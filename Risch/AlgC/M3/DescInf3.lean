import Risch.AlgC.M3.BiInfMax

/-!
# ADR 0060 stage S3: residue maps at infinity on K1 (for the descent at infinity, `torsion_of_elementary3`)

On `E : wⁿ = tʳ·V(t)`, `V(0) ≠ 0` (the K1 curve at infinity, over any field `K` of characteristic 0), with
`biInf`'s elements `bⱼ = wʲ/t^{⌊jr/n⌋}`:
* `exists_den_smul_mem_span`: every element of `FF E` has a nonzero multiple `D·z`, `D ∈ K[t]`, in the
  `K[t]`-span of the `bⱼ`;
* `ringHom_eq_of_u`: two ring homs `OC E → A` (`A` a reduced ring) that agree on `K`, kill `t` and agree on
  `u = wᵉ/t^{r'}` are equal (local maximality of `biInf` at `t`, `local_max`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Polynomial

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {E : Curve K} [Fact (Irreducible E.toPolyK)]

/-- **Clearing denominators into the span of `B`** when `B.elem j = yʲ/x^{aⱼ}`. -/
lemma exists_den_smul_mem_span {U : K[X]}
    (hE : E.toPolyK = X ^ E.n - Polynomial.C (algebraMap K[X] (RatFunc K) U))
    (B : OrderBasis K) (a : ℕ → ℕ) (hB : ∀ j : Fin E.n, B.elem E j = yF E ^ (j : ℕ) * ((xF E) ^ a j)⁻¹)
    (z : FF E) : ∃ D : K[X], D ≠ 0 ∧ D • z ∈ B.span E := by
  classical
  have hne : E.toPolyK ≠ 0 := (Fact.out : Irreducible E.toPolyK).ne_zero
  set pb := AdjoinRoot.powerBasis hne with hpb
  have hdim : pb.dim = E.n := by
    rw [hpb, AdjoinRoot.powerBasis_dim, hE, Polynomial.natDegree_X_pow_sub_C]
  have hz := pb.basis.sum_repr z
  set r : Fin pb.dim → RatFunc K := fun i => pb.basis.repr z i with hr
  set D : K[X] := ∏ i, (r i).denom with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => RatFunc.denom_ne_zero _
  have hx0 : xF E ≠ 0 := by
    rw [xF]; exact (_root_.map_ne_zero _).2 RatFunc.X_ne_zero
  -- `D·rᵢ` is a polynomial
  have hpol : ∀ i, ∃ c : K[X], algebraMap K[X] (RatFunc K) D * r i = algebraMap K[X] (RatFunc K) c := by
    intro i
    refine ⟨(∏ j ∈ Finset.univ.erase i, (r j).denom) * (r i).num, ?_⟩
    rw [hD, ← Finset.mul_prod_erase Finset.univ (fun j => (r j).denom) (Finset.mem_univ i), map_mul, map_mul]
    have hd : algebraMap K[X] (RatFunc K) (r i).denom ≠ 0 :=
      (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 (RatFunc.denom_ne_zero _)
    have h2 : algebraMap K[X] (RatFunc K) (r i).denom * r i = algebraMap K[X] (RatFunc K) (r i).num := by
      nth_rewrite 2 [← RatFunc.num_div_denom (r i)]
      field_simp
    calc algebraMap K[X] (RatFunc K) (r i).denom * algebraMap K[X] (RatFunc K) (∏ j ∈ Finset.univ.erase i, (r j).denom) * r i
        = algebraMap K[X] (RatFunc K) (∏ j ∈ Finset.univ.erase i, (r j).denom) *
            (algebraMap K[X] (RatFunc K) (r i).denom * r i) := by ring
      _ = _ := by rw [h2]
  choose c hc using hpol
  refine ⟨D, hD0, ?_⟩
  rw [← hz, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hi : (i : ℕ) < E.n := hdim ▸ i.2
  have hbi : pb.basis i = yF E ^ (i : ℕ) := by
    rw [PowerBasis.basis_eq_pow]
    show (AdjoinRoot.powerBasis hne).gen ^ (i : ℕ) = _
    rw [AdjoinRoot.powerBasis_gen]; rfl
  have hyi : yF E ^ (i : ℕ) = (xF E) ^ a i * B.elem E ⟨i, hi⟩ := by
    rw [hB ⟨i, hi⟩]; field_simp
  have hxX : xF E = algebraMap K[X] (FF E) X := by
    rw [xF, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF E), RatFunc.algebraMap_X]
  have key : algebraMap K[X] (FF E) D * algebraMap (RatFunc K) (FF E) (r i) = algebraMap K[X] (FF E) (c i) := by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF E), IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF E) (c i),
      ← map_mul, hc i]
  have : D • (pb.basis.repr z i • pb.basis i) = (c i * X ^ a i) • B.elem E ⟨i, hi⟩ := by
    rw [hbi, hyi]
    simp only [Algebra.smul_def]
    rw [map_mul, map_pow, ← hxX, ← key]
    show _ * (algebraMap (RatFunc K) (FF E) (r i) * _) = _
    ring
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- `bⱼⁿ = t^{rj − n·aⱼ}·Vʲ`. -/
lemma b_pow_n {n r e r' : ℕ} {U V : K[X]}
    (hE : E.toPolyK = X ^ n - Polynomial.C (algebraMap K[X] (RatFunc K) U))
    (hUV : U = X ^ r * V) (he : 0 < e) (hrn : r' * n = e * r) (j : ℕ) :
    n * (j * r' / e) ≤ r * j ∧
    (yF E ^ j * ((xF E) ^ (j * r' / e))⁻¹) ^ n =
      algebraMap K[X] (FF E) (X ^ (r * j - n * (j * r' / e)) * V ^ j) := by
  have hle : n * (j * r' / e) ≤ r * j := by
    have h1 : e * (j * r' / e) ≤ j * r' := Nat.mul_div_le _ _
    have h2 : n * (e * (j * r' / e)) ≤ n * (j * r') := Nat.mul_le_mul_left _ h1
    have h3 : e * (n * (j * r' / e)) ≤ e * (r * j) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h3 he
  refine ⟨hle, ?_⟩
  have hx0 := Risch.GC.K.xF_ne_zero E
  rw [mul_pow, ← pow_mul, mul_comm j n, pow_mul, yF_pow_eq hE, hUV,
    inv_pow, ← pow_mul, map_mul, map_pow, ← Risch.GC.K.xF_eq_algebraMap, map_mul, map_pow, map_pow,
    ← Risch.GC.K.xF_eq_algebraMap]
  field_simp
  rw [← pow_add, mul_comm (j * r' / e) n, Nat.add_sub_cancel' hle, mul_pow, ← pow_mul, mul_comm r j]

/-- `n·aⱼ < r·j` when `e ∤ j` (`gcd(e, r') = 1`). -/
lemma lt_of_not_dvd {n r e r' j : ℕ} (he : 0 < e) (hrn : r' * n = e * r) (hcop : Nat.Coprime e r')
    (hn0 : 0 < n) (hj : ¬ e ∣ j) : n * (j * r' / e) < r * j := by
  have h1 : e * (j * r' / e) < j * r' := by
    have hlt := Nat.mul_div_le (j * r') e
    rcases Nat.lt_or_eq_of_le hlt with h | h
    · exact h
    · exfalso; apply hj
      have : e ∣ j * r' := ⟨_, h.symm⟩
      exact hcop.dvd_of_dvd_mul_right this
  have h3 : e * (n * (j * r' / e)) < e * (r * j) := by
    have : n * (e * (j * r' / e)) < n * (j * r') := Nat.mul_lt_mul_of_pos_left h1 hn0
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left h3

set_option synthInstance.maxHeartbeats 200000 in
/-- A ring hom killing `t` reads a polynomial at `0`. -/
lemma ringHom_poly {A : Type} [CommRing A] (ψ : Risch.GC.K.OC E →+* A)
    (hX : ψ (algebraMap K[X] (Risch.GC.K.OC E) X) = 0) (p : K[X]) :
    ψ (algebraMap K[X] (Risch.GC.K.OC E) p) = ψ (algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C (p.coeff 0))) := by
  conv_lhs => rw [← Polynomial.X_mul_divX_add p]
  rw [map_add, map_mul, map_add, map_mul, hX, zero_mul, zero_add]

set_option synthInstance.maxHeartbeats 200000 in
/-- **Residue maps at infinity are determined by `u`** (cyclic-specific shape, any `K`). -/
theorem ringHom_eq_of_u {r e r' : ℕ} {U V : K[X]}
    (hE : E.toPolyK = X ^ E.n - Polynomial.C (algebraMap K[X] (RatFunc K) U))
    (hUV : U = X ^ r * V) (hV0 : V.coeff 0 ≠ 0) (hn0 : 0 < E.n) (he : 0 < e) (hrn : r' * E.n = e * r)
    (hcop : Nat.Coprime e r')
    (B : OrderBasis K) (hB : ∀ j : Fin E.n, B.elem E j = yF E ^ (j : ℕ) * ((xF E) ^ ((j : ℕ) * r' / e))⁻¹)
    {A : Type} [Field A] (ψ₁ ψ₂ : Risch.GC.K.OC E →+* A)
    (hK : ∀ c : K, ψ₁ (algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C c)) =
      ψ₂ (algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C c)))
    (h₁ : ψ₁ (algebraMap K[X] (Risch.GC.K.OC E) X) = 0) (h₂ : ψ₂ (algebraMap K[X] (Risch.GC.K.OC E) X) = 0)
    (u : Risch.GC.K.OC E) (hu : (u : FF E) = yF E ^ e * ((xF E) ^ r')⁻¹) (hψu : ψ₁ u = ψ₂ u) : ψ₁ = ψ₂ := by
  classical
  obtain ⟨hbI, hmax⟩ := local_max hE hUV hV0 hn0 he hrn B hB
  -- the basis elements in `OC`
  set b : Fin E.n → Risch.GC.K.OC E := fun j => ⟨B.elem E j, hbI j⟩ with hb
  have hψb : ∀ j, ψ₁ (b j) = ψ₂ (b j) := by
    intro j
    by_cases hj : e ∣ (j : ℕ)
    · obtain ⟨k, hk⟩ := hj
      have : b j = u ^ k := by
        apply Subtype.ext
        rw [SubmonoidClass.coe_pow, hu]
        show B.elem E j = _
        rw [hB j, hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ he, mul_pow, ← pow_mul, inv_pow, ← pow_mul, mul_comm k r']
      rw [this, map_pow, map_pow, hψu]
    · obtain ⟨hle, hpow⟩ := b_pow_n hE hUV he hrn (j : ℕ)
      have hlt := lt_of_not_dvd he hrn hcop hn0 hj
      have hbn : b j ^ E.n = algebraMap K[X] (Risch.GC.K.OC E) (X ^ (r * j - E.n * (j * r' / e)) * V ^ (j : ℕ)) := by
        apply Subtype.ext
        rw [SubmonoidClass.coe_pow]
        show B.elem E j ^ E.n = _
        rw [hB j, hpow]; rfl
      have hz : ∀ ψ : Risch.GC.K.OC E →+* A, ψ (algebraMap K[X] (Risch.GC.K.OC E) X) = 0 → ψ (b j) = 0 := by
        intro ψ hX
        apply pow_eq_zero_iff hn0.ne' |>.1
        rw [← map_pow, hbn, map_mul, map_mul, map_pow, map_pow, hX, zero_pow (by omega), zero_mul]
      rw [hz ψ₁ h₁, hz ψ₂ h₂]
  have hψp : ∀ p : K[X], ψ₁ (algebraMap K[X] (Risch.GC.K.OC E) p) = ψ₂ (algebraMap K[X] (Risch.GC.K.OC E) p) :=
    fun p => by rw [ringHom_poly ψ₁ h₁, ringHom_poly ψ₂ h₂, hK]
  ext z
  obtain ⟨D, hD0, hDz⟩ := exists_den_smul_mem_span hE B (fun j => j * r' / e) hB (z : FF E)
  -- `D = tᵏ·s`, `s(0) ≠ 0`
  obtain ⟨s, hDs, hs0⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd D hD0 0
  rw [map_zero, sub_zero] at hDs hs0
  have hs0' : s.coeff 0 ≠ 0 := fun h0 => hs0 (Polynomial.X_dvd_iff.2 h0)
  have hsz : s • (z : FF E) ∈ B.span E :=
    hmax _ (IsIntegral.smul s z.2) ⟨Polynomial.rootMultiplicity 0 D, by rw [smul_smul, ← hDs]; exact hDz⟩
  rw [OrderBasis.span, Submodule.mem_span_range_iff_exists_fun] at hsz
  obtain ⟨f, hf⟩ := hsz
  have hOC : algebraMap K[X] (Risch.GC.K.OC E) s * z = ∑ j, algebraMap K[X] (Risch.GC.K.OC E) (f j) * b j := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, AddSubmonoidClass.coe_finset_sum, hb]
    rw [← Algebra.smul_def, ← hf]
    simp only [Algebra.smul_def]
  have key : ∀ ψ : Risch.GC.K.OC E →+* A, ψ (algebraMap K[X] (Risch.GC.K.OC E) s) * ψ z =
      ∑ j, ψ (algebraMap K[X] (Risch.GC.K.OC E) (f j)) * ψ (b j) := by
    intro ψ; rw [← map_mul, hOC, map_sum]; simp only [map_mul]
  have hinj : ψ₁ (algebraMap K[X] (Risch.GC.K.OC E) s) ≠ 0 := by
    rw [ringHom_poly ψ₁ h₁]
    have : (ψ₁.comp ((algebraMap K[X] (Risch.GC.K.OC E)).comp Polynomial.C)) (s.coeff 0) ≠ 0 :=
      (_root_.map_ne_zero _).2 hs0'
    exact this
  have k1 := key ψ₁
  have k2 := key ψ₂
  rw [← hψp s] at k2
  have : ψ₁ (algebraMap K[X] (Risch.GC.K.OC E) s) * ψ₁ z = ψ₁ (algebraMap K[X] (Risch.GC.K.OC E) s) * ψ₂ z := by
    rw [k1, k2]
    exact Finset.sum_congr rfl fun j _ => by rw [hψp, hψb]
  exact mul_left_cancel₀ hinj this

end Risch.AlgC.M3
