import Risch.AlgC.M3.SanityGcd3
import Risch.AlgC.M3.ResDivInfPl3
import Risch.AlgC.M3.ResDivSupp3
import Risch.AlgC.M3.BiInfMax

/-!
# ADR 0060 stage S4: M3-S12d `overPl3_inf_unique` (one infinite place under each point at infinity)

At every infinite place `w` of a K1 curve, `z₀ = y^{n/g}/x^{d/g}` is integral (`phiInf z₀ = wᵉ/t^{r'}`), so
`I_w = {P ∈ ℚ[X] : P(z₀) ∈ w}` is a prime ideal (`idealInf`); it contains `Yᵍ − ℓ` (`z₀ᵍ − ℓ = V(t) − ℓ ∈ t·OC`),
so it is `(q_w)` for one factor `q_w` of `Yᵍ − ℓ`. At the listed place of the factor `q` it contains `q`
(`inf_place_vals`). A point `u` (`uᵍ = ℓ`) lies over `w` iff `q_w(u) = 0`, i.e. iff `q_w` is `u`'s minimal
polynomial over `ℚ`: one place.
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

section Ideal

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

/-- `phiInf` on a `ℚ`-polynomial in an element. -/
lemma phiInf_eval₂ (P : ℚ[X]) (z : FF C) :
    phiInf C (P.eval₂ (algebraMap ℚ (FF C)) z) = P.eval₂ (algebraMap ℚ (FF C.atInf)) (phiInf C z) := by
  rw [show phiInf C (P.eval₂ (algebraMap ℚ (FF C)) z) =
    ((phiInf C : FF C →+* FF C.atInf)) (P.eval₂ (algebraMap ℚ (FF C)) z) from rfl, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_rat _ _

/-- `z₀` at infinity is `wᵉ/t^{r'}`, integral over `ℚ[t]`, with `(wᵉ/t^{r'})ᵍ = V(t)`, `V(0) = ℓ`. -/
lemma z0_inf_facts (h : kumSqf C = true) {f : PQ} (hf : superF C = some f) :
    ∃ V : ℚ[X], V.coeff 0 = (infData3 C).ℓ ∧
      IsIntegral (Polynomial ℚ) (phiInf C (z0F C f)) ∧
      phiInf C (z0F C f) ^ (infData3 C).g = algebraMap ℚ[X] (FF C.atInf) V := by
  classical
  obtain ⟨hn2, hDn, he1, heg, hrg, -, -, hU, hUr, hℓ, -, -, hsU, -, -, -, -⟩ := inf3_ctx h
  obtain ⟨T', hT', -, -, -, hD3⟩ := infData3_facts h
  have hTf : T' = f := Option.some.inj (hT'.symm.trans hf)
  subst hTf
  set D := infData3 C with hD
  have hdvd : (X : ℚ[X]) ^ D.r ∣ tp D.U := Polynomial.X_pow_dvd_iff.2 hU
  obtain ⟨V, hV⟩ := hdvd
  have hV0 : V.coeff 0 = D.ℓ := by
    have := congrArg (fun p => Polynomial.coeff p D.r) hV
    simp only [Polynomial.coeff_X_pow_mul', le_refl, if_true, Nat.sub_self] at this
    rw [← this, hUr]
  have hE : C.atInf.toPolyK = X ^ C.atInf.n - Polynomial.C (algebraMap ℚ[X] (RatFunc ℚ) (tp D.U)) := by
    rw [Curve.toPolyK, toPoly_of_superF C.atInf hsU, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
  have hnC : C.atInf.n = C.n := rfl
  have hrn : D.r' * C.atInf.n = D.e * D.r := by rw [hnC, ← hDn, ← heg, ← hrg]; ring
  have hz : z0F C T' = yF C ^ D.e * ((xF C) ^ (T'.natDegree / D.g))⁻¹ := by
    rw [z0F, div_eq_mul_inv, zExpK1, hD3]
  have hphi : phiInf C (z0F C T') = yF C.atInf ^ D.e * ((xF C.atInf) ^ D.r')⁻¹ := by
    rw [hz, phiInf_u h hf]
  refine ⟨V, hV0, ?_, ?_⟩
  · have := b_integral (E := C.atInf) hE hV (by rw [hnC]; omega) (by omega) hrn D.e
    rwa [Nat.mul_div_cancel_left _ (by omega), ← hphi] at this
  · have hx0 := Risch.GC.K.xF_ne_zero C.atInf
    rw [hphi, mul_pow, ← pow_mul, heg, hDn, ← hnC, yF_pow_eq hE, inv_pow, ← pow_mul,
      show D.r' * D.g = D.r from hrg, hV, map_mul, map_pow, ← Risch.GC.K.xF_eq_algebraMap]
    field_simp

/-- `z₀` at infinity, as an element of `OC(C at ∞)`. -/
noncomputable def zInfOC (h : kumSqf C = true) {f : PQ} (hf : superF C = some f) : OC C.atInf :=
  ⟨phiInf C (z0F C f), by obtain ⟨V, -, hI, -⟩ := z0_inf_facts h hf; exact hI⟩

/-- **`I_w = {P : P(z₀) ∈ w}`**, the kernel of `ℚ[X] → OC/w`, `X ↦ z₀`. -/
noncomputable def idealInf (h : kumSqf C = true) {f : PQ} (hf : superF C = some f) (w : InfPlace C) :
    Ideal ℚ[X] :=
  Ideal.comap (Polynomial.eval₂RingHom (algebraMap ℚ (OC C.atInf)) (zInfOC h hf)) w.1.asIdeal

lemma mem_idealInf (h : kumSqf C = true) {f : PQ} (hf : superF C = some f) (w : InfPlace C) (P : ℚ[X]) :
    P ∈ idealInf h hf w ↔ Place.val C (.inr w) (Polynomial.aeval (z0F C f) P) < 1 := by
  have hρ : algebraMap (OC C.atInf) (FF C.atInf)
      ((Polynomial.eval₂RingHom (algebraMap ℚ (OC C.atInf)) (zInfOC h hf)) P) =
      P.eval₂ (algebraMap ℚ (FF C.atInf)) (phiInf C (z0F C f)) := by
    rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
    congr 1
  have key : Place.val C (.inr w) (Polynomial.aeval (z0F C f) P) = w.1.valuation (FF C.atInf)
      (algebraMap (OC C.atInf) (FF C.atInf) ((Polynomial.eval₂RingHom (algebraMap ℚ (OC C.atInf)) (zInfOC h hf)) P)) := by
    show w.1.valuation (FF C.atInf) (phiInf C (Polynomial.aeval (z0F C f) P)) = _
    rw [hρ, Polynomial.aeval_def, phiInf_eval₂]
  rw [key, w.1.valuation_lt_one_iff_mem]
  rfl

instance idealInf_prime (h : kumSqf C = true) {f : PQ} (hf : superF C = some f) (w : InfPlace C) :
    (idealInf h hf w).IsPrime := by
  haveI := w.1.isPrime; unfold idealInf; infer_instance

lemma one_not_mem_idealInf (h : kumSqf C = true) {f : PQ} (hf : superF C = some f) (w : InfPlace C) :
    (1 : ℚ[X]) ∉ idealInf h hf w := fun h1 => (idealInf_prime h hf w).ne_top ((Ideal.eq_top_iff_one _).2 h1)

/-- `Yᵍ − ℓ ∈ I_w`: `z₀ᵍ − ℓ = V(t) − ℓ ∈ t·OC ⊆ w`. -/
lemma pow_sub_mem_idealInf (h : kumSqf C = true) {f : PQ} (hf : superF C = some f) (w : InfPlace C) :
    (X ^ (infData3 C).g - Polynomial.C (infData3 C).ℓ : ℚ[X]) ∈ idealInf h hf w := by
  obtain ⟨V, hV0, -, hVg⟩ := z0_inf_facts h hf
  have hdvd : (X : ℚ[X]) ∣ V - Polynomial.C (infData3 C).ℓ := by
    rw [Polynomial.X_dvd_iff, coeff_sub, coeff_C_zero, hV0, sub_self]
  obtain ⟨W, hW⟩ := hdvd
  rw [idealInf, Ideal.mem_comap]
  have heq : (Polynomial.eval₂RingHom (algebraMap ℚ (OC C.atInf)) (zInfOC h hf))
      (X ^ (infData3 C).g - Polynomial.C (infData3 C).ℓ) =
      algebraMap ℚ[X] (OC C.atInf) X * algebraMap ℚ[X] (OC C.atInf) W := by
    apply Subtype.ext
    rw [← map_mul, ← hW]
    simp only [Polynomial.coe_eval₂RingHom, eval₂_sub, eval₂_X_pow, eval₂_C]
    show (zInfOC h hf : FF C.atInf) ^ (infData3 C).g - algebraMap ℚ (FF C.atInf) (infData3 C).ℓ =
      algebraMap ℚ[X] (FF C.atInf) (V - Polynomial.C (infData3 C).ℓ)
    rw [show (zInfOC h hf : FF C.atInf) = phiInf C (z0F C f) from rfl, hVg, map_sub,
      IsScalarTower.algebraMap_apply ℚ ℚ[X] (FF C.atInf), Polynomial.algebraMap_apply]
    rfl
  rw [heq]
  exact Ideal.mul_mem_right _ _ w.2

/-- **`I_w = (q_w)`** for one factor `q_w` of `Yᵍ − ℓ`. -/
lemma idealInf_eq_span (h : kumSqf C = true) {f : PQ} (hf : superF C = some f) (w : InfPlace C) :
    ∃ q ∈ infFactors3 (infData3 C), idealInf h hf w = Ideal.span {tp q} := by
  classical
  obtain ⟨hfac, -, hprod⟩ := infFactors3_facts h
  have hmem := pow_sub_mem_idealInf h hf w
  rw [← hprod] at hmem
  rw [← Multiset.prod_coe] at hmem
  obtain ⟨p, hp, hpI⟩ := ((idealInf_prime h hf w).multiset_prod_mem_iff_exists_mem _).1 hmem
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hp)
  refine ⟨q, hq, ?_⟩
  have hmax := PrincipalIdealRing.isMaximal_of_irreducible (hfac q hq).2.1
  exact (hmax.eq_of_le (idealInf_prime h hf w).ne_top
    ((Ideal.span_singleton_le_iff_mem _).2 hpI)).symm

end Ideal

section Listed

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

lemma z0F_eq (h : kumSqf C = true) {f : PQ} (hf : superF C = some f) :
    z0F C f = yF C ^ (infData3 C).e * ((xF C) ^ (f.natDegree / (infData3 C).g))⁻¹ := by
  obtain ⟨T', hT', -, -, -, hD3⟩ := infData3_facts h
  have hTf : T' = f := Option.some.inj (hT'.symm.trans hf)
  subst hTf
  rw [z0F, div_eq_mul_inv, zExpK1, hD3]

/-- The support `⟨[], fibreInfOf3 C⟩` passes `checkSuppP3`: every infinite place is listed. -/
lemma suppFacts_inf3 (h : kumSqf C = true) :
    SuppFacts C (powB C.n) (mcPow C) (biInf C) (mcInf C) ⟨[], fibreInfOf3 C⟩ := by
  apply checkSuppP3_facts
  unfold checkSuppP3
  simp only [Bool.and_eq_true, List.all_nil, List.map_nil, List.length_nil, List.range_zero, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨h, checkC01_mcPow3 _ h⟩, checkC01_mcInf3 _ h⟩, trivial⟩, checkFibre_fibreInfOf3 _ h⟩, rfl⟩, trivial⟩

/-- At the listed place of the factor `qᵢ`, `qᵢ ∈ I_w`. -/
lemma mem_idealInf_listed (h : kumSqf C = true) {f : PQ} (hf : superF C = some f) (i : ℕ)
    (hi : i < (infFactors3 (infData3 C)).length) (w : InfPlace C)
    (hw : PlaceIs C.atInf ((fibreInfOf3 C).places[i]'(by rw [fibreInfOf3_length]; exact hi)) w.1.asIdeal) :
    tp ((infFactors3 (infData3 C))[i]) ∈ idealInf h hf w := by
  classical
  obtain ⟨T', hT', -, -, -, hD3⟩ := infData3_facts h
  have hTf : T' = f := Option.some.inj (hT'.symm.trans hf)
  subst hTf
  obtain ⟨hn2, hDn, -, heg, -⟩ := inf3_ctx h
  have hDg : (infData3 C).g = Nat.gcd C.n T'.natDegree := by rw [hD3]
  have hDℓ : (infData3 C).ℓ = T'.leadingCoeff := by rw [hD3]
  obtain ⟨-, hqv⟩ := inf_place_vals h hT' i hi w hw
  obtain ⟨hfac, -, -⟩ := infFactors3_facts h
  set q := (infFactors3 (infData3 C))[i] with hqdef
  obtain ⟨hqlc, -, hqK⟩ := hfac q (List.getElem_mem hi)
  have hg1 : 1 ≤ (infData3 C).g := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at heg; omega
  have hqdeg : q.natDegree ≤ (infData3 C).g := by
    have h1 := Polynomial.natDegree_le_of_dvd hqK (Polynomial.X_pow_sub_C_ne_zero (by omega) _)
    rw [Polynomial.natDegree_X_pow_sub_C] at h1
    rw [CPolynomial.natDegree_toPoly]; exact h1
  rcases Nat.lt_or_ge q.natDegree (infData3 C).g with hlt | hge
  · rw [mem_idealInf, Polynomial.aeval_def, z0F_eq h hT']
    exact hqv hlt
  · have hqe : tp q = X ^ (infData3 C).g - Polynomial.C (infData3 C).ℓ := by
      have hm : (tp q).Monic := monic_of_lc hqlc
      have hdq : (tp q).natDegree = (infData3 C).g := by
        rw [← CPolynomial.natDegree_toPoly]; exact le_antisymm hqdeg hge
      exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hm
        (Polynomial.monic_X_pow_sub_C _ (by omega)) hqK (by rw [Polynomial.natDegree_X_pow_sub_C, hdq])).symm
    rw [hqe]; exact pow_sub_mem_idealInf h hT' w

/-- The listed place of `fibreInfOf3`'s `i`-th witness, as an infinite place, and its uniqueness. -/
lemma exists_inf_place_listed (h : kumSqf C = true) (i : ℕ) (hi : i < (infFactors3 (infData3 C)).length) :
    ∃ w : InfPlace C, PlaceIs C.atInf ((fibreInfOf3 C).places[i]'(by rw [fibreInfOf3_length]; exact hi))
        w.1.asIdeal ∧
      ∀ w' : InfPlace C, PlaceIs C.atInf ((fibreInfOf3 C).places[i]'(by rw [fibreInfOf3_length]; exact hi))
        w'.1.asIdeal → w' = w := by
  classical
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf h
  obtain ⟨hn2, hDn, he1, heg, -⟩ := inf3_ctx h
  have hi' : i < (fibreInfOf3 C).places.length := by rw [fibreInfOf3_length]; exact hi
  set q := (infFactors3 (infData3 C))[i] with hqdef
  obtain ⟨hfac, -, -⟩ := infFactors3_facts h
  obtain ⟨hqlc, hqirr, hqK⟩ := hfac q (List.getElem_mem hi)
  have hg1 : 0 < (infData3 C).g := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at heg; omega)
  obtain ⟨μ, B, rg, heq, hμlc, hμirr, -, h0, -⟩ := infWq3_spec (C := C) (infN3 (infData3 C)) q hqlc hqirr hqK hDn hg1
  have hβ : ev μ B ^ (infData3 C).g = algebraMap ℚ (Kμ μ) (infData3 C).ℓ := by
    obtain ⟨k, hk⟩ := hqK
    have := congrArg (Polynomial.aeval (ev μ B)) hk
    rw [map_mul, h0, zero_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at this
    exact sub_eq_zero.1 this
  haveI : Fact (Irreducible (tp μ)) := ⟨hμirr⟩
  have hfw := checkFibre_fibreInfOf3 C h
  have hmax := checkC01_basis (checkC01_mcInf3 C h)
  obtain ⟨v0, ε, hε, -, huniq, hbr⟩ := val_bridge_of C.atInf (biInf C) (mcInf C) hmax (fibreInfOf3 C) hfw ⟨i, hi'⟩
  have hget : (fibreInfOf3 C).places.get ⟨i, hi'⟩ = infW3 (infData3 C) (infN3 (infData3 C)) μ B rg := by
    rw [← heq]; simp [fibreInfOf3_places, hqdef]
  obtain ⟨hx, -⟩ := inf_witness_vals h hT q μ B rg hμlc hβ h0 hmax v0 _ hget ε hε hbr
  have hX : algebraMap ℚ[X] (OC C.atInf) X ∈ v0.asIdeal := by
    have hxe : algebraMap (OC C.atInf) (FF C.atInf) (algebraMap ℚ[X] (OC C.atInf) X) = xF C.atInf := by
      rw [← IsScalarTower.algebraMap_apply, xF_eq_algebraMap]
    have : v0.valuation (FF C.atInf) (xF C.atInf) = WithZero.exp (-((infData3 C).e : ℤ)) := hx
    have h1 : v0.valuation (FF C.atInf) (algebraMap (OC C.atInf) (FF C.atInf) (algebraMap ℚ[X] (OC C.atInf) X)) < 1 := by
      rw [hxe, this, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    exact (v0.valuation_lt_one_iff_mem _).1 h1
  refine ⟨⟨v0, hX⟩, (huniq v0).2 rfl, fun w' hw' => Subtype.ext ((huniq w'.1).1 hw')⟩

end Listed

section Main

open Polynomial

/-- **M3-S12d. One point per embedding:** over an algebraically closed `𝕂`-image, each place at infinity
`w` of a K1 curve has exactly `f_w` points `.inr u` over it (its residue degree), and distinct places
have disjoint sets: `OverPl3` at infinity is the analogue of D-S2's finite case (`overPl_unique`). -/
theorem overPl3_inf_unique {p : ℕ} [Fact p.Prime] (C : Curve) [Fact (Irreducible C.toPolyK)] (hk : kumSqf C = true) (f : PQ)
    (hf : superF C = some f) (u : PtK3 (PadicAlgCl p)) (hu : onCurveK3 C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) u)
    (hinf : u.isRight) :
    ∃! w : InfPlace C, OverPl3 (p := p) C f (.inr w) u  := by
  classical
  cases u with
  | inl _ => simp at hinf
  | inr u0 =>
  obtain ⟨T', hT', -, -, -, hD3⟩ := infData3_facts hk
  have hTf : T' = f := Option.some.inj (hT'.symm.trans hf)
  subst hTf
  obtain ⟨hn2, hDn, -, heg, -⟩ := inf3_ctx hk
  have hDg : (infData3 C).g = Nat.gcd C.n T'.natDegree := by rw [hD3]
  have hDℓ : (infData3 C).ℓ = T'.leadingCoeff := by rw [hD3]
  obtain ⟨hfac, hnd, hprod⟩ := infFactors3_facts hk
  -- `uᵍ = ℓ`
  have hdegK : (toKK (p := p) (tp T')).natDegree = T'.natDegree := by
    rw [toKK, natDegree_map_eq_of_injective (algebraMap ℚ (PadicAlgCl p)).injective, CPolynomial.natDegree_toPoly]
  have hlcK : (toKK (p := p) (tp T')).leadingCoeff = algebraMap ℚ (PadicAlgCl p) T'.leadingCoeff := by
    rw [toKK, leadingCoeff_map_of_injective (algebraMap ℚ (PadicAlgCl p)).injective, CPolynomial.leadingCoeff_toPoly]
  have hug : ((X ^ (infData3 C).g - Polynomial.C (infData3 C).ℓ : ℚ[X]).map (algebraMap ℚ (PadicAlgCl p))).eval u0 = 0 := by
    have : (X ^ Nat.gcd C.n (toKK (p := p) (tp T')).natDegree -
        Polynomial.C (toKK (p := p) (tp T')).leadingCoeff : (PadicAlgCl p)[X]).IsRoot u0 := hu
    rw [hdegK, hlcK] at this
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hDg, hDℓ]
    exact this
  -- the factor `q` with `q(u) = 0`
  rw [← hprod, Polynomial.map_list_prod, Polynomial.eval_list_prod, List.prod_eq_zero_iff] at hug
  obtain ⟨P, hP, hPe⟩ := List.mem_map.1 hug
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hP
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hQ
  obtain ⟨hqlc, hqirr, -⟩ := hfac q hq
  have hqm : (tp q).Monic := monic_of_lc hqlc
  -- `OverPl3` at infinity is `I_w`'s vanishing at `u`
  have hover : ∀ w' : InfPlace C, OverPl3 (p := p) C T' (.inr w') (.inr u0) ↔
      ∀ P ∈ idealInf hk hT' w', (P.map (algebraMap ℚ (PadicAlgCl p))).eval u0 = 0 := by
    intro w'
    show (onCurveK3 C.n (toKK (p := p) (tp T')) (.inr u0) ∧ ∀ P : ℚ[X],
      Place.val C (.inr w') (Polynomial.aeval (z0F C T') P) < 1 →
        (P.map (algebraMap ℚ (PadicAlgCl p))).eval u0 = 0) ↔ _
    constructor
    · rintro ⟨-, hP⟩ P hPm; exact hP P ((mem_idealInf hk hT' w' P).1 hPm)
    · intro hP; exact ⟨hu, fun P hval => hP P ((mem_idealInf hk hT' w' P).2 hval)⟩
  -- the place of `q`
  obtain ⟨i, hi, hqi⟩ := List.getElem_of_mem hq
  obtain ⟨w, hw, hwu⟩ := exists_inf_place_listed hk i hi
  have hIw : idealInf hk hT' w = Ideal.span {tp q} := by
    have hm := mem_idealInf_listed hk hT' i hi w hw
    rw [hqi] at hm
    exact ((PrincipalIdealRing.isMaximal_of_irreducible hqirr).eq_of_le (idealInf_prime hk hT' w).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 hm)).symm
  -- monic irreducible factors with a common root are equal
  have hmin : ∀ q' ∈ infFactors3 (infData3 C),
      ((tp q').map (algebraMap ℚ (PadicAlgCl p))).eval u0 = 0 → tp q' = tp q := by
    intro q' hq' hq'u
    obtain ⟨hq'lc, hq'irr, -⟩ := hfac q' hq'
    have h1 : Polynomial.aeval u0 (tp q) = 0 := by rw [Polynomial.aeval_def, ← eval_map]; exact hPe
    have h2 : Polynomial.aeval u0 (tp q') = 0 := by rw [Polynomial.aeval_def, ← eval_map]; exact hq'u
    rw [minpoly.eq_of_irreducible_of_monic hq'irr h2 (monic_of_lc hq'lc),
      minpoly.eq_of_irreducible_of_monic hqirr h1 hqm]
  refine ⟨w, (hover w).2 fun P hPm => ?_, fun w' hw' => ?_⟩
  · rw [hIw, Ideal.mem_span_singleton] at hPm
    obtain ⟨c, rfl⟩ := hPm
    rw [Polynomial.map_mul, eval_mul, hPe, zero_mul]
  · obtain ⟨q', hq', hIw'⟩ := idealInf_eq_span hk hT' w'
    have hq'u := (hover w').1 hw' _ (by rw [hIw']; exact Ideal.subset_span rfl)
    have hqq := hmin q' hq' hq'u
    obtain ⟨i', hi'S, hw'i⟩ := inf_listed_of C (suppFacts_inf3 hk) w'
    have hi'' : i' < (infFactors3 (infData3 C)).length := by
      rw [← fibreInfOf3_length]; exact hi'S
    have hm' := mem_idealInf_listed hk hT' i' hi'' w' hw'i
    rw [hIw', hqq, Ideal.mem_span_singleton] at hm'
    obtain ⟨hlc', hirr', -⟩ := hfac _ (List.getElem_mem hi'')
    have hassoc : Associated (tp q) (tp (infFactors3 (infData3 C))[i']) :=
      hqirr.associated_of_dvd hirr' hm'
    have heq' : tp (infFactors3 (infData3 C))[i'] = tp q :=
      (Polynomial.eq_of_monic_of_associated hqm (monic_of_lc hlc') hassoc).symm
    have hidx : (infFactors3 (infData3 C))[i'] = (infFactors3 (infData3 C))[i] := by
      rw [hqi]; exact CPolynomial.toPoly_injective heq'
    have hii : i' = i := (hnd.getElem_inj_iff).1 hidx
    subst hii
    exact hwu w' hw'i
end Main


end Risch.AlgC.M3
