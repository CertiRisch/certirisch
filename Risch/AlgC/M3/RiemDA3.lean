import Risch.AlgC.M3.RedModel3
import Risch.AlgC.M3.InfDatum
import Risch.G5.RiemDA
import Risch.G5.RiemDAp
import Risch.G5.K.RiemDAp

/-!
# ADR 0060 stage S4: `ℓ(dĀ) = 1` at full rank on K1 (`eq_dA_of_linEq3`, `eq_dA_of_linEqσ3`)

M2's `eq_dA_generic` (F-S1, C4a + C4c) on `PtK3`, with no `gcd` condition (`eq_dA_generic3`). The affine
steps are M2's. At the `g` points at infinity `.inr u` (cyclic-specific: K1's branch `x = s^{−e}`,
`y = s^{−β}·U`, `U(0)ᵉ = u`):
- `ord(q) = −e·deg q` (`ordK3_cstK_inr`) and orders multiply (`ordK3_smulK_inr`);
- **the weights** (`weight_le_inf3`): if `Σ bₖ(x)yᵏ` has order `≥ −N` at every `.inr u`, then
  `e·deg bₖ + β·k ≤ N`. The top-weight terms have `k ≡ k₀ mod e` (`gcd(e, β) = 1`); their leading
  coefficient at `u` is `c^{k₀ mod e}·Q(u)` with `Q ≠ 0`, `deg Q < g`, so it is nonzero at one of the `g`
  distinct roots of `Yᵍ − lc F`. With one point (`g = 1`) this is M2's `weight_le_of_ordK_inf`.
`deg F ≥ 1` is not assumed: for constant `F`, `holoIdx n 0 = []` makes the rank hypothesis false.
The two K1 texts are M2's proofs with `eq_dA_generic3` in place of `eq_dA_generic`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial Risch.G5

section RiemInf

variable {K : Type*} [Field K]

/-- The branch series at a root `u` of K1's `R`: `Uⁿ = T̃(sᵉ)`, `U(0)ᵉ = u`, and `u ≠ 0`. -/
lemma brInfK_spec [IsAlgClosed K] (n : ℕ) (F : K[X]) (hn : (n : K) ≠ 0) (hF : F ≠ 0) (u : K)
    (hu : (infDatumK1 n F).R.IsRoot u) :
    brInfK n F u ^ n = revSer F (n / Nat.gcd n F.natDegree) ∧
      PowerSeries.constantCoeff (brInfK n F u) ^ (n / Nat.gcd n F.natDegree) = u ∧ u ≠ 0 := by
  classical
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  set g := Nat.gcd n F.natDegree with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn0)
  set e := n / g with he
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n _)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at heg; omega
  have hlc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hF
  have hug : u ^ g = F.leadingCoeff := by
    have : (X ^ g - C F.leadingCoeff : K[X]).IsRoot u := hu
    simpa [sub_eq_zero] using this
  have hu0 : u ≠ 0 := by rintro rfl; rw [zero_pow hg0.ne'] at hug; exact hlc hug.symm
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_pow_nat_eq u he0
  have hw0 : w₀ ≠ 0 := by rintro rfl; rw [zero_pow he0.ne'] at hw₀; exact hu0 hw₀.symm
  have hrev0 : PowerSeries.constantCoeff (revSer F e) = F.leadingCoeff := by
    rw [revSer, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, zero_pow he0.ne',
      ← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_reverse]
  obtain ⟨U₁, hU₁n, hU₁0⟩ := exists_root_ps_of hn (revSer F e) w₀
    (by rw [hrev0, ← heg, pow_mul, hw₀, hug]) hw0
  have hex : ∃ U : PowerSeries K, U ^ n = revSer F (n / Nat.gcd n F.natDegree) ∧
      PowerSeries.constantCoeff U ^ (n / Nat.gcd n F.natDegree) = u :=
    ⟨U₁, hU₁n, by rw [hU₁0]; exact hw₀⟩
  have hbr : brInfK n F u = hex.choose := by unfold brInfK; rw [dif_pos hex]
  rw [hbr]
  exact ⟨hex.choose_spec.1, hex.choose_spec.2, hu0⟩

/-- `revSer c e` has constant coefficient `lc c`. -/
lemma constantCoeff_revSer {e : ℕ} (he : 0 < e) (c : K[X]) :
    PowerSeries.constantCoeff (revSer c e) = c.leadingCoeff := by
  rw [revSer, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    Polynomial.coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, zero_pow he.ne',
    ← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_reverse]

/-- One term of `evalBr` along K1's branch shape `(s^{−e}, s^{−β}·U)`. -/
lemma evalBr_term {e : ℕ} (he : 0 < e) (β : ℕ) (U : PowerSeries K) (c : K[X]) (k : ℕ) :
    c.eval₂ (HahnSeries.C : K →+* LaurentSeries K) (HahnSeries.single (-(e : ℤ)) 1) *
        (HahnSeries.single (-(β : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K U) ^ k =
      HahnSeries.single (-((e * c.natDegree + β * k : ℕ) : ℤ)) 1 *
        HahnSeries.ofPowerSeries ℤ K (revSer c e * U ^ k) := by
  rw [eval₂_single_eq he, mul_pow, single_pow_one, map_mul, map_pow]
  have : (HahnSeries.single (-((e * c.natDegree : ℕ) : ℤ)) (1 : K) : LaurentSeries K) *
      HahnSeries.single ((k : ℤ) * -(β : ℤ)) 1 = HahnSeries.single (-((e * c.natDegree + β * k : ℕ) : ℤ)) 1 := by
    rw [HahnSeries.single_mul_single, one_mul]; congr 1; push_cast; ring_nf
  rw [← this, mul_mul_mul_comm]

/-- The coefficient of `s^j` in `s^a·ofPS V`. -/
lemma coeff_single_mul_ofPS (a j : ℤ) (V : PowerSeries K) :
    ((HahnSeries.single a (1 : K) : LaurentSeries K) * HahnSeries.ofPowerSeries ℤ K V).coeff j =
      if a ≤ j then PowerSeries.coeff (j - a).toNat V else 0 := by
  rw [HahnSeries.coeff_single_mul, one_mul]
  split_ifs with hja
  · rw [show j - a = ((j - a).toNat : ℤ) by omega, HahnSeries.ofPowerSeries_apply_coeff, Int.toNat_natCast]
  · rw [HahnSeries.ofPowerSeries_apply]
    apply HahnSeries.embDomain_of_notMem_range
    rintro ⟨m, hm⟩
    have : (m : ℤ) = j - a := by simpa using hm
    omega

/-- `evalBr` of a `cstK`: the `x`-coordinate evaluated. -/
lemma evalBr_cstK {n : ℕ} (hn : 0 < n) (q : K[X]) (B : LaurentSeries K × LaurentSeries K) :
    evalBr (cstK n q) B = q.eval₂ (HahnSeries.C : K →+* LaurentSeries K) B.1 := by
  classical
  rw [evalBr, Finset.sum_eq_single ⟨0, hn⟩]
  · simp [cstK]
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [cstK, this]
  · simp

/-- `evalBr` of a `smulK`: multiplicative. -/
lemma evalBr_smulK {n : ℕ} (G : K[X]) (b : Fin n → K[X]) (B : LaurentSeries K × LaurentSeries K) :
    evalBr (smulK G b) B = G.eval₂ (HahnSeries.C : K →+* LaurentSeries K) B.1 * evalBr b B := by
  rw [evalBr, evalBr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smulK, eval₂_mul, mul_assoc]

/-- **`ord(q) = −e·deg q` at each point at infinity** (K1; `q ≠ 0`). -/
lemma ordK3_cstK_inr {n : ℕ} (hn : 0 < n) (F q : K[X]) (hq : q ≠ 0) (u : K) :
    ordK3 n F (cstK n q) (.inr u) =
      ((-(((n / Nat.gcd n F.natDegree) * q.natDegree : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
  have hg0 : 0 < Nat.gcd n F.natDegree := Nat.gcd_pos_of_pos_left _ hn
  have he0 : 0 < n / Nat.gcd n F.natDegree := Nat.div_pos (Nat.gcd_le_left _ hn) hg0
  show (evalBr _ _).orderTop = _
  rw [evalBr_cstK hn]
  simp only [infDatumK1]
  rw [eval₂_single_eq he0, orderTop_single_mul_ofPS _ (by
    rw [constantCoeff_revSer he0]; exact leadingCoeff_ne_zero.2 hq)]

/-- **The product rule at a point at infinity.** -/
lemma ordK3_smulK_inr {n : ℕ} (hn : 0 < n) (F G : K[X]) (b : Fin n → K[X]) (u : K) :
    ordK3 n F (smulK G b) (.inr u) = ordK3 n F (cstK n G) (.inr u) + ordK3 n F b (.inr u) := by
  show (evalBr _ _).orderTop = (evalBr _ _).orderTop + (evalBr _ _).orderTop
  rw [evalBr_smulK, evalBr_cstK hn, HahnSeries.orderTop_mul]

/-- **Weights from the orders at the points at infinity** (K1, no `gcd` condition): if `Σ bₖ(x)yᵏ` has
order `≥ −N` at every point `.inr u`, then `e·deg bₖ + β·k ≤ N` for every `bₖ ≠ 0`
(`e = n/g`, `β = deg F/g`). The terms of top weight `W` have `k ≡ k₀ mod e`; their `s^{−W}` coefficient at
`u` is `c^{k₀ mod e}·Q(u)` (`cᵉ = u`), `Q ≠ 0` of degree `< g`, so it is nonzero at one of the `g` roots. -/
theorem weight_le_inf3 [IsAlgClosed K] (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (hF0 : F ≠ 0)
    (b : Fin n → K[X]) (N : ℕ)
    (h : ∀ u, (infDatumK1 n F).R.IsRoot u → ((-(N : ℤ) : ℤ) : WithTop ℤ) ≤ ordK3 n F b (.inr u)) :
    ∀ k, b k ≠ 0 → (n / Nat.gcd n F.natDegree) * (b k).natDegree +
      (F.natDegree / Nat.gcd n F.natDegree) * (k : ℕ) ≤ N := by
  classical
  have hn0 : n ≠ 0 := fun h0 => hn (by rw [h0, Nat.cast_zero])
  set g := Nat.gcd n F.natDegree with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn0)
  set e := n / g with he
  set β := F.natDegree / g with hβ
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n _)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at heg; omega
  have hcop : Nat.Coprime e β := Nat.coprime_div_gcd_div_gcd hg0
  have hgK : (g : K) ≠ 0 := fun h0 => hn (by rw [← heg, Nat.cast_mul, h0, mul_zero])
  have hlc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hF0
  intro k hk
  set wt : Fin n → ℕ := fun k => e * (b k).natDegree + β * (k : ℕ) with hwt
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun k => b k ≠ 0) wt
    ⟨k, by simp [hk]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₀ hmax
  by_contra hcon
  push_neg at hcon
  set W := wt k₀ with hW
  have hNW : N < W := lt_of_lt_of_le hcon (hmax k hk)
  set S := Finset.univ.filter fun k : Fin n => b k ≠ 0 ∧ wt k = W with hS
  have hk₀S : k₀ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk₀, rfl⟩
  -- the classes mod `e`
  have hmod : ∀ k ∈ S, (k : ℕ) % e = (k₀ : ℕ) % e := by
    intro k hkS
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hkS
    have h1 : β * (k : ℕ) ≡ β * (k₀ : ℕ) [MOD e] := by
      have h2 : e * (b k).natDegree + β * (k : ℕ) = e * (b k₀).natDegree + β * (k₀ : ℕ) := hkS.2
      have h3 : (e * (b k).natDegree + β * (k : ℕ)) % e = (e * (b k₀).natDegree + β * (k₀ : ℕ)) % e := by
        rw [h2]
      simpa [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right] using h3
    exact Nat.ModEq.cancel_left_of_coprime hcop h1
  set r := (k₀ : ℕ) % e with hr
  set Q : K[X] := ∑ k ∈ S, C (b k).leadingCoeff * X ^ ((k : ℕ) / e) with hQ
  -- `Q ≠ 0`: its coefficient at `k₀ / e` is `lc (b k₀)`
  have hQc : Q.coeff ((k₀ : ℕ) / e) = (b k₀).leadingCoeff := by
    rw [hQ, Polynomial.finsetSum_coeff, Finset.sum_eq_single k₀]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
    · intro k hkS hne
      rw [coeff_C_mul_X_pow, if_neg]
      intro heq
      apply hne
      apply Fin.ext
      have h1 := Nat.mod_add_div (k : ℕ) e
      have h2 := Nat.mod_add_div (k₀ : ℕ) e
      rw [hmod k hkS] at h1
      rw [heq] at h2
      omega
    · intro h0; exact absurd hk₀S h0
  have hQ0 : Q ≠ 0 := fun h0 => by
    have := hQc; rw [h0, coeff_zero] at this
    exact (leadingCoeff_ne_zero.2 hk₀) this.symm
  have hQdeg : Q.natDegree < g := by
    rw [hQ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := (n - 1) / e) fun k _ => ?_) ?_
    · refine (natDegree_C_mul_X_pow_le _ _).trans ?_
      exact Nat.div_le_div_right (by omega)
    · rw [← heg]
      rcases Nat.lt_or_ge 0 g with hg1 | hg1
      · have : (e * g - 1) / e < g := by
          have : 0 < e * g := Nat.mul_pos he0 hg1
          rw [Nat.div_lt_iff_lt_mul he0, Nat.mul_comm g e]; omega
        exact this
      · omega
  -- a root `u` of `R` with `Q(u) ≠ 0`
  set R := (infDatumK1 n F).R with hRdef
  have hRe : R = X ^ g - C F.leadingCoeff := rfl
  have hRsep : R.Separable := by rw [hRe]; exact separable_X_pow_sub_C _ hgK hlc
  have hRdeg : R.natDegree = g := by rw [hRe, natDegree_X_pow_sub_C]
  have hR0 : R ≠ 0 := by rw [hRe]; exact X_pow_sub_C_ne_zero hg0 _
  obtain ⟨u, hu, hQu⟩ : ∃ u, R.IsRoot u ∧ Q.eval u ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hsub : R.roots.toFinset ⊆ Q.roots.toFinset := by
      intro u hu
      rw [Multiset.mem_toFinset, mem_roots hR0] at hu
      rw [Multiset.mem_toFinset, mem_roots hQ0]
      exact hall u hu
    have h1 : R.roots.toFinset.card = g := by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots hRsep), ← hRdeg]
      exact (IsAlgClosed.splits R).natDegree_eq_card_roots.symm
    have h2 := Finset.card_le_card hsub
    have h3 := (Multiset.toFinset_card_le Q.roots).trans (card_roots' Q)
    omega
  obtain ⟨hUn, hU0, hu0⟩ := brInfK_spec n F hn hF0 u hu
  set c := PowerSeries.constantCoeff (brInfK n F u) with hc
  have hc0 : c ≠ 0 := by intro h0; rw [h0, zero_pow he0.ne'] at hU0; exact hu0 hU0.symm
  -- the coefficient of `s^{−W}` at `u`
  have hcoeff : (evalBr b ((infDatumK1 n F).br u)).coeff (-(W : ℤ)) = c ^ r * Q.eval u := by
    simp only [infDatumK1, evalBr]
    rw [HahnSeries.coeff_sum]
    have hterm : ∀ k : Fin n, ((b k).eval₂ (HahnSeries.C : K →+* LaurentSeries K)
        (HahnSeries.single (-((n / Nat.gcd n F.natDegree : ℕ) : ℤ)) 1) *
        (HahnSeries.single (-((F.natDegree / Nat.gcd n F.natDegree : ℕ) : ℤ)) 1 *
          HahnSeries.ofPowerSeries ℤ K (brInfK n F u)) ^ (k : ℕ)).coeff (-(W : ℤ)) =
        if k ∈ S then (b k).leadingCoeff * c ^ (k : ℕ) else 0 := by
      intro k
      rw [evalBr_term he0, coeff_single_mul_ofPS]
      by_cases hbk : b k = 0
      · have : k ∉ S := by simp [hS, hbk]
        rw [if_neg this, hbk, revSer, Polynomial.reverse_zero, Polynomial.zero_comp, Polynomial.coe_zero,
          zero_mul, map_zero]
        split_ifs <;> rfl
      have hle : wt k ≤ W := hmax k hbk
      by_cases hkW : wt k = W
      · have hkS : k ∈ S := by simp [hS, hbk, hkW]
        rw [if_pos hkS]
        have hw : (e * (b k).natDegree + β * (k : ℕ) : ℕ) = W := hkW
        rw [if_pos (by rw [hw]), hw, sub_self]
        rw [Int.toNat_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
          constantCoeff_revSer he0]
      · have hkS : k ∉ S := by simp [hS, hkW]
        rw [if_neg hkS, if_neg]
        have : wt k < W := lt_of_le_of_ne hle hkW
        have h' : (e * (b k).natDegree + β * (k : ℕ) : ℕ) < W := this
        push_neg
        exact_mod_cast (by omega : -(W : ℤ) < -((e * (b k).natDegree + β * (k : ℕ) : ℕ) : ℤ))
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite_mem, Finset.univ_inter, hQ, eval_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hkS => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, ← hU0]
    have h1 := Nat.mod_add_div (k : ℕ) e
    rw [hmod k hkS] at h1
    conv_lhs => rw [← h1]
    rw [pow_add, pow_mul]
    ring
  have hne : (evalBr b ((infDatumK1 n F).br u)).coeff (-(W : ℤ)) ≠ 0 := by
    rw [hcoeff]; exact mul_ne_zero (pow_ne_zero _ hc0) hQu
  have hle := HahnSeries.orderTop_le_of_coeff_ne_zero hne
  have hh := h u hu
  have : ((-(N : ℤ) : ℤ) : WithTop ℤ) ≤ ((-(W : ℤ) : ℤ) : WithTop ℤ) := hh.trans hle
  have := WithTop.coe_le_coe.1 this
  omega

/-- `holoIdx n 0` is empty. -/
lemma holoIdx_zero (n : ℕ) : holoIdx n 0 = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  rintro ⟨i, j⟩ hij
  have := (mem_holoIdx hij).2.2
  rw [mul_zero] at this
  omega

/-- **C4a + C4c on K1 (`ℓ(dA) = 1` at full rank), no `gcd` condition.** M2's `eq_dA_generic` on `PtK3`:
the affine steps are unchanged; at the points at infinity `.inr u` the order of `cstK q` is `−e·deg q`
(`ordK3_cstK_inr`), orders multiply (`ordK3_smulK_inr`), and the weights come from all `g` points together
(`weight_le_inf3`). `deg F ≥ 1` follows from the rank hypothesis (`holoIdx n 0 = []`). -/
theorem eq_dA_generic3 [IsAlgClosed K] (n : ℕ) (hn : (n : K) ≠ 0) (hn2 : 2 ≤ n) (F : K[X]) (hF0 : F ≠ 0)
    (hsq : Squarefree F) (ξ η : K) (hη : η ≠ 0)
    (hP : η ^ n = F.eval ξ) (d : ℕ) (hd : 1 ≤ d)
    (hrank : ∀ v : Fin d → K, (∀ ij ∈ holoIdx n F.natDegree, ∑ l : Fin d,
      PowerSeries.coeff (l : ℕ) (shiftK ((X : K[X]) ^ ij.1) ξ * (brK n F ξ η)⁻¹ ^ ij.2) * v l = 0) →
      v = 0)
    (E : PtK3 K →₀ ℤ) (hE0 : 0 ≤ E)
    (hlin : LinEqK3 n F E ((d : ℤ) • Finsupp.single (.inl (ξ, η)) 1)) :
    E = (d : ℤ) • Finsupp.single (.inl (ξ, η)) 1 := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hnpos : 0 < n := by omega
  have : NeZero (n : K) := ⟨hn⟩
  -- `deg F ≥ 1`, from the rank hypothesis
  have hm1 : 1 ≤ F.natDegree := by
    by_contra h0
    have h0' : F.natDegree = 0 := by omega
    have := hrank (fun _ => 1) (fun ij hij => by rw [h0', holoIdx_zero] at hij; simp at hij)
    have := congrFun this ⟨0, by omega⟩
    simp at this
  set g := Nat.gcd n F.natDegree with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hnpos
  set e := n / g with he
  set β := F.natDegree / g with hβ
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n _)
  have hβg : β * g = F.natDegree := Nat.div_mul_cancel (Nat.gcd_dvd_right n _)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  obtain ⟨b, q, hq, hsupp, heq⟩ := hlin
  set A : PtK3 K := .inl (ξ, η) with hAdef
  set D' : PtK3 K →₀ ℤ := E - (d : ℤ) • Finsupp.single A 1 with hD'
  have hD'A : D' A = E A - d := by simp [hD']
  have hD'ne : ∀ P, P ≠ A → D' P = E P := by
    intro P hPA
    simp [hD', Ne.symm hPA]
  have hEnn : ∀ P, 0 ≤ E P := fun P => hE0 P
  set t : K[X] := X - Polynomial.C ξ with htdef
  have ht0 : t ^ d ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero ξ)
  have hrt : (t ^ d).rootMultiplicity ξ = d := rootMultiplicity_X_sub_C_pow ξ d
  have htdeg : (t ^ d).natDegree = d := by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  set b' := smulK (t ^ d) b with hb'def
  have hmul : ∀ (G : K[X]) (c : Fin n → K[X]) (P : PtK3 K), onCurveK3 n F P →
      ordK3 n F (smulK G c) P = ordK3 n F (cstK n G) P + ordK3 n F c P := by
    intro G c P hP'
    rcases P with ⟨ξ', η'⟩ | u
    · exact ordK_mul n hn F hF0 _ _ _ (isProdRep_cstK_smul n hnpos F G c) (some (ξ', η')) hP'
    · exact ordK3_smulK_inr hnpos F G c u
  have hb'P : ∀ P, onCurveK3 n F P → ordK3 n F b' P = ordK3 n F (cstK n (t ^ d)) P + ordK3 n F b P :=
    fun P hP' => hmul _ _ P hP'
  have hqaff : ∀ ξ' η', ordK3 n F (cstK n q) (.inl (ξ', η')) = ((oqZ n q ξ' η' : ℤ) : WithTop ℤ) :=
    fun ξ' η' => ordK_cstK_aff n hnpos F q hq ξ' η'
  have htA : ordK3 n F (cstK n (t ^ d)) A = ((d : ℤ) : WithTop ℤ) := by
    rw [hAdef]
    show ordK n F (cstK n (t ^ d)) (some (ξ, η)) = _
    rw [ordK_cstK_aff n hnpos F _ ht0]
    simp only [oqZ, hη, ite_false, hrt]
  -- 1. `w` is a polynomial
  have hcl1 : ∀ ξ' η' : K, η' ^ n = F.eval ξ' →
      ordK n F (cstK n q) (some (ξ', η')) ≤ ordK n F b' (some (ξ', η')) := by
    intro ξ' η' hP'
    have hon : onCurveK3 n F (.inl (ξ', η')) := hP'
    show ordK3 n F (cstK n q) (.inl (ξ', η')) ≤ ordK3 n F b' (.inl (ξ', η'))
    rw [hb'P _ hon, heq _ hon]
    by_cases hPA : (.inl (ξ', η') : PtK3 K) = A
    · rw [hPA, htA, hD'A, hAdef, hqaff]
      rw [← WithTop.coe_add, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.2 (by linarith [hEnn A])
    · rw [hD'ne _ hPA]
      exact le_add_of_nonneg_of_le (ordK_aff_nonneg n F _ ξ' η')
        (le_add_of_nonneg_right (by exact_mod_cast hEnn _))
  have hdvd := dvd_of_ordK_ge n hn hn2 F hF0 hsq b' q hq hcl1
  choose w hw using hdvd
  have hb'w : b' = smulK q w := funext hw
  have hwP : ∀ P, onCurveK3 n F P → ordK3 n F b' P = ordK3 n F (cstK n q) P + ordK3 n F w P := by
    intro P hP'
    rw [hb'w]
    exact hmul _ _ P hP'
  -- 2. the sheets `r ≠ 0`, and the points at infinity
  have hPr : ∀ r : ℕ, (ζ ^ r * η) ^ n = F.eval ξ := fun r => by
    rw [mul_pow, ← pow_mul, mul_comm r n, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hP]
  have hsh : ∀ r, 0 < r → r < n → ((d : ℤ) : WithTop ℤ) ≤ ordK n F w (some (ξ, ζ ^ r * η)) := by
    intro r hr0 hrn
    have hne : (.inl (ξ, ζ ^ r * η) : PtK3 K) ≠ A := by
      intro h
      have h2 : ζ ^ r * η = η := (Prod.mk.inj (Sum.inl.inj h)).2
      exact hζ.pow_ne_one_of_pos_of_lt (by omega) hrn (mul_right_cancel₀ hη (by rw [h2, one_mul]))
    have hon : onCurveK3 n F (.inl (ξ, ζ ^ r * η)) := hPr r
    have hηr : ζ ^ r * η ≠ 0 := mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hn0)) hη
    have h1 := hwP _ hon
    rw [hb'P _ hon, heq _ hon, hD'ne _ hne, hqaff] at h1
    change ordK n F (cstK n (t ^ d)) (some (ξ, ζ ^ r * η)) + _ = _ + ordK n F w (some (ξ, ζ ^ r * η)) at h1
    rw [ordK_cstK_aff n hnpos F _ ht0] at h1
    simp only [oqZ, hηr, ite_false, hrt] at h1
    generalize ordK n F w (some (ξ, ζ ^ r * η)) = o at h1 ⊢
    induction o using WithTop.recTopCoe with
    | top => exact le_top
    | coe z =>
      rw [← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add] at h1
      have := WithTop.coe_injective h1
      exact WithTop.coe_le_coe.2 (by linarith [hEnn (.inl (ξ, ζ ^ r * η))])
  have hinf : ∀ u, (infDatumK1 n F).R.IsRoot u →
      ((-((e * d : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ ordK3 n F w (.inr u) := by
    intro u hu
    have hon : onCurveK3 n F (.inr u) := hu
    have h1 := hwP _ hon
    rw [hb'P _ hon, heq _ hon, hD'ne _ (by simp [hAdef]), ordK3_cstK_inr hnpos F _ ht0,
      ordK3_cstK_inr hnpos F q hq, htdeg, ← hg, ← he] at h1
    generalize ordK3 n F w (.inr u) = o at h1 ⊢
    induction o using WithTop.recTopCoe with
    | top => exact le_top
    | coe z =>
      rw [← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add] at h1
      have := WithTop.coe_injective h1
      exact WithTop.coe_le_coe.2 (by linarith [hEnn (.inr u)])
  have hwt : ∀ k, w k ≠ 0 → n * (w k).natDegree + (k : ℕ) * F.natDegree ≤ n * d := by
    intro k hk
    have h := weight_le_inf3 n hn F hF0 w (e * d) hinf k hk
    calc n * (w k).natDegree + (k : ℕ) * F.natDegree
        = (e * g) * (w k).natDegree + (k : ℕ) * (β * g) := by rw [heg, hβg]
      _ = g * (e * (w k).natDegree + β * (k : ℕ)) := by ring
      _ ≤ g * (e * d) := Nat.mul_le_mul_left g h
      _ = (e * g) * d := by ring
      _ = n * d := by rw [heg]
  -- 3. the character sum at each holomorphic differential
  set Y := brK n F ξ η with hYdef
  obtain ⟨hY, hY0⟩ := brK_spec' n hn F ξ η hη hP
  have hYinv : Y * Y⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [hY0]; exact hη)
  have hS : ∀ r, ordK n F w (some (ξ, ζ ^ r * η)) =
      ofENat (sheetK w ξ (PowerSeries.C (ζ ^ r) * Y)).order := by
    intro r
    have hηr : ζ ^ r * η ≠ 0 := mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hn0)) hη
    simp only [ordK, ne_eq, hηr, not_false_eq_true, ite_true]
    rw [brK_sheet n hn F ξ η hη hP ζ hζ r]
    rfl
  have hsmall : ∀ r, 0 < r → r < n → ∀ s < d,
      PowerSeries.coeff s (sheetK w ξ (PowerSeries.C (ζ ^ r) * Y)) = 0 := by
    intro r hr0 hrn s hs
    have h := hsh r hr0 hrn
    rw [hS r] at h
    exact PowerSeries.coeff_of_lt_order s (lt_of_lt_of_le (by exact_mod_cast hs) (le_of_ofENat_ge d _ h))
  have hrow : ∀ ij ∈ holoIdx n F.natDegree, PowerSeries.coeff (d - 1)
      ((shiftK ((X : K[X]) ^ ij.1) ξ * Y⁻¹ ^ ij.2) * sheetK w ξ Y) = 0 := by
    rintro ⟨i, j⟩ hij
    obtain ⟨hj1, hjn, hij'⟩ := mem_holoIdx hij
    set Ω := shiftK ((X : K[X]) ^ i) ξ * Y⁻¹ ^ j with hΩ
    have hcs := congrArg (fun S => PowerSeries.coeff (d - 1) (S * Ω))
      (charsum_sheets hζ w ξ Y ⟨j, hjn⟩)
    simp only at hcs
    have hR : PowerSeries.C (n : K) * (shiftK (w ⟨j, hjn⟩) ξ * Y ^ j) * Ω =
        PowerSeries.C (n : K) * shiftK ((X : K[X]) ^ i * w ⟨j, hjn⟩) ξ := by
      have hmulS : shiftK ((X : K[X]) ^ i * w ⟨j, hjn⟩) ξ =
          shiftK ((X : K[X]) ^ i) ξ * shiftK (w ⟨j, hjn⟩) ξ := by
        rw [← shiftRH_apply, map_mul]; rfl
      rw [hΩ, hmulS]
      calc PowerSeries.C (n : K) * (shiftK (w ⟨j, hjn⟩) ξ * Y ^ j) *
            (shiftK ((X : K[X]) ^ i) ξ * Y⁻¹ ^ j)
          = PowerSeries.C (n : K) * (shiftK ((X : K[X]) ^ i) ξ * shiftK (w ⟨j, hjn⟩) ξ) *
            (Y * Y⁻¹) ^ j := by rw [mul_pow]; ring
        _ = _ := by rw [hYinv, one_pow, mul_one]
    have hR0 : PowerSeries.coeff (d - 1) (shiftK ((X : K[X]) ^ i * w ⟨j, hjn⟩) ξ) = 0 := by
      by_cases hw0 : w ⟨j, hjn⟩ = 0
      · rw [hw0, mul_zero, shiftK, Polynomial.zero_comp, Polynomial.coe_zero, map_zero]
      have hwj := hwt ⟨j, hjn⟩ hw0
      simp only at hwj
      have hdeg : ((X : K[X]) ^ i * w ⟨j, hjn⟩).natDegree < d - 1 := by
        rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hw0, natDegree_X_pow]
        have h1 : n * (i + (w ⟨j, hjn⟩).natDegree + 1) < n * d := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
        have := Nat.lt_of_mul_lt_mul_left h1
        omega
      rw [shiftK, Polynomial.coeff_coe]
      refine coeff_eq_zero_of_natDegree_lt ?_
      rw [natDegree_comp, natDegree_X_add_C, mul_one]; exact hdeg
    rw [hR, PowerSeries.coeff_C_mul, hR0, mul_zero, Finset.sum_mul, map_sum,
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)] at hcs
    have hrest : ∑ r ∈ Finset.Ico (0 + 1) n, PowerSeries.coeff (d - 1)
        (PowerSeries.C (ζ ^ (r * (n - j))) *
          sheetK w ξ (PowerSeries.C (ζ ^ r) * Y) * Ω) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr' := Finset.mem_Ico.1 hr
      rw [mul_assoc, PowerSeries.coeff_C_mul]
      have := coeff_mul_mem (⊥ : Ideal K) _ Ω d (fun s hs => by
        rw [Ideal.mem_bot]; exact hsmall r (by omega) hr'.2 s hs) (d - 1) (by omega)
      rw [Ideal.mem_bot] at this
      rw [this, mul_zero]
    rw [hrest, add_zero] at hcs
    simp only [zero_mul, pow_zero, map_one, one_mul] at hcs
    rw [mul_comm]; exact hcs
  -- the kernel vector
  set v : Fin d → K := fun l => PowerSeries.coeff (d - 1 - (l : ℕ)) (sheetK w ξ Y) with hvdef
  have hv : v = 0 := hrank v (fun ij hij => by
    have h := hrow ij hij
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a c => PowerSeries.coeff a (shiftK ((X : K[X]) ^ ij.1) ξ * Y⁻¹ ^ ij.2) *
        PowerSeries.coeff c (sheetK w ξ Y)),
      show (d - 1).succ = d by omega, ← Fin.sum_univ_eq_sum_range] at h
    exact h)
  have hS0 : ((d : ℤ) : WithTop ℤ) ≤ ordK n F w (some (ξ, ζ ^ 0 * η)) := by
    rw [hS 0, pow_zero, map_one, one_mul]
    apply ofENat_ge
    apply PowerSeries.nat_le_order
    intro s hs
    have := congrFun hv ⟨d - 1 - s, by omega⟩
    simp only [hvdef, Pi.zero_apply] at this
    rwa [show d - 1 - (d - 1 - s) = s by omega] at this
  have hall : ∀ r < n, ((d : ℤ) : WithTop ℤ) ≤ ordK n F w (some (ξ, ζ ^ r * η)) := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact hS0
    · exact hsh r hr0 hr
  -- 4. `w = c·tᵈ`, `b = c·q`
  have htw := dvd_of_ordK_nonbranch n hn F ξ η hη hP ζ hζ w d hall
  choose z hz using htw
  have hzk : ∀ k : Fin n, (k : ℕ) ≠ 0 → z k = 0 := by
    intro k hk
    by_contra hzk0
    have hwk : w k ≠ 0 := by rw [hz k]; exact mul_ne_zero ht0 hzk0
    have h := hwt k hwk
    rw [hz k, natDegree_mul ht0 hzk0, htdeg, Nat.mul_add] at h
    have : 1 ≤ (k : ℕ) * F.natDegree := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hk (by omega))
    omega
  have hz0 : (z ⟨0, by omega⟩).natDegree = 0 := by
    by_cases hz00 : z ⟨0, by omega⟩ = 0
    · rw [hz00, natDegree_zero]
    have hwk : w ⟨0, by omega⟩ ≠ 0 := by rw [hz _]; exact mul_ne_zero ht0 hz00
    have h := hwt _ hwk
    rw [hz _, natDegree_mul ht0 hz00, htdeg, Nat.mul_add] at h
    simp only [zero_mul, add_zero] at h
    have : n * (z ⟨0, by omega⟩).natDegree = 0 := by omega
    exact (Nat.mul_eq_zero.1 this).resolve_left hn0
  have hbk : ∀ k, b k = q * z k := by
    intro k
    have h := hw k
    simp only [hb'def, smulK, hz k] at h
    exact mul_left_cancel₀ ht0 (by rw [h]; ring)
  set c := (z ⟨0, by omega⟩).coeff 0
  have hz0C : z ⟨0, by omega⟩ = Polynomial.C c := eq_C_of_natDegree_eq_zero hz0
  have hb_eq : b = cstK n (Polynomial.C c * q) := by
    funext k
    rw [hbk k]
    by_cases hk : (k : ℕ) = 0
    · have : k = ⟨0, by omega⟩ := Fin.ext hk
      rw [this, hz0C]; simp [cstK, mul_comm]
    · rw [hzk k hk, mul_zero]; simp [cstK, hk]
  -- `c ≠ 0`: `b` has finite order at a point at infinity
  obtain ⟨u₀, hu₀⟩ : ∃ u, (infDatumK1 n F).R.IsRoot u := by
    have hRdeg : (infDatumK1 n F).R.degree ≠ 0 := by
      show (X ^ g - C F.leadingCoeff : K[X]).degree ≠ 0
      rw [degree_X_pow_sub_C hg0]; exact_mod_cast hg0.ne'
    exact IsAlgClosed.exists_root _ hRdeg
  have hc : c ≠ 0 := by
    intro hc0
    have h := heq (.inr u₀) hu₀
    rw [hb_eq, hc0, map_zero, zero_mul, ordK3_cstK_inr hnpos F q hq] at h
    have : ordK3 n F (cstK n (0 : K[X])) (.inr u₀) = ⊤ := by
      show (evalBr _ _).orderTop = ⊤
      rw [evalBr_cstK hnpos, eval₂_zero, HahnSeries.orderTop_zero]
    rw [this] at h
    exact WithTop.coe_ne_top (by rw [← WithTop.coe_add] at h; exact h.symm)
  -- `D' = 0`
  have hD'0 : D' = 0 := by
    ext P
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_cases hon : onCurveK3 n F P
    · have h := heq P hon
      rw [hb_eq] at h
      have hcq0 : Polynomial.C c * q ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.2 hc) hq
      rcases P with ⟨ξ', η'⟩ | u
      · change ordK n F (cstK n (Polynomial.C c * q)) (some (ξ', η')) =
          ordK3 n F (cstK n q) (.inl (ξ', η')) + _ at h
        rw [ordK_cstK_aff n hnpos F _ hcq0, hqaff, ← WithTop.coe_add] at h
        have := WithTop.coe_injective h
        have hrm : (Polynomial.C c * q).rootMultiplicity ξ' = q.rootMultiplicity ξ' := by
          rw [rootMultiplicity_mul hcq0, rootMultiplicity_C, zero_add]
        simp only [oqZ, hrm] at this
        linarith
      · rw [ordK3_cstK_inr hnpos F _ hcq0, ordK3_cstK_inr hnpos F q hq, natDegree_C_mul hc,
          ← WithTop.coe_add] at h
        have := WithTop.coe_injective h
        linarith
    · by_contra hne
      exact hon (hsupp P hne)
  exact sub_eq_zero.1 hD'0

end RiemInf

end Risch.AlgC.M3

section
namespace Risch.G5
open Polynomial Risch.GC CompPoly Valued
open Risch.AlgC.M3
variable {p : ℕ} [Fact p.Prime]
set_option quotPrecheck false in
local notation "𝕂" => PadicAlgCl p
/-- **M3-K1-eq_dA_of_linEq (`eq_dA_of_linEq`; source: F-S1 [C4], 'ℓ[dĀ] = 1' at full rank).** Generated K1 text (ADR 0060 part 2). -/
theorem eq_dA_of_linEq3 (n : ℕ) (f : PQ) (gw : GoodW) (hp : goodRed5 p n f gw = true)
    (xA yA : ℚ)
    (hA : yA ^ n = (CompPoly.CPolynomial.toPoly f).eval xA) (hx : pInt p xA = true)
    (hy : pUnit p yA = true) (d : ℕ) (hd : 1 ≤ d) (L : List (List ℚ))
    (hL : leftInvP p L (taylorM n f xA yA d) d = true) (E : Risch.AlgC.M3.PtK3 𝓀[𝕂] →₀ ℤ) (hE0 : 0 ≤ E)
    (hlin : Risch.AlgC.M3.LinEqK3 n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) E
      ((d : ℤ) • Finsupp.single (Risch.AlgC.M3.ptBar3 (p := p) xA yA) 1)) :
    E = (d : ℤ) • Finsupp.single (Risch.AlgC.M3.ptBar3 (p := p) xA yA) 1 := by
  classical
  obtain ⟨hmod, hfp, hsp, htp, hlc, hgw⟩ := goodRed5_unpack hp
  have hn2 := two_le_of_mod n hmod
  have hnK : (n : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res n hmod
  have hfi := qInt_toPoly (p := p) f hfp
  set F := redPoly (p := p) (CompPoly.CPolynomial.toPoly f) with hFdef
  -- `f̄` separable, of degree `deg f`
  have hsep : F.Separable := by
    have hsi := qInt_toPoly (p := p) gw.s hsp
    have hti := qInt_toPoly (p := p) gw.t htp
    have hB := congrArg (redPoly (p := p)) (bezout_toPoly hgw)
    rw [redPoly_add (qInt_mul hsi hfi) (qInt_mul hti (qInt_derivative hfi)), redPoly_mul hsi hfi,
      redPoly_mul hti (qInt_derivative hfi), redPoly_derivative hfi, redPoly_one] at hB
    exact ⟨_, _, hB⟩
  have hlc' : pUnit p ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hdF : F.natDegree = f.natDegree := by
    rw [hFdef, natDegree_redPoly_eq _ hlc', CPolynomial.natDegree_toPoly]
  have hF0 : F ≠ 0 := by
    intro h0
    have := hsep
    rw [h0] at this
    exact not_separable_zero this
  -- `Ā` on `C̄`, `ȳ_A ≠ 0`
  have hxK : ‖algebraMap ℚ 𝕂 xA‖ ≤ 1 := norm_alg_le_of_pInt _ hx
  have hyA1 : ‖((yA : ℚ) : ℚ_[p])‖ = 1 := by
    rw [← norm_algebraMap_rat (p := p)]; exact norm_eq_one_of_pUnit _ hy
  have hη : Risch.JacK.rd (algebraMap ℚ 𝕂 yA) ≠ 0 := by
    rw [Ne, Risch.JacK.rd_eq_zero_iff (by rw [norm_algebraMap_rat]; exact le_of_eq hyA1),
      norm_algebraMap_rat, hyA1]
    exact lt_irrefl 1
  have hon : onCurveK n F (ptBar (p := p) xA yA) := by
    rw [← redPt_ptBar xA yA hxK]
    refine redPt_onCurve n (by omega) _ hfi _ ?_
    show (algebraMap ℚ 𝕂 yA) ^ n = (toKK (p := p) (CPolynomial.toPoly f)).eval (algebraMap ℚ 𝕂 xA)
    rw [toKK, eval_map, ← map_pow, hA, eval₂_at_apply]
  have hP : (Risch.JacK.rd (algebraMap ℚ 𝕂 yA)) ^ n = F.eval (Risch.JacK.rd (algebraMap ℚ 𝕂 xA)) := hon
  -- the rank hypothesis
  have hrank : ∀ v : Fin d → 𝓀[𝕂], (∀ ij ∈ holoIdx n F.natDegree, ∑ l : Fin d,
      PowerSeries.coeff (l : ℕ) (shiftK ((X : (𝓀[𝕂])[X]) ^ ij.1) (Risch.JacK.rd (algebraMap ℚ 𝕂 xA)) *
        (brK n F (Risch.JacK.rd (algebraMap ℚ 𝕂 xA)) (Risch.JacK.rd (algebraMap ℚ 𝕂 yA)))⁻¹ ^ ij.2) *
        v l = 0) → v = 0 := by
    intro v hv
    refine ker_red_of_leftInvP L _ d hL v fun j => ?_
    have hj : (taylorM n f xA yA d)[j] =
        taylorRow n f xA yA d ((holoIdx n f.natDegree)[(j : ℕ)]'(by
          have := j.2; simp only [taylorM, List.length_map] at this; exact this)) := by
      show ((holoIdx n f.natDegree).map (taylorRow n f xA yA d))[(j : ℕ)] = _
      rw [List.getElem_map]
    rw [hj]
    have hmem : (holoIdx n f.natDegree)[(j : ℕ)]'(by
        have := j.2; simp only [taylorM, List.length_map] at this; exact this) ∈
        holoIdx n F.natDegree := by rw [hdF]; exact List.getElem_mem _
    have := hv _ hmem
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    exact taylorRow_red n f gw hp xA yA hA hx hy d _ _ l l.2
  have hsq : Squarefree F := hsep.squarefree
  exact Risch.AlgC.M3.eq_dA_generic3 n hnK hn2 F hF0 hsq _ _ hη hP d hd hrank E hE0 hlin
end Risch.G5
end


section
namespace Risch.G5.K
open Polynomial Risch.GC Risch.GC.K CompPoly Valued
open Risch.AlgC.M3
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
set_option quotPrecheck false in
local notation "𝕂" => PadicAlgCl R.p
/-- **M3-K1-eq_dA_of_linEqσ (`eq_dA_of_linEqσ`; source: F-S1 [C4] over 'K', 'ℓ[dĀ] = 1' at full rank).** Generated K1 text (ADR 0060 part 2). -/
theorem eq_dA_of_linEqσ3 (hR : R.Realizes σ₀) (n : ℕ) (f : Poly K) (gw : GoodWK K) (hp : goodRed5K R n f gw = true)
    (xA yA : K)
    (hA : yA ^ n = (CompPoly.CPolynomial.toPoly f).eval xA) (hx : pIntK R xA = true)
    (hy : pUnitK R yA = true) (d : ℕ) (hd : 1 ≤ d) (L : List (List K))
    (hL : leftInvPK R L (taylorMK n f xA yA d) d = true) (E : Risch.AlgC.M3.PtK3 𝓀[𝕂] →₀ ℤ) (hE0 : 0 ≤ E)
    (hlin : Risch.AlgC.M3.LinEqK3 n (redPolyσ σ₀ (CompPoly.CPolynomial.toPoly f)) E
      ((d : ℤ) • Finsupp.single (Risch.AlgC.M3.ptBarσ3 σ₀ xA yA) 1)) :
    E = (d : ℤ) • Finsupp.single (Risch.AlgC.M3.ptBarσ3 σ₀ xA yA) 1 := by
  classical
  obtain ⟨hmod, hfp, hsp, htp, hlc, hgw⟩ := goodRed5_unpackK R hp
  have hn2 := G5.two_le_of_mod n hmod
  have hnK : (n : 𝓀[𝕂]) ≠ 0 := G5.natCast_ne_zero_res n hmod
  have hfi := qInt_toPolyσ R hR f hfp
  set F := redPolyσ σ₀ (CompPoly.CPolynomial.toPoly f) with hFdef
  -- `f̄` separable, of degree `deg f`
  have hsep : F.Separable := by
    have hsi := qInt_toPolyσ R hR gw.s hsp
    have hti := qInt_toPolyσ R hR gw.t htp
    have hB := congrArg (redPolyσ σ₀) (bezout_toPolyK hgw)
    rw [redPoly_addσ (qInt_mulσ hsi hfi) (qInt_mulσ hti (qInt_derivativeσ hfi)), redPoly_mulσ hsi hfi,
      redPoly_mulσ hti (qInt_derivativeσ hfi), redPoly_derivativeσ hfi, redPoly_oneσ] at hB
    exact ⟨_, _, hB⟩
  have hlc' : pUnitK R ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hdF : F.natDegree = f.natDegree := by
    rw [hFdef, natDegree_redPoly_eqσ R hR _ hlc', CPolynomial.natDegree_toPoly]
  have hF0 : F ≠ 0 := by
    intro h0
    have := hsep
    rw [h0] at this
    exact not_separable_zero this
  -- `Ā` on `C̄`, `ȳ_A ≠ 0`
  have hxK : ‖embσ σ₀ xA‖ ≤ 1 := norm_le_one_of_pIntσ R hR _ hx
  have hyA1 : ‖embσ σ₀ yA‖ = 1 := norm_eq_one_of_pUnitσ R hR _ hy
  have hη : Risch.JacK.rd (embσ σ₀ yA) ≠ 0 := by
    rw [Ne, Risch.JacK.rd_eq_zero_iff (le_of_eq hyA1), hyA1]
    exact lt_irrefl 1
  have hon : onCurveK n F (ptBarσ σ₀ xA yA) := by
    rw [← redPt_ptBarσ σ₀ xA yA hxK]
    refine redPt_onCurveσ σ₀ n (by omega) _ hfi _ ?_
    show (embσ σ₀ yA) ^ n = (toKKσ (embσ σ₀) (CPolynomial.toPoly f)).eval (embσ σ₀ xA)
    rw [toKKσ, eval_map, ← map_pow, hA, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]
  have hP : (Risch.JacK.rd (embσ σ₀ yA)) ^ n = F.eval (Risch.JacK.rd (embσ σ₀ xA)) := hon
  -- the rank hypothesis
  have hrank : ∀ v : Fin d → 𝓀[𝕂], (∀ ij ∈ holoIdx n F.natDegree, ∑ l : Fin d,
      PowerSeries.coeff (l : ℕ) (shiftK ((X : (𝓀[𝕂])[X]) ^ ij.1) (Risch.JacK.rd (embσ σ₀ xA)) *
        (brK n F (Risch.JacK.rd (embσ σ₀ xA)) (Risch.JacK.rd (embσ σ₀ yA)))⁻¹ ^ ij.2) *
        v l = 0) → v = 0 := by
    intro v hv
    refine ker_red_of_leftInvPσ R hR L _ d hL v fun j => ?_
    have hj : (taylorMK n f xA yA d)[j] =
        taylorRowK n f xA yA d ((holoIdx n f.natDegree)[(j : ℕ)]'(by
          have := j.2; simp only [taylorMK, List.length_map] at this; exact this)) := by
      show ((G5.holoIdx n f.natDegree).map (taylorRowK n f xA yA d))[(j : ℕ)] = _
      rw [List.getElem_map]
    rw [hj]
    have hmem : (holoIdx n f.natDegree)[(j : ℕ)]'(by
        have := j.2; simp only [taylorMK, List.length_map] at this; exact this) ∈
        holoIdx n F.natDegree := by rw [hdF]; exact List.getElem_mem _
    have := hv _ hmem
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    exact taylorRow_redσ R hR n f gw hp xA yA hA hx hy d _ _ l l.2
  have hsq : Squarefree F := hsep.squarefree
  exact Risch.AlgC.M3.eq_dA_generic3 n hnK hn2 F hF0 hsq _ _ hη hP d hd hrank E hE0 hlin
end Risch.G5.K
end

