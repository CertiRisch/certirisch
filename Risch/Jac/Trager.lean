import Risch.Jac.Chain
import Risch.Tor.Trager

/-!
# Trager's step in odd degree (ADR 0023 V5, `trager_step_odd`; stage J5)

ADR 0020's U5 (`Risch.Tor.trager_step`, degree 3) for `deg P` odd, on checked residue witnesses
alone (`checkRes`):
* the residue of `c_r dx/y` at every used place is `D_res(pt q)·σ(e)`, where
  `D_res = Σᵢ nᵢ([Pᵢ] − [ιPᵢ])` (`res_dres`): ordinary places by ADR 0020's `res_kind1`, Weierstrass
  places and `∞` by stage 2a's `res_place2`, `res_place3`;
* Liouville and a `ℚ`-linear `λ` with `λ(σe) = 1` give `w` with divisor `M·D_res` (as in U5);
* `D_res − div(resDiv)` is principal (V3's group: `cadd_div`, `rel_czsmul`, `neg_div`), so `w`
  times a power of the connecting function has divisor `M·div(resDiv)`.
-/

namespace Risch.Jac

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Tor.AJ Risch.Tor.Tr
open Polynomial HahnSeries Kinds CompPoly
open scoped Differential

local notation "tp" => CompPoly.CPolynomial.toPoly

/-! ## Checked residue witnesses (ADR 0020's lemmas, on `checkDivisor` alone) -/

section Witness

variable {C : Type} [Field C] [IsAlgClosed C] [CharZero C]

/-- `Dn` is separable (the certificate's Bézout pair); `denQ_separable` on `checkDivisor`. -/
lemma denQ_separable_of {inp : HypInput} {c : TorCert} (hdv : checkDivisor inp c = true) :
    (denQ (cr inp c)).Separable := by
  simp only [checkDivisor, Bool.and_eq_true, decide_eq_true_eq] at hdv
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, ht⟩, hb⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hdv
  have hb' := congrArg toR0 hb
  rw [map_add, map_mul, map_mul, map_one, toR0_D0, toR0_Dn, toRF_of_isPoly hs, toRF_of_isPoly ht,
    ratDeriv_algebraMap, ← map_mul, ← map_mul, ← map_add,
    ← map_one (algebraMap ℚ[X] (RatFunc ℚ))] at hb'
  exact ⟨numQ c.sD, numQ c.tD, RatFunc.algebraMap_injective ℚ hb'⟩

/-- Every pole of `c_r` over `C` is some `σαᵢ`; `pole_is_place` on `checkDivisor`. -/
lemma pole_is_place_of {inp : HypInput} {c : TorCert} [Fact (¬ IsSquare c.d)]
    (hdv : checkDivisor inp c = true) (σ : QF c.d →+* C) {a : C} (ha : ((denQ (cr inp c)).map (algebraMap ℚ C)).eval a = 0) :
    ∃ pl ∈ c.places, a = σ pl.α := by
  classical
  simp only [checkDivisor, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdv
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hlen⟩, hnd⟩, hall⟩ := hdv
  set dC := (denQ (cr inp c)).map (algebraMap ℚ C)
  have hdC0 : dC ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ C).injective).mpr (denQ_ne_zero _)
  set S := (c.places.map fun pl => σ pl.α).toFinset
  have hsub : S ⊆ dC.roots.toFinset := by
    intro x hx
    simp only [S, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨pl, hpl, rfl⟩ := hx
    rw [Multiset.mem_toFinset, mem_roots hdC0, IsRoot, ← sigma_evDen, (hall pl hpl).1.1.1, map_zero]
  have hcard : S.card = c.places.length := by
    rw [List.toFinset_card_of_nodup]
    · simp
    · rw [show (c.places.map fun pl => σ pl.α) = (c.places.map (·.α)).map σ by simp [List.map_map]]
      exact hnd.map σ.injective
  have hle : dC.roots.toFinset.card ≤ S.card := by
    rw [hcard, hlen, ddeg_eq, ← natDegree_map_eq_of_injective (algebraMap ℚ C).injective]
    exact (Multiset.toFinset_card_le _).trans (card_roots' _)
  have heq := Finset.eq_of_subset_of_card_le hsub hle
  have : a ∈ dC.roots.toFinset := by rw [Multiset.mem_toFinset, mem_roots hdC0]; exact ha
  rw [← heq] at this
  simp only [S, List.mem_toFinset, List.mem_map] at this
  obtain ⟨pl, hpl, rfl⟩ := this
  exact ⟨pl, hpl, rfl⟩

end Witness

/-! ## The residue divisor `D_res = Σᵢ nᵢ([Pᵢ] − [ιPᵢ])` -/

section Dres

open Classical

variable {C : Type} [Field C] {d : ℚ} [Fact (¬ IsSquare d)] (σ : QF d →+* C)

/-- The point pair `(x − α, β)`. -/
def ptMP (α β : QF d) : MP (QF d) := ⟨CPolynomial.X - CPolynomial.C α, CPolynomial.C β⟩

lemma mpDiv_pt_none (α β : QF d) : mpDiv σ (ptMP α β) none = -1 := by
  simp only [mpDiv, ptMP, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_sub,
    CPolynomial.X_toPoly, CPolynomial.C_toPoly, natDegree_X_sub_C, Nat.cast_one]

lemma mpDiv_ptneg_none (α β : QF d) : mpDiv σ (ptMP α β).neg none = -1 :=
  mpDiv_pt_none σ α β

lemma mpDiv_pt_some (α β : QF d) (a b : C) :
    mpDiv σ (ptMP α β) (some (a, b)) = if a = σ α ∧ σ β = b then 1 else 0 := by
  by_cases h : a = σ α ∧ σ β = b
  · obtain ⟨rfl, rfl⟩ := h
    simp [mpDiv, ptMP, CPolynomial.toPoly_sub, CPolynomial.X_toPoly, CPolynomial.C_toPoly,
      rootMultiplicity_X_sub_C_self]
  · rw [ite_eq_right (fun h' => absurd h' h)]
    simp only [mpDiv, ptMP, CPolynomial.toPoly_sub, CPolynomial.X_toPoly, CPolynomial.C_toPoly,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C, sub_eq_zero]
    rw [ite_eq_right (fun h' => absurd h' h)]

lemma mpDiv_ptneg_some (α β : QF d) (a b : C) :
    mpDiv σ (ptMP α β).neg (some (a, b)) = if a = σ α ∧ -σ β = b then 1 else 0 := by
  by_cases h : a = σ α ∧ -σ β = b
  · obtain ⟨rfl, rfl⟩ := h
    simp [mpDiv, ptMP, MP.neg, CPolynomial.toPoly_sub, CPolynomial.toPoly_neg, CPolynomial.X_toPoly,
      CPolynomial.C_toPoly, rootMultiplicity_X_sub_C_self]
  · rw [ite_eq_right (fun h' => absurd h' h)]
    simp only [mpDiv, ptMP, MP.neg, CPolynomial.toPoly_sub, CPolynomial.toPoly_neg,
      CPolynomial.X_toPoly, CPolynomial.C_toPoly, Polynomial.map_sub, Polynomial.map_neg,
      Polynomial.map_X, Polynomial.map_C, eval_sub, eval_neg, eval_X, eval_C, sub_eq_zero]
    rw [ite_eq_right (fun h' => absurd h' h)]

/-- `Σ nᵢ([Pᵢ] − [ιPᵢ])` over a list of places. -/
noncomputable def DresL (l : List (TorPlace d)) : Option (C × C) → ℤ :=
  (l.map fun pl => pl.n • (mpDiv σ (ptMP pl.α pl.β) - mpDiv σ (ptMP pl.α pl.β).neg)).sum

lemma dresL_nil : DresL σ ([] : List (TorPlace d)) = 0 := rfl

lemma dresL_cons (pl : TorPlace d) (l : List (TorPlace d)) :
    DresL σ (pl :: l) =
      pl.n • (mpDiv σ (ptMP pl.α pl.β) - mpDiv σ (ptMP pl.α pl.β).neg) + DresL σ l := by
  simp only [DresL, List.map_cons, List.sum_cons]

lemma dresL_apply (l : List (TorPlace d)) (q : Option (C × C)) :
    DresL σ l q = (l.map fun pl =>
      pl.n * (mpDiv σ (ptMP pl.α pl.β) q - mpDiv σ (ptMP pl.α pl.β).neg q)).sum := by
  induction l with
  | nil => rfl
  | cons pl l ih =>
    rw [dresL_cons, Pi.add_apply, ih, List.map_cons, List.sum_cons, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]

lemma dresL_none (l : List (TorPlace d)) : DresL σ l none = 0 := by
  rw [dresL_apply]
  exact List.sum_eq_zero (fun x hx => by
    obtain ⟨pl, -, rfl⟩ := List.mem_map.1 hx
    rw [mpDiv_pt_none, mpDiv_ptneg_none, sub_self, mul_zero])

/-- One term of a list sum: the others vanish (distinct keys). -/
lemma sum_single {X K : Type} (l : List X) (key : X → K) (hnd : (l.map key).Nodup) {x : X}
    (hx : x ∈ l) (f : X → ℤ) (hf : ∀ y ∈ l, key y ≠ key x → f y = 0) : (l.map f).sum = f x := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · have : (l.map f).sum = 0 := List.sum_eq_zero (by
        intro z hz
        obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hz
        exact hf y' (List.mem_cons_of_mem _ hy')
          (fun he => hnd.1 (List.mem_map.2 ⟨y', hy', he⟩)))
      rw [this, add_zero]
    · have hyx : key y ≠ key x := fun he => hnd.1 (List.mem_map.2 ⟨x, hx', he.symm⟩)
      rw [hf y List.mem_cons_self hyx, zero_add]
      exact ih hnd.2 hx' (fun z hz => hf z (List.mem_cons_of_mem _ hz))

end Dres

/-! ## The residue of `c_r dx/y` is `D_res(pt q)·σ(e)` -/

section Res

open Classical

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

local notation "κ" => algebraMap C (LaurentSeries C)

variable {inp : HypInput} {res : TorCert} [Fact (¬ IsSquare res.d)] (σ : QF res.d →+* C)

/-- At an ordinary place over `x = a` with `y(0) = b`. -/
lemma res_ord {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)
    (hdv : checkDivisor inp res = true) {q : Place inp C} {a b : C} (hs : q.s = κ a + T)
    (hnn : NN q.yp) (hy0 : q.yp.coeff 0 = b) (hb : b ≠ 0)
    (hb2 : b ^ 2 = (Pk (C := C) inp).eval a) :
    q.res hc R (R.ev (cr inp res) / R.y) = (DresL σ res.places (some (a, b)) : C) * σ res.e := by
  have hdv' := hdv
  simp only [checkDivisor, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdv'
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, hnd⟩, hall⟩ := hdv'
  have hkind := res_kind1 (hc := hc) (R := R) (cr inp res) hs hnn (by rw [hy0]; exact hb)
  set dC := (denQ (cr inp res)).map (algebraMap ℚ C)
  by_cases hd : dC.eval a = 0
  · obtain ⟨pl, hpl, rfl⟩ := pole_is_place_of hdv σ hd
    obtain ⟨⟨⟨-, hβ0⟩, hβ2⟩, hres⟩ := hall pl hpl
    have hPσ : (σ pl.β) ^ 2 = (Pk (C := C) inp).eval (σ pl.α) := by
      rw [Pk, ← sigma_evNum, ← hβ2, map_pow]
    have hσβ : σ pl.β ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hβ0
    have hsep := (denQ_separable_of hdv).map (f := algebraMap ℚ C)
    have hden' : (derivative dC).eval (σ pl.α) ≠ 0 := by
      have := hsep.aeval_derivative_ne_zero (x := σ pl.α)
        (by simpa [Polynomial.aeval_def, dC] using hd)
      simpa [Polynomial.aeval_def, dC] using this
    have hnum : ((numQ (cr inp res)).map (algebraMap ℚ C)).eval (σ pl.α) =
        (pl.n : C) * σ res.e * (derivative dC).eval (σ pl.α) * σ pl.β := by
      rw [← sigma_evNum, hres, ← sigma_evDen']; simp
    have hpm : b = σ pl.β ∨ b = -σ pl.β := by
      have : (b - σ pl.β) * (b + σ pl.β) = 0 := by linear_combination hb2 - hPσ
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (by linear_combination h)
    have hne : σ pl.β ≠ -σ pl.β := fun h => hσβ (by linear_combination h / 2)
    have hD : DresL σ res.places (some (σ pl.α, b)) =
        pl.n * ((if σ pl.β = b then 1 else 0) - (if -σ pl.β = b then 1 else 0)) := by
      rw [dresL_apply, sum_single res.places (·.α) hnd hpl]
      · rw [mpDiv_pt_some, mpDiv_ptneg_some]; simp
      · intro y _ hy
        rw [mpDiv_pt_some, mpDiv_ptneg_some,
          ite_eq_right (fun h => hy (σ.injective h.1.symm)),
          ite_eq_right (fun h => hy (σ.injective h.1.symm)), sub_self, mul_zero]
    rw [hkind.2 hd hden', hnum, hy0, hD]
    rcases hpm with rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_right (fun h => hne h.symm)]
      push_cast; field_simp
    · rw [ite_eq_right hne, ite_eq_left rfl]
      push_cast; field_simp
  · rw [hkind.1 hd]
    have : DresL σ res.places (some (a, b)) = 0 := by
      rw [dresL_apply]
      refine List.sum_eq_zero (fun x hx => ?_)
      obtain ⟨pl, hpl, rfl⟩ := List.mem_map.1 hx
      have hne : a ≠ σ pl.α := by
        rintro rfl
        exact hd (by rw [← sigma_evDen, (hall pl hpl).1.1.1, map_zero])
      rw [mpDiv_pt_some, mpDiv_ptneg_some, ite_eq_right (fun h => hne h.1),
        ite_eq_right (fun h => hne h.1), sub_self, mul_zero]
    rw [this]; simp

omit [IsAlgClosed C] [CharZero C] in
lemma dres_wei {a : C} : DresL σ res.places (some (a, 0)) = 0 := by
  rw [dresL_apply]
  refine List.sum_eq_zero (fun x hx => ?_)
  obtain ⟨pl, hpl, rfl⟩ := List.mem_map.1 hx
  by_cases hβ : σ pl.β = 0
  · rw [mpDiv_pt_some, mpDiv_ptneg_some, hβ, neg_zero, sub_self, mul_zero]
  · rw [mpDiv_pt_some, mpDiv_ptneg_some, ite_eq_right (fun h => hβ h.2),
      ite_eq_right (fun h => hβ (neg_eq_zero.1 h.2)), sub_self, mul_zero]

lemma kord_neg {q : Place inp C} {α : C} {G : PowerSeries C} (h : KOrd inp q α G) :
    KOrd inp q.neg α (-G) := by
  obtain ⟨hs, hy, hG0, hG⟩ := h
  refine ⟨hs, ?_, by rw [map_neg]; exact neg_ne_zero.2 hG0, by rw [neg_sq, hG]⟩
  show -q.yp = _; rw [hy, map_neg]

lemma kwei_neg {q : Place inp C} {α : C} {G : PowerSeries C} (h : KWei inp q α G) :
    KWei inp q.neg α (-G) := by
  obtain ⟨hα, hs, hy, hG0⟩ := h
  refine ⟨hα, hs, ?_, by rw [map_neg]; exact neg_ne_zero.2 hG0⟩
  show -q.yp = _; rw [hy, map_neg, map_neg, mul_neg]

lemma kinf_neg {q : Place inp C} {G : PowerSeries C} (h : KInf inp q G) : KInf inp q.neg (-G) := by
  obtain ⟨hs, hy, hG0⟩ := h
  refine ⟨hs, ?_, by rw [map_neg]; exact neg_ne_zero.2 hG0⟩
  show -q.yp = _; rw [hy, map_neg, map_neg, mul_neg]

/-- **The residue of `c_r dx/y` at every used place is `D_res(pt q)·σ(e)`** (`deg P` odd). -/
lemma res_dres {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)
    (hodd : Odd (pdeg inp.P)) (hdv : checkDivisor inp res = true) {q : Place inp C}
    (hq : IsUsed hc q) :
    q.res hc R (R.ev (cr inp res) / R.y) = (DresL σ res.places (ptcG q) : C) * σ res.e := by
  -- the ordinary places, through `KOrd`
  have hord : ∀ (q : Place inp C) (α : C) (G : PowerSeries C), KOrd inp q α G →
      q.res hc R (R.ev (cr inp res) / R.y) = (DresL σ res.places (ptcG q) : C) * σ res.e := by
    intro q α G hK
    obtain ⟨hs, hy, hG0, hG⟩ := hK
    rw [ptcG_ord ⟨hs, hy, hG0, hG⟩]
    refine res_ord σ hc R hdv hs (by rw [hy]; exact nn_ofPS _) (by rw [hy, ofPS_coeff_zero]) hG0 ?_
    have := congrArg PowerSeries.constantCoeff hG
    rw [map_pow, ofPS_coe_constantCoeff, taylor_coeff_zero] at this
    exact this
  have hzero : ∀ q : Place inp C, (ptcG q = none ∨ ∃ a, ptcG q = some (a, 0)) →
      (0 : C) = (DresL σ res.places (ptcG q) : C) * σ res.e := by
    intro q h
    rcases h with h | ⟨a, h⟩
    · rw [h, dresL_none]; simp
    · rw [h, dres_wei]; simp
  have hexp : ∀ p : Place inp C, IsExplicit hc p →
      p.res hc R (R.ev (cr inp res) / R.y) = (DresL σ res.places (ptcG p) : C) * σ res.e ∧
      p.neg.res hc R (R.ev (cr inp res) / R.y) =
        (DresL σ res.places (ptcG p.neg) : C) * σ res.e := by
    rintro p (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩ | ⟨ho, rfl⟩ | ⟨he, -, -, -⟩)
    · have hK : KOrd inp (place1 hc α hα) α _ := ⟨rfl, rfl, sqrtPS_constantCoeff _ _, sqrtPS_sq _ _⟩
      exact ⟨hord _ _ _ hK, hord _ _ _ (kord_neg hK)⟩
    · have hK : KWei inp (place2 hc α hα) α _ := ⟨hα, rfl, rfl, sqrtPS_constantCoeff _ _⟩
      refine ⟨?_, ?_⟩
      · rw [res_place2 hc R α hα _]; exact hzero _ (Or.inr ⟨α, ptcG_wei hK⟩)
      · rw [Place.res_neg_cy, res_place2 hc R α hα _, neg_zero]
        exact hzero _ (Or.inr ⟨α, ptcG_wei (kwei_neg hK)⟩)
    · have hK : KInf inp (place3 (C := C) hc) _ := ⟨rfl, rfl, sqrtPS_constantCoeff _ _⟩
      refine ⟨?_, ?_⟩
      · rw [res_place3 hc R ho _]; exact hzero _ (Or.inl (ptcG_inf hK))
      · rw [Place.res_neg_cy, res_place3 hc R ho _, neg_zero]
        exact hzero _ (Or.inl (ptcG_inf (kinf_neg hK)))
    · exact absurd he (Nat.not_even_iff_odd.2 hodd)
  rcases hq with hq | ⟨p, hp, rfl⟩
  · exact (hexp q hq).1
  · exact (hexp p hp).2

end Res

/-! ## Liouville: `w` with divisor `M·D_res` -/

section Core

open Classical

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **U5 in odd degree.** An elementary integral gives `M ≥ 1` and `w` with divisor `M·D_res`. -/
theorem trager_core {inp : HypInput} {res : TorCert} (hc : checkRes inp res = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare res.d)] (σ : QF res.d →+* C)
    (he : HasElementaryIntegralAnyConstants L R.srcVal) :
    ∃ (M : ℕ) (w : L), 1 ≤ M ∧ HasDivG (checkCurve_of_checkRes hc) R w
      ((M : ℤ) • DresL σ res.places) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  set hcc := checkCurve_of_checkRes hc
  have h' := hc
  simp only [checkRes, Bool.and_eq_true, decide_eq_true_eq] at h'
  have hodd : Odd (pdeg inp.P) := h'.1.1.1.1.1.2
  have hs : checkSrcH inp = true := h'.1.1.1.2
  have hdv : checkDivisor inp res = true := h'.1.1.2
  have hdv' := hdv
  simp only [checkDivisor, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdv'
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, he0⟩, -⟩, -⟩, -⟩, -⟩ := hdv'
  -- the odd part, then `c_r/y`
  have hecr : HasElementaryIntegralAnyConstants L (R.ev (cr inp res) / R.y) := by
    rw [R.srcVal_eq hcc hs] at he
    have hB := (hasElementaryIntegral_odd_iff hcc R).2.mp he
    have hcr := hasElementaryIntegralAnyConstants_sub_deriv R (R.ev res.base.h * R.y) hB
    rwa [R.sub_deriv_eq_cr hcc] at hcr
  -- Liouville (as in U5)
  obtain ⟨ι, _, cc, hcc', u, v, hf⟩ := liouville_anyConstants R.constantsAlgClosed hecr
  choose γ hγ using fun i => R.constants (cc i) (hcc' i)
  set u' : ι → L := fun i => if u i = 0 then 1 else u i with hu'def
  have hu' : ∀ i, u' i ≠ 0 := fun i => by
    simp only [hu'def]; split_ifs with h
    · exact one_ne_zero
    · exact h
  have hlu : ∀ i, Differential.logDeriv (u' i) = Differential.logDeriv (u i) := fun i => by
    simp only [hu'def]; split_ifs with h
    · rw [h, Differential.logDeriv_one, Differential.logDeriv_zero]
    · rfl
  have hfF : R.ev (cr inp res) / R.y =
      ∑ i, algebraMap C L (γ i) * Differential.logDeriv (u' i) + v′ := by
    rw [hf]; congr 1; apply Finset.sum_congr rfl; intro i _
    rw [hlu i, hγ i]
  set ν : Place inp C → ι → ℤ := fun q i => (q.phi hcc R (u' i)).order
  have hrel : ∀ q : Place inp C, q.res hcc R (R.ev (cr inp res) / R.y) =
      ∑ i, γ i * ((ν q i : ℤ) : C) := fun q => by
    rw [hfF, Place.res_add, Place.res_deriv, add_zero, Place.res_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Place.res_const_mul]
    show _ * q.res hcc R ((u' i)′ / u' i) = _
    rw [Place.res_logDeriv hcc R q (hu' i)]
  -- the functional `λ` with `λ(σe) = 1`
  have hσe : σ res.e ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr he0
  let V := Submodule.span ℚ (insert (σ res.e) (Set.range γ))
  have hV : FiniteDimensional ℚ V :=
    FiniteDimensional.span_of_finite ℚ ((Set.finite_range γ).insert _)
  let eV : V := ⟨σ res.e, Submodule.subset_span (Set.mem_insert _ _)⟩
  let gV : ι → V := fun i => ⟨γ i, Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ V, φ eV ≠ 0 := by
    by_contra hall'
    push Not at hall'
    have := (Module.forall_dual_apply_eq_zero_iff ℚ eV).mp hall'
    exact hσe (congrArg Subtype.val this)
  set lam : Module.Dual ℚ V := (φ eV)⁻¹ • φ
  have hlam : lam eV = 1 := by simp [lam, hφ]
  -- a common denominator of the `λ(γᵢ)`
  obtain ⟨D, hD, hn⟩ := exists_common_den (Finset.univ (α := ι)) (fun i => lam (gV i))
  choose! n hn using hn
  have hnn : ∀ i, (n i : ℚ) = lam (gV i) * D := fun i => hn i (Finset.mem_univ _)
  set w : L := ∏ i, u' i ^ n i
  have hw : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hu' i)
  -- the order of `w` where the residue is `k·σe`
  have hord : ∀ (q : Place inp C) (k : ℤ),
      q.res hcc R (R.ev (cr inp res) / R.y) = (k : C) * σ res.e →
      (q.phi hcc R w).order = D * k := fun q k hk => by
    rw [map_prod, order_prod' _ _ fun i _ => by
      rw [map_zpow₀]; exact zpow_ne_zero _ ((_root_.map_ne_zero _).mpr (hu' i))]
    simp only [map_zpow₀]
    rw [Finset.sum_congr rfl fun i _ => order_zpow' ((_root_.map_ne_zero _).mpr (hu' i)) _]
    have hx : (∑ i, (ν q i : ℚ) • gV i : V) = (k : ℚ) • eV := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def, eV, gV]
      push_cast
      rw [← hk, hrel q]
      apply Finset.sum_congr rfl; intro i _; ring
    have := congrArg lam hx
    simp only [map_sum, map_smul, smul_eq_mul, hlam, mul_one] at this
    have : ((∑ i, n i * ν q i : ℤ) : ℚ) = D * k := by
      push_cast
      rw [Finset.sum_congr rfl fun i _ => by rw [hnn i], ← this, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    exact_mod_cast this
  refine ⟨D, w, hD, hw, fun q hq => ?_⟩
  rw [hord q _ (res_dres σ hcc R hodd hdv hq), Pi.smul_apply, smul_eq_mul]

end Core

/-! ## `D_res − div(resDiv)` is principal; V5 -/

section V5

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

section Mult

variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)

lemma prin_nsmul {D : Option (C × C) → ℤ} (h : Prin hc R D) (M : ℕ) : Prin hc R ((M : ℤ) • D) := by
  induction M with
  | zero => exact prin_congr hc R (by simp) (prin_zero hc R)
  | succ M ih => exact prin_congr hc R (by rw [Nat.cast_succ, add_smul, one_smul]) (prin_add hc R ih h)

lemma prin_zsmul {D : Option (C × C) → ℤ} (h : Prin hc R D) (n : ℤ) : Prin hc R (n • D) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact prin_nsmul hc R h k
  · exact prin_congr hc R (by rw [neg_smul]) (prin_neg hc R (prin_nsmul hc R h k))

end Mult

variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (hodd : Odd (pdeg inp.P))
  (R : HypRealization inp C L) {d : ℚ} [Fact (¬ IsSquare d)] (σ : QF d →+* C)

include hodd in
/-- The fold defining `resDiv` tracks `D_res` up to a principal divisor. -/
lemma fold_rel : ∀ (l : List (TorPlace d)) (acc : MP (QF d)) (F : Option (C × C) → ℤ),
    (∀ pl ∈ l, pl.β ^ 2 = evNum inp.P pl.α) → acc.Valid (polyQF d inp.P) →
    Prin hc R (F - mpDiv σ acc) →
    Prin hc R (F + DresL σ l - mpDiv σ (l.foldl (fun acc pl =>
      cadd (genus inp.P) (polyQF d inp.P) acc
        (czsmul (genus inp.P) (polyQF d inp.P) (ptMP pl.α pl.β) (2 * pl.n))) acc)) := by
  intro l
  induction l with
  | nil => intro acc F _ _ h; exact prin_congr hc R (by rw [dresL_nil, add_zero]; rfl) h
  | cons pl l ih =>
    intro acc F hl hacc h
    have hP := deg_PQ (d := d) hodd
    have hpt : (ptMP pl.α pl.β).Valid (polyQF d inp.P) :=
      point_valid (by rw [eval_polyQF]; exact hl pl List.mem_cons_self)
    have hz := rel_czsmul hc hodd R σ (D₀ := ptMP pl.α pl.β) (b := 1)
      ⟨hpt, prin_congr hc R (by simp) (prin_zero hc R)⟩ (2 * pl.n)
    have hcd := cadd_div hc hodd R σ hacc hz.1
    have hng := prin_zsmul hc R (neg_div hc hodd R σ hpt) pl.n
    rw [List.foldl_cons]
    have step := ih (cadd (genus inp.P) (polyQF d inp.P) acc
        (czsmul (genus inp.P) (polyQF d inp.P) (ptMP pl.α pl.β) (2 * pl.n)))
      (F + pl.n • (mpDiv σ (ptMP pl.α pl.β) - mpDiv σ (ptMP pl.α pl.β).neg))
      (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (cadd_valid hP hacc hz.1).1
      (prin_congr hc R ?_ (prin_sub hc R (prin_add hc R (prin_add hc R h hcd) hz.2) hng))
    · exact prin_congr hc R (by rw [dresL_cons]; abel) step
    · rw [smul_add, smul_sub, mul_one, mul_smul, two_smul]
      abel

/-- **V5 (Trager's step in odd degree; ADR 0020's U5 with `Kind3`, `used_kind`, `place3_kind`
generalized).** An elementary integral gives `M ≥ 1`, `w ≠ 0` with divisor `M·D_res`, where
`D_res = Σᵢ nᵢ([Pᵢ] − [ιPᵢ])`. v2 (N-3): on checked residue witnesses alone (`checkRes`), so the
torsion side can reuse it. -/
theorem trager_step_odd {inp : HypInput} {res : TorCert} (hc : checkRes inp res = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare res.d)] (σ : QF res.d →+* C)
    (he : HasElementaryIntegralAnyConstants L R.srcVal) :
    ∃ (M : ℕ) (w : L), 1 ≤ M ∧ HasDivG (checkCurve_of_checkRes hc) R w
      ((M : ℤ) • mpDiv σ (resDiv inp.P res)) := by
  obtain ⟨M, w, hM, hw⟩ := trager_core hc R σ he
  set hcc := checkCurve_of_checkRes hc
  have h' := hc
  simp only [checkRes, Bool.and_eq_true, decide_eq_true_eq] at h'
  have hodd : Odd (pdeg inp.P) := h'.1.1.1.1.1.2
  have hdv := h'.1.1.2
  simp only [checkDivisor, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdv
  have hl : ∀ pl ∈ res.places, pl.β ^ 2 = evNum inp.P pl.α := fun pl hpl => (hdv.2 pl hpl).1.2
  have hrel := fold_rel hcc hodd R σ res.places MP.zero 0 hl (zero_valid _)
    (prin_congr hcc R (by rw [mpDiv_zero, sub_zero]) (prin_zero hcc R))
  have hfin := prin_sub hcc R ⟨w, hw⟩ (prin_nsmul hcc R hrel M)
  have hfin' : Prin hcc R ((M : ℤ) • mpDiv σ (resDiv inp.P res)) :=
    prin_congr hcc R (by simp only [zero_add, smul_sub, sub_sub_cancel]; rfl) hfin
  obtain ⟨w', hw'⟩ := hfin'
  exact ⟨M, w', hM, hw'⟩

end V5

end Risch.Jac
