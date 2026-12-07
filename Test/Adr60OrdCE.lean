import Risch

/-!
# ADR 0060 §11l: `ordRedK_sound3` as signed is false at `g ≥ 2` (a permanent guard)

`y² = x⁴ + 1` (`kumSqf`, genus 1, `g = 2`: two places at infinity `w₀`, `w₁`), the support at infinity alone
(`fins = []`, `inf = fibreInfOf3`), `m.inf = [−1, 1]`, so `D = [∞_{w₁}] − [∞_{w₀}]`, of degree 0.
- **Every hypothesis of the signed text holds**:
  - `kumSqf`; `C = C₀.baseChange ℚ` (`baseChange_rat`); `superF`; the Bézout pair;
  - `goodRed5K` at `p = 5` and at `p = 13`;
  - `SuppFacts` (`suppFacts_inf3`); `checkMults`; `degWK = 0`;
  - `HintK` and `SepRedK` (vacuous and `1`, there being no finite fibres).
- **M2's search answers `N = 1`.** With no finite fibres there are no rows, and `topW = −N·m.inf[0] = N`
  leaves unknowns.
- **The conclusion fails.** `redDivσ3 D = [.inr b] − [.inr a]`, one point over each listed place
  (`overPlσ3_card_inf`, `deg μ = 1`), `{a, b} = {±1}` in the residue field. A function with that divisor would be
  `q·c` with `c = c₀(x)` (`weight_le_inf3`), whose orders at the two points are equal (`not_linEq_inf`).

`#print axioms`: `propext`, `Classical.choice` and `Quot.sound`, plus the four `native_decide` facts
about `fibreInfOf3 C₀`, which the kernel cannot reduce because they factor `Y² − 1` over `ℚ` (as in
`Test/Adr54.lean`). Everything else, including the search's answer, is `decide +kernel`.

§11m (below): the completeness halves of `prinOf_spec3` and `prinOfK_spec3`, and so both signed texts, are
false on the same curve (`div(y − x²) = 2∞₊ − 2∞₋`); the producers' answers there are `native_decide` facts.
-/

set_option linter.unusedVariables false

open Risch.AlgC.F2 CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5 Risch.AlgC.M3
open Polynomial Valued

namespace T60CE

def q (cs : List ℚ) : PQ := ofList cs
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩
def C₀ : Curve := sup 2 (q [1, 0, 0, 0, 1])
def f : PQ := q [1, 0, 0, 0, 1]
def gw : Risch.GC.K.GoodWK ℚ := ⟨q [1], q [0, -1/4]⟩
def s : Risch.GC.K.WSuppK ℚ (IrrCert × Option Risch.NumField.ZCert) := Risch.GC.K.WSupp.toK ⟨[], fibreInfOf3 C₀⟩
def m : Mults := ⟨[], [-1, 1]⟩
/-- The degree-1 prime of `ℚ` at `p`. -/
abbrev Rq (p : ℕ) : Risch.GC.K.DegOnePrime ℚ := Risch.K0.G5C.Rp p
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

lemma hS : kumSqf C₀ = true := by decide +kernel
instance hirr : Fact (Irreducible C₀.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
lemma hR (p : ℕ) [Fact p.Prime] : (Rq p).Realizes (algebraMap ℚ ℚ_[(Rq p).p]) := Risch.K0.G5C.realizes_alg
lemma hint (p : ℕ) : HintK (Rq p) s := by intro fw hfw; simp [s, Risch.GC.K.WSupp.toK] at hfw
lemma hsep (p : ℕ) [Fact p.Prime] : SepRedK (Rq p) (algebraMap ℚ ℚ_[(Rq p).p]) s f := by
  refine ⟨fun fw hfw => by simp [s, Risch.GC.K.WSupp.toK] at hfw, ?_, fun fw hfw => by simp [s, Risch.GC.K.WSupp.toK] at hfw⟩
  have : piProdK s = 1 := by simp [piProdK, s, Risch.GC.K.WSupp.toK]
  rw [this, CPolynomial.toPoly_one, Risch.G5.K.redPoly_oneσ]
  exact Polynomial.separable_one

lemma hC : C₀ = C₀.baseChange ℚ := (baseChange_rat C₀).symm
lemma hf : Risch.GC.K.superF C₀ = some f := by decide +kernel
lemma hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1 := by decide +kernel
lemma hp5 : Risch.GC.K.goodRed5K (Rq 5) C₀.n f gw = true := by decide +kernel
lemma hp13 : Risch.GC.K.goodRed5K (Rq 13) C₀.n f gw = true := by decide +kernel
lemma hs : Risch.GC.K.SuppFacts Risch.GC.K.irrQZ C₀ (powB C₀.n) (mcPow C₀) (biInf C₀) (mcInf C₀) s :=
  Risch.GC.suppFacts_toK C₀ (suppFacts_inf3 hS)
/-- The search answers `1`, at `p = 5` and at `p = 13`. -/
lemma hN5 : ordRedK (Rq 5) C₀ s m 2 = some 1 := by decide +kernel
lemma hN13 : ordRedK (Rq 13) C₀ s m 2 = some 1 := by decide +kernel
/-! The fibre at infinity is computed by factoring `Y² − 1` over `ℚ`, which the kernel does not reduce;
these four facts are checked by `native_decide` (as in `Test/Adr54.lean`). -/
lemma hlen : (fibreInfOf3 C₀).places.length = 2 := by native_decide
lemma hμ : ∀ w ∈ (fibreInfOf3 C₀).places, w.μ.natDegree = 1 := by native_decide
lemma hm : Risch.GC.K.checkMults s m = true := by native_decide
lemma hdeg : Risch.AlgC.M2.degWK s m = 0 := by native_decide

lemma hlenS : s.inf.places.length = 2 := by
  show ((fibreInfOf3 C₀).places.map Risch.GC.K.PlaceW.toK).length = 2
  rw [List.length_map, hlen]

/-- The two listed places at infinity (`K = ℚ`). -/
lemma listed (i : ℕ) (hi : i < 2) :
    ∃ w : Risch.GC.K.InfPlace C₀,
      Risch.GC.K.PlaceIs C₀.atInf (s.inf.places[i]'(by rw [hlenS]; exact hi)) w.1.asIdeal ∧
      ∀ w' : Risch.GC.K.InfPlace C₀,
        Risch.GC.K.PlaceIs C₀.atInf (s.inf.places[i]'(by rw [hlenS]; exact hi)) w'.1.asIdeal → w' = w := by
  have hi' : i < (infFactors3 (infData3 C₀)).length := by
    have h1 := fibreInfOf3_length C₀; rw [hlen] at h1; omega
  obtain ⟨w, hw, hu⟩ := exists_inf_place_listed hS i hi'
  have e : ∀ w' : Risch.GC.K.InfPlace C₀,
      Risch.GC.K.PlaceIs C₀.atInf (s.inf.places[i]'(by rw [hlenS]; exact hi)) w'.1.asIdeal ↔
      PlaceIs C₀.atInf ((fibreInfOf3 C₀).places[i]'(by rw [hlen]; exact hi)) w'.1.asIdeal := by
    intro w'
    have : s.inf.places[i]'(by rw [hlenS]; exact hi) =
        Risch.GC.K.PlaceW.toK ((fibreInfOf3 C₀).places[i]'(by rw [hlen]; exact hi)) := by
      exact List.getElem_map _
    rw [this]
    exact Risch.K0.Wrap.placeIs_iff C₀.atInf _ _
  exact ⟨w, (e w).2 hw, fun w' h => hu w' ((e w').1 h)⟩

/-- **L1. The divisor:** `D = [∞_{w₁}] − [∞_{w₀}]` at the two listed places. -/
lemma D_eq (D : Risch.GC.K.Divisor C₀) (hD : ⇑D = Risch.GC.K.wdivFun C₀ s m) :
    ∃ w₀ w₁ : Risch.GC.K.InfPlace C₀, w₀ ≠ w₁ ∧
      Risch.GC.K.PlaceIs C₀.atInf (s.inf.places[0]'(by rw [hlenS]; norm_num)) w₀.1.asIdeal ∧
      Risch.GC.K.PlaceIs C₀.atInf (s.inf.places[1]'(by rw [hlenS]; norm_num)) w₁.1.asIdeal ∧
      D = Finsupp.single (.inr w₁) 1 - Finsupp.single (.inr w₀) 1 := by
  classical
  obtain ⟨w₀, hw₀, hu₀⟩ := listed 0 (by norm_num)
  obtain ⟨w₁, hw₁, hu₁⟩ := listed 1 (by norm_num)
  have hD0 : D (.inr w₀) = -1 := by
    rw [hD, Risch.GC.K.wdivFun_inr_of C₀ hs hm 0 (by rw [hlenS]; norm_num) w₀ hw₀]; rfl
  have hD1 : D (.inr w₁) = 1 := by
    rw [hD, Risch.GC.K.wdivFun_inr_of C₀ hs hm 1 (by rw [hlenS]; norm_num) w₁ hw₁]; rfl
  have hne : w₀ ≠ w₁ := by intro h; rw [h, hD1] at hD0; norm_num at hD0
  refine ⟨w₀, w₁, hne, hw₀, hw₁, ?_⟩
  ext P
  rcases P with v | w
  · rw [hD]
    simp [Risch.GC.K.wdivFun, s, m, Risch.GC.K.WSupp.toK]
  · by_cases h0 : w = w₀
    · subst h0; rw [hD0]; simp [Finsupp.single_apply, Ne.symm hne, hne]
    by_cases h1 : w = w₁
    · subst h1; rw [hD1]; simp [Finsupp.single_apply, hne]
    rw [hD]
    obtain ⟨p0, p1, hp⟩ := List.length_eq_two.1 hlenS
    have hp0 : s.inf.places[0]'(by rw [hlenS]; norm_num) = p0 := by simp [hp]
    have hp1 : s.inf.places[1]'(by rw [hlenS]; norm_num) = p1 := by simp [hp]
    have n0 : ¬ Risch.GC.K.PlaceIs C₀.atInf p0 w.1.asIdeal := fun h => h0 (hu₀ w (by rw [hp0]; exact h))
    have n1 : ¬ Risch.GC.K.PlaceIs C₀.atInf p1 w.1.asIdeal := fun h => h1 (hu₁ w (by rw [hp1]; exact h))
    simp only [Risch.GC.K.wdivFun, hp, m, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, if_neg n0, if_neg n1]
    simp [Finsupp.single_apply, Ne.symm h0, Ne.symm h1]

/-- **L5.** On `y² = x⁴ + 1` over an algebraically closed field with `2 ≠ 0`, two distinct points at infinity
are not linearly equivalent (genus 1). -/
theorem not_linEq_inf {L : Type*} [Field L] [IsAlgClosed L] (h2 : (2 : L) ≠ 0) (a b : L)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hab : a ≠ b) :
    ¬ LinEqK3 2 (X ^ 4 + 1 : L[X]) (Finsupp.single (.inr b) 1 - Finsupp.single (.inr a) 1) 0 := by
  classical
  rintro ⟨b', q, hq, -, heq⟩
  set F : L[X] := X ^ 4 + 1 with hF
  have hFdeg : F.natDegree = 4 := by rw [hF, ← C_1, natDegree_X_pow_add_C]
  have hF0 : F ≠ 0 := fun h => by rw [h, natDegree_zero] at hFdeg; norm_num at hFdeg
  have hFlc : F.leadingCoeff = 1 := by rw [leadingCoeff, hFdeg, hF]; simp [coeff_one]
  have hnK : ((2 : ℕ) : L) ≠ 0 := by exact_mod_cast h2
  have h4 : ((4 : ℕ) : L) ≠ 0 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, Nat.cast_mul]; exact mul_ne_zero hnK hnK
  have hsep : F.Separable := by
    have : F = X ^ 4 - C (-1) := by rw [hF, map_neg, map_one, sub_neg_eq_add]
    rw [this]; exact separable_X_pow_sub_C _ h4 (by norm_num)
  have hsq : Squarefree F := hsep.squarefree
  have hg : Nat.gcd 2 F.natDegree = 2 := by rw [hFdeg]; rfl
  -- the points at infinity are the roots of `Y² − 1`
  have hR : ∀ u, (infDatumK1 2 F).R.IsRoot u ↔ u ^ 2 = 1 := by
    intro u
    simp only [infDatumK1, hg, hFlc, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
  set D' : PtK3 L →₀ ℤ := Finsupp.single (.inr b) 1 - Finsupp.single (.inr a) 1 with hD'
  have hDinl : ∀ p, (D' - 0) (.inl p) = 0 := fun p => by simp [hD']
  -- affine: `q ∣ b'`
  have hcl : ∀ ξ η : L, η ^ 2 = F.eval ξ →
      ordK 2 F (cstK 2 q) (some (ξ, η)) ≤ ordK 2 F b' (some (ξ, η)) := by
    intro ξ η hP
    have h := heq (.inl (ξ, η)) hP
    rw [hDinl, WithTop.coe_zero, add_zero] at h
    exact le_of_eq h.symm
  have hdvd := dvd_of_ordK_ge 2 hnK le_rfl F hF0 hsq b' q hq hcl
  choose c hc using hdvd
  have hb'c : b' = smulK q c := funext hc
  -- at infinity: `ord c = D'`
  have hord : ∀ u, u ^ 2 = 1 → ordK3 2 F c (.inr u) = (((D' - 0) (.inr u) : ℤ) : WithTop ℤ) := by
    intro u hu
    have h := heq (.inr u) ((hR u).2 hu)
    rw [hb'c, ordK3_smulK_inr (by norm_num) F q c u, ordK3_cstK_inr (by norm_num) F q hq u] at h
    generalize ordK3 2 F c (.inr u) = o at h ⊢
    induction o using WithTop.recTopCoe with
    | top => rw [WithTop.add_top, ← WithTop.coe_add] at h; exact absurd h.symm WithTop.coe_ne_top
    | coe z => rw [← WithTop.coe_add, ← WithTop.coe_add] at h; exact congrArg _ (by linarith [WithTop.coe_injective h])
  have hDa : (D' - 0) (.inr a) = -1 := by simp [hD', Finsupp.single_apply, hab, Ne.symm hab]
  have hDb : (D' - 0) (.inr b) = 1 := by simp [hD', Finsupp.single_apply, hab, Ne.symm hab]
  -- weights: `e = 1`, `β = 2`, `N = 1`
  have hw := weight_le_inf3 2 hnK F hF0 c 1 (by
    intro u hu
    rw [hord u ((hR u).1 hu)]
    by_cases h1 : u = a
    · subst h1; rw [hDa]; exact WithTop.coe_le_coe.2 (by norm_num)
    by_cases h2 : u = b
    · subst h2; rw [hDb]; exact WithTop.coe_le_coe.2 (by norm_num)
    · rw [show (D' - 0) (.inr u) = 0 by simp [hD', Finsupp.single_apply, Ne.symm h1, Ne.symm h2]]
      exact WithTop.coe_le_coe.2 (by norm_num))
  have hc1 : c 1 = 0 := by
    by_contra h
    have := hw 1 h
    rw [hFdeg] at this
    norm_num at this
  have hcst : c = cstK 2 (c 0) := by
    funext k
    fin_cases k
    · simp [cstK]
    · simp [cstK, hc1]
  by_cases hc0 : c 0 = 0
  · have h := hord a ha
    rw [hcst, hc0] at h
    have : ordK3 2 F (cstK 2 (0 : L[X])) (.inr a) = ⊤ := by
      show (evalBr _ _).orderTop = ⊤
      rw [evalBr_cstK (by norm_num), eval₂_zero, HahnSeries.orderTop_zero]
    rw [this] at h; exact WithTop.top_ne_coe h
  have ha' := hord a ha
  have hb' := hord b hb
  rw [hcst, ordK3_cstK_inr (by norm_num) F _ hc0, hDa] at ha'
  rw [hcst, ordK3_cstK_inr (by norm_num) F _ hc0, hDb] at hb'
  have := (WithTop.coe_injective ha').symm.trans (WithTop.coe_injective hb')
  norm_num at this


section Prime
variable (p : ℕ) [Fact p.Prime]
set_option quotPrecheck false in
local notation "σ5" => (algebraMap ℚ ℚ_[p])
set_option quotPrecheck false in
local notation "𝕂5" => PadicAlgCl p

lemma tp_f : CPolynomial.toPoly f = ((X ^ 4 + 1 : Polynomial ℤ)).map (Int.castRingHom ℚ) := by
  have : f = ofList [1, 0, 0, 0, 1] := rfl
  rw [this, ofList, Risch.GC.toPoly_list_sum, List.map_map, Risch.GC.list_sum_range]
  simp [Finset.sum_range_succ, Risch.NumField.toPoly_pC, show CPolynomial.toPoly pX = Polynomial.X from
    CPolynomial.X_toPoly]
  ring

lemma hFbar : Risch.G5.K.redPolyσ σ5 (CPolynomial.toPoly f) = (X ^ 4 + 1 : (𝓀[𝕂5])[X]) := by
  rw [tp_f, Risch.G5.K.redPolyσ_map_int]; simp

lemma hRdat : (infDatumK1 C₀.n (CPolynomial.toPoly f)).R = (X ^ 2 - 1 : ℚ[X]) := by
  have hd : (CPolynomial.toPoly f).natDegree = 4 := by rw [tp_f]; simp only [Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]; rw [← C_1, natDegree_X_pow_add_C]
  have hl : (CPolynomial.toPoly f).leadingCoeff = 1 := by
    rw [leadingCoeff, hd, tp_f]; simp [coeff_one]
  simp only [infDatumK1, hd, hl, show C₀.n = 2 from rfl]
  rw [map_one]; rfl

/-- **L3.** The unique point over a listed place at infinity, and its reduction. -/
lemma pts_listed (i : ℕ) (hi : i < 2) (w : Risch.GC.K.InfPlace C₀)
    (hw : Risch.GC.K.PlaceIs C₀.atInf (s.inf.places[i]'(by rw [hlenS]; exact hi)) w.1.asIdeal) :
    ∃ u : 𝕂5, u ^ 2 = 1 ∧ OverPlσ3 (Risch.G5.K.embσ σ5) C₀ f (.inr w) (.inr u) ∧
      ptsRedσ3 σ5 C₀ f (.inr w) = Finsupp.single (.inr (Risch.JacK.rd u)) 1 := by
  classical
  obtain ⟨hfin, hcard⟩ := overPlσ3_card_inf (Risch.G5.K.embσ σ5) hf gw hgw hs i (by rw [hlenS]; exact hi) w hw
  have hμ1 : (s.inf.places[i]'(by rw [hlenS]; exact hi)).μ.natDegree = 1 := by
    have : s.inf.places[i]'(by rw [hlenS]; exact hi) =
        Risch.GC.K.PlaceW.toK ((fibreInfOf3 C₀).places[i]'(by rw [hlen]; exact hi)) := List.getElem_map _
    rw [this]; exact hμ _ (List.getElem_mem _)
  rw [hμ1] at hcard
  obtain ⟨P, hP⟩ := Set.ncard_eq_one.1 hcard
  have hPmem : OverPlσ3 (Risch.G5.K.embσ σ5) C₀ f (.inr w) P := by
    have : P ∈ ({P} : Set (PtK3 𝕂5)) := rfl
    rw [← hP] at this; exact this
  rcases P with ξη | u
  · exact absurd hPmem (by simp [OverPlσ3])
  refine ⟨u, ?_, hPmem, ?_⟩
  · have h := hPmem.1
    rw [hRdat] at h
    simpa [sub_eq_zero] using h
  · unfold ptsRedσ3
    rw [dif_pos hfin]
    have : hfin.toFinset = {Sum.inr u} := by ext Q; simp [hP]
    rw [this, Finset.sum_singleton]
    rfl

/-- **The conclusion of `ordRedK_sound3` fails here.** -/
theorem conclusion_false (hodd : p % 2 = 1) (D : Risch.GC.K.Divisor C₀) (hD : ⇑D = Risch.GC.K.wdivFun C₀ s m) :
    ¬ (1 ≤ 1 ∧ LinEqK3 C₀.n (Risch.G5.K.redPolyσ σ5 (CPolynomial.toPoly f)) (1 • redDivσ3 σ5 C₀ f D) 0) := by
  classical
  rintro ⟨-, hlin⟩
  obtain ⟨w₀, w₁, hne, hw₀, hw₁, hDe⟩ := D_eq D hD
  obtain ⟨u₀, hu₀, ho₀, hp₀⟩ := pts_listed p 0 (by norm_num) w₀ hw₀
  obtain ⟨u₁, hu₁, ho₁, hp₁⟩ := pts_listed p 1 (by norm_num) w₁ hw₁
  have hu : u₀ ≠ u₁ := by
    intro h; subst h
    have := overPl3_atMostOneσ hf gw hgw (Risch.G5.K.embσ σ5) (.inr w₀) (.inr w₁) (.inr u₀) ho₀ ho₁
    exact hne (Sum.inr.inj this)
  have hred : redDivσ3 σ5 C₀ f D =
      Finsupp.single (.inr (Risch.JacK.rd u₁)) 1 - Finsupp.single (.inr (Risch.JacK.rd u₀)) 1 := by
    unfold redDivσ3
    rw [hDe, Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _),
      Finsupp.sum_single_index (h := fun v m => m • ptsRedσ3 σ5 C₀ f v) (by simp),
      Finsupp.sum_single_index (h := fun v m => m • ptsRedσ3 σ5 C₀ f v) (by simp), one_smul, one_smul, hp₀, hp₁]
  rw [one_smul, hred, show C₀.n = 2 from rfl, hFbar p] at hlin
  -- `u₀, u₁ = ±1`, distinct
  have hpm : ∀ u : 𝕂5, u ^ 2 = 1 → u = 1 ∨ u = -1 := fun u h => by
    have : (u - 1) * (u + 1) = 0 := by ring_nf; rw [h]; ring
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  have h2 : (2 : 𝓀[𝕂5]) ≠ 0 := by
    have := Risch.G5.natCast_ne_zero_res (p := p) 2 hodd
    exact_mod_cast this
  have hrd1 : Risch.JacK.rd (1 : 𝕂5) = 1 := Risch.JacK.rd_one
  have hrdm : Risch.JacK.rd (-1 : 𝕂5) = -1 := by rw [Risch.JacK.rd_neg (by rw [norm_one]), hrd1]
  have hsq : ∀ u : 𝕂5, u ^ 2 = 1 → (Risch.JacK.rd u) ^ 2 = 1 := fun u h => by
    rcases hpm u h with rfl | rfl
    · rw [hrd1, one_pow]
    · rw [hrdm]; ring
  have hne' : Risch.JacK.rd u₀ ≠ Risch.JacK.rd u₁ := by
    rcases hpm u₀ hu₀ with rfl | rfl <;> rcases hpm u₁ hu₁ with rfl | rfl
    · exact absurd rfl hu
    · rw [hrd1, hrdm]; intro h; apply h2; linear_combination h
    · rw [hrd1, hrdm]; intro h; apply h2; linear_combination -h
    · exact absurd rfl hu
  exact not_linEq_inf h2 _ _ (hsq u₀ hu₀) (hsq u₁ hu₁) hne' hlin

end Prime

end T60CE

namespace Risch.AlgC.M2
open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain
open Risch.AlgC.M1 (oRedP oRedQ oEv oEv_apply oInv rowsAll rowsUnram rowsRam ordUnknowns denExp
  ordSearch solvableN bVec topW ceilPos superM1)
open Risch.AlgC.M3
/-- The signed text of `ordRedK_sound3` (ADR 0060 Appendix A part 2), as a proposition. -/
def T60CE_OrdRedKSound3Stmt : Prop :=
  ∀ {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)]
    (C₀ : Curve) (hS : kumSqf C₀ = true) (hC : C = C₀.baseChange K)
    (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (gw : Risch.GC.K.GoodWK K) (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true)
    (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K)
    (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0)
    (hint : HintK R s) (hsep : SepRedK R σ s f)
    (fuel N : ℕ) (hN : ordRedK R C s m fuel = some N)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m),
    1 ≤ N ∧ Risch.AlgC.M3.LinEqK3 C.n (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly f))
      (N • Risch.AlgC.M3.redDivσ3 σ C f D) 0
end Risch.AlgC.M2

namespace T60CE
open Polynomial

/-- **ADR 0060 §11l: `ordRedK_sound3` as signed is false** (permanent guard). On `y² = x⁴ + 1` (`g = 2`), with
the support at infinity alone and `D = [∞_{w₁}] − [∞_{w₀}]`, every hypothesis holds at `p = 5`, M2's search
answers `N = 1`, and `1·D̄` is not principal on the reduced genus-1 curve. -/
lemma refute (p : ℕ) [Fact p.Prime] (hodd : p % 2 = 1) (hp : Risch.GC.K.goodRed5K (Rq p) C₀.n f gw = true)
    (hNp : ordRedK (Rq p) C₀ s m 2 = some 1) : ¬ Risch.AlgC.M2.T60CE_OrdRedKSound3Stmt := by
  intro h
  obtain ⟨D, hD⟩ := Risch.GC.K.wdiv_exists_of C₀ (powB C₀.n) (mcPow C₀) (biInf C₀) (mcInf C₀) s m hs hm
  exact conclusion_false p hodd D hD (h (Algebra.IsAlgebraic.of_finite ℚ ℚ) Risch.GC.K.irrQZ C₀ C₀ hS hC f hf gw
    (Rq p) (algebraMap ℚ ℚ_[(Rq p).p]) (hR p) hp (powB C₀.n) (mcPow C₀) (biInf C₀) (mcInf C₀) s hs m hm hdeg
    (hint p) (hsep p) 2 1 hNp D hD)

theorem ordRedK_sound3_false : ¬ Risch.AlgC.M2.T60CE_OrdRedKSound3Stmt := refute 5 (by norm_num) hp5 hN5

/-- The same at `p = 13`. -/
theorem ordRedK_sound3_false_13 : ¬ Risch.AlgC.M2.T60CE_OrdRedKSound3Stmt := refute 13 (by norm_num) hp13 hN13

end T60CE

/-! ## §11m: the single-place sweep's other findings, as guards

`div(y − x²) = 2∞₊ − 2∞₋` on `y² = x⁴ + 1`, since `(y − x²)(y + x²) = 1`. So `±2(∞₊ − ∞₋)` is principal, yet
`prinOf3` (M3-D27; its S1b stand-in, now `prinOf3S1b`: the name the pin read when it was refuted, §11r) and `prinOfK` both answer `none` for it: their unknowns are bounded by `degBnd … dinf`
with `dinf = mD.inf.getD 0 0`, and they have no conditions at infinity. So the completeness halves of
`prinOf_spec3` and `prinOfK_spec3` are false at `g ≥ 2`.

Machine-checked below: both pinned texts (generated from the pin by `stmtprop.py`) and their completeness halves are
refuted at `m = [2, −2]` and at `m = [−2, 2]`. The principal function is `y − x²` or `y + x²`: a unit at every
finite place (integral, with integral inverse), of order `±2` at the two places at infinity (the branch at
`z₀ = u`, `u = ±1`: `branch_at_root`, `branch_overPl`). The producers' answers and the pinned hypotheses are
`native_decide` facts (they read `fibreInfOf3 C₀`). Positive control: the zero divisor is found. -/

section
namespace Risch.AlgC.M1
open CompPoly Risch Risch.GC Risch.G5 Risch.Linear Polynomial IsDedekindDomain Matrix
open Risch.AlgC.M3
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
/-- The signed text of `prinOf_spec3` (ADR 0060 Appendix A part 2, generated from the pin), as a proposition. -/
def T60CE_PrinOfSpec3Stmt : Prop :=
  ∀ (C : Curve) [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true)
    (s : WSupp) (hs : checkSuppP3 C s = true) (mD : Mults) (hm : checkMults s mD = true)
    (hp : precP C s mD = true),
    (∀ pc, Risch.AlgC.M3.prinOf3S1b C s mD = some pc → Risch.AlgC.M3.checkPrinP3 C s mD (Mults.zeroOn s) pc = true) ∧
    ((∃ (E : Divisor C) (a : FF C), ⇑E = wdivFun C s mD ∧ PrincipalRel C E 0 a) →
      (Risch.AlgC.M3.prinOf3S1b C s mD).isSome)
/-- `prinOf_spec3`'s second conjunct (its completeness half), under the pin's binders. -/
def T60CE_PrinOfSpec3Compl : Prop :=
  ∀ (C : Curve) [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true)
    (s : WSupp) (hs : checkSuppP3 C s = true) (mD : Mults) (hm : checkMults s mD = true)
    (hp : precP C s mD = true),
    ((∃ (E : Divisor C) (a : FF C), ⇑E = wdivFun C s mD ∧ PrincipalRel C E 0 a) →
      (Risch.AlgC.M3.prinOf3S1b C s mD).isSome)

end Risch.AlgC.M1
end

section
namespace Risch.AlgC.M2
open CompPoly Risch Risch.GC Risch.Linear Polynomial IsDedekindDomain Matrix
open Risch.AlgC.M3
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
set_option quotPrecheck false in
local notation "ιA" => algebraMap (Polynomial K) (FF C)
set_option quotPrecheck false in
local notation "ιA" => algebraMap (Polynomial K) (FF C)
/-- The signed text of `prinOfK_spec3` (ADR 0060 Appendix A part 2, generated from the pin), as a proposition. -/
def T60CE_PrinOfKSpec3Stmt : Prop :=
  ∀ {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)]
    (C₀ : Curve) (hS : kumSqf C₀ = true) (hC : C = C₀.baseChange K)
    (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K)
    (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hp : precPK C s m = true),
    (∀ pc, prinOfK C s m = some pc → ∃ a : FF C, a ≠ 0 ∧
      ∀ Q, Risch.GC.K.Place.val C Q a = WithZero.exp (-(Risch.GC.K.wdivFun C s m Q))) ∧
    ((∃ (E : Risch.GC.K.Divisor C) (a : FF C), ⇑E = Risch.GC.K.wdivFun C s m ∧
        Risch.GC.K.PrincipalRel C E 0 a) → (prinOfK C s m).isSome)
/-- `prinOfK_spec3`'s second conjunct (its completeness half), under the pin's binders. -/
def T60CE_PrinOfKSpec3Compl : Prop :=
  ∀ {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)]
    (C₀ : Curve) (hS : kumSqf C₀ = true) (hC : C = C₀.baseChange K)
    (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K)
    (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hp : precPK C s m = true),
    ((∃ (E : Risch.GC.K.Divisor C) (a : FF C), ⇑E = Risch.GC.K.wdivFun C s m ∧
        Risch.GC.K.PrincipalRel C E 0 a) → (prinOfK C s m).isSome)

end Risch.AlgC.M2
end


namespace T60CE
open Polynomial IsDedekindDomain

set_option quotPrecheck false in
local notation "σc" => Risch.G5.K.embσ (algebraMap ℚ ℚ_[5])
set_option quotPrecheck false in
local notation "Kc" => PadicAlgCl 5

lemma hf0 : f ≠ 0 := by decide +kernel
lemma hfd : f.natDegree = 4 := by decide +kernel

lemma ord_zero_of {k : Type*} [Field k] (s : LaurentSeries k) (h0 : (0 : WithTop ℤ) ≤ s.orderTop)
    (hc : s.coeff 0 ≠ 0) : s ≠ 0 ∧ s.order = 0 := by
  have hs : s ≠ 0 := by rintro rfl; exact hc (HahnSeries.coeff_zero)
  refine ⟨hs, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_⟩
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hs] at h0
  exact_mod_cast h0

/-- On a branch at infinity of `y² = x⁴ + 1` (`x = s⁻¹·unit`, `z = y/x²` with `z(0) = u`, `u² = 1`),
`y − x²` has order `2` if `u = 1` and `−2` if `u = −1` (`(y − x²)(y + x²) = 1`). -/
lemma series_ord {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (X Y : LaurentSeries k) (u : k)
    (hY : Y ^ 2 = X ^ 4 + 1) (hXo : X.orderTop = ((-1 : ℤ) : WithTop ℤ))
    (hzo : (Y * (X ^ 2)⁻¹).orderTop = 0) (hzv : (Y * (X ^ 2)⁻¹).coeff 0 = u) (hu : u ^ 2 = 1) :
    Y - X ^ 2 ≠ 0 ∧ ((u = 1 ∧ (Y - X ^ 2).order = 2) ∨ (u = -1 ∧ (Y - X ^ 2).order = -2)) := by
  have hX0 : X ≠ 0 := by
    rintro rfl; rw [HahnSeries.orderTop_zero] at hXo; exact WithTop.top_ne_coe hXo
  have hXord : X.order = -1 := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hX0] at hXo; exact_mod_cast hXo
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hX0
  have hX2o : (X ^ 2).order = -2 := by rw [HahnSeries.order_pow, hXord]; norm_num
  set z := Y * (X ^ 2)⁻¹ with hz
  have hYz : Y = z * X ^ 2 := by rw [hz, mul_assoc, inv_mul_cancel₀ hX2, mul_one]
  have hprod : (Y - X ^ 2) * (Y + X ^ 2) = 1 := by linear_combination hY
  have hm0 : Y - X ^ 2 ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hp0 : Y + X ^ 2 ≠ 0 := right_ne_zero_of_mul_eq_one hprod
  have hsum : (Y - X ^ 2).order + (Y + X ^ 2).order = 0 := by
    rw [← HahnSeries.order_mul hm0 hp0, hprod, HahnSeries.order_one]
  have hz0 : (0 : WithTop ℤ) ≤ z.orderTop := by rw [hzo]
  refine ⟨hm0, ?_⟩
  have hu' : (u - 1) * (u + 1) = 0 := by linear_combination hu
  rcases mul_eq_zero.1 hu' with h | h
  · have hu1 : u = 1 := sub_eq_zero.1 h
    refine Or.inl ⟨hu1, ?_⟩
    have h1 : (0 : WithTop ℤ) ≤ (1 : LaurentSeries k).orderTop := by rw [HahnSeries.orderTop_one]
    have hc : (z + 1).coeff 0 ≠ 0 := by
      rw [HahnSeries.coeff_add, hzv, HahnSeries.coeff_one, if_pos rfl, hu1, one_add_one_eq_two]; exact h2
    obtain ⟨hs0, hso⟩ :=
      ord_zero_of (z + 1) (le_trans (le_min hz0 h1) HahnSeries.min_orderTop_le_orderTop_add) hc
    have : (Y + X ^ 2).order = -2 := by
      rw [show Y + X ^ 2 = (z + 1) * X ^ 2 by rw [hYz]; ring, HahnSeries.order_mul hs0 hX2, hso, hX2o,
        zero_add]
    omega
  · have hu1 : u = -1 := eq_neg_of_add_eq_zero_left h
    refine Or.inr ⟨hu1, ?_⟩
    have h1 : (0 : WithTop ℤ) ≤ (-1 : LaurentSeries k).orderTop := by
      rw [HahnSeries.orderTop_neg, HahnSeries.orderTop_one]
    have hc : (z - 1).coeff 0 ≠ 0 := by
      rw [HahnSeries.coeff_sub, hzv, HahnSeries.coeff_one, if_pos rfl, hu1]
      intro h'; apply h2; linear_combination -h'
    have hle := le_trans (le_min hz0 h1) (HahnSeries.min_orderTop_le_orderTop_add (x := z) (y := -1))
    rw [← sub_eq_add_neg] at hle
    obtain ⟨hs0, hso⟩ := ord_zero_of (z - 1) hle hc
    rw [show Y - X ^ 2 = (z - 1) * X ^ 2 by rw [hYz]; ring, HahnSeries.order_mul hs0 hX2, hso, hX2o, zero_add]

/-- `y − x²` and `y + x²` on `C₀`. -/
noncomputable def am : FF C₀ := yF C₀ - xF C₀ ^ 2
noncomputable def ap : FF C₀ := yF C₀ + xF C₀ ^ 2

lemma hY4 (X Y : LaurentSeries Kc)
    (hY : Y ^ C₀.n = (CPolynomial.toPoly f).eval₂ ((HahnSeries.C : Kc →+* LaurentSeries Kc).comp σc) X) :
    Y ^ 2 = X ^ 4 + 1 := by
  rw [show C₀.n = 2 from rfl, tp_f, eval₂_map] at hY; simpa using hY

lemma am_mul_ap : am * ap = 1 := by
  have hu : ((infDatumK1 C₀.n (CPolynomial.toPoly f)).R.map σc).IsRoot 1 := by rw [hRdat]; simp
  obtain ⟨X, Y, hX, hY, -⟩ := branch_at_root hf hf0 σc 1 hu
  apply (branchEmb hf σc X Y hX hY).injective
  rw [map_mul, map_one, am, ap, map_sub, map_add, map_pow, branchEmb_y, branchEmb_x]
  linear_combination hY4 X Y hY

lemma am_ne : am ≠ 0 := left_ne_zero_of_mul_eq_one am_mul_ap
lemma ap_eq : ap = am⁻¹ := eq_inv_of_mul_eq_one_right am_mul_ap

/-- **The valuation of `y − x²` at a place at infinity:** `−2` (order `2`) over `u = 1`, `2` over `u = −1`. -/
lemma val_am_inf (w : Risch.GC.K.InfPlace C₀) (u : Kc) (h : OverPlσ3 σc C₀ f (.inr w) (.inr u)) :
    (u = 1 ∧ WithZero.log (Risch.GC.K.Place.val C₀ (.inr w) am) = -2) ∨
      (u = -1 ∧ WithZero.log (Risch.GC.K.Place.val C₀ (.inr w) am) = 2) := by
  obtain ⟨X, Y, hX, hY, hXo, hzo, hzv, hunif⟩ := branch_at_root hf hf0 σc u h.1
  have e := branch_overPl hf hf0 σc X Y hX hY u hXo hzo hzv hunif w h.2 am am_ne
  have hΦ : branchEmb hf σc X Y hX hY am = Y - X ^ 2 := by
    rw [am, map_sub, map_pow, branchEmb_y, branchEmb_x]
  have hY' := hY4 X Y hY
  have hz : zExpK1 C₀.n f.natDegree = (1, 2) := by rw [hfd]; rfl
  have hq : C₀.n / Nat.gcd C₀.n f.natDegree = 1 := by rw [hfd]; rfl
  rw [hz] at hzo hzv; rw [hq] at hXo
  simp only [pow_one] at hzo hzv
  have hu2 : u ^ 2 = 1 := by have := h.1; rw [hRdat] at this; simpa [sub_eq_zero] using this
  obtain ⟨-, hcase⟩ := series_ord two_ne_zero X Y u hY' (by rw [hXo]; rfl) hzo hzv hu2
  rw [hΦ] at e
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr ⟨h1, by omega⟩

lemma log_val_ap (P : Risch.GC.K.Place C₀) :
    WithZero.log (Risch.GC.K.Place.val C₀ P ap) = -WithZero.log (Risch.GC.K.Place.val C₀ P am) := by
  have hv : Risch.GC.K.Place.val C₀ P am ≠ 0 := by
    cases P with
    | inl v => exact (Valuation.ne_zero_iff _).2 am_ne
    | inr w => exact (Valuation.ne_zero_iff _).2 ((RingEquiv.map_ne_zero_iff _).2 am_ne)
  have hmul : Risch.GC.K.Place.val C₀ P ap * Risch.GC.K.Place.val C₀ P am = 1 := by
    cases P with
    | inl v => show v.valuation _ ap * v.valuation _ am = 1; rw [← map_mul, mul_comm, am_mul_ap, map_one]
    | inr w =>
      show w.1.valuation _ _ * w.1.valuation _ _ = 1
      rw [← map_mul, ← map_mul, mul_comm, am_mul_ap, map_one, map_one]
  have hv' : Risch.GC.K.Place.val C₀ P ap ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have := congrArg WithZero.log hmul
  rw [WithZero.log_mul hv' hv, WithZero.log_one] at this
  omega

lemma isInt (a : FF C₀) (ha : a = am ∨ a = ap) : IsIntegral ℚ[X] a := by
  have hx : IsIntegral ℚ[X] (xF C₀) := by rw [Risch.GC.K.xF_eq_algebraMap]; exact isIntegral_algebraMap
  rcases ha with rfl | rfl
  · exact (Risch.GC.K.isIntegral_yF C₀).sub (hx.pow 2)
  · exact (Risch.GC.K.isIntegral_yF C₀).add (hx.pow 2)

/-- `y ∓ x²` are units at every finite place. -/
lemma val_fin (v : HeightOneSpectrum (Risch.GC.K.OC C₀)) (a : FF C₀) (ha : a = am ∨ a = ap) :
    Risch.GC.K.Place.val C₀ (.inl v) a = 1 := by
  have hle : ∀ b, (hb : b = am ∨ b = ap) → Risch.GC.K.Place.val C₀ (.inl v) b ≤ 1 := fun b hb =>
    HeightOneSpectrum.valuation_le_one (K := FF C₀) v (⟨b, isInt b hb⟩ : Risch.GC.K.OC C₀)
  have hmul : Risch.GC.K.Place.val C₀ (.inl v) am * Risch.GC.K.Place.val C₀ (.inl v) ap = 1 := by
    show v.valuation _ am * v.valuation _ ap = 1; rw [← map_mul, am_mul_ap, map_one]
  have h1 := hle am (Or.inl rfl); have h2 := hle ap (Or.inr rfl)
  have k1 : 1 ≤ Risch.GC.K.Place.val C₀ (.inl v) am := by
    calc (1 : WithZero (Multiplicative ℤ)) = _ := hmul.symm
      _ ≤ _ := mul_le_of_le_one_right' h2
  have k2 : 1 ≤ Risch.GC.K.Place.val C₀ (.inl v) ap := by
    calc (1 : WithZero (Multiplicative ℤ)) = _ := hmul.symm
      _ ≤ _ := mul_le_of_le_one_left' h1
  rcases ha with rfl | rfl
  · exact le_antisymm h1 k1
  · exact le_antisymm h2 k2

/-- **`±2(∞₊ − ∞₋)` is principal** (`= div(y ∓ x²)`): for `m = [k, −k]`, `k = ±2`, the divisor `wdivFun s m`
is `div(y − x²)` or `div(y + x²)`. -/
theorem principal_pm2 (k : ℤ) (hk : k = 2 ∨ k = -2) (hm' : Risch.GC.K.checkMults s ⟨[], [k, -k]⟩ = true)
    (E : Risch.GC.K.Divisor C₀) (hE : ⇑E = Risch.GC.K.wdivFun C₀ s ⟨[], [k, -k]⟩) :
    ∃ a : FF C₀, Risch.GC.K.PrincipalRel C₀ E 0 a := by
  classical
  obtain ⟨w₀, hw₀, -⟩ := listed 0 (by norm_num)
  obtain ⟨w₁, hw₁, -⟩ := listed 1 (by norm_num)
  have hE0 : E (.inr w₀) = k := by
    rw [hE, Risch.GC.K.wdivFun_inr_of C₀ hs hm' 0 (by rw [hlenS]; norm_num) w₀ hw₀]; rfl
  have hE1 : E (.inr w₁) = -k := by
    rw [hE, Risch.GC.K.wdivFun_inr_of C₀ hs hm' 1 (by rw [hlenS]; norm_num) w₁ hw₁]; rfl
  have hEf : ∀ v, E (.inl v) = 0 := by
    intro v; rw [hE]; simp [Risch.GC.K.wdivFun, s, Risch.GC.K.WSupp.toK]
  have hne : w₀ ≠ w₁ := by intro h; rw [h, hE1] at hE0; omega
  obtain ⟨u₀, h₀⟩ := exists_over_inr σc hf w₀
  obtain ⟨u₁, h₁⟩ := exists_over_inr σc hf w₁
  have hu01 : u₀ ≠ u₁ := by
    intro h; subst h; exact hne (over_inr_unique hf hf0 σc u₀ w₀ w₁ h₀ h₁)
  have c₀ := val_am_inf w₀ u₀ h₀
  have c₁ := val_am_inf w₁ u₁ h₁
  have hw : ∀ w, w = w₀ ∨ w = w₁ := by
    intro w
    obtain ⟨u, hu⟩ := exists_over_inr σc hf w
    have c := val_am_inf w u hu
    have : u = u₀ ∨ u = u₁ := by
      rcases c with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases c₀ with ⟨h0, -⟩ | ⟨h0, -⟩ <;>
        rcases c₁ with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        first | exact Or.inl (h.trans h0.symm) | exact Or.inr (h.trans h1.symm) | exact absurd (h0.trans h1.symm) hu01
    rcases this with e | e
    · rw [e] at hu; exact Or.inl (over_inr_unique hf hf0 σc _ w w₀ hu h₀)
    · rw [e] at hu; exact Or.inr (over_inr_unique hf hf0 σc _ w w₁ hu h₁)
  set L₀ := WithZero.log (Risch.GC.K.Place.val C₀ (.inr w₀) am)
  set L₁ := WithZero.log (Risch.GC.K.Place.val C₀ (.inr w₁) am)
  have hL : (L₀ = -2 ∧ L₁ = 2) ∨ (L₀ = 2 ∧ L₁ = -2) := by
    rcases c₀ with ⟨h0, l0⟩ | ⟨h0, l0⟩ <;> rcases c₁ with ⟨h1, l1⟩ | ⟨h1, l1⟩
    · exact absurd (h0.trans h1.symm) hu01
    · exact Or.inl ⟨l0, l1⟩
    · exact Or.inr ⟨l0, l1⟩
    · exact absurd (h0.trans h1.symm) hu01
  -- the function: `y − x²` if its order at `w₀` is `k`, else `y + x²`
  have key : ∀ a : FF C₀, (a = am ∨ a = ap) → a ≠ 0 →
      WithZero.log (Risch.GC.K.Place.val C₀ (.inr w₀) a) = -k →
      WithZero.log (Risch.GC.K.Place.val C₀ (.inr w₁) a) = k → Risch.GC.K.PrincipalRel C₀ E 0 a := by
    intro a ha ha0 l0 l1
    refine ⟨ha0, fun P => ?_⟩
    rcases P with v | w
    · rw [val_fin v a ha, hEf]; simp
    · have hv : Risch.GC.K.Place.val C₀ (.inr w) a ≠ 0 :=
        (Valuation.ne_zero_iff _).2 ((RingEquiv.map_ne_zero_iff _).2 ha0)
      rw [← WithZero.exp_log hv]
      congr 1
      rcases hw w with rfl | rfl
      · rw [l0, hE0]; simp
      · rw [l1, hE1]; simp
  by_cases hc : L₀ = -k
  · refine ⟨am, key am (Or.inl rfl) am_ne hc ?_⟩
    show L₁ = k; omega
  · refine ⟨ap, key ap (Or.inr rfl) (by rw [ap_eq]; exact inv_ne_zero am_ne) ?_ ?_⟩
    · rw [log_val_ap]; show -L₀ = -k; omega
    · rw [log_val_ap]; show -L₁ = k; omega

/-! The two producers' answers and the pinned hypotheses at `m = [±2, ∓2]` (`native_decide`: they read
`fibreInfOf3 C₀`). -/
lemma hmP : Risch.GC.K.checkMults s ⟨[], [2, -2]⟩ = true := by native_decide
lemma hmM : Risch.GC.K.checkMults s ⟨[], [-2, 2]⟩ = true := by native_decide
lemma hpKP : Risch.AlgC.M2.precPK C₀ s ⟨[], [2, -2]⟩ = true := by native_decide
lemma hpKM : Risch.AlgC.M2.precPK C₀ s ⟨[], [-2, 2]⟩ = true := by native_decide
lemma noneKP : Risch.AlgC.M2.prinOfK C₀ s ⟨[], [2, -2]⟩ = none := by native_decide
lemma noneKM : Risch.AlgC.M2.prinOfK C₀ s ⟨[], [-2, 2]⟩ = none := by native_decide
def s0 : WSupp := ⟨[], fibreInfOf3 C₀⟩
lemma hs0 : checkSuppP3 C₀ s0 = true := by native_decide
lemma hm0P : checkMults s0 ⟨[], [2, -2]⟩ = true := by native_decide
lemma hm0M : checkMults s0 ⟨[], [-2, 2]⟩ = true := by native_decide
lemma hp0P : precP C₀ s0 ⟨[], [2, -2]⟩ = true := by native_decide
lemma hp0M : precP C₀ s0 ⟨[], [-2, 2]⟩ = true := by native_decide
lemma none0P : prinOf3S1b C₀ s0 ⟨[], [2, -2]⟩ = none := by native_decide
lemma none0M : prinOf3S1b C₀ s0 ⟨[], [-2, 2]⟩ = none := by native_decide

lemma prin_ex (k : ℤ) (hk : k = 2 ∨ k = -2) (hm' : Risch.GC.K.checkMults s ⟨[], [k, -k]⟩ = true) :
    ∃ (E : Risch.GC.K.Divisor C₀) (a : FF C₀), ⇑E = Risch.GC.K.wdivFun C₀ s ⟨[], [k, -k]⟩ ∧
      Risch.GC.K.PrincipalRel C₀ E 0 a := by
  obtain ⟨E, hE⟩ := Risch.GC.K.wdiv_exists_of C₀ (powB C₀.n) (mcPow C₀) (biInf C₀) (mcInf C₀) s _ hs hm'
  obtain ⟨a, ha⟩ := principal_pm2 k hk hm' E hE
  exact ⟨E, a, hE, ha⟩

/-- **ADR 0060 §11m: `prinOfK_spec3`'s completeness half as signed is false** (permanent guard), at
`m = [2, −2]`. -/
theorem prinOfK_spec3_compl_false : ¬ Risch.AlgC.M2.T60CE_PrinOfKSpec3Compl := by
  intro h
  have := h (Algebra.IsAlgebraic.of_finite ℚ ℚ) Risch.GC.K.irrQZ C₀ C₀ hS hC f hf (powB C₀.n) (mcPow C₀)
    (biInf C₀) (mcInf C₀) s hs ⟨[], [2, -2]⟩ hmP hpKP (prin_ex 2 (Or.inl rfl) hmP)
  rw [noneKP] at this; exact absurd this (by simp)

/-- The same at `m = [−2, 2]`. -/
theorem prinOfK_spec3_compl_false' : ¬ Risch.AlgC.M2.T60CE_PrinOfKSpec3Compl := by
  intro h
  have := h (Algebra.IsAlgebraic.of_finite ℚ ℚ) Risch.GC.K.irrQZ C₀ C₀ hS hC f hf (powB C₀.n) (mcPow C₀)
    (biInf C₀) (mcInf C₀) s hs ⟨[], [-2, 2]⟩ hmM hpKM (prin_ex (-2) (Or.inr rfl) hmM)
  rw [noneKM] at this; exact absurd this (by simp)

/-- Hence the signed text of `prinOfK_spec3` is false. -/
theorem prinOfK_spec3_false : ¬ Risch.AlgC.M2.T60CE_PrinOfKSpec3Stmt := by
  intro h; apply prinOfK_spec3_compl_false
  intro K _ _ _ W _ hK S C _ C₀ hS hC f hf B mc Bi mci s hs m hm hp
  exact (h hK S C C₀ hS hC f hf B mc Bi mci s hs m hm hp).2

/-- The ℚ-level divisor of `±2(∞₊ − ∞₋)` (K0's bridges: `wdivFun_eq`, `PrincipalRel_iff`). -/
lemma prin_ex0 (k : ℤ) (hk : k = 2 ∨ k = -2) (hm' : Risch.GC.K.checkMults s ⟨[], [k, -k]⟩ = true) :
    ∃ (E : Divisor C₀) (a : FF C₀), ⇑E = wdivFun C₀ s0 ⟨[], [k, -k]⟩ ∧ PrincipalRel C₀ E 0 a := by
  obtain ⟨E, a, hE, ha⟩ := prin_ex k hk hm'
  exact ⟨E, a, hE.trans (Risch.K0.Wrap.wdivFun_eq C₀ s0 _), (Risch.K0.Wrap.PrincipalRel_iff C₀ E 0 a).1 ha⟩

/-- **ADR 0060 §11m: `prinOf_spec3`'s completeness half as signed is false** (permanent guard), at
`m = [2, −2]`. -/
theorem prinOf_spec3_compl_false : ¬ Risch.AlgC.M1.T60CE_PrinOfSpec3Compl := by
  intro h
  have := h C₀ hS s0 hs0 ⟨[], [2, -2]⟩ hm0P hp0P (prin_ex0 2 (Or.inl rfl) hmP)
  rw [none0P] at this; exact absurd this (by simp)

/-- The same at `m = [−2, 2]`. -/
theorem prinOf_spec3_compl_false' : ¬ Risch.AlgC.M1.T60CE_PrinOfSpec3Compl := by
  intro h
  have := h C₀ hS s0 hs0 ⟨[], [-2, 2]⟩ hm0M hp0M (prin_ex0 (-2) (Or.inr rfl) hmM)
  rw [none0M] at this; exact absurd this (by simp)

/-- Hence the signed text of `prinOf_spec3` is false. -/
theorem prinOf_spec3_false : ¬ Risch.AlgC.M1.T60CE_PrinOfSpec3Stmt := by
  intro h; apply prinOf_spec3_compl_false
  intro C _ hS s hs mD hm hp
  exact (h C hS s hs mD hm hp).2

end T60CE

namespace T60CE
#guard checkSuppP3 C₀ s0 && precP C₀ s0 ⟨[], [2, -2]⟩ && precP C₀ s0 ⟨[], [-2, 2]⟩
#guard (prinOf3S1b C₀ s0 ⟨[], [2, -2]⟩).isNone && (prinOf3S1b C₀ s0 ⟨[], [-2, 2]⟩).isNone
#guard (prinOfK C₀ s ⟨[], [2, -2]⟩).isNone && (prinOfK C₀ s ⟨[], [-2, 2]⟩).isNone
#guard (prinOf3S1b C₀ s0 ⟨[], [0, 0]⟩).isSome && (prinOfK C₀ s ⟨[], [0, 0]⟩).isSome
-- the non-principal `±(∞₂ − ∞₁)`: `prinOf3` answers `none` (the soundness half is not refuted here)
#guard (prinOf3S1b C₀ s0 ⟨[], [-1, 1]⟩).isNone && (prinOf3S1b C₀ s0 ⟨[], [1, -1]⟩).isNone
end T60CE
