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
`prinOf3` (M3-D27) and `prinOfK` both answer `none` for it: their unknowns are bounded by `degBnd … dinf`
with `dinf = mD.inf.getD 0 0`, and they have no conditions at infinity. So the completeness halves of
`prinOf_spec3` and `prinOfK_spec3` are false at `g ≥ 2`. Positive control: the zero divisor is found. -/

namespace T60CE
def s0 : WSupp := ⟨[], fibreInfOf3 C₀⟩
#guard checkSuppP3 C₀ s0 && precP C₀ s0 ⟨[], [2, -2]⟩ && precP C₀ s0 ⟨[], [-2, 2]⟩
#guard (prinOf3 C₀ s0 ⟨[], [2, -2]⟩).isNone && (prinOf3 C₀ s0 ⟨[], [-2, 2]⟩).isNone
#guard (prinOfK C₀ s ⟨[], [2, -2]⟩).isNone && (prinOfK C₀ s ⟨[], [-2, 2]⟩).isNone
#guard (prinOf3 C₀ s0 ⟨[], [0, 0]⟩).isSome && (prinOfK C₀ s ⟨[], [0, 0]⟩).isSome
-- the non-principal `±(∞₂ − ∞₁)`: `prinOf3` answers `none` (the soundness half is not refuted here)
#guard (prinOf3 C₀ s0 ⟨[], [-1, 1]⟩).isNone && (prinOf3 C₀ s0 ⟨[], [1, -1]⟩).isNone
end T60CE
