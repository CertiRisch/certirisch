import Risch.GCInt5.ResRead

/-!
# ADR 0035 (GI5a): the refusals' data, characterized (GI5-S6, GI5-S7, GI5-S7b)

The run's read residues are the residues: at every listed index `A` and every place `p` through
`A`'s witness, `res_p(g dx) = v_A(θ)` (`GReal.res_gVal_through`, from GI5-S1a/b on `readRes`'s
witnesses and Hermite's identity `g = h′ + r`, GI-S3).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp Risch.Hyp.Laurent

local notation "tp" => CPolynomial.toPoly

/-! ## `readRes`'s entries -/

section Read

lemma mapM_some_getD' {α β : Type*} [Inhabited β] (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r →
      ∀ i (hi : i < l.length), f l[i] = some (r.getD i default)
  | [], r, _, i, hi => absurd hi (by simp)
  | a :: l, r, h, i, hi => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases i with _ | i
    · simpa using hb
    · simp only [List.getElem_cons_succ, List.getD_cons_succ]
      exact mapM_some_getD' f l bs hbs i (by simpa using hi)

variable {C : Curve} {c : GCert} {rw : ResW} {vs : RVals PQ}

lemma readRes_guard (h : readRes C c rw = some vs) :
    supported c.s c.hw.r.d = true ∧ rw.fin.length = c.s.fins.length ∧
      rw.inf.length = c.s.inf.places.length := by
  unfold readRes at h
  dsimp only at h
  split_ifs at h with hg
  simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or, not_not] at hg
  exact ⟨by simpa using hg.1.1, hg.1.2, hg.2⟩

/-- `readRes`'s value at a listed finite place comes from `resFinAt` with some witness. -/
lemma readRes_fin (h : readRes C c rw = some vs) {k i : ℕ} (hk : k < c.s.fins.length)
    (hi : i < c.s.fins[k].places.length) :
    ∃ qf, resFinAt C c.B c.hw.r c.s.fins[k].places[i] qf =
      some ((vs.fin.getD k default).getD i default) := by
  obtain ⟨-, hlf, -⟩ := readRes_guard h
  unfold readRes at h
  dsimp only at h
  split_ifs at h with hg
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨fins, hfins, infs, -, rfl⟩ := h
  have hzk : k < (c.s.fins.zip rw.fin).length := by simp [hlf, hk]
  have h1 := mapM_some_getD' _ _ _ hfins k hzk
  simp only [List.getElem_zip] at h1
  split_ifs at h1 with hl
  simp only [bne_iff_ne, ne_eq, not_not] at hl
  have hzi : i < (c.s.fins[k].places.zip rw.fin[k]).length := by simp [hl, hi]
  have h2 := mapM_some_getD' _ _ _ h1 i hzi
  simp only [List.getElem_zip] at h2
  exact ⟨_, h2⟩

/-- `readRes`'s value at a listed place over `∞` comes from `resInfAt` with some witness. -/
lemma readRes_inf (h : readRes C c rw = some vs) {i : ℕ} (hi : i < c.s.inf.places.length) :
    ∃ qi, resInfAt C c.B c.hw.r c.s.inf.places[i] qi = some (vs.inf.getD i default) := by
  obtain ⟨-, -, hli⟩ := readRes_guard h
  unfold readRes at h
  dsimp only at h
  split_ifs at h with hg
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨fins, -, infs, hinfs, rfl⟩ := h
  have hzi : i < (c.s.inf.places.zip rw.inf).length := by simp [hli, hi]
  have h1 := mapM_some_getD' _ _ _ hinfs i hzi
  simp only [List.getElem_zip] at h1
  exact ⟨_, h1⟩

lemma mem_idx_cases {s : WSupp} {A : Bool × ℕ × ℕ} (hA : A ∈ s.idx) :
    (∃ k i, A = (false, k, i) ∧ ∃ hk : k < s.fins.length, i < s.fins[k].places.length) ∨
      ∃ i, A = (true, 0, i) ∧ i < s.inf.places.length := by
  simp only [WSupp.idx, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hA
  rcases hA with ⟨k, hk, i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · refine Or.inl ⟨k, i, rfl, hk, ?_⟩
    rwa [List.getD_eq_getElem _ _ hk] at hi
  · exact Or.inr ⟨i, rfl, hi⟩

lemma placeAt_fin (s : WSupp) {k i : ℕ} (hk : k < s.fins.length) (hi : i < s.fins[k].places.length) :
    s.placeAt (false, k, i) = s.fins[k].places[i] := by
  simp only [WSupp.placeAt, Bool.false_eq_true, ite_false, List.getD_eq_getElem _ _ hk,
    List.getD_eq_getElem _ _ hi]

lemma placeAt_inf (s : WSupp) {i : ℕ} (hi : i < s.inf.places.length) :
    s.placeAt (true, 0, i) = s.inf.places[i] := by
  simp only [WSupp.placeAt, ite_true, List.getD_eq_getElem _ _ hi]

lemma at_fin {α : Type} [Inhabited α] (v : RVals α) (k i : ℕ) :
    v.at (false, k, i) = (v.fin.getD k default).getD i default := by
  simp [RVals.at]; rfl

lemma at_inf {α : Type} [Inhabited α] (v : RVals α) (i : ℕ) :
    v.at (true, 0, i) = v.inf.getD i default := by
  simp [RVals.at]

end Read

/-! ## The read residues are the residues -/

section Through

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

/-- **The run's read residue at a listed index is the residue of `r dx`** at every place through
that index's witness (GI5-S1a/b on `readRes`'s witnesses). -/
lemma GReal.res_r_through [Fact (Irreducible inp.C.toPolyK)] (c : GCert)
    (hc : checkCurveG inp c = true) (hd : c.hw.r.d ≠ 0) {rw : ResW} {vs : RVals PQ}
    (hv : readRes inp.C c rw = some vs) {A : Bool × ℕ × ℕ} (hA : A ∈ c.s.idx) (θ : Ck)
    (hθ : (tp (c.s.placeAt A).μ).eval₂ (algebraMap ℚ Ck) θ = 0) (p : DPlace Ck L)
    (hp : R.ThroughAt c.s A θ hθ p) :
    p.res (R.eVal c.B c.hw.r) = (tp (vs.at A)).eval₂ (algebraMap ℚ Ck) θ := by
  have hmax := checkMaxAt_basis (checkCurveG_max hc)
  have hs := checkCurveG_supp hc
  obtain ⟨-, -, hfibs, hfinf, hπ, -⟩ := checkSupp_spec inp.C hs
  obtain ⟨hμ, hp⟩ := hp
  rcases mem_idx_cases hA with ⟨k, i, rfl, hk, hi⟩ | ⟨i, rfl, hi⟩
  · simp only [Bool.false_eq_true, ite_false] at hp
    obtain ⟨ε, hε, hpε⟩ := hp
    obtain ⟨qf, hqf⟩ := readRes_fin hv hk hi
    have e := placeAt_fin c.s hk hi
    have pc : PlaceCheck inp.C c.B c.s.fins[k].π c.s.fins[k].places[i] :=
      placeCheck_of ((checkFibre_spec (hfibs _ (List.getElem_mem hk))).1 _ (List.getElem_mem hi))
    rw [← e] at hqf pc
    rw [at_fin]
    exact R.res_fin_read_of hmax hd pc hε hqf θ hθ p hpε
  · simp only [ite_true] at hp
    obtain ⟨ε, hε, hpε⟩ := hp
    obtain ⟨qi, hqi⟩ := readRes_inf hv hi
    have e := placeAt_inf c.s hi
    have pc : PlaceCheck inp.C.atInf c.Bi c.s.inf.π c.s.inf.places[i] :=
      placeCheck_of ((checkFibre_spec hfinf).1 _ (List.getElem_mem hi))
    rw [hπ, ← e] at pc
    rw [← e] at hqi
    rw [at_inf]
    exact R.res_inf_read_of hmax (checkCurveG_n_pos hc) hd pc hε hqi θ hθ p hpε

/-- **A place through every listed witness exists** (ADR 0032's `exists_witnessedPlace`/`Inf`, with
G2's expansion and a root `θ` of `μ`). -/
lemma GReal.exists_through [Fact (Irreducible inp.C.toPolyK)] (c : GCert)
    (hc : checkCurveG inp c = true) {A : Bool × ℕ × ℕ} (hA : A ∈ c.s.idx) :
    ∃ θ hθ, ∃ p : DPlace Ck L, R.ThroughAt c.s A θ hθ p := by
  have hs := checkCurveG_supp hc
  obtain ⟨-, -, hfibs, hfinf, hπ, -⟩ := checkSupp_spec inp.C hs
  have root : ∀ w : PlaceW, Fact (Irreducible (tp w.μ)) →
      ∃ θ : Ck, (tp w.μ).eval₂ (algebraMap ℚ Ck) θ = 0 := fun w hw =>
    IsAlgClosed.exists_eval₂_eq_zero _ _ (fun h0 => hw.out.not_isUnit
      (Polynomial.isUnit_iff_degree_eq_zero.2 h0))
  have hcne : ∀ {D : Curve} {B : OrderBasis} {π : PQ} {w : PlaceW}, PlaceCheck D B π w →
      ev w.μ w.c ≠ 0 := fun {_ _ _ w} pc h0 => by
    have : Fact (Irreducible (tp w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
    have := congrArg (ev w.μ) pc.c_unit
    rw [ev_nred (monic_of_checkIrrQZ pc.μIrr), map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  rcases mem_idx_cases hA with ⟨k, i, rfl, hk, hi⟩ | ⟨i, rfl, hi⟩
  · have hcp := (checkFibre_spec (hfibs _ (List.getElem_mem hk))).1 _ (List.getElem_mem hi)
    rw [← placeAt_fin c.s hk hi] at hcp
    have pc := placeCheck_of hcp
    have hirr : Fact (Irreducible (tp (c.s.placeAt (false, k, i)).μ)) :=
      ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
    obtain ⟨ε, hε⟩ := exists_expansion inp.C c.B _ _ hcp
    obtain ⟨θ, hθ⟩ := root _ hirr
    obtain ⟨p, hp⟩ := R.exists_witnessedPlace ε hε (hcne pc) pc.e_pos θ hθ
    exact ⟨θ, hθ, p, hirr, ε, hε, hp⟩
  · have hcp := (checkFibre_spec hfinf).1 _ (List.getElem_mem hi)
    rw [← placeAt_inf c.s hi] at hcp
    have pc := placeCheck_of hcp
    have hirr : Fact (Irreducible (tp (c.s.placeAt (true, 0, i)).μ)) :=
      ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
    obtain ⟨ε, hε⟩ := exists_expansion inp.C.atInf c.Bi _ _ hcp
    obtain ⟨θ, hθ⟩ := root _ hirr
    obtain ⟨p, hp⟩ := R.exists_witnessedPlaceInf ε hε (hcne pc) pc.e_pos θ hθ
    exact ⟨θ, hθ, p, hirr, ε, hε, hp⟩

/-- A listed witness's `μ` is monic. -/
lemma monic_placeAt [Fact (Irreducible inp.C.toPolyK)] {c : GCert} (hc : checkCurveG inp c = true) {A : Bool × ℕ × ℕ}
    (hA : A ∈ c.s.idx) : (tp (c.s.placeAt A).μ).Monic := by
  have hs := checkCurveG_supp hc
  obtain ⟨-, -, hfibs, hfinf, -, -⟩ := checkSupp_spec inp.C hs
  rcases mem_idx_cases hA with ⟨k, i, rfl, hk, hi⟩ | ⟨i, rfl, hi⟩
  · rw [placeAt_fin c.s hk hi]
    exact monic_of_checkIrrQZ (placeCheck_of
      ((checkFibre_spec (hfibs _ (List.getElem_mem hk))).1 _ (List.getElem_mem hi))).μIrr
  · rw [placeAt_inf c.s hi]
    exact monic_of_checkIrrQZ (placeCheck_of ((checkFibre_spec hfinf).1 _ (List.getElem_mem hi))).μIrr

/-- **An irrational read value is irrational at every root of `μ`** (`μ` is the minimal
polynomial of the root). -/
lemma eval_not_rat {μ v : PQ} (hirr : Irreducible (tp μ)) (hμ : (tp μ).Monic)
    (hrat : isRat μ v = false) (θ : Ck) (hθ : (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0) :
    (tp v).eval₂ (algebraMap ℚ Ck) θ ∉ Set.range (algebraMap ℚ Ck) := by
  rintro ⟨a, ha⟩
  have hmin : tp μ = minpoly ℚ θ :=
    minpoly.eq_of_irreducible_of_monic hirr (by rw [aeval_def]; exact hθ) hμ
  have hdvd : tp μ ∣ tp v - C a := by
    rw [hmin]
    apply minpoly.dvd
    rw [map_sub, aeval_C, aeval_def, ← ha, sub_self]
  have hdeg : (C a).degree < (tp μ).degree :=
    lt_of_le_of_lt degree_C_le (Polynomial.degree_pos_of_irreducible hirr)
  have hmod : tp v % tp μ = C a := by
    rw [Polynomial.mod_def, hμ.leadingCoeff, inv_one, C_1, mul_one,
      modByMonic_eq_of_dvd_sub hμ hdvd, (modByMonic_eq_self_iff hμ).2 hdeg]
  have h0 : (nred μ v).natDegree = 0 := by
    rw [CPolynomial.natDegree_toPoly, nred, toPoly_mod_monic hμ, hmod, natDegree_C]
  simp [isRat, h0] at hrat

end Through

/-! ## GI5-S6 -/

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

lemma checkHerm_rd {C : Curve} {B : OrderBasis} {w : DerivW} {g : BElt} {hw : HermW}
    (h : checkHerm C B w g hw = true) : hw.r.d ≠ 0 := by
  simp only [checkHerm, Bool.and_eq_true, bne_iff_ne, ne_eq] at h; exact h.1.1.2

/-- At a residue refusal, `res_p(g dx)` at a place through a listed witness is the read value. -/
lemma GReal.res_gVal_through (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] (c : GCert)
    (hc : checkCurveG inp c = true) (hs : checkSrcG inp c = true)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) {rw : ResW} {vs : RVals PQ}
    (hv : readRes inp.C c rw = some vs) {A : Bool × ℕ × ℕ} (hA : A ∈ c.s.idx) (θ : Ck)
    (hθ : (tp (c.s.placeAt A).μ).eval₂ (algebraMap ℚ Ck) θ = 0) (p : DPlace Ck L)
    (hp : R.ThroughAt c.s A θ hθ p) :
    p.res R.gVal = (tp (vs.at A)).eval₂ (algebraMap ℚ Ck) θ := by
  rw [R.herm_sound c hc hs hh, p.res_add, p.res_deriv, zero_add]
  exact R.res_r_through c hc (checkHerm_rd hh) hv hA θ hθ p hp

/-! ## Off the listed fibres (GI5-S7 (ii′)) -/

lemma supported_spec {s : WSupp} {d : PQ} (h : supported s d = true) :
    d ≠ 0 ∧ tp d ∣ tp (piPow (s.fins.map (·.π)) (s.fins.map fun _ => 1)) := by
  simp only [supported, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  have h2 := congrArg CPolynomial.toPoly h.2
  rw [show (piPow (s.fins.map (·.π)) (s.fins.map fun _ => 1) % d) =
      CPolynomial.mod (piPow (s.fins.map (·.π)) (s.fins.map fun _ => 1)) d from rfl,
    CPolynomial.mod_toPoly_eq_smul_mod, CPolynomial.toPoly_zero] at h2
  have hd : tp d ≠ 0 := fun h0 => h.1 (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  have hlc : d.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly]; exact leadingCoeff_ne_zero.2 hd
  rw [smul_eq_zero, inv_eq_zero] at h2
  exact EuclideanDomain.mod_eq_zero.1 (h2.resolve_left hlc)

lemma GReal.vx_eq_aeval (R : GReal inp Ck L) (a : PQ) : R.vx a = aeval R.x (tp a) :=
  (aeval_def _ _).symm

/-- The listed `π(x)`'s product has order `0` where each `π(x)` does. -/
lemma GReal.order_piPow_one (R : GReal inp Ck L) (p : DPlace Ck L) :
    ∀ l : List FibreW, (∀ fw ∈ l, fw.π ≠ 0) → (∀ fw ∈ l, (p.φ (R.vx fw.π)).order = 0) →
      p.φ (R.vx (piPow (l.map (·.π)) (l.map fun _ => 1))) ≠ 0 ∧
        (p.φ (R.vx (piPow (l.map (·.π)) (l.map fun _ => 1)))).order = 0
  | [], _, _ => by
    simp only [List.map_nil, piPow, List.zip_nil_left, List.prod_nil]
    rw [show R.vx 1 = 1 by simp [GReal.vx, CPolynomial.toPoly_one], map_one]
    exact ⟨one_ne_zero, HahnSeries.order_one⟩
  | a :: l, h0, ho => by
    obtain ⟨ih0, iho⟩ := R.order_piPow_one p l (fun fw h => h0 fw (List.mem_cons_of_mem _ h))
      (fun fw h => ho fw (List.mem_cons_of_mem _ h))
    have e : piPow ((a :: l).map (·.π)) ((a :: l).map fun _ => 1) =
        a.π * piPow (l.map (·.π)) (l.map fun _ => 1) := by
      simp [piPow]
    have ha0 : p.φ (R.vx a.π) ≠ 0 := (_root_.map_ne_zero _).2 (R.vx_ne (h0 a List.mem_cons_self))
    rw [e, R.vx_mul, map_mul]
    exact ⟨mul_ne_zero ha0 ih0, by rw [HahnSeries.order_mul ha0 ih0, ho a List.mem_cons_self, iho,
      add_zero]⟩

/-- **(ii′): no residue off the listed fibres.** At a place where `x` has no pole and every listed
`π(x)` has order `0`, `res_p(g dx) = 0` (`readRes`'s `supported`, and `checkMaxAt`). -/
lemma GReal.res_gVal_off (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] (c : GCert)
    (hc : checkCurveG inp c = true) (hs : checkSrcG inp c = true)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) (hsup : supported c.s c.hw.r.d = true)
    (p : DPlace Ck L) (hx : NN (p.φ R.x)) (hπ : ∀ fw ∈ c.s.fins, (p.φ (R.vx fw.π)).order = 0) :
    p.res R.gVal = 0 := by
  rw [R.herm_sound c hc hs hh, p.res_add, p.res_deriv, zero_add]
  have hmax := checkMaxAt_basis (checkCurveG_max hc)
  obtain ⟨-, -, hfibs, -⟩ := checkSupp_spec inp.C (checkCurveG_supp hc)
  have hπ0 : ∀ fw ∈ c.s.fins, fw.π ≠ 0 := by
    intro fw hfw h0
    have hfib := hfibs fw hfw
    have hsum := (checkFibre_spec hfib).2.1
    have hn := checkCurveG_n_pos hc
    obtain ⟨w, hw⟩ : ∃ w, w ∈ fw.places := by
      by_contra hne
      push Not at hne
      rw [List.eq_nil_iff_forall_not_mem.2 hne] at hsum
      simp at hsum; omega
    have pc := placeCheck_of ((checkFibre_spec hfib).1 w hw)
    have hirr := irreducible_of_checkIrrQZ _ _ _ pc.πIrr
    rw [h0, CPolynomial.toPoly_zero] at hirr
    exact not_irreducible_zero hirr
  obtain ⟨hd, e', he'⟩ := supported_spec hsup
  obtain ⟨hP0, hPo⟩ := R.order_piPow_one p c.s.fins hπ0 hπ
  rw [R.vx_eq_aeval, he', map_mul, map_mul, DPlace.φ_aeval_x, DPlace.φ_aeval_x] at hP0 hPo
  have hA0 := left_ne_zero_of_mul hP0
  have hB0 := right_ne_zero_of_mul hP0
  rw [HahnSeries.order_mul hA0 hB0] at hPo
  have hAn := (NN_aeval hx (tp c.hw.r.d)).resolve_left hA0
  have hBn := (NN_aeval hx e').resolve_left hB0
  have hAo : (aeval (p.φ R.x) (tp c.hw.r.d)).order = 0 := by omega
  -- `p.φ(r)` is `NN`
  have hvd : p.φ (R.vx c.hw.r.d) = aeval (p.φ R.x) (tp c.hw.r.d) := by
    rw [R.vx_eq_aeval, DPlace.φ_aeval_x]
  have hinv : NN (p.φ (R.vx c.hw.r.d))⁻¹ := by
    refine Or.inr (le_of_eq ?_)
    have h1 : p.φ (R.vx c.hw.r.d) * (p.φ (R.vx c.hw.r.d))⁻¹ = 1 := mul_inv_cancel₀ (by rwa [hvd])
    have hAo' : (p.φ (R.vx c.hw.r.d)).order = 0 := by rw [hvd]; exact hAo
    have h2 := congrArg HahnSeries.order h1
    rw [HahnSeries.order_mul (by rwa [hvd]) (inv_ne_zero (by rwa [hvd])), hAo', zero_add,
      HahnSeries.order_one] at h2
    exact h2.symm
  have hr : p.φ (R.eVal c.B c.hw.r) =
      p.φ (R.toFF (vecL c.B inp.C c.hw.r.c)) * (p.φ (R.vx c.hw.r.d))⁻¹ := by
    rw [← R.toFF_val, val_eq_vecL, map_mul, map_inv₀, R.toFF_ιA, map_mul, map_inv₀]
  have hw : NN p.w := by
    rw [DPlace.w_eq R p]
    by_cases h0 : ld (p.φ R.x) = 0
    · exact Or.inl h0
    · exact Or.inr (order_ld_nonneg hx h0)
  rw [DPlace.res, hr]
  exact res_eq_zero_of_NN (NN_mul (NN_mul (DPlace.NN_toFF R p hx (isIntegral_vecL hmax _)) hinv) hw)

/-! ## The cited divisor (GI5-S7 (i)) -/

/-- A rational read value's value at a root of `μ` is its constant coefficient. -/
lemma rat_val {μ v : PQ} (hμ : (tp μ).Monic) (hr : isRat μ v = true) (θ : Ck)
    (hθ : (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0) :
    (tp v).eval₂ (algebraMap ℚ Ck) θ = algebraMap ℚ Ck ((nred μ v).coeff 0) := by
  have h1 : (tp v).eval₂ (algebraMap ℚ Ck) θ = (tp (nred μ v)).eval₂ (algebraMap ℚ Ck) θ := by
    rw [nred, toPoly_mod_monic hμ]
    conv_lhs => rw [← EuclideanDomain.div_add_mod (tp v) (tp μ)]
    rw [eval₂_add, eval₂_mul, hθ, zero_mul, zero_add]
  have h0 : (tp (nred μ v)).natDegree = 0 := by
    rw [← CPolynomial.natDegree_toPoly]; simpa [isRat] using hr
  rw [h1, Polynomial.eq_C_of_natDegree_eq_zero h0, eval₂_C, CPolynomial.coeff_toPoly]

lemma foldl_lcm_spec : ∀ (l : List ℚ) (a : ℕ), 0 < a →
    0 < l.foldl (fun a q => Nat.lcm a q.den) a ∧ a ∣ l.foldl (fun a q => Nat.lcm a q.den) a ∧
      ∀ q ∈ l, q.den ∣ l.foldl (fun a q => Nat.lcm a q.den) a
  | [], a, ha => by simp [ha]
  | q :: l, a, ha => by
    obtain ⟨h1, h2, h3⟩ := foldl_lcm_spec l (Nat.lcm a q.den) (Nat.lcm_pos ha q.den_pos)
    simp only [List.foldl_cons]
    refine ⟨h1, (Nat.dvd_lcm_left a q.den).trans h2, fun q' hq' => ?_⟩
    rcases List.mem_cons.1 hq' with rfl | hq'
    · exact (Nat.dvd_lcm_right a q'.den).trans h2
    · exact h3 q' hq'

lemma denLcm_pos (ρ : RVals ℚ) : 0 < denLcm ρ := (foldl_lcm_spec _ 1 one_pos).1

lemma den_dvd_denLcm {ρ : RVals ℚ} {q : ℚ} (hq : q ∈ ρ.fin.flatten ++ ρ.inf) : q.den ∣ denLcm ρ :=
  (foldl_lcm_spec _ 1 one_pos).2.2 q hq

lemma getD_map_map {α β : Type*} (f : α → β) (l : List (List α)) (k : ℕ) :
    (l.map (·.map f)).getD k [] = (l.getD k []).map f := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases l[k]? <;> rfl

lemma scaleD_at (N : ℕ) (ρ : RVals ℚ) (A : Bool × ℕ × ℕ) :
    (scaleD N ρ).at A = (ρ.at A * N).num := by
  rcases A with ⟨b, k, i⟩
  have hd : ((default : ℚ) * N).num = 0 := by simp [show (default : ℚ) = 0 from rfl]
  cases b
  · show ((scaleD N ρ).fin.getD k []).getD i 0 = (((ρ.fin.getD k []).getD i default) * N).num
    simp only [scaleD]
    rw [getD_map_map]
    generalize ρ.fin.getD k [] = l
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases l[i]? <;> simp [hd]
  · show (scaleD N ρ).inf.getD i 0 = ((ρ.inf.getD i default) * N).num
    simp only [scaleD]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases ρ.inf[i]? <;> simp [hd]

/-- **The rational residues at a listed index**, read through `ratRes`, and their membership in the
list `denLcm` reads. -/
lemma ratRes_at {s : WSupp} {vs : RVals PQ} (hlf : vs.fin.length = s.fins.length)
    (hlk : ∀ k (hk : k < s.fins.length), (vs.fin.getD k default).length = s.fins[k].places.length)
    (hli : vs.inf.length = s.inf.places.length) {A : Bool × ℕ × ℕ} (hA : A ∈ s.idx) :
    (ratRes s vs).at A = (nred (s.placeAt A).μ (vs.at A)).coeff 0 ∧
      (ratRes s vs).at A ∈ (ratRes s vs).fin.flatten ++ (ratRes s vs).inf := by
  rcases mem_idx_cases hA with ⟨k, i, rfl, hk, hi⟩ | ⟨i, rfl, hi⟩
  · have hk' : k < vs.fin.length := hlf ▸ hk
    have hik : i < (vs.fin.getD k default).length := (hlk k hk) ▸ hi
    rw [List.getD_eq_getElem _ _ hk'] at hik
    have hz : k < (s.fins.zip vs.fin).length := by simp [hlf, hk]
    have hz2 : i < (s.fins[k].places.zip vs.fin[k]).length := by simp [hi, hik]
    have e1 : (ratRes s vs).fin.getD k default =
        (s.fins[k].places.zip vs.fin[k]).map fun wv => (nred wv.1.μ wv.2).coeff 0 := by
      simp only [ratRes]
      rw [List.getD_eq_getElem _ _ (by simpa using hz), List.getElem_map, List.getElem_zip]
    have e2 : (ratRes s vs).at (false, k, i) = (nred s.fins[k].places[i].μ vs.fin[k][i]).coeff 0 := by
      rw [at_fin, e1, List.getD_eq_getElem _ _ (by simpa using hz2), List.getElem_map,
        List.getElem_zip]
    refine ⟨?_, ?_⟩
    · rw [e2, placeAt_fin s hk hi, at_fin, List.getD_eq_getElem _ _ hk',
        List.getD_eq_getElem _ _ hik]
    · rw [at_fin]
      refine List.mem_append_left _ (List.mem_flatten.2 ⟨(ratRes s vs).fin.getD k default, ?_, ?_⟩)
      · rw [List.getD_eq_getElem _ _ (by simp only [ratRes, List.length_map]; simpa using hz)]
        exact List.getElem_mem _
      · rw [e1, List.getD_eq_getElem _ _ (by simpa using hz2)]
        exact List.getElem_mem _
  · have hi' : i < vs.inf.length := hli ▸ hi
    have hz : i < (s.inf.places.zip vs.inf).length := by simp [hli, hi]
    have e2 : (ratRes s vs).at (true, 0, i) = (nred s.inf.places[i].μ vs.inf[i]).coeff 0 := by
      rw [at_inf]
      simp only [ratRes]
      rw [List.getD_eq_getElem _ _ (by simpa using hz), List.getElem_map, List.getElem_zip]
    refine ⟨?_, ?_⟩
    · rw [e2, placeAt_inf s hi, at_inf, List.getD_eq_getElem _ _ hi']
    · rw [at_inf]
      refine List.mem_append_right _ ?_
      rw [List.getD_eq_getElem _ _ (by simp only [ratRes, List.length_map]; simpa using hz)]
      exact List.getElem_mem _

lemma mapM_length' {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → r.length = l.length
  | [], r, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, bs, hbs, rfl⟩ := h
    simp [mapM_length' f l bs hbs]

/-- `readRes`'s shape. -/
lemma readRes_lengths {C : Curve} {c : GCert} {rw : ResW} {vs : RVals PQ}
    (h : readRes C c rw = some vs) :
    vs.fin.length = c.s.fins.length ∧
      (∀ k (hk : k < c.s.fins.length), (vs.fin.getD k default).length = c.s.fins[k].places.length) ∧
      vs.inf.length = c.s.inf.places.length := by
  obtain ⟨-, hlf, hli⟩ := readRes_guard h
  unfold readRes at h
  dsimp only at h
  split_ifs at h with hg
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨fins, hfins, infs, hinfs, rfl⟩ := h
  refine ⟨?_, fun k hk => ?_, ?_⟩
  · rw [mapM_length' _ _ _ hfins]; simp [hlf]
  · have hzk : k < (c.s.fins.zip rw.fin).length := by simp [hlf, hk]
    have h1 := mapM_some_getD' _ _ _ hfins k hzk
    simp only [List.getElem_zip] at h1
    split_ifs at h1 with hl
    simp only [bne_iff_ne, ne_eq, not_not] at hl
    rw [mapM_length' _ _ _ h1]; simp [hl]
  · rw [mapM_length' _ _ _ hinfs]; simp [hli]

/-- **GI5-S6. An irrational residue, characterized** (v2, for GI5b: the value at every place
through `A`'s witness). The run read the value `v` at `A` (recomputable from `f` and the
witnesses), `v` is irrational mod `μ`, and at **every** place of the realization through `A`'s
witness (under the embedding `θ`), the residue of `g dx` is `v(θ)`; so some residue is not in
`ℚ`. -/
theorem rischGC5_irrational (prod : GInput → GCert5) (inp : GInput)
    [Fact (Irreducible inp.C.toPolyK)] (A : Bool × ℕ × ℕ)
    (h : rischGC5 prod inp = .refused (.residuesIrrational A)) (R : GReal inp Ck L) :
    let s := (prod inp).base.s
    ∃ vs v, readRes inp.C (prod inp).base (prod inp).rw = some vs ∧ v = vs.at A ∧
      A ∈ s.idx ∧ isRat (s.placeAt A).μ v = false ∧
      (∀ (θ : Ck) (hθ : (CPolynomial.toPoly (s.placeAt A).μ).eval₂ (algebraMap ℚ Ck) θ = 0)
        (p : DPlace Ck L), R.ThroughAt s A θ hθ p →
          p.res R.gVal = (CPolynomial.toPoly v).eval₂ (algebraMap ℚ Ck) θ) ∧
      ∃ p : DPlace Ck L, p.res R.gVal ∉ Set.range (algebraMap ℚ Ck) := by
  intro s
  have hiff := rischGC5_iff prod inp
  simp only at hiff
  obtain ⟨hres, vs, hv, hA⟩ := (hiff.2.2.1 A).1 h
  obtain ⟨hc, hs, hh⟩ := rischGC_resid hres
  have hAidx : A ∈ s.idx := List.mem_of_find?_eq_some hA
  have hirr : isRat (s.placeAt A).μ (vs.at A) = false := by
    have := List.find?_some hA
    simpa using this
  have hval := fun θ hθ p hp => R.res_gVal_through _ hc hs hh hv hAidx θ hθ p hp
  refine ⟨vs, vs.at A, hv, rfl, hAidx, hirr, hval, ?_⟩
  obtain ⟨θ, hθ, p, hp⟩ := R.exists_through _ hc hAidx
  refine ⟨p, ?_⟩
  rw [hval θ hθ p hp]
  exact eval_not_rat hp.1.out (monic_placeAt hc hAidx) hirr θ hθ

/-- At a residue refusal with rational residues, `res_p(g dx) = ρ_A` at every place through a
listed witness (`ρ = ratRes`). -/
lemma GReal.res_gVal_rat (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] (c : GCert)
    (hc : checkCurveG inp c = true) (hs : checkSrcG inp c = true)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) {rw : ResW} {v : RVals PQ}
    (hv : readRes inp.C c rw = some v) (hfi : firstIrr c.s v = none) {A : Bool × ℕ × ℕ}
    (hA : A ∈ c.s.idx) (p : DPlace Ck L) (hp : R.Through c.s A p) :
    p.res R.gVal = algebraMap ℚ Ck ((ratRes c.s v).at A) ∧
      (ratRes c.s v).at A ∈ (ratRes c.s v).fin.flatten ++ (ratRes c.s v).inf := by
  obtain ⟨hlf, hlk, hli⟩ := readRes_lengths hv
  have hrat : isRat (c.s.placeAt A).μ (v.at A) = true := by
    have := List.find?_eq_none.1 hfi A hA
    simpa using this
  obtain ⟨θ, hθ, hp⟩ := hp
  obtain ⟨e1, e2⟩ := ratRes_at hlf hlk hli hA
  refine ⟨?_, e2⟩
  rw [R.res_gVal_through c hc hs hh hv hA θ hθ p hp, rat_val (monic_placeAt hc hA) hrat θ hθ, e1]

/-- `(q·N).num = q·N` in `Ck` when `q.den ∣ N`. -/
lemma num_mul_cast {q : ℚ} {N : ℕ} (hdvd : q.den ∣ N) :
    (((q * N).num : ℤ) : Ck) = (N : Ck) * algebraMap ℚ Ck q := by
  obtain ⟨m, hm⟩ := hdvd
  have hq : (q * N : ℚ) = ((q.num * m : ℤ) : ℚ) := by
    rw [hm]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hden1 : (q * N : ℚ).den = 1 := by rw [hq]; rfl
  calc (((q * N).num : ℤ) : Ck) = ((((q * N).num : ℤ) : ℚ) : Ck) := (Rat.cast_intCast _).symm
    _ = ((q * N : ℚ) : Ck) := by rw [Rat.coe_int_num_of_den_eq_one hden1]
    _ = (N : Ck) * algebraMap ℚ Ck q := by rw [Rat.cast_mul, Rat.cast_natCast, mul_comm, eq_ratCast]

/-! ## The log terms' orders (GI5-S7b) -/

lemma GReal.uVal_eq (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] (B : OrderBasis)
    (s : WSupp) (pc : PCert) : R.uVal B s pc = R.toFF (aElem inp.C B s pc) := by
  rw [GReal.uVal, ← R.toFF_val, val_eq_vecL, aElem, div_eq_mul_inv]

lemma zeroOn_fin (s : WSupp) (k i : ℕ) : ((Mults.zeroOn s).fin.getD k []).getD i 0 = 0 := by
  simp only [Mults.zeroOn, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s.fins[k]? <;> simp

lemma zeroOn_inf (s : WSupp) (i : ℕ) : (Mults.zeroOn s).inf.getD i 0 = 0 := by
  simp only [Mults.zeroOn, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s.inf.places[i]? <;> simp

/-- **A certified log term's order at a place through a listed witness** is its claimed
multiplicity (`checkPrin`'s exact orders, at any expansion through the witness). -/
lemma GReal.order_u_through (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] (c : GCert)
    (hc : checkCurveG inp c = true) {m : Mults} {pc : PCert}
    (hP : checkPrin inp.C c.B c.mc c.Bi c.mci c.s m (Mults.zeroOn c.s) pc = true)
    {A : Bool × ℕ × ℕ} (hA : A ∈ c.s.idx) (θ : Ck)
    (hθ : (tp (c.s.placeAt A).μ).eval₂ (algebraMap ℚ Ck) θ = 0) (p : DPlace Ck L)
    (hp : R.ThroughAt c.s A θ hθ p) :
    (p.φ (R.uVal c.B c.s pc)).order = m.at A := by
  have hmax := checkMaxAt_basis (checkCurveG_max hc)
  have hP' := hP
  simp only [checkPrin, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hP'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hmD⟩, hmE⟩, -⟩, -⟩, -⟩, -⟩, hleq⟩, hfinO⟩, hinfO⟩ := hP'
  obtain ⟨-, -, hfibs, hfinf, hπ, -⟩ := checkSupp_spec inp.C hs
  obtain ⟨hl1D, hl2D, hl3D⟩ := checkMults_spec hmD
  obtain ⟨hl1E, hl2E, hl3E⟩ := checkMults_spec hmE
  set δ := piPow (c.s.fins.map (·.π)) pc.aexp with hδdef
  have hδ : tp δ ≠ 0 := toPoly_piPow_ne_zero hmax c.s.fins hfibs pc.aexp
  have hδ' : tp (piPow (c.s.fins.map (·.π)) pc.aexp') ≠ 0 :=
    toPoly_piPow_ne_zero hmax c.s.fins hfibs pc.aexp'
  have hδA : algebraMap (Polynomial ℚ) (FF inp.C) (tp δ) ≠ 0 :=
    fun h0 => hδ (algebraMap_injective inp.C (h0.trans (map_zero _).symm))
  have hδA' : algebraMap (Polynomial ℚ) (FF inp.C) (tp (piPow (c.s.fins.map (·.π)) pc.aexp')) ≠ 0 :=
    fun h0 => hδ' (algebraMap_injective inp.C (h0.trans (map_zero _).symm))
  have hunit : aElem inp.C c.B c.s pc * (vecL c.B inp.C pc.u' /
      algebraMap (Polynomial ℚ) (FF inp.C) (tp (piPow (c.s.fins.map (·.π)) pc.aexp'))) = 1 := by
    rw [aElem, div_mul_div_comm, vecL_mul_of_leqN hmax hleq, div_self (mul_ne_zero hδA hδA')]
  have ha0 : aElem inp.C c.B c.s pc ≠ 0 := left_ne_zero_of_mul_eq_one hunit
  rw [R.uVal_eq]
  obtain ⟨hμ, hp⟩ := hp
  rcases mem_idx_cases hA with ⟨k, i, rfl, hk, hi⟩ | ⟨i, rfl, hi⟩
  · simp only [Bool.false_eq_true, ite_false] at hp
    obtain ⟨ε, hε, hpε⟩ := hp
    have hO := hfinO _ (mem_zip3 c.s.fins m.fin (Mults.zeroOn c.s).fin k hk hl1D hl1E [] [])
      _ (mem_zip3 c.s.fins[k].places _ _ i hi (hl2D k hk) (hl2E k hk) 0 0)
    rw [zeroOn_fin, sub_zero, ← placeAt_fin c.s hk hi] at hO
    have pc' := placeCheck_of ((checkFibre_spec (hfibs _ (List.getElem_mem hk))).1 _ (List.getElem_mem hi))
    rw [← placeAt_fin c.s hk hi] at pc'
    have hord := ord_of_ordFin hmax (monic_of_checkIrrQZ pc'.μIrr) hε hδ hO
    have hφ : p.φ (R.toFF (aElem inp.C c.B c.s pc)) =
        lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ) (ε (aElem inp.C c.B c.s pc)) :=
      RingHom.congr_fun hpε _
    have hε0 : ε (aElem inp.C c.B c.s pc) ≠ 0 := (_root_.map_ne_zero _).2 ha0
    rw [hφ, (order_lmap _ hε0).2]
    simp only [Mults.at, Bool.false_eq_true, ite_false]
    have e : ε (aElem inp.C c.B c.s pc) =
        ε (vecL c.B inp.C pc.u / algebraMap (Polynomial ℚ) (FF inp.C) (tp δ)) := rfl
    rw [← e, HahnSeries.orderTop_of_ne_zero hε0] at hord
    have h2 := WithTop.coe_injective hord
    simpa [HahnSeries.order, hε0] using h2
  · simp only [ite_true] at hp
    obtain ⟨ε, hε, hpε⟩ := hp
    have pcw : PlaceCheck inp.C.atInf c.Bi pX (c.s.placeAt (true, 0, i)) := by
      have := placeCheck_of ((checkFibre_spec hfinf).1 _ (List.getElem_mem hi))
      rw [hπ, ← placeAt_inf c.s hi] at this
      exact this
    have hO := hinfO _ (mem_zip3 c.s.inf.places m.inf (Mults.zeroOn c.s).inf i hi hl3D hl3E 0 0)
    rw [zeroOn_inf, sub_zero, ← placeAt_inf c.s hi] at hO
    unfold ordInf at hO
    generalize hic : infCoords inp.C c.B (pc.u.map fun c => [c]) δ [0] = SA at hO
    obtain ⟨S, As⟩ := SA
    simp only at hO
    split_ifs at hO with hk
    rw [Option.some_inj] at hO
    set Q := δ * denExcept c.B inp.C.n inp.C.n
    have hQ : tp Q ≠ 0 := by
      rw [CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (toPoly_denAll_ne_zero hmax)
    have hid := phiInf_basis inp.C hmax (pc.u.map fun c => [c]) δ hδ [0] 0 (checkCurveG_n_pos hc)
    rw [hic] at hid
    simp only [List.getD_cons_zero, zpow_zero, one_mul, vecL_colN_single] at hid
    have hord := ord_inf_exact (monic_of_checkIrrQZ pcw.μIrr) hε pcw (aElem inp.C c.B c.s pc) S
      (As.getD 0 []) _ (coeff_zero_recip Q hQ) hid hk
    rw [hO] at hord
    have hφ : p.φ (R.toFF (aElem inp.C c.B c.s pc)) =
        lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ) (ε (phiInf inp.C (aElem inp.C c.B c.s pc))) :=
      RingHom.congr_fun hpε _
    have hε0 : ε (phiInf inp.C (aElem inp.C c.B c.s pc)) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (phiInf inp.C).injective).2 ha0)
    rw [hφ, (order_lmap _ hε0).2]
    simp only [Mults.at, ite_true]
    rw [HahnSeries.orderTop_of_ne_zero hε0] at hord
    have h2 := WithTop.coe_injective hord
    simpa [HahnSeries.order, hε0] using h2

/-- **GI5-S7. The cited divisor of `logPartUnproved`, characterized semantically** (v3, re-review
H-1 option (a): no clause asks a `DPlace` to be literally a witness's expansion unless it says so).
In every realization, with `N > 0` (the run's `denLcm`):
(i) at every listed place `A` and every place `p` through `A`'s witness, `D(A) = N·res_p(g dx)`;
(ii′) at every place over no listed finite fibre and not over `∞` (`p.φ(x)` has no pole, and
`p.φ(π(x))` has order `0` for every listed `π`), `res_p(g dx) = 0` (`readRes`'s `supported`, and
`checkMaxAt`);
(ii″e) `R.ListedEmb s` (v4, brief check M-1): over every root of every listed finite fibre and over
`∞`, `n` injective embeddings over `τ`, each `lsub ∘ q.φ` with `q` through a listed witness
(GI5-S7c `GReal.listedEmb`; the run has passed ADR 0032's `checkCurveG` on this support);
(iii) at every place through a listed witness, `res_p(g dx)` is rational.
So `D` is `N` times `g`'s residue divisor on the listed places, a function of `g` (rule 9c), and no
residue lies over an unlisted fibre. Residues at places over a listed fibre that are not literally
through a witness (a reparametrized `DPlace`) are not stated: that is F-1. -/
theorem rischGC5_unproved (prod : GInput → GCert5) (inp : GInput)
    [Fact (Irreducible inp.C.toPolyK)] (D : Mults)
    (h : rischGC5 prod inp = .refused (.logPartUnproved D)) (R : GReal inp Ck L) :
    let s := (prod inp).base.s
    ∃ N : ℕ, 0 < N ∧
      (∀ A ∈ s.idx, ∀ p : DPlace Ck L, R.Through s A p →
        ((D.at A : ℤ) : Ck) = (N : Ck) * p.res R.gVal) ∧
      (∀ p : DPlace Ck L, NN (p.φ R.x) → (∀ fw ∈ s.fins, (p.φ (R.vx fw.π)).order = 0) →
        p.res R.gVal = 0) ∧
      R.ListedEmb s ∧
      (∀ A ∈ s.idx, ∀ p : DPlace Ck L, R.Through s A p →
        p.res R.gVal ∈ Set.range (algebraMap ℚ Ck)) := by
  intro s
  have hiff := rischGC5_iff prod inp
  simp only at hiff
  obtain ⟨hres, v, ⟨hv, hfi⟩, hD, -⟩ := (hiff.2.2.2.1 D).1 h
  obtain ⟨hc, hs, hh⟩ := rischGC_resid hres
  refine ⟨denLcm (ratRes s v), denLcm_pos _, fun A hA p hp => ?_, fun p hx hπ => ?_,
    R.listedEmb _ hc, fun A hA p hp => ?_⟩
  · obtain ⟨e1, e2⟩ := R.res_gVal_rat _ hc hs hh hv hfi hA p hp
    rw [e1, hD, scaleD_at]
    exact num_mul_cast (den_dvd_denLcm e2)
  · exact R.res_gVal_off _ hc hs hh (readRes_guard hv).1 p hx hπ
  · rw [(R.res_gVal_rat _ hc hs hh hv hfi hA p hp).1]
    exact ⟨_, rfl⟩

/-- **GI5-S7b. A `remainder r` refusal has a complete log part** (v3, re-review M-1). In every
realization: every `u ≠ 0`; at every place `p` through a listed witness,
`res_p(g dx) = Σ aₜ·ord_p(uₜ)` (so `g₁ = g − Σ a·u′/u` has no residue there, by
`DPlace.res_logDeriv`); and at every place over no listed fibre and not over `∞`,
`res_p(g dx) = 0` (as GI5-S7 (ii′)); and (ii″e) `R.ListedEmb s` (GI5-S7c). So the refusal is the remainder producer's, and `remainder r`
cites no question honestly (§Shape). -/
theorem rischGC5_remainder (prod : GInput → GCert5) (inp : GInput)
    [Fact (Irreducible inp.C.toPolyK)] (r : GRefuse)
    (h : rischGC5 prod inp = .refused (.remainder r)) (R : GReal inp Ck L) :
    let c := (prod inp).base
    let s := c.s
    let ts := (prod inp).logs
    (∀ t ∈ ts, R.uVal c.B s t.pc ≠ 0) ∧
      (∀ A ∈ s.idx, ∀ p : DPlace Ck L, R.Through s A p →
        p.res R.gVal = (ts.map fun t => (t.a : Ck) * ((p.φ (R.uVal c.B s t.pc)).order : Ck)).sum) ∧
      (∀ p : DPlace Ck L, NN (p.φ R.x) → (∀ fw ∈ s.fins, (p.φ (R.vx fw.π)).order = 0) →
        p.res R.gVal = 0) ∧
      R.ListedEmb s := by
  intro c s ts
  have hiff := rischGC5_iff prod inp
  simp only at hiff
  obtain ⟨hres, v, ⟨hv, hfi⟩, hinv, -, hch⟩ := (hiff.2.2.2.2.1 r).1 h
  obtain ⟨hc, hs, hh⟩ := rischGC_resid hres
  have hch' := hch
  unfold charLog at hch'
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hch'
  obtain ⟨hprin, hid⟩ := hch'
  refine ⟨(R.eVal_remG c hc hs hh ts hinv).1, fun A hA p hp => ?_,
    fun p hx hπ => R.res_gVal_off c hc hs hh (readRes_guard hv).1 p hx hπ, R.listedEmb c hc⟩
  obtain ⟨e1, -⟩ := R.res_gVal_rat c hc hs hh hv hfi hA p hp
  obtain ⟨θ, hθ, hpt⟩ := hp
  rw [e1, hid A hA, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  simp only [Function.comp_apply, map_mul, map_intCast, eq_ratCast]
  rw [R.order_u_through c hc (hprin t ht) hA θ hθ p hpt]

end Risch.GCInt
