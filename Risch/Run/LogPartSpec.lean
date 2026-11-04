import Risch.Run.RootSumIsSome
import Risch.Run.ResultantSide
import Risch.Run.SqfreeSpec
import Risch.Run.LimIntXSpec

/-!
# The log part succeeds and its pieces are well formed (ADR 0005 P10c, Appendix I v2 §5)
-/

namespace Risch.Run

open Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

/-- `mapM` in `Option` succeeds when every entry does. -/
theorem List.mapM_isSome_of_forall {α β : Type*} (f : α → Option β) :
    ∀ l : List α, (∀ x ∈ l, (f x).isSome) → (l.mapM f).isSome
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp
      (List.mapM_isSome_of_forall f l fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [List.mapM_cons, hb, hbs]
    rfl

/-- Each value of a successful `mapM` in `Option` comes from an entry. -/
theorem List.mem_of_mapM_eq_some {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ l, f x = some y
  | [], ys, h, y, hy => by cases h; cases hy
  | a :: l, ys, h, y, hy => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => rw [ha] at h; cases h
    | some b =>
      rw [ha] at h
      cases hl : l.mapM f with
      | none => rw [hl] at h; cases h
      | some bs =>
        rw [hl] at h
        cases h
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨x, hx, hfx⟩ := List.mem_of_mapM_eq_some f l bs hl y hy
          exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

section Data

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] [Differential K]

/-- The stage's `R` is nonzero and nonzero at `0`. -/
theorem logInputs_R_ne [FastResultant K] (η₀ : K) (f : Frac K) :
    (logInputs η₀ f).2.2.2 ≠ 0 ∧ (logInputs η₀ f).2.2.2.eval 0 ≠ 0 := by
  by_cases h1 : 1 ≤ (logInputs η₀ f).2.2.1.natDegree
  · have h0 := logInputs_eval_zero η₀ f h1
    exact ⟨fun h => h0 (by rw [h, CompPoly.CPolynomial.eval_toPoly,
      CompPoly.CPolynomial.toPoly_zero, Polynomial.eval_zero]), h0⟩
  · obtain ⟨hR, hdeg⟩ := rtResultantM_deg_zero η₀ f (by omega)
    refine ⟨hR, fun h => hR ?_⟩
    apply CompPoly.CPolynomial.toPoly_injective
    rw [CompPoly.CPolynomial.eval_toPoly] at h
    have hd : (CompPoly.CPolynomial.toPoly (logInputs η₀ f).2.2.2).natDegree = 0 := by
      rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval_C] at h
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h, map_zero, CompPoly.CPolynomial.toPoly_zero]

/-- **The data of the log part** (for a sound reader): the read monic part `Rm`, its squarefree
part and the rest are monic, squarefree and nonzero at `0`; a nonconstant rest needs `deg d ≥ 1`. -/
theorem logPart_data [FastResultant K] (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (η₀ : K) (f : Frac K) (Rm : Poly ℚ) (hRm : readMonic (logInputs η₀ f).2.2.2 = some Rm) :
    (restQ (sqfreeQ Rm)).leadingCoeff = 1 ∧
      Squarefree (CompPoly.CPolynomial.toPoly (restQ (sqfreeQ Rm))) ∧
      (restQ (sqfreeQ Rm)).eval 0 ≠ 0 ∧ (sqfreeQ Rm).eval 0 ≠ 0 ∧
      (1 ≤ (restQ (sqfreeQ Rm)).natDegree → 1 ≤ (logInputs η₀ f).2.2.1.natDegree) := by
  set R := (logInputs η₀ f).2.2.2
  obtain ⟨hR0, hR00⟩ := logInputs_R_ne η₀ f
  have hspec := readMonic_spec hread R Rm hRm
  have hRP : (CompPoly.CPolynomial.toPoly Rm).map (Rat.castHom K) =
      Polynomial.C R.leadingCoeff⁻¹ * CompPoly.CPolynomial.toPoly R := by
    rw [← toPoly_toK, hspec, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly]
  have hRP0 : CompPoly.CPolynomial.toPoly R ≠ 0 := (CompPoly.CPolynomial.toPoly_eq_zero_iff R).not.mpr hR0
  have hlc : R.leadingCoeff ≠ 0 := by
    rw [CompPoly.CPolynomial.leadingCoeff_toPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hRP0
  -- `Rm` is monic, of the same degree, nonzero at `0`
  have hRmlc : Rm.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hRP
    rw [Polynomial.leadingCoeff_map_of_injective (Rat.castHom K).injective,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      ← CompPoly.CPolynomial.leadingCoeff_toPoly R, inv_mul_cancel₀ hlc,
      ← CompPoly.CPolynomial.leadingCoeff_toPoly Rm] at this
    exact (Rat.castHom K).injective (this.trans (map_one _).symm)
  have hRmdeg : Rm.natDegree = R.natDegree := by
    have := congrArg Polynomial.natDegree hRP
    rw [Polynomial.natDegree_map_eq_of_injective (Rat.castHom K).injective,
      Polynomial.natDegree_C_mul (inv_ne_zero hlc), ← CompPoly.CPolynomial.natDegree_toPoly,
      ← CompPoly.CPolynomial.natDegree_toPoly] at this
    exact this
  have hRm0 : Rm.eval 0 ≠ 0 := by
    intro h
    apply hR00
    have hc := congrArg (fun p => p.coeff 0) hRP
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hc
    rw [CompPoly.CPolynomial.eval_toPoly, ← Polynomial.coeff_zero_eq_eval_zero] at h ⊢
    rw [h, map_zero] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (inv_ne_zero hlc)
  have hRm0' : Rm ≠ 0 := fun h => by
    rw [h, CompPoly.CPolynomial.leadingCoeff_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.leadingCoeff_zero] at hRmlc
    exact zero_ne_one hRmlc
  obtain ⟨hsq, hsqm, hsq0, ⟨c, hc⟩, -⟩ := sqfreeQ_spec Rm hRm0'
  have hRqm := hsqm hRmlc
  have hRq0 := hsq0 hRm0
  obtain ⟨hrm, hrsq, hr0, hlin⟩ := restQ_spec (sqfreeQ Rm) hRqm hsq
  refine ⟨hrm, hrsq, hr0 hRq0, hRq0, fun h1 => ?_⟩
  by_contra hd
  have hRdeg := (rtResultantM_deg_zero η₀ f (by omega)).2
  have hRmP0 : (CompPoly.CPolynomial.toPoly Rm) ≠ 0 :=
    (CompPoly.CPolynomial.toPoly_eq_zero_iff Rm).not.mpr hRm0'
  have hle1 : (sqfreeQ Rm).natDegree ≤ Rm.natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly Rm]
    exact Polynomial.natDegree_le_of_dvd ⟨CompPoly.CPolynomial.toPoly c, by
      rw [← CompPoly.CPolynomial.toPoly_mul, ← hc]⟩ hRmP0
  have hsqP0 : (CompPoly.CPolynomial.toPoly (sqfreeQ Rm)) ≠ 0 := hsq.ne_zero
  have hle2 : (restQ (sqfreeQ Rm)).natDegree ≤ (sqfreeQ Rm).natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly (sqfreeQ Rm)]
    exact Polynomial.natDegree_le_of_dvd ⟨CompPoly.CPolynomial.toPoly (linQ (Poly.fastRationalRoots
      (sqfreeQ Rm))), by rw [← CompPoly.CPolynomial.toPoly_mul, mul_comm, hlin]⟩ hsqP0
  have hR0deg : R.natDegree = 0 := hRdeg
  rw [hRmdeg, hR0deg] at hle1
  omega

/-- A factor of the checked list divides `rest`, so inherits squarefreeness and `≠ 0` at `0`. -/
theorem factorsOf_dvd (rest : Poly ℚ) (hm : rest.leadingCoeff = 1) (h1 : 1 ≤ rest.natDegree)
    (Rs : List (Poly ℚ)) (Ri : Poly ℚ) (hRi : Ri ∈ factorsOf rest Rs) :
    CompPoly.CPolynomial.toPoly Ri ∣ CompPoly.CPolynomial.toPoly rest := by
  obtain ⟨-, hprod⟩ := factorsOf_spec rest hm h1 Rs
  obtain ⟨c, hc⟩ := List.dvd_prod hRi
  rw [hprod] at hc
  exact ⟨CompPoly.CPolynomial.toPoly c, by rw [← CompPoly.CPolynomial.toPoly_mul, ← hc]⟩

/-- The logs of a successful log part. -/
theorem logPartB_logs (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (a B d R : Poly K)
    (logs : List (ℚ × Frac K)) (roots : List (RootSumG (Frac K)))
    (h : logPartB η₀ Rs a B d R = some (logs, roots)) :
    ∃ Rm, readMonic R = some Rm ∧ logs = (Poly.fastRationalRoots (sqfreeQ Rm)).map fun (c : ℚ) =>
      (c, Frac.mk (RatFn.ofPoly (CompPoly.CPolynomial.gcdU d (a - CompPoly.CPolynomial.C (c : K) * B)))) := by
  unfold logPartB at h
  cases hRm : readMonic R with
  | none => rw [hRm] at h; cases h
  | some Rm =>
    rw [hRm] at h
    simp only at h
    refine ⟨Rm, rfl, ?_⟩
    split_ifs at h
    · cases h; rfl
    · obtain ⟨rss, -, hr⟩ := Option.map_eq_some_iff.mp h
      cases hr; rfl

/-- The rational logs' formula has `c ≠ 0`, `u ≠ 0` (the body of `logPartB_logs_ne_zero`). -/
theorem ratLogs_ne_zero [FastResultant K] (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (η₀ : K) (f : Frac K) (Rm : Poly ℚ) (hRm : readMonic (logInputs η₀ f).2.2.2 = some Rm) :
    ∀ cu ∈ (Poly.fastRationalRoots (sqfreeQ Rm)).map fun (c : ℚ) =>
      (c, Frac.mk (RatFn.ofPoly (CompPoly.CPolynomial.gcdU (logInputs η₀ f).2.2.1
        ((logInputs η₀ f).1 - CompPoly.CPolynomial.C (c : K) * (logInputs η₀ f).2.1)))),
      cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  obtain ⟨-, -, -, hRq0, -⟩ := logPart_data hread η₀ f Rm hRm
  have hd0 : CompPoly.CPolynomial.toPoly (logInputs η₀ f).2.2.1 ≠ 0 := by
    have := logInputs_den_monic η₀ f
    intro h0
    rw [CompPoly.CPolynomial.leadingCoeff_toPoly, h0, Polynomial.leadingCoeff_zero] at this
    exact zero_ne_one this
  intro cu hcu
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcu
  refine ⟨fun h0 => hRq0 ?_, fun h0 => ?_⟩
  · have hc0 : c = 0 := h0
    have := Poly.mem_fastRationalRoots hc
    rw [hc0] at this
    rw [CompPoly.CPolynomial.eval_toPoly]; exact this
  · have h0' : Frac.mk (RatFn.ofPoly (CompPoly.CPolynomial.gcdU (logInputs η₀ f).2.2.1
        ((logInputs η₀ f).1 - CompPoly.CPolynomial.C (c : K) * (logInputs η₀ f).2.1))) = 0 := h0
    have hT := congrArg Frac.toRF h0'
    rw [Frac.toRF_mk, RatFn.toRatFunc_ofPoly, Frac.toRF_zero, CompPoly.CPolynomial.gcdU_eq,
      CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd] at hT
    have hg := (RatFunc.algebraMap_ne_zero (K := K) (x := normalize (EuclideanDomain.gcd
      (CompPoly.CPolynomial.toPoly (logInputs η₀ f).2.2.1) (CompPoly.CPolynomial.toPoly
        ((logInputs η₀ f).1 - CompPoly.CPolynomial.C (c : K) * (logInputs η₀ f).2.1)))) (by
      rw [Ne, normalize_eq_zero, EuclideanDomain.gcd_eq_zero_iff]; exact fun h' => hd0 h'.1))
    exact hg hT


/-- **The rational logs have `c ≠ 0`, `u ≠ 0`** (Appendix I v2 §5, signed off; M-4). -/
theorem logPartB_logs_ne_zero [FastResultant K] (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (η₀ : K) (f : Frac K) (Rs : Poly ℚ → List (Poly ℚ)) (logs : List (ℚ × Frac K))
    (roots : List (RootSumG (Frac K)))
    (h : logPartB η₀ Rs (logInputs η₀ f).1 (logInputs η₀ f).2.1 (logInputs η₀ f).2.2.1
      (logInputs η₀ f).2.2.2 = some (logs, roots)) :
    ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  obtain ⟨Rm, hRm, rfl⟩ := logPartB_logs η₀ Rs _ _ _ _ logs roots h
  exact ratLogs_ne_zero hread η₀ f Rm hRm

/-- The fast path's rational logs are `logPartB`'s (P11.13 item 4). -/
theorem logPartF_logs (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (a B d R : Poly K)
    (logs : List (ℚ × Frac K)) (roots : List (RootSumG (Frac K)))
    (h : logPartF η₀ Rs a B d R = some (logs, roots)) :
    ∃ Rm, readMonic R = some Rm ∧ logs = (Poly.fastRationalRoots (sqfreeQ Rm)).map fun (c : ℚ) =>
      (c, Frac.mk (RatFn.ofPoly (CompPoly.CPolynomial.gcdU d (a - CompPoly.CPolynomial.C (c : K) * B)))) := by
  unfold logPartF at h
  cases hRm : readMonic R with
  | none => rw [hRm] at h; cases h
  | some Rm =>
    rw [hRm] at h
    simp only at h
    refine ⟨Rm, rfl, ?_⟩
    split_ifs at h
    · cases h; rfl
    · obtain ⟨rss, -, hr⟩ := Option.map_eq_some_iff.mp h
      cases hr; rfl

/-- **The fast path's rational logs have `c ≠ 0`, `u ≠ 0`** (P11.13 item 4). -/
theorem logPartF_logs_ne_zero [FastResultant K] (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (η₀ : K) (f : Frac K) (Rs : Poly ℚ → List (Poly ℚ)) (logs : List (ℚ × Frac K))
    (roots : List (RootSumG (Frac K)))
    (h : logPartF η₀ Rs (logInputs η₀ f).1 (logInputs η₀ f).2.1 (logInputs η₀ f).2.2.1
      (logInputs η₀ f).2.2.2 = some (logs, roots)) :
    ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  obtain ⟨Rm, hRm, rfl⟩ := logPartF_logs η₀ Rs _ _ _ _ logs roots h
  exact ratLogs_ne_zero hread η₀ f Rm hRm

/-- **The log part's root sums pass `rootOkG`** (for a sound reader). -/
theorem logPartB_roots_ok [FastResultant K] (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (η₀ : K) (f : Frac K) (Rs : Poly ℚ → List (Poly ℚ)) (logs : List (ℚ × Frac K))
    (roots : List (RootSumG (Frac K)))
    (h : logPartB η₀ Rs (logInputs η₀ f).1 (logInputs η₀ f).2.1 (logInputs η₀ f).2.2.1
      (logInputs η₀ f).2.2.2 = some (logs, roots)) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    ∀ r ∈ roots, rootOkG r = true := by
  intro r hr
  unfold logPartB at h
  cases hRm : readMonic (logInputs η₀ f).2.2.2 with
  | none => rw [hRm] at h; cases h
  | some Rm =>
    rw [hRm] at h
    simp only at h
    obtain ⟨hrm, hrsq, hr0, -, hdeg⟩ := logPart_data hread η₀ f Rm hRm
    split_ifs at h with hrest
    · cases h; cases hr
    · obtain ⟨rss, hmap, hpair⟩ := Option.map_eq_some_iff.mp h
      cases hpair
      obtain ⟨l, hl, hrl⟩ := List.mem_flatten.mp hr
      obtain ⟨Ri, hRi, hRil⟩ := List.mem_of_mapM_eq_some _ _ rss hmap l hl
      have h1 : 1 ≤ (restQ (sqfreeQ Rm)).natDegree := by omega
      obtain ⟨hall, -⟩ := factorsOf_spec _ hrm h1 (Rs (restQ (sqfreeQ Rm)))
      obtain ⟨hRim, hRi1⟩ := hall Ri hRi
      have hdvd := factorsOf_dvd _ hrm h1 _ Ri hRi
      have hRi0 : Ri.eval 0 ≠ 0 := fun h0 => hr0 (by
        obtain ⟨c, hc⟩ := hdvd
        rw [CompPoly.CPolynomial.eval_toPoly] at h0 ⊢
        rw [hc, Polynomial.eval_mul, h0, zero_mul])
      have hd1 := hdeg h1
      exact rootSumsB_rootOk η₀ _ _ _ (logInputs_den_monic η₀ f) hd1 _ Ri hRim hRi1 hRi0
        (hrsq.squarefree_of_dvd hdvd) l hRil r hrl

end Data

/-- **The log part succeeds** once the residue test passed (generic form of `logPartB_isSome`):
over a field whose rationals are read soundly and completely, and whose `readMonic` succeeds on
every nonzero `R` passing `monicConstB`. -/
theorem logPartB_isSome_gen {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] [FastResultant K]
    [Differential K]
    (hrat : ∀ R : Poly ℚ, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 → G ∣ toK K R →
      ∃ Gq : Poly ℚ, G = toK K Gq)
    (hreadQ : ∀ Gq : Poly ℚ, (readMonic (toK K Gq)).isSome)
    (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (hreadM : ∀ R : Poly K, R ≠ 0 → monicConstB R = true → (readMonic R).isSome)
    (η₀ : K) (f : Frac K) (Rs : Poly ℚ → List (Poly ℚ)) :
    (0 < (logInputs η₀ f).2.2.1.natDegree → monicConstB (logInputs η₀ f).2.2.2 = true) →
      (logPartB η₀ Rs (logInputs η₀ f).1 (logInputs η₀ f).2.1 (logInputs η₀ f).2.2.1
        (logInputs η₀ f).2.2.2).isSome := by
  intro hres
  obtain ⟨hR0, -⟩ := logInputs_R_ne η₀ f
  have hmc : monicConstB (logInputs η₀ f).2.2.2 = true := by
    by_cases hd : 0 < (logInputs η₀ f).2.2.1.natDegree
    · exact hres hd
    · obtain ⟨h0, hdeg⟩ := rtResultantM_deg_zero η₀ f (by omega)
      exact monicConstB_of_natDegree_eq_zero _ h0 hdeg
  obtain ⟨Rm, hRm⟩ := Option.isSome_iff_exists.mp (hreadM _ hR0 hmc)
  obtain ⟨hrm, hrsq, -, -, hdeg⟩ := logPart_data hread η₀ f Rm hRm
  unfold logPartB
  rw [hRm]
  simp only
  split_ifs with hrest
  · rfl
  rw [Option.isSome_map]
  have h1 : 1 ≤ (restQ (sqfreeQ Rm)).natDegree := by omega
  obtain ⟨ha, hB⟩ := logInputs_deg_lt η₀ f (hdeg h1)
  refine List.mapM_isSome_of_forall _ _ fun Ri hRi => ?_
  obtain ⟨hall, -⟩ := factorsOf_spec _ hrm h1 (Rs (restQ (sqfreeQ Rm)))
  obtain ⟨hRim, hRi1⟩ := hall Ri hRi
  exact rootSumsB_isSome_gen hrat hreadQ hread η₀ _ _ _ (logInputs_den_monic η₀ f) (hdeg h1) ha hB Ri hRim hRi1
    (hrsq.squarefree_of_dvd (factorsOf_dvd _ hrm h1 _ Ri hRi)) _ le_rfl

/-- **H-2, replacing `logPartB_isSome_iff`** (Appendix I v2 §5, signed off): on `Lvl n` the log
part succeeds for **every** factor source, once the residue test passed. -/
theorem logPartB_isSome {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (η₀ : Lvl n)
    (f : Lvl (n + 1)) (Rs : Poly ℚ → List (Poly ℚ)) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    (0 < (logInputs η₀ f).2.2.1.natDegree → monicConstB (logInputs η₀ f).2.2.2 = true) →
      (logPartB η₀ Rs (logInputs η₀ f).1 (logInputs η₀ f).2.1 (logInputs η₀ f).2.2.1
        (logInputs η₀ f).2.2.2).isSome :=
  letI : Differential (Lvl n) := ⟨T.D⟩
  logPartB_isSome_gen (monic_dvd_toK_rat n) (readMonic_toK_isSome n) (fun a q h => lvlToRat_sound n a q h)
    (fun R hR0 hmc => readMonic_isSome T hreg R hR0 hmc) η₀ f Rs

end Risch.Run
