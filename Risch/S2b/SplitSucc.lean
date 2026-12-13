import Risch.S2b.RadF2
import Risch.S2b.GaussCorrect

/-!
# ADR 0064 N1-S4 (R1): the split succeeds

At an evaluation that kills the relations, reads `backW` correctly, is injective on box-reduced
polynomials ((F1)) and does not kill `B` ((F2)), `splitFrom` returns a certificate: the columns reduce,
Gauss's system has only the trivial homogeneous solution, and the multiplier's box coefficients are
`1, 0, …, 0` (`splitFrom_succeeds`).
-/

namespace Risch.S2b.RadDyn
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I

theorem sum_zip_range {α β R : Type*} [AddCommMonoid R] (f : α → β → R) (da : α) (db : β) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      ((l1.zip l2).map fun p => f p.1 p.2).sum = ∑ i ∈ Finset.range l1.length, f (l1.getD i da) (l2.getD i db)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, sum_zip_range f da db l1 l2 (by simpa using h),
      List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

theorem zip_append_left_of_length {α β : Type*} : ∀ (l r : List α) (x : List β), x.length = l.length →
    (l ++ r).zip x = l.zip x
  | [], _, [], _ => by simp
  | [], _, _ :: _, h => by simp at h
  | _ :: _, _, [], h => by simp at h
  | a :: l, r, b :: x, h => by
    simp only [List.cons_append, List.zip_cons_cons, zip_append_left_of_length l r x (by simpa using h)]

theorem dotL_append_single {F : Type} [Field F] (l : List F) (a : F) (x : List F) (hx : x.length = l.length) :
    dotL (l ++ [a]) x = ∑ i ∈ Finset.range l.length, l.getD i 0 * x.getD i 0 := by
  unfold dotL
  rw [zip_append_left_of_length _ _ _ hx, sum_zip_range (fun p q => p * q) 0 0 l x hx.symm]

section Suc
variable {k J n : ℕ} {L : Type} [Field L]

/-- **The split succeeds** at an evaluation `(c', vals')` that kills the relations, reads `backW`
correctly, is injective on box-reduced polynomials ((F1)) and does not kill `B` ((F2)). -/
theorem splitFrom_succeeds (Lg : List (LedgerE (FQ (k + J)))) (rc : RadCert)
    (hDl : (rc.dep.map (symVar k)).length = rc.ders.length) (hgn : ∀ g ∈ rc.gens, 0 < g.n)
    (hgK : ∀ g ∈ rc.gens, ∃ c, toKF (fun {n} x => repCanon x) (rc.dep.map (symVar k))
      (freeMono (symsFQ k J) Lg g.ns) = some c)
    (hdK : ∀ d ∈ rc.ders, ∃ c, toKF (fun {n} x => repCanon x) (rc.dep.map (symVar k))
      (freeMono (symsFQ k J) Lg d.ms) = some c)
    {A B : WP (k + J) (rc.dep.map (symVar k)) n}
    (hAw : WfV ((rc.dep.map (symVar k)).length + rc.gens.length) A)
    (hBw : WfV ((rc.dep.map (symVar k)).length + rc.gens.length) B)
    (c' : LvlK ↥(subD (k + J) (rc.dep.map (symVar k))) n →+* L) (vals' : ℕ → L)
    (hrels : ∀ (hs ks : List (WP (k + J) (rc.dep.map (symVar k)) n)),
      ((rc.gens.zipIdx.zip hs).map fun gh => (vals' ((rc.dep.map (symVar k)).length + gh.1.2) ^ gh.1.1.n -
        c' (LvlK.cst n (kfv (fun {n} x => repCanon x) (rc.dep.map (symVar k))
          (freeMono (symsFQ k J) Lg gh.1.1.ns)))) * evalW c' vals' gh.2).sum +
      ((rc.ders.zipIdx.zip ks).map fun dk => (vals' dk.1.2 -
        c' (LvlK.cst n (kfv (fun {n} x => repCanon x) (rc.dep.map (symVar k))
          (freeMono (symsFQ k J) Lg dk.1.1.ms))) *
          monE vals' (rc.dep.map (symVar k)).length
            ((List.range rc.gens.length).map fun g => dk.1.1.cs.getD g 0)) * evalW c' vals' dk.2).sum = 0)
    (hback : ∀ p : WP (k + J) (rc.dep.map (symVar k)) n,
      WfV ((rc.dep.map (symVar k)).length + rc.gens.length) p →
      evalW c' vals' ((backW Lg rc rc.dep p).map fun t => (t.1 ++ List.replicate rc.gens.length 0, t.2)) =
        evalW c' vals' p)
    (hF1 : ∀ x : List (LvlK ↥(subD (k + J) (rc.dep.map (symVar k))) n),
      x.length = (boxIdx (rc.gens.map (·.n))).length →
      ∑ j ∈ Finset.range (boxIdx (rc.gens.map (·.n))).length, c' (x.getD j 0) *
        monE vals' (rc.dep.map (symVar k)).length ((boxIdx (rc.gens.map (·.n))).getD j []) = 0 →
      ∀ j < (boxIdx (rc.gens.map (·.n))).length, x.getD j 0 = 0)
    (hB0 : evalW c' vals' B ≠ 0) :
    ∃ sc, splitFrom k (symsFQ k J) Lg rc A B = some sc := by
  set box := boxIdx (rc.gens.map (·.n)) with hbox
  set N := box.length with hN
  set θe : List ℕ → L := fun e => monE vals' (rc.dep.map (symVar k)).length e with hθe
  -- the reduction's identity, under the evaluation
  have hred : ∀ P : WP (k + J) (rc.dep.map (symVar k)) n, WfV ((rc.dep.map (symVar k)).length + rc.gens.length) P → ∃ fs hs ks, reduceW (fun {n} x => repCanon x) (symsFQ k J) Lg rc P =
      some (fs, hs, ks) ∧ fs.length = N ∧
      evalW c' vals' P = ∑ i ∈ Finset.range N, c' (fs.getD i 0) * θe (box.getD i []) := by
    intro P hP
    obtain ⟨⟨fs, hs, ks⟩, hr⟩ := reduceW_isSome _ _ Lg rc hDl hP hdK hgK
    obtain ⟨-, -, -, -, h5, hE⟩ := reduceW_spec c' vals' _ _ _ rc (by omega) hgn hP hr
    refine ⟨fs, hs, ks, hr, h5, ?_⟩
    rw [hE, add_assoc, hrels hs ks, add_zero,
      sum_zip_range (fun e f => c' f * monE vals' (rc.dep.map (symVar k)).length e) [] 0 box fs h5.symm]
  -- the columns
  have hTm : ∀ e ∈ box, WfV ((rc.dep.map (symVar k)).length + rc.gens.length)
      (WP.mul (WP.mono (List.replicate (rc.dep.map (symVar k)).length 0 ++ e)) B :
        WP (k + J) (rc.dep.map (symVar k)) n) := by
    intro e he
    have hl := ((mem_boxIdx _ _).mp he).1
    exact wf_mul (wf_mono (by simp [hl])) hBw
  choose fsOf hsOf ksOf hfsOf hlenOf hidOf using fun (e : {e // e ∈ box}) => hred _ (hTm e.1 e.2)
  have hcolsE : ∃ cols, box.mapM (fun e => (reduceW (fun {n} x => repCanon x) (symsFQ k J) Lg rc
      (WP.mul (WP.mono (List.replicate (rc.dep.map (symVar k)).length 0 ++ e)) B)).bind
        fun r => pure r.1) = some cols := by
    refine mapM_isSome_of _ _ fun e he => ⟨fsOf ⟨e, he⟩, ?_⟩
    rw [hfsOf ⟨e, he⟩]; rfl
  obtain ⟨cols, hcols⟩ := hcolsE
  have hcolF := List.forall₂_of_mapM_eq_some _ box cols hcols
  have hcolsLen : cols.length = N := hcolF.length_eq.symm
  have hcolsEq : ∀ j (hj : j < N), cols.getD j [] = fsOf ⟨box[j], List.getElem_mem hj⟩ := by
    intro j hj
    have h1 := hcolF.get (by omega) (by omega)
    simp only [List.get_eq_getElem] at h1
    rw [hfsOf ⟨box[j], List.getElem_mem hj⟩] at h1
    simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h1
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact h1.symm
  have hcolId : ∀ j < N, θe (box.getD j []) * evalW c' vals' B =
      ∑ i ∈ Finset.range N, c' ((cols.getD j []).getD i 0) * θe (box.getD i []) := by
    intro j hj
    have he := List.getElem_mem hj
    rw [hcolsEq j hj, ← hidOf ⟨box[j], he⟩, evalW_mul _ _ (wf_mono (by simp [((mem_boxIdx _ _).mp he).1])) hBw,
      evalW_mono, monE_rep_append, List.getD_eq_getElem _ _ hj]
  set one : List (LvlK ↥(subD (k + J) (rc.dep.map (symVar k))) n) :=
    box.map fun e => if e.all (· == 0) then 1 else 0 with hone
  set rows := (List.range N).map fun i => cols.map (·.getD i 0) ++ [one.getD i 0] with hrows
  have hdotRow : ∀ i < N, ∀ x : List (LvlK ↥(subD (k + J) (rc.dep.map (symVar k))) n), x.length = N →
      dotL (cols.map (·.getD i 0) ++ [one.getD i 0]) x =
        ∑ j ∈ Finset.range N, (cols.getD j []).getD i 0 * x.getD j 0 := by
    intro i _ x hx
    rw [dotL_append_single _ _ x (by simp [hx, hcolsLen]), List.length_map, hcolsLen]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show (cols.map (·.getD i 0)).getD j 0 = (cols.getD j []).getD i 0 from by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases cols[j]? <;> rfl]
  -- the column identities, combined
  have hcomb : ∀ x : List (LvlK ↥(subD (k + J) (rc.dep.map (symVar k))) n),
      evalW c' vals' B * ∑ j ∈ Finset.range N, c' (x.getD j 0) * θe (box.getD j []) =
        ∑ i ∈ Finset.range N, c' (∑ j ∈ Finset.range N, (cols.getD j []).getD i 0 * x.getD j 0) *
          θe (box.getD i []) := by
    intro x
    rw [Finset.mul_sum]
    have : ∀ j ∈ Finset.range N, evalW c' vals' B * (c' (x.getD j 0) * θe (box.getD j [])) =
        ∑ i ∈ Finset.range N, c' (x.getD j 0) * (c' ((cols.getD j []).getD i 0) * θe (box.getD i [])) := by
      intro j hj
      rw [← Finset.mul_sum, ← hcolId j (Finset.mem_range.mp hj)]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring
  obtain ⟨z, hz, hzl, hzr⟩ := gaussSolve_complete N rows (by simp [hrows])
    (fun r hr => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
      simp [hcolsLen])
    (fun x hx h0 => by
      have hrow : ∀ i < N, ∑ j ∈ Finset.range N, (cols.getD j []).getD i 0 * x.getD j 0 = 0 := by
        intro i hi
        rw [← hdotRow i hi x hx]
        exact h0 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      have hsum : ∑ j ∈ Finset.range N, c' (x.getD j 0) * θe (box.getD j []) = 0 := by
        have := hcomb x
        have hR : ∑ i ∈ Finset.range N, c' (∑ j ∈ Finset.range N, (cols.getD j []).getD i 0 * x.getD j 0) *
            θe (box.getD i []) = 0 :=
          Finset.sum_eq_zero (fun i hi => by rw [hrow i (Finset.mem_range.mp hi), map_zero, zero_mul])
        rw [hR] at this
        exact (mul_eq_zero.mp this).resolve_left hB0
      have hx0 := hF1 x hx hsum
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have := hx0 j (by omega)
      rwa [List.getD_eq_getElem _ _ hj] at this)
  have hzsol : ∀ i < N, ∑ j ∈ Finset.range N, (cols.getD j []).getD i 0 * z.getD j 0 = one.getD i 0 := by
    intro i hi
    rw [← hdotRow i hi z hzl]
    have := hzr _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    rw [this]; simp
  -- `Z_T`, `Z_D` and the multiplier
  set ZT : WP (k + J) (rc.dep.map (symVar k)) n := WP.norm ((box.zip z).map fun ez =>
    (List.replicate (rc.dep.map (symVar k)).length 0 ++ ez.1, ez.2)) with hZT
  have hZTw : WfV ((rc.dep.map (symVar k)).length + rc.gens.length) ZT := by
    refine wf_norm fun t ht => ?_
    obtain ⟨ez, hez, rfl⟩ := List.mem_map.mp ht
    have := ((mem_boxIdx _ _).mp (List.of_mem_zip hez).1).1
    simp [this]
  have hZTev : evalW c' vals' ZT = ∑ j ∈ Finset.range N, c' (z.getD j 0) * θe (box.getD j []) := by
    rw [hZT, evalW_norm]
    unfold evalW
    rw [List.map_map]
    have := sum_zip_range (fun (e : List ℕ) (zz : LvlK ↥(subD (k + J) (rc.dep.map (symVar k))) n) =>
      c' zz * monE vals' 0 (List.replicate (rc.dep.map (symVar k)).length 0 ++ e)) [] 0 box z hzl.symm
    simp only [Function.comp_def] at this ⊢
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [monE_rep_append]
  set ZD : WP (k + J) (rc.dep.map (symVar k)) n :=
    (backW Lg rc rc.dep ZT).map fun t => (t.1 ++ List.replicate rc.gens.length 0, t.2) with hZD
  have hZDw : WfV ((rc.dep.map (symVar k)).length + rc.gens.length) ZD := by
    intro t ht; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    simp [backW_keys Lg rc rc.dep (D := rc.dep.map (symVar k)) (by omega) hZTw u hu]
  obtain ⟨fd, hs', ks', hd, hfdl, hfdE⟩ := hred (B.mul ZD) (wf_mul hBw hZDw)
  obtain ⟨fs, hs, ks, hr, -, -⟩ := hred (ZD.mul A) (wf_mul hZDw hAw)
  -- the multiplier's box coefficients are `1, 0, …, 0`
  have hfdone : ∀ j < N, fd.getD j 0 = one.getD j 0 := by
    have hE : ∑ i ∈ Finset.range N, c' (fd.getD i 0) * θe (box.getD i []) =
        ∑ i ∈ Finset.range N, c' (one.getD i 0) * θe (box.getD i []) := by
      rw [← hfdE, evalW_mul _ _ hBw hZDw, hback ZT hZTw, hZTev, hcomb z]
      exact Finset.sum_congr rfl fun i hi => by rw [hzsol i (Finset.mem_range.mp hi)]
    have hx := hF1 ((List.range N).map fun i => fd.getD i 0 - one.getD i 0) (by simp) (by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hE
      rw [← hE]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [List.getD_eq_getElem _ _ (by simpa using Finset.mem_range.mp hi)]
      simp only [List.getElem_map, List.getElem_range, map_sub, sub_mul]
      rfl)
    intro j hj
    have := hx j hj
    rw [List.getD_eq_getElem _ _ (by simpa using hj)] at this
    simpa [sub_eq_zero] using this
  have hbox0 := boxIdx_head (rc.gens.map (·.n)) (fun x hx => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx; exact hgn g hg)
  have hN0 : 0 < N := by rw [hN, hbox, hbox0]; simp
  have hone0 : one.getD 0 0 = 1 := by
    rw [hone, hbox, hbox0]; simp
  have honej : ∀ j, 0 < j → j < N → one.getD j 0 = 0 := by
    intro j hj0 hjN
    rw [hone, List.getD_eq_getElem _ _ (by simpa using hjN), List.getElem_map]
    rw [if_neg]
    intro hall
    have hl := ((mem_boxIdx _ _).mp (List.getElem_mem hjN)).1
    have heq : box[j] = List.replicate (rc.gens.map (·.n)).length 0 := by
      apply List.eq_replicate_iff.mpr
      refine ⟨hl, fun a ha => ?_⟩
      simpa using List.all_eq_true.mp hall a ha
    have h0 : box[0]'hN0 = List.replicate (rc.gens.map (·.n)).length 0 := by
      have := congrArg (fun l => l[0]?) hbox0
      simp only [List.getElem?_cons_zero] at this
      rw [List.getElem?_eq_getElem hN0] at this
      exact Option.some.inj (by simpa [hbox] using this)
    have := (List.Nodup.getElem_inj_iff (nodup_boxIdx (rc.gens.map (·.n)))).mp (heq.trans h0.symm)
    omega
  have hguard : ((fd.tail.any fun x => decide (x ≠ 0)) || decide (fd.headD 0 = 0)) = false := by
    have hfd0 : fd.headD 0 = 1 := by
      have h := hfdone 0 hN0
      rw [hone0] at h
      cases fd with
      | nil => simp at hfdl; omega
      | cons a l => simpa using h
    simp only [Bool.or_eq_false_iff, List.any_eq_false, decide_eq_false_iff_not, not_not, hfd0,
      one_ne_zero, decide_false, and_true]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_tail]
    have := hfdone (j + 1) (by simp at hj; omega)
    rw [List.getD_eq_getElem _ _ (by simp at hj; omega)] at this
    rw [this, honej (j + 1) (by omega) (by simp at hj; omega)]
    simp
  unfold splitFrom
  simp only [Option.bind_eq_bind]
  rw [hcols]
  simp only [Option.bind_some]
  rw [hz]
  simp only [Option.bind_some]
  rw [hd]
  simp only [Option.bind_some, hguard, Bool.false_eq_true, ↓reduceIte]
  rw [hr]
  exact ⟨_, rfl⟩

end Suc

end Risch.S2b.RadDyn

namespace Risch.S2b
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b.RadDyn
open scoped Differential
open LocalSpecF

section Inst
variable (rep : FQRep) (k J : ℕ) (Lg : List (LedgerE (FQ (k + J)))) (rc : RadCert)

/-- **The walk's reading of a symbolic evaluation** (`T_g ↦ θ_g`): coefficients through `ρ₀`, the
variables through their readings. -/
theorem F_evalW {n : ℕ} {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L]
    {Dd : Derivation ℤ (LvlK (FQ (k + J)) n) (LvlK (FQ (k + J)) n)} (P : Const.LocalSpec Dd L)
    (ψ : radRing rep k J rc.dep →+* C)
    (ρ₀ : LvlK ↥(FQ.otherSubD (k + J) (rc.dep.map (symVar k))) n →+* L)
    (hagR : ∀ a, LvlK.mapRH (FQ.otherSubD (k + J) (rc.dep.map (symVar k))).subtype n a ∈ P.A ∧
      F P (LvlK.mapRH (FQ.otherSubD (k + J) (rc.dep.map (symVar k))).subtype n a) = ρ₀ a)
    (vals' : ℕ → L) (hv : ∀ i, thVals k J Lg rc n i ∈ P.A ∧ F P (thVals k J Lg rc n i) = vals' i)
    (p : WP (k + J) (rc.dep.map (symVar k)) n) :
    evalW (LvlK.mapRH (subD (k + J) (rc.dep.map (symVar k))).subtype n) (thVals k J Lg rc n) p ∈ P.A ∧
    F P (evalW (LvlK.mapRH (subD (k + J) (rc.dep.map (symVar k))).subtype n) (thVals k J Lg rc n) p) =
      evalW (ρ₀.comp (LvlK.mapRH (eKD k J rc.dep) n)) vals' p := by
  have hmon : ∀ (e : List ℕ) (i : ℕ), monE (thVals k J Lg rc n) i e ∈ P.A ∧
      F P (monE (thVals k J Lg rc n) i e) = monE vals' i e := by
    intro e
    induction e with
    | nil => intro i; exact ⟨P.A.one_mem, by simp [monE, F_one]⟩
    | cons a e ih =>
      intro i
      obtain ⟨h1, h2⟩ := LocalSpecF.pow_mem (hv i).1 a
      obtain ⟨h3, h4⟩ := ih (i + 1)
      refine ⟨P.A.mul_mem h1 h3, ?_⟩
      simp only [monE]
      rw [F_mul h1 h3, h2, h4, (hv i).2]
  unfold evalW
  have hterm : ∀ t : List ℕ × LvlK ↥(subD (k + J) (rc.dep.map (symVar k))) n,
      LvlK.mapRH (subD (k + J) (rc.dep.map (symVar k))).subtype n t.2 * monE (thVals k J Lg rc n) 0 t.1 ∈ P.A ∧
      F P (LvlK.mapRH (subD (k + J) (rc.dep.map (symVar k))).subtype n t.2 * monE (thVals k J Lg rc n) 0 t.1) =
        ρ₀ (LvlK.mapRH (eKD k J rc.dep) n t.2) * monE vals' 0 t.1 := by
    intro t
    have hc := hagR (LvlK.mapRH (eKD k J rc.dep) n t.2)
    rw [← mapF_subD_eq, ← LvlK.mapRH_coe] at hc
    obtain ⟨h1, h2⟩ := hmon t.1 0
    exact ⟨P.A.mul_mem hc.1 h1, by rw [F_mul hc.1 h1, hc.2, h2]⟩
  obtain ⟨hs1, hs2⟩ := list_sum_memF _ fun x hx => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx; exact (hterm t).1
  refine ⟨hs1, ?_⟩
  rw [hs2, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, RingHom.comp_apply]
  exact (hterm t).2

end Inst

end Risch.S2b
