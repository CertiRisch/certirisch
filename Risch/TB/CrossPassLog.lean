import Risch.TB.CrossPassStep

/-!
# Known debt 27 (ADR 0051, the restart alternative): the cross-pass step at log positions

`logConstAnn`'s body restated with its oracle results as arguments (`logConstAnnF`, equal by `rfl`),
so that its equivariance under the re-basing is a statement about explicit arguments.
-/

namespace Risch.TB

set_option linter.unusedSectionVars false

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- The exp entries with their symbols, by ledger index. -/
def exOf (σ : List K) (L : List (LedgerE K)) : List (ℕ × K) :=
  L.zipIdx.filterMap fun ei => match ei.1 with
    | .expK j _ => some (ei.2, σ.getD j 0) | _ => none

/-- The log entries with their arguments, by ledger index. -/
def lgOf (L : List (LedgerE K)) : List (ℕ × K) :=
  L.zipIdx.filterMap fun ei => match ei.1 with
    | .logK _ _ bb _ => some (ei.2, bb) | _ => none

/-- `logConstAnn`'s split of the symbol part (checked, or the trivial split). -/
def splitC (cf : BCfg K₀ K) (ex : List (ℕ × K)) (κ : K) : K × List ℤ :=
  match cf.ops.splitSym (ex.map (·.2)) κ with
  | some (κ0, n) => if n.length = ex.length ∧
        κ0 * (ex.zip n).foldr (fun en acc => zpowB en.1.2 en.2 * acc) 1 = κ then (κ0, n)
      else (κ, ex.map fun _ => 0)
  | none => (κ, ex.map fun _ => 0)

/-- `logConstAnn`'s placement of log and exp coordinates on the ledger's indices. -/
def placeC (lg ex : List (ℕ × K)) (lgm exm : List ℤ) (len : ℕ) : List ℤ :=
  (List.range len).map fun i =>
    (((lg.zip lgm).find? (·.1.1 = i)).map (·.2)).getD
      ((((ex.zip exm).find? (·.1.1 = i)).map (·.2)).getD 0)

/-- `logConstAnn`'s checked relation, in normal form when that passes the check. -/
def relC (cf : BCfg K₀ K) (lg : List (ℕ × K)) (κ0 : K) : Option (ℕ × List ℤ) :=
  let relOK (N2 : ℕ) (m : List ℤ) : Bool :=
    decide (0 < N2 ∧ m.length = lg.length ∧
      npowB κ0 (2 * N2) = ((lg.zip m).foldr (fun bm acc => zpowB bm.1.2 bm.2 * acc) 1) ^ 2)
  match cf.ops.logRel (lg.map (·.2)) κ0 with
  | some (N2, m) =>
    if relOK N2 m then
      let c := canonRel N2 m
      some (if relOK c.1 c.2 then c else (N2, m))
    else none
  | none => none

/-- `logConstAnn` with the split as an argument. -/
def logConstAnnF (cf : BCfg K₀ K) (b : BSt K₀ K) (N : ℕ) (k : List ℤ) (κ : K) (S : K × List ℤ) :
    Except RefuseC (AnnC K × List (LedgerE K) × Bool) :=
  let L := b.L
  if b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) then
    if L.length < cf.J then
      .ok (.rwL N k (unitV (L.length + 1) L.length 1), L ++ [.logK L.length 1 κ false], true)
    else .error (.internal "ledger full")
  else
  let ex := exOf cf.σ L
  let lg := lgOf L
  let (κ0, nE) : K × List ℤ := S
  let place (lgm : List ℤ) (exm : List ℤ) (len : ℕ) : List ℤ := placeC lg ex lgm exm len
  if κ0 = 1 then .ok (.rwL N k (place [] nE L.length), L, false)
  else if κ0 ^ 2 = 1 then
    if b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) then
      .ok (.rwL (2 * N) (k.map (2 * ·)) (place [] (nE.map (2 * ·)) L.length), L, false)
    else .error .undefined
  else
    match relC cf lg κ0 with
    | some (N2, m) =>
      .ok (.rwL (2 * N * N2) (k.map (2 * N2 * ·))
        (place (m.map (2 * ·)) (nE.map (2 * N2 * ·)) L.length), L, false)
    | none =>
      if L.length < cf.J then
        let i := L.length
        let L' := L ++ [.logK i 1 κ0 false]
        .ok (.rwL N k (place [] nE L'.length |>.set i 1), L', true)
      else .error (.internal "ledger full")

theorem logConstAnn_eqF (cf : BCfg K₀ K) (b : BSt K₀ K) (N : ℕ) (k : List ℤ) (κ : K) :
    logConstAnn cf b N k κ = logConstAnnF cf b N k κ (splitC cf (exOf cf.σ b.L) κ) := by
  rfl

/-! ## The pieces after the re-basing -/

theorem exOf_mapRebase (f : K → K) (σ : List K) (fd : List (ℕ × ℕ)) (L : List (LedgerE K)) :
    exOf σ (LedgerE.mapRebase f fd L) = exOf σ L := by
  unfold exOf
  rw [mapRebase_eq]
  generalize 0 = k
  induction L generalizing k with
  | nil => rfl
  | cons e L ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.filterMap_cons]
    cases e <;> simp only [LedgerE.reb] <;> rw [← ih (k + 1)] <;> rfl

theorem lgOf_mapRebase (f : K → K) (fd : List (ℕ × ℕ)) (L : List (LedgerE K)) :
    lgOf (LedgerE.mapRebase f fd L) = (lgOf L).map (fun p => (p.1, f p.2)) := by
  unfold lgOf
  rw [mapRebase_eq]
  generalize 0 = k
  induction L generalizing k with
  | nil => rfl
  | cons e L ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.filterMap_cons]
    cases e <;> simp only [LedgerE.reb, List.map_cons] <;> rw [ih (k + 1)] <;> rfl

/-- Exp coordinates (aligned with `ex`) scaled by their entries' divisors. -/
def scaleEx (fd : List (ℕ × ℕ)) (ex : List (ℕ × K)) (n : List ℤ) : List ℤ :=
  (ex.zip n).map (fun p => p.2 * ((lookD fd p.1.1 1 : ℕ) : ℤ)) ++ n.drop ex.length

theorem scaleEx_cons (fd : List (ℕ × ℕ)) (e : ℕ × K) (ex : List (ℕ × K)) (z : ℤ) (n : List ℤ) :
    scaleEx fd (e :: ex) (z :: n) = (z * ((lookD fd e.1 1 : ℕ) : ℤ)) :: scaleEx fd ex n := by
  simp [scaleEx]

theorem scaleEx_length (fd : List (ℕ × ℕ)) (ex : List (ℕ × K)) (n : List ℤ) :
    (scaleEx fd ex n).length = n.length := by
  simp [scaleEx]; omega

theorem find_zip_scaleEx (fd : List (ℕ × ℕ)) (i : ℕ) :
    ∀ (ex : List (ℕ × K)) (n : List ℤ),
      ((ex.zip (scaleEx fd ex n)).find? (·.1.1 = i)).map (·.2) =
        ((ex.zip n).find? (·.1.1 = i)).map (fun p => p.2 * ((lookD fd i 1 : ℕ) : ℤ))
  | [], _ => by simp [scaleEx]
  | _ :: _, [] => by simp [scaleEx]
  | e :: ex, z :: n => by
    rw [scaleEx_cons]
    simp only [List.zip_cons_cons, List.find?_cons]
    by_cases he : e.1 = i
    · simp [he]
    · simp only [he, decide_false]; exact find_zip_scaleEx fd i ex n

theorem find_zip_mapsnd {α : Type} (f : K → K) (i : ℕ) :
    ∀ (lg : List (ℕ × K)) (m : List α),
      (((lg.map fun p => (p.1, f p.2)).zip m).find? (·.1.1 = i)).map (·.2) =
        ((lg.zip m).find? (·.1.1 = i)).map (·.2)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | e :: lg, z :: m => by
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
    by_cases he : e.1 = i
    · simp [he]
    · simp only [he, decide_false]; exact find_zip_mapsnd f i lg m

theorem mem_exOf {σ : List K} {L : List (LedgerE K)} {x : ℕ × K} (hx : x ∈ exOf σ L) :
    ∃ i a, L[x.1]? = some (.expK i a) := by
  unfold exOf at hx
  obtain ⟨⟨e, j⟩, hej, hx⟩ := List.mem_filterMap.mp hx
  cases e with
  | logK => cases hx
  | expK i a =>
    simp only [Option.some.injEq] at hx
    subst hx
    obtain ⟨-, h2⟩ := List.mem_zipIdx hej
    simp only [Nat.sub_zero, zero_add] at h2
    exact ⟨i, a, by rw [List.getElem?_eq_getElem (show j < L.length from h2.1), ← h2.2]⟩

/-- **The placement after the re-basing**: log coordinates unchanged (their divisor is `1`), exp
coordinates scaled — `scaleV` of the old placement. -/
theorem placeC_mapRebase (fd : List (ℕ × ℕ)) (f : K → K) (lg ex : List (ℕ × K)) (lgm exm : List ℤ)
    (len : ℕ) (hlog1 : ∀ p ∈ lg, lookD fd p.1 1 = 1) :
    placeC (lg.map fun p => (p.1, f p.2)) ex lgm (scaleEx fd ex exm) len =
      scaleV fd (placeC lg ex lgm exm len) := by
  unfold placeC scaleV
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_zipIdx, zero_add]
  rw [find_zip_mapsnd f i lg lgm, find_zip_scaleEx fd i ex exm]
  cases hl : (lg.zip lgm).find? (·.1.1 = i) with
  | some q =>
    have hq := List.find?_some hl
    have hmem := List.mem_of_find?_eq_some hl
    simp only [decide_eq_true_eq] at hq
    have hD := hlog1 q.1 (List.of_mem_zip hmem).1
    rw [hq] at hD
    simp [hD]
  | none =>
    cases hx : (ex.zip exm).find? (·.1.1 = i) <;> simp

theorem scaleEx_zeros (fd : List (ℕ × ℕ)) (ex : List (ℕ × K)) :
    scaleEx fd ex (ex.map fun _ => (0 : ℤ)) = ex.map fun _ => 0 := by
  induction ex with
  | nil => rfl
  | cons e ex ih => rw [List.map_cons, scaleEx_cons, ih]; simp

theorem scaleEx_map_mul (fd : List (ℕ × ℕ)) (c : ℤ) :
    ∀ (ex : List (ℕ × K)) (n : List ℤ), scaleEx fd ex (n.map (c * ·)) = (scaleEx fd ex n).map (c * ·)
  | [], n => by simp [scaleEx]
  | _ :: _, [] => by simp [scaleEx]
  | e :: ex, z :: n => by
    rw [List.map_cons, scaleEx_cons, scaleEx_cons, scaleEx_map_mul fd c ex n, List.map_cons]; ring_nf

theorem scaleV_set (fd : List (ℕ × ℕ)) (l : List ℤ) (i : ℕ) (z : ℤ) (hD : lookD fd i 1 = 1) :
    scaleV fd (l.set i z) = (scaleV fd l).set i z := by
  unfold scaleV
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_set]
  split_ifs with hij
  · subst hij; rw [hD]; simp
  · rfl

theorem prodE_scaleEx (f : K → K) (hf : ∃ φ : K →+* K, ⇑φ = f) (fd : List (ℕ × ℕ)) :
    ∀ (ex : List (ℕ × K)) (n : List ℤ), (∀ e ∈ ex, f e.2 = e.2 ^ lookD fd e.1 1) →
      (ex.zip (scaleEx fd ex n)).foldr (fun en acc => zpowB en.1.2 en.2 * acc) 1 =
        f ((ex.zip n).foldr (fun en acc => zpowB en.1.2 en.2 * acc) 1)
  | [], n, _ => by obtain ⟨φ, rfl⟩ := hf; simp [scaleEx]
  | _ :: _, [], _ => by obtain ⟨φ, rfl⟩ := hf; simp [scaleEx]
  | e :: ex, z :: n, hσ => by
    rw [scaleEx_cons]
    simp only [List.zip_cons_cons, List.foldr_cons]
    rw [prodE_scaleEx f hf fd ex n (fun e' h' => hσ e' (List.mem_cons_of_mem _ h'))]
    obtain ⟨φ, rfl⟩ := hf
    rw [map_mul, zpowB_eq, zpowB_eq, map_zpow₀, hσ e List.mem_cons_self, ← zpow_natCast, ← zpow_mul,
      mul_comm (z : ℤ)]

theorem radProdK_ne_zero {n m : ℕ} (T : TowerK K n) (k : Fin n → ℤ) : radProdK k T.rad ≠ 0 := by
  unfold radProdK
  exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (TowerK.rad_specS T j).1

theorem kappa_ne_zero {n : ℕ} {T : TowerK K n} {v : LvlK K n} (hv : v ≠ 0) {N : ℕ} {k : Fin n → ℤ} {κ : K}
    (h : constOfK (npowB v N / radProdK k T.rad) = some κ) : κ ≠ 0 := by
  intro h0
  have hc := constOfK_spec h
  rw [h0, map_zero, eq_comm, div_eq_zero_iff, npowB_eq] at hc
  rcases hc with hc | hc
  · exact hv (pow_eq_zero_iff'.mp hc).1
  · exact radProdK_ne_zero (m := 0) T k hc

/-- **The split after the re-basing** (given the oracle's equivariance): the re-based constant, the
exp exponents scaled. -/
theorem splitC_mapRebase (cf : BCfg K₀ K) (f : K → K) (hf : ∃ φ : K →+* K, ⇑φ = f)
    (hinj : Function.Injective f) (fd : List (ℕ × ℕ)) (ex : List (ℕ × K))
    (hσ : ∀ e ∈ ex, f e.2 = e.2 ^ lookD fd e.1 1)
    (κ : K) (hsplit : cf.ops.splitSym (ex.map (·.2)) (f κ) =
      (cf.ops.splitSym (ex.map (·.2)) κ).map (fun r => (f r.1, scaleEx fd ex r.2))) :
    splitC cf ex (f κ) = (f (splitC cf ex κ).1, scaleEx fd ex (splitC cf ex κ).2) := by
  unfold splitC
  rw [hsplit]
  cases hs : cf.ops.splitSym (ex.map (·.2)) κ with
  | none => simp only [Option.map_none, Prod.mk.injEq, true_and]; exact (scaleEx_zeros fd ex).symm
  | some r =>
    obtain ⟨κ0, n⟩ := r
    simp only [Option.map_some]
    have hp := prodE_scaleEx f hf fd ex n hσ
    have hiff : ((scaleEx fd ex n).length = ex.length ∧
        f κ0 * (ex.zip (scaleEx fd ex n)).foldr (fun en acc => zpowB en.1.2 en.2 * acc) 1 = f κ) ↔
        (n.length = ex.length ∧ κ0 * (ex.zip n).foldr (fun en acc => zpowB en.1.2 en.2 * acc) 1 = κ) := by
      rw [scaleEx_length, hp]
      obtain ⟨φ, rfl⟩ := hf
      rw [← map_mul]
      exact and_congr_right fun _ => hinj.eq_iff
    by_cases hc : n.length = ex.length ∧ κ0 * (ex.zip n).foldr (fun en acc => zpowB en.1.2 en.2 * acc) 1 = κ
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc, scaleEx_zeros]

theorem anyW_mapRebase (f : K → K) (fd : List (ℕ × ℕ)) (anns : List (ℕ × AnnC K)) :
    (anns.map fun pa => (pa.1, AnnC.mapRebase f fd (LW.mapK f) pa.2)).any
      (fun pa => match pa.2 with | .genW .. => true | _ => false) =
    anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) := by
  induction anns with
  | nil => rfl
  | cons pa anns ih =>
    simp only [List.map_cons, List.any_cons, ih]
    obtain ⟨x, a⟩ := pa
    cases a <;> rfl

theorem mem_lgOf_log {L : List (LedgerE K)} {x : ℕ × K} (hx : x ∈ lgOf L) : isLogAt L x.1 = true := by
  unfold lgOf at hx
  obtain ⟨⟨e, j⟩, hej, hx⟩ := List.mem_filterMap.mp hx
  cases e with
  | expK => cases hx
  | logK i c bb ab =>
    simp only [Option.some.injEq] at hx
    subst hx
    obtain ⟨-, h2⟩ := List.mem_zipIdx hej
    simp only [Nat.sub_zero, zero_add] at h2
    simp [isLogAt, List.getElem?_eq_getElem (show j < L.length from h2.1), ← h2.2]

theorem lenOf_mapRebase (f : K → K) (fd : List (ℕ × ℕ)) (L : List (LedgerE K)) :
    (LedgerE.mapRebase f fd L).length = L.length := mapRebase_length f fd L

/-- **`logConstAnn` after the re-basing** (no witness generator; the split and the relation
equivariant): the re-based annotation, ledger and flag. -/
theorem logConstAnnF_mapRebase {cf : BCfg K₀ K} (hl : RebaseLawful cf) {fd : List (ℕ × ℕ)}
    {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K} {S : K × List ℤ}
    (hnoW : b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) = false)
    (hok : RebaseOK (rebaseMap cf fd) cf.σ fd b.L)
    (hlogN : ∀ r, logConstAnnF cf b N k κ S = .ok r → r.2.2 = true → lookD fd b.L.length 1 = 1)
    (hrel : relC cf ((lgOf b.L).map fun p => (p.1, rebaseMap cf fd p.2)) (rebaseMap cf fd S.1) =
      relC cf (lgOf b.L) S.1) :
    logConstAnnF cf (b.mapRebase cf fd) N k (rebaseMap cf fd κ)
        (rebaseMap cf fd S.1, scaleEx fd (exOf cf.σ b.L) S.2) =
      (logConstAnnF cf b N k κ S).map (fun r =>
        (AnnC.mapRebase (rebaseMap cf fd) fd (LW.mapK (rebaseMap cf fd)) r.1,
          LedgerE.mapRebase (rebaseMap cf fd) fd r.2.1, r.2.2)) := by
  have hψ := rebaseRH_coe cf hl fd
  have hinj : Function.Injective (rebaseMap cf fd) := rebaseMap_injective cf hl fd
  have h1 : rebaseMap cf fd 1 = 1 := by rw [← hψ, map_one]
  have hsq : ∀ x, rebaseMap cf fd x ^ 2 = 1 ↔ x ^ 2 = 1 := by
    intro x
    have e : rebaseMap cf fd x ^ 2 = rebaseMap cf fd (x ^ 2) := by rw [← hψ, map_pow]
    rw [e]
    exact ⟨fun h => hinj (h.trans h1.symm), fun h => by rw [h, h1]⟩
  have hone : ∀ x, rebaseMap cf fd x = 1 ↔ x = 1 :=
    fun x => ⟨fun h => hinj (h.trans h1.symm), fun h => by rw [h, h1]⟩
  have hlog1 : ∀ p ∈ lgOf b.L, lookD fd p.1 1 = 1 := fun p hp => lookD_log_one hok (mem_lgOf_log hp)
  obtain ⟨κ0, nE⟩ := S
  have hlogN' := hlogN
  unfold logConstAnnF
  simp only [mapRebase_anns, anyW_mapRebase, hnoW, Bool.false_eq_true, if_false, mapRebase_L,
    exOf_mapRebase, lgOf_mapRebase, lenOf_mapRebase, hone, hsq]
  simp only at hrel ⊢
  rw [hrel]
  by_cases hk1 : κ0 = 1
  · simp only [hk1, if_true, Except.map, AnnC.mapRebase, placeC_mapRebase fd _ _ _ _ _ _ hlog1]
  · simp only [hk1, if_false]
    by_cases hk2 : κ0 ^ 2 = 1
    · simp only [hk2, if_true, Except.map]
    · simp only [hk2, if_false]
      cases hr : relC cf (lgOf b.L) κ0 with
      | some rm =>
        obtain ⟨N2, m⟩ := rm
        simp only [Except.map, AnnC.mapRebase]
        rw [← scaleEx_map_mul, placeC_mapRebase fd _ _ _ _ _ _ hlog1]
      | none =>
        by_cases hJ : b.L.length < cf.J
        · have hD : lookD fd b.L.length 1 = 1 := hlogN' _ (by
            unfold logConstAnnF
            simp only [hnoW, Bool.false_eq_true, if_false, hk1, hk2, hr, hJ, if_true]; rfl) rfl
          simp only [hJ, if_true, Except.map, AnnC.mapRebase, mapRebase_append_single, LedgerE.reb, h1,
            List.length_append, List.length_singleton]
          rw [placeC_mapRebase fd _ _ _ _ _ _ hlog1, scaleV_set fd _ _ _ hD, lenOf_mapRebase]
        · simp only [hJ, if_false, Except.map]

theorem exOf_sigma {f : K → K} {σ : List K} {fd : List (ℕ × ℕ)} {L : List (LedgerE K)}
    (hok : RebaseOK f σ fd L) : ∀ e ∈ exOf σ L, f e.2 = e.2 ^ lookD fd e.1 1 := by
  intro e he
  unfold exOf at he
  obtain ⟨⟨x, j⟩, hxj, he⟩ := List.mem_filterMap.mp he
  cases x with
  | logK => cases he
  | expK i a =>
    simp only [Option.some.injEq] at he
    subst he
    obtain ⟨-, h2⟩ := List.mem_zipIdx hxj
    simp only [Nat.sub_zero, zero_add] at h2
    have hg : L[j]? = some (.expK i a) := by
      rw [List.getElem?_eq_getElem (show j < L.length from h2.1), ← h2.2]
    exact (hok j _ hg).2.1

theorem rec_npow_div (f : K → K) (hf : ∃ φ : K →+* K, ⇑φ = f) {n : ℕ} (T : TowerK K n) (v : LvlK K n)
    (N : ℕ) (k : Fin n → ℤ) :
    constOfK (npowB (LvlK.mapF f n v) N / radProdK k (TowerK.mapF f T).rad) =
      (constOfK (npowB v N / radProdK k T.rad)).map f := by
  obtain ⟨φ, rfl⟩ := hf
  have hrd : (TowerK.mapF φ T).rad = fun j => LvlK.mapF φ n (T.rad j) :=
    funext fun j => rad_mapK φ T j
  rw [hrd, ← radProdK_mapK, npowB_eq, npowB_eq, ← LvlK.mapRH_coe, ← map_pow, ← map_div₀,
    LvlK.mapRH_coe, constOfK_mapF]

/-- `logConstAnn`'s outputs (no witness generator): a log rewrite, and the ledger kept or extended
by one log entry (flagged new). -/
theorem logConstAnn_shape {cf : BCfg K₀ K} {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K}
    {a : AnnC K} {L' : List (LedgerE K)} {isNew : Bool}
    (hnoW : b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) = false)
    (h : logConstAnn cf b N k κ = .ok (a, L', isNew)) :
    (∃ N' k' m', a = .rwL N' k' m') ∧
      ((isNew = false ∧ L' = b.L) ∨ (isNew = true ∧ ∃ y, L' = b.L ++ [LedgerE.logK b.L.length 1 y false])) := by
  rw [logConstAnn_eqF] at h
  unfold logConstAnnF at h
  simp only [hnoW, Bool.false_eq_true, if_false] at h
  generalize splitC cf (exOf cf.σ b.L) κ = S at h
  obtain ⟨κ0, nE⟩ := S
  simp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
       exact ⟨⟨_, _, _, rfl⟩, .inl ⟨rfl, rfl⟩⟩)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
       exact ⟨⟨_, _, _, rfl⟩, .inr ⟨rfl, _, rfl⟩⟩)

theorem apply_fields_cp {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b b' : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)}
    {epos : List ℕ} {base : List (Piece K × Bool)}
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b') :
    visitC cf.σ L sub b.s p a = .ok b'.s ∧ b'.anns = b.anns ++ [(p, a)] ∧ b'.L = L := by
  unfold BSt.apply at h
  cases hv : visitC cf.σ L sub b.s p a with
  | error m => rw [hv] at h; cases h
  | ok s' => rw [hv] at h; cases h; exact ⟨rfl, rfl, rfl⟩

attribute [local irreducible] BSt.apply in
/-- **A log position's rewrite after the re-basing.** -/
theorem logRw_mapRebase {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {fd : List (ℕ × ℕ)} {b b1 : BSt K₀ K} {p : ℕ} {c : ExprK K}
    (hR : RebaseCtx cf sub) (hfdk : ∀ jd ∈ fd, jd.1 < cf.σ.length ∧ 0 < jd.2)
    (hreg : IsRegularTowerK b.s.T)
    (hnoW : b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) = false)
    (hok : RebaseOK (rebaseMap cf fd) cf.σ fd b.L)
    (hlogN : isLogAt b1.L b.L.length = true → lookD fd b.L.length 1 = 1)
    (hokN : isLogAt b1.L b.L.length = true →
      ∀ y, RebaseOK (rebaseMap cf fd) cf.σ fd (b.L ++ [LedgerE.logK b.L.length 1 y false]))
    (hmir : ∀ m ∈ b.m0, ∀ i, isLogAt m.2.2 i = true → isLogAt b.L i = true)
    (hmirlen : ∀ m ∈ b.m0, m.2.2.length = b.L.length)
    (hsplit : ∀ κ, κ ≠ 0 → cf.ops.splitSym ((exOf cf.σ b.L).map (·.2)) (rebaseMap cf fd κ) =
      (cf.ops.splitSym ((exOf cf.σ b.L).map (·.2)) κ).map
        (fun r => (rebaseMap cf fd r.1, scaleEx fd (exOf cf.σ b.L) r.2)))
    (hrel : ∀ κ0, relC cf ((lgOf b.L).map fun p => (p.1, rebaseMap cf fd p.2)) (rebaseMap cf fd κ0) =
      relC cf (lgOf b.L) κ0)
    (hv0 : ∀ v, b.s.get (posOf sub c) = some v → v ≠ 0)
    (h : bstep.logRw cf sub sub0 b p c = .go b1) :
    bstep.logRw cf sub sub0 (b.mapRebase cf fd) p c = .go (b1.mapRebase cf fd) := by
  obtain ⟨hl, hσJ, hsub⟩ := hR
  have hψ := rebaseRH_coe cf hl fd
  have hf : ∃ φ : K →+* K, ⇑φ = rebaseMap cf fd := ⟨_, hψ⟩
  have hinj : Function.Injective (rebaseMap cf fd) := rebaseMap_injective cf hl fd
  have hfd' : ∀ jd ∈ fd, jd.1 < cf.σ.length := fun jd h' => (hfdk jd h').1
  -- the log constant's annotation, re-based
  have hlc : ∀ N k κ, κ ≠ 0 → (∀ r, logConstAnn cf b N k κ = .ok r → r.2.2 = true →
      lookD fd b.L.length 1 = 1) → logConstAnn cf (b.mapRebase cf fd) N k (rebaseMap cf fd κ) =
      (logConstAnn cf b N k κ).map (fun r =>
        (AnnC.mapRebase (rebaseMap cf fd) fd (LW.mapK (rebaseMap cf fd)) r.1,
          LedgerE.mapRebase (rebaseMap cf fd) fd r.2.1, r.2.2)) := by
    intro N k κ hκ hp
    rw [logConstAnn_eqF, logConstAnn_eqF, mapRebase_L, exOf_mapRebase,
      splitC_mapRebase cf _ hf hinj fd _ (exOf_sigma hok) κ (hsplit κ hκ)]
    exact logConstAnnF_mapRebase hl hnoW hok
      (fun r hr hn => hp r (by rw [logConstAnn_eqF]; exact hr) hn) (hrel _)
  obtain ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, base⟩ := b
  have hlc' := hlc
  rw [show BSt.mapRebase cf fd ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, base⟩ =
      ⟨⟨n, TowerK.mapF (rebaseMap cf fd) T,
        val.map (fun pv => (pv.1, LvlK.mapF (rebaseMap cf fd) n pv.2)), sh.map (rebaseMap cf fd)⟩,
        anns.map (fun pa => (pa.1, AnnC.mapRebase (rebaseMap cf fd) fd (LW.mapK (rebaseMap cf fd)) pa.2)),
        LedgerE.mapRebase (rebaseMap cf fd) fd L, epos, isExp, gpos, ev,
        m0.map (fun m => (m.1, m.2.1.map (fun pa => (pa.1, AnnC.mapRebase id fd id pa.2)),
          LedgerE.mapRebase id fd m.2.2)),
        base.map fun pc => (⟨pc.1.1, PolyLv.mapF (rebaseMap cf fd) pc.1.1 pc.1.2⟩, pc.2)⟩ from rfl] at hlc' ⊢
  unfold bstep.logRw at h ⊢
  try dsimp only at h ⊢
  rw [rec_get (rebaseMap cf fd) n T val sh]
  cases hv : StC.get ⟨n, T, val, sh⟩ (posOf sub c) with
  | none => simp only [hv] at h; cases h
  | some v =>
    simp only [hv] at h
    simp only [Option.map_some]
    have hspan := rec_spanQS_wlog (rebaseMap cf fd) hf T hreg v
    split
    · rename_i hs'
      have hs : spanQS T.w (T.D v / v) = none := hspan.symm.trans hs'
      simp only [hs] at h; cases h
    rename_i r hs'
    have hs : spanQS T.w (T.D v / v) = some r := hspan.symm.trans hs'
    simp only [hs] at h
    simp only [rec_npow_div (rebaseMap cf fd) hf T v]
    cases hq : constOfK (npowB v (denL r) / radProdK (vecOf (List.map (fun j => ((denL r : ℚ) * r j).num)
        (List.finRange n)) n) T.rad) with
    | none => simp only [hq] at h; cases h
    | some κ =>
      simp only [hq] at h
      simp only [Option.map_some]
      cases hc : logConstAnn cf ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, base⟩ (denL r)
          (List.map (fun j => ((denL r : ℚ) * r j).num) (List.finRange n)) κ with
      | error w => simp only [hc] at h; cases h
      | ok res =>
        obtain ⟨a, L', isNew⟩ := res
        simp only [hc] at h
        have hb1L : b1.L = L' := (apply_fields_cp h).2.2
        obtain ⟨⟨N', k', m', rfl⟩, hsh⟩ := logConstAnn_shape hnoW hc
        have hlogb1 : isNew = true → isLogAt b1.L L.length = true := by
          intro hn
          rcases hsh with ⟨hf', -⟩ | ⟨-, y, rfl⟩
          · rw [hn] at hf'; cases hf'
          · rw [hb1L]; simp [isLogAt]
        rw [hlc' _ _ _ (kappa_ne_zero (hv0 v ‹_›) hq) (fun r' hr' hn' => by
          rw [hc] at hr'; cases hr'; exact hlogN (hlogb1 hn')), hc]
        simp only [Except.map]
        have hokL' : RebaseOK (rebaseMap cf fd) cf.σ fd L' := by
          rcases hsh with ⟨-, rfl⟩ | ⟨hn, y, rfl⟩
          · exact hok
          · exact hokN (hlogb1 hn) y
        have hok0 : ∀ x ∈ (do
            let L0 ← Option.map (fun x => x.2.2) m0
            if isNew = true then do
                let v0 ← BSt.get0 (⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, base⟩ : BSt K₀ K)
                  (posOf sub c)
                let m0_1 ← m0
                if h : m0_1.1.n = n then do
                    let κ0 ← constOfK (npowB v0 (denL r) / radProdK (vecOf (List.map
                      (fun j => ((denL r : ℚ) * r j).num) (List.finRange n)) n) (h ▸ m0_1.1.T.rad))
                    pure (AnnC.rwL N' k' m', L0 ++ [LedgerE.logK L0.length 1 κ0 false])
                  else none
              else pure (AnnC.rwL N' k' m', L0) : Option (AnnC K₀ × List (LedgerE K₀))),
            RebaseOK (RingHom.id K₀) (List.replicate cf.J 0) fd x.2 := by
          intro x hx
          cases m0 with
          | none => simp at hx
          | some m =>
            have hlen := hmirlen m rfl
            have hlogm := hmir m rfl
            have hd := lookD_pos fd (fun jd h' => (hfdk jd h').2)
            rw [Option.mem_def] at hx
            cases isNew
            · simp only [Option.map_some, bind, Option.bind, pure, Bool.false_eq_true, if_false,
                Option.some.injEq] at hx
              subst hx
              exact rebaseOK_mirror cf.J fd _ hd (fun i hi => lookD_log_one hok (hlogm i hi))
            · simp only [Option.map_some, bind, Option.bind, pure, if_true] at hx
              split at hx
              · cases hx
              · split at hx
                · beta_reduce at hx
                  split at hx
                  · cases hx
                  · simp only [Option.some.injEq] at hx
                    subst hx
                    refine rebaseOK_mirror cf.J fd _ hd (fun i hi => ?_)
                    by_cases hil : i < m.2.2.length
                    · rw [isLogAt_append_lt' hil] at hi
                      exact lookD_log_one hok (hlogm i hi)
                    · have : i = m.2.2.length := by
                        by_contra hne
                        simp only [isLogAt] at hi
                        rw [List.getElem?_eq_none (by simp; omega)] at hi
                        cases hi
                      rw [this, hlen]; exact hlogN (hlogb1 rfl)
                · cases hx
        convert apply_mapRebase (b := ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, base⟩)
          ⟨hl, hσJ, hsub⟩ hokL' hok0 hfd' h using 2
        all_goals first | rfl | skip
        · cases m0 with
          | none => rfl
          | some m =>
            have hlen := hmirlen m rfl
            cases isNew
            · simp [AnnC.mapRebase, pure]
            · simp only [Option.map_some, bind, Option.bind, BSt.get0, if_true, pure]
              split
              · rename_i hx; simp [hx]
              · rename_i v0 hx
                simp only [hx]
                split
                · rename_i hn'
                  cases hX : constOfK (npowB v0 (denL r) / radProdK (vecOf (List.map
                      (fun j => ((denL r : ℚ) * r j).num) (List.finRange n)) n) (hn' ▸ m.1.T.rad)) with
                  | none => rfl
                  | some κ0 =>
                    simp only [AnnC.mapRebase, mapRebase_append_single, LedgerE.reb, mapRebase_length, id,
                      Option.map_some]
                · rfl
        · rw [mapRebase_length]

end Risch.TB
