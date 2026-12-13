import Risch.S2b.SplitOK

/-!
# ADR 0064 N1-S4: the split's check, its tools

How the run's check reads the split's witnesses: a `WP` without `T` exponents evaluates to `wpEmb`
(`evalW_TZ`); the run's symbols are `fv (symVar k j)` (`symsFQ_getD`); a generator's monomial is its
`thetaExp` monomial in the dependent symbols (`thetaExp_mono`); so `backW` (`T_g ↦ θ_g`) reads a `WP`
at `T_g ↦ θ_g` (`backW_emb`).
-/

namespace Risch.S2b.RadDyn
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I
variable {m : ℕ} {D : List ℕ} {n : ℕ}

theorem monE_congr {R : Type} [CommRing R] (v v' : ℕ → R) :
    ∀ (i : ℕ) (e : List ℕ), (∀ j < e.length, e.getD j 0 ≠ 0 → v (i + j) = v' (i + j)) →
      monE v i e = monE v' i e
  | _, [], _ => rfl
  | i, a :: e, h => by
    simp only [monE]
    rw [monE_congr v v' (i + 1) e fun j hj hne => by
      have := h (j + 1) (by simp; omega) (by simpa using hne)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this]
    by_cases ha : a = 0
    · subst ha; simp
    · rw [show v i = v' i from by simpa using h 0 (by simp) (by simpa using ha)]

/-- A pair without `T` exponents evaluates to `wpEmb` at any `T` values. -/
theorem evalW_TZ (vals : ℕ → LvlK (FQ m) n)
    (hv : ∀ i < D.length, vals i = embVals (m := m) D n i) {p : WP m D n} (hp : TZ p) :
    evalW (LvlK.mapRH (subD m D).subtype n) vals p = wpEmb p := by
  rw [wpEmb_eq_evalW]
  unfold evalW
  congr 1
  refine List.map_congr_left fun t ht => ?_
  congr 1
  refine monE_congr _ _ 0 t.1 fun j hj hne => ?_
  rw [Nat.zero_add]
  by_cases hjD : j < D.length
  · exact hv j hjD
  · exact absurd (hp t ht j (by omega)) hne

/-- The run's symbols: `σ_j = fv (symVar k j)`. -/
theorem symsFQ_getD (k J j : ℕ) : (symsFQ k J).getD j 0 = fv (m := k + J) (symVar k j) := by
  unfold symsFQ fv symVar
  by_cases hj : j < J
  · rw [List.getD_eq_getElem _ _ (by simpa using hj)]
    rw [dif_pos (show k + 1 + j < k + J + 1 by omega)]
    simp [show k + 1 + j ≤ k + J by omega]
  · rw [List.getD_eq_default _ _ (by simpa using hj)]
    simp [show ¬ (k + 1 + j < k + J + 1) by omega]

/-- **A generator's monomial is its `thetaExp` monomial** in the dependent symbols (its exponents sit
only on exp entries with a dependent index, `RadGen.check`). -/
theorem thetaExp_mono (k J : ℕ) (Lg : List (LedgerE (FQ (k + J)))) (rc : RadCert) (g : RadGen)
    (hus : ∀ eu ∈ Lg.zip g.us, eu.2 = 0 ∨ (eu.1.idx ∈ rc.dep ∧ ∃ i a, eu.1 = .expK i a)) :
    monL ((rc.dep.map (symVar k)).map (fv (m := k + J)))
      (thetaExp Lg rc (rc.dep.map (symVar k)) rc.dep g) = g.mono (symsFQ k J) Lg := by
  unfold thetaExp RadGen.mono
  set vs := (rc.dep.map (symVar k)).map (fv (m := k + J)) with hvs
  have key : ∀ (l : List (LedgerE (FQ (k + J)) × ℕ)) (e : List ℕ), e.length = rc.dep.length →
      (∀ eu ∈ l, eu.2 = 0 ∨ (eu.1.idx ∈ rc.dep ∧ ∃ i a, eu.1 = .expK i a)) →
      monL vs (l.foldl (fun e eu => if eu.2 = 0 then e else
        match rc.dep.idxOf? eu.1.idx with
        | some i => e.modify i (· + eu.2)
        | none => e) e) = monL vs e * l.foldr (fun eu acc => eu.1.b (symsFQ k J) ^ eu.2 * acc) 1 := by
    intro l
    induction l with
    | nil => intro e _ _; simp
    | cons eu l ih =>
      intro e he hl
      rw [List.foldl_cons, List.foldr_cons]
      rcases hl eu List.mem_cons_self with h0 | ⟨hmem, i, a, hea⟩
      · rw [if_pos h0, ih e he fun x hx => hl x (List.mem_cons_of_mem _ hx), h0, pow_zero, one_mul]
      · by_cases h0 : eu.2 = 0
        · rw [if_pos h0, ih e he fun x hx => hl x (List.mem_cons_of_mem _ hx), h0, pow_zero, one_mul]
        rw [if_neg h0]
        obtain ⟨pos, hpos⟩ : ∃ pos, rc.dep.idxOf? eu.1.idx = some pos := by
          cases h : rc.dep.idxOf? eu.1.idx with
          | some pos => exact ⟨pos, rfl⟩
          | none => rw [List.idxOf?_eq_none_iff] at h; exact absurd hmem h
        have hlt : pos < rc.dep.length := (List.idxOf?_eq_some_iff.mp hpos).1
        have hdp : rc.dep[pos] = eu.1.idx := (List.idxOf?_eq_some_iff.mp hpos).2.1
        simp only [hpos]
        rw [ih _ (by simp [he]) fun x hx => hl x (List.mem_cons_of_mem _ hx),
          monL_modify vs e pos eu.2 (by simp [hvs]; omega) (by omega)]
        have hb : eu.1.b (symsFQ k J) = vs.getD pos 1 := by
          rw [hea, LedgerE.b, symsFQ_getD, hvs, List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_map]
          rw [hdp, hea]; rfl
        rw [hb]; ring
  have h1 := key (Lg.zip g.us) (List.replicate (rc.dep.map (symVar k)).length 0) (by simp) hus
  rw [show List.replicate (rc.dep.map (symVar k)).length 0 = List.replicate vs.length 0 by simp [hvs],
    monL_replicate, one_mul] at h1
  rw [show List.replicate (rc.dep.map (symVar k)).length 0 = List.replicate vs.length 0 by simp [hvs]]
  convert h1 using 3

theorem monL_zipWith_add {R : Type*} [CommMonoid R] : ∀ (vs : List R) (a b : List ℕ),
    a.length = b.length → monL vs (List.zipWith (· + ·) a b) = monL vs a * monL vs b
  | [], _, _, _ => by simp [monL]
  | _ :: _, [], [], _ => by simp [monL]
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | v :: vs, x :: a, y :: b, h => by
    have := monL_zipWith_add vs a b (by simpa using h)
    simp only [monL, List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.prod_cons,
      pow_add] at this ⊢
    rw [this]; ac_rfl

theorem monL_map_mul {R : Type*} [CommMonoid R] : ∀ (vs : List R) (a : List ℕ) (c : ℕ),
    monL vs (a.map (· * c)) = monL vs a ^ c
  | [], _, _ => by simp [monL]
  | _ :: _, [], _ => by simp [monL]
  | v :: vs, x :: a, c => by
    have := monL_map_mul vs a c
    simp only [monL, List.map_cons, List.zip_cons_cons, List.prod_cons, pow_mul] at this ⊢
    rw [this, mul_pow]

theorem foldl_length_eq {α : Type*} (f : List ℕ → α → List ℕ) (hf : ∀ e x, (f e x).length = e.length) :
    ∀ (l : List α) (e : List ℕ), (l.foldl f e).length = e.length
  | [], _ => rfl
  | x :: l, e => by rw [List.foldl_cons, foldl_length_eq f hf l, hf]

theorem thetaExp_length (Lg : List (LedgerE (FQ m))) (rc : RadCert) (D dep : List ℕ) (g : RadGen) :
    (thetaExp Lg rc D dep g).length = D.length := by
  unfold thetaExp
  refine (foldl_length_eq _ ?_ _ _).trans (by simp)
  intro e eu
  split_ifs
  · rfl
  · split <;> simp

theorem cst_prod_map (n : ℕ) {α : Type*} (f : α → FQ m) : ∀ l : List α,
    LvlK.cst n ((l.map f).prod) = (l.map fun a => LvlK.cst n (f a)).prod
  | [] => map_one _
  | a :: l => by
    simp only [List.map_cons, List.prod_cons]
    rw [← cst_prod_map n f l]
    exact map_mul _ _ _

section Th
variable (k J : ℕ) (Lg : List (LedgerE (FQ (k + J)))) (rc : RadCert)

/-- The values reading a `WP` over `D ++ T` in the full tower: `σ_v ↦ fvar v`, `T_g ↦ θ_g`. -/
noncomputable def thVals (n : ℕ) : ℕ → LvlK (FQ (k + J)) n := fun i =>
  if i < rc.dep.length then LvlK.cst n (fv (symVar k (rc.dep.getD i 0)))
  else LvlK.cst n ((rc.gens.getD (i - rc.dep.length) ⟨[], 0, []⟩).mono (symsFQ k J) Lg)

theorem thVals_D (n i : ℕ) (hi : i < (rc.dep.map (symVar k)).length) :
    thVals k J Lg rc n i = embVals (m := k + J) (rc.dep.map (symVar k)) n i := by
  simp only [List.length_map] at hi
  simp [thVals, embVals, hi, List.getD_eq_getElem _ _ hi]

theorem monE_thVals_T (n : ℕ) : ∀ (g0 : ℕ) (eT : List ℕ), g0 + eT.length ≤ rc.gens.length →
    monE (thVals k J Lg rc n) (rc.dep.length + g0) eT =
      (((rc.gens.drop g0).zip eT).map fun ge => LvlK.cst n (ge.1.mono (symsFQ k J) Lg) ^ ge.2).prod
  | _, [], _ => by simp [monE]
  | g0, a :: eT, hl => by
    have hg : g0 < rc.gens.length := by simp at hl; omega
    rw [monE, show rc.dep.length + g0 + 1 = rc.dep.length + (g0 + 1) by omega,
      monE_thVals_T n (g0 + 1) eT (by simp at hl; omega)]
    have hv : thVals k J Lg rc n (rc.dep.length + g0) =
        LvlK.cst n (rc.gens[g0].mono (symsFQ k J) Lg) := by
      simp [thVals, List.getElem?_eq_getElem hg]
    rw [hv, List.drop_eq_getElem_cons hg]
    simp only [List.zip_cons_cons, List.map_cons, List.prod_cons]

theorem monL_foldl_theta (hus : ∀ g ∈ rc.gens, ∀ eu ∈ Lg.zip g.us,
      eu.2 = 0 ∨ (eu.1.idx ∈ rc.dep ∧ ∃ i a, eu.1 = .expK i a)) :
    ∀ (l : List (RadGen × ℕ)) (e : List ℕ), e.length = rc.dep.length → (∀ ge ∈ l, ge.1 ∈ rc.gens) →
      monL ((rc.dep.map (symVar k)).map (fv (m := k + J))) (l.foldl (fun e ge =>
        List.zipWith (· + ·) e ((thetaExp Lg rc (rc.dep.map (symVar k)) rc.dep ge.1).map (· * ge.2))) e) =
      monL ((rc.dep.map (symVar k)).map (fv (m := k + J))) e *
        (l.map fun ge => ge.1.mono (symsFQ k J) Lg ^ ge.2).prod
  | [], e, _, _ => by simp
  | ge :: l, e, he, hl => by
    have hlen : (thetaExp Lg rc (rc.dep.map (symVar k)) rc.dep ge.1).length = rc.dep.length := by
      rw [thetaExp_length]; simp
    rw [List.foldl_cons, monL_foldl_theta hus l _ (by simp [he, hlen]) fun x hx => hl x (List.mem_cons_of_mem _ hx),
      monL_zipWith_add _ _ _ (by simp [he, hlen]), monL_map_mul,
      thetaExp_mono k J Lg rc ge.1 (hus ge.1 (hl ge List.mem_cons_self))]
    simp only [List.map_cons, List.prod_cons]
    ring

/-- **`backW` reads a `WP` at `T_g ↦ θ_g`.** -/
theorem backW_emb (hus : ∀ g ∈ rc.gens, ∀ eu ∈ Lg.zip g.us,
      eu.2 = 0 ∨ (eu.1.idx ∈ rc.dep ∧ ∃ i a, eu.1 = .expK i a)) {n : ℕ}
    {p : WP (k + J) (rc.dep.map (symVar k)) n}
    (hp : WfV ((rc.dep.map (symVar k)).length + rc.gens.length) p) :
    RDE.emb (backW Lg rc rc.dep p) =
      evalW (LvlK.mapRH (subD (k + J) (rc.dep.map (symVar k))).subtype n) (thVals k J Lg rc n) p := by
  set D := rc.dep.map (symVar k) with hD
  show wpEmb (WP.norm _) = _
  rw [wpEmb_eq_evalW, evalW_norm, ← wpEmb_eq_evalW]
  unfold wpEmb evalW
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have hlt := hp t ht
  have hmon : ∀ e : List ℕ, ((D.zip e).map fun ve =>
      (if h : ve.1 < k + J + 1 then FQ.fvar (k + J) ⟨ve.1, h⟩ else 0) ^ ve.2).prod =
        monL (D.map (fv (m := k + J))) e := fun e => by
    simp only [monL, List.zip_map_left, List.map_map]; rfl
  simp only [Function.comp_apply]
  have htk : (t.1.take D.length).length = rc.dep.length := by
    simp only [List.length_take, hlt, hD, List.length_map]; omega
  have hdr : (t.1.drop D.length).length = rc.gens.length := by
    simp only [List.length_drop, hlt, hD, List.length_map]; omega
  rw [hmon, monL_foldl_theta k J Lg rc hus _ _ htk
    (fun ge hge => (List.of_mem_zip hge).1)]
  rw [show t.1 = t.1.take D.length ++ t.1.drop D.length from (List.take_append_drop _ _).symm]
  rw [monE_append, List.take_append_drop]
  have h1 : monE (thVals k J Lg rc n) 0 (t.1.take D.length) =
      LvlK.cst n (monL (D.map (fv (m := k + J))) (t.1.take D.length)) := by
    rw [monE_congr _ (embVals (m := k + J) D n) 0 _ fun j hj _ => by
      rw [Nat.zero_add]; exact thVals_D k J Lg rc n j (by rw [htk] at hj; simpa [hD] using hj)]
    rw [monE_embVals, List.drop_zero]
  have h2 : monE (thVals k J Lg rc n) (0 + (t.1.take D.length).length) (t.1.drop D.length) =
      (((rc.gens.drop 0).zip (t.1.drop D.length)).map fun ge =>
        LvlK.cst n (ge.1.mono (symsFQ k J) Lg) ^ ge.2).prod := by
    rw [show 0 + (t.1.take D.length).length = rc.dep.length + 0 by rw [htk]; omega]
    exact monE_thVals_T k J Lg rc n 0 _ (by rw [hdr]; omega)
  rw [h1, h2, List.drop_zero, LvlK.mapRH_coe, map_mul, cst_prod_map]
  simp only [Function.comp_apply, map_pow]
  ring

end Th

/-! ## If the split succeeds, the run's check passes -/

theorem boxIdx_head : ∀ ns : List ℕ, (∀ x ∈ ns, 0 < x) →
    boxIdx ns = List.replicate ns.length 0 :: (boxIdx ns).tail
  | [], _ => by simp [boxIdx]
  | a :: ns, h => by
    have ha : 0 < a := h a List.mem_cons_self
    have ih := boxIdx_head ns fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    simp only [boxIdx, List.range_succ_eq_map, List.flatMap_cons, List.length_cons,
      List.replicate_succ]
    rw [ih]
    simp

theorem backW_keys (Lg : List (LedgerE (FQ m))) (rc : RadCert) (dep : List ℕ) {V : ℕ}
    (hV : D.length ≤ V) {p : WP m D n} (hp : WfV V p) :
    ∀ t ∈ backW Lg rc dep p, t.1.length = D.length := by
  intro u hu
  obtain ⟨v, hv, hvu⟩ := keys_norm hu
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
  rw [← hvu]
  have hlen := hp t ht
  have key : ∀ (l : List (RadGen × ℕ)) (e : List ℕ), e.length = D.length →
      (l.foldl (fun e ge => List.zipWith (· + ·) e ((thetaExp Lg rc D dep ge.1).map (· * ge.2))) e).length =
        D.length := by
    intro l; induction l with
    | nil => intro e he; exact he
    | cons x l ih => intro e he; rw [List.foldl_cons]; exact ih _ (by simp [he, thetaExp_length])
  exact key _ _ (by simp [List.length_take]; omega)

theorem kfv_of_toKF {rep : FQRep} {y : FQ m} {c : ↥(subD m D)} (h : toKF rep D y = some c) :
    (kfv rep D y : FQ m) = y := by
  unfold kfv; rw [h]; exact toKF_coe h

/-- Re-indexing a sum over `zipIdx`, when the index is read only through `l`. -/
theorem sum_zipIdx_zip {α β R : Type*} [AddCommMonoid R] (F : α → ℕ → β → R) (F' : α → β → R) :
    ∀ (l : List α) (hs : List β) (i0 : ℕ), (∀ i (hi : i < l.length), ∀ b, F l[i] (i0 + i) b = F' l[i] b) →
      (((l.zipIdx i0).zip hs).map fun gh => F gh.1.1 gh.1.2 gh.2).sum =
        ((l.zip hs).map fun gh => F' gh.1 gh.2).sum
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | a :: l, b :: hs, i0, h => by
    simp only [List.zipIdx_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [sum_zipIdx_zip F F' l hs (i0 + 1) fun i hi b => by
      have := h (i + 1) (by simp; omega) b
      simpa [show i0 + (i + 1) = i0 + 1 + i by omega] using this]
    have := h 0 (by simp) b
    simp only [List.getElem_cons_zero, Nat.add_zero] at this
    rw [this]

theorem zip_take_length {α β : Type*} : ∀ (a : List α) (b : List β), a.zip (b.take a.length) = a.zip b
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: a, y :: b => by simp [zip_take_length a b]

theorem wpEmb_take (p : WP m D n) :
    RDE.emb (p.map fun t => (t.1.take D.length, t.2)) = wpEmb p := by
  unfold RDE.emb wpEmb
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  congr 3
  rw [zip_take_length]

section Main
variable {k J : ℕ}

theorem depFree_toKF {rep : FQRep} {dep : List ℕ} {x : FQ (k + J)} (h : depFree rep k dep x = true) :
    ∃ c, toKF (fun {n} y => repCanon y) (dep.map (symVar k)) x = some c := by
  have hall : ∀ v ∈ dep.map (symVar k), freeOfVar canonRep v x = true := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact List.all_eq_true.mp h j hj
  unfold toKF
  split_ifs with h'
  · exact ⟨_, rfl⟩
  · exact absurd hall h'

/-- **If the split succeeds, the run's check of it passes.** -/
theorem splitFrom_check (rep' : FQRep) (Lg : List (LedgerE (FQ (k + J)))) (rc : RadCert)
    (hrc : rc.check rep' k (symsFQ k J) Lg = true)
    {A B : WP (k + J) (rc.dep.map (symVar k)) n}
    (hAw : WfV ((rc.dep.map (symVar k)).length + rc.gens.length) A)
    (hBw : WfV ((rc.dep.map (symVar k)).length + rc.gens.length) B)
    (hAz : ZeroAt (fun j => (rc.dep.map (symVar k)).length ≤ j) A)
    (hBz : ZeroAt (fun j => (rc.dep.map (symVar k)).length ≤ j) B)
    (hB0 : wpEmb B ≠ 0) {top : LvlK (FQ (k + J)) n} (htop : top = wpEmb A / wpEmb B)
    {sc : SplitCertR (k + J) n} (h : splitFrom k (symsFQ k J) Lg rc A B = some sc) :
    sc.check k (symsFQ k J) Lg rc top = true := by
  set V := (rc.dep.map (symVar k)).length + rc.gens.length with hV
  have hDl : (rc.dep.map (symVar k)).length = rc.ders.length := by simp [RadCert.dep]
  simp only [RadCert.check, Bool.and_eq_true, List.all_eq_true] at hrc
  obtain ⟨⟨⟨-, hg⟩, hd⟩, -⟩ := hrc
  have hgc : ∀ g ∈ rc.gens, 2 ≤ g.n ∧ (∀ eu ∈ Lg.zip g.us,
      eu.2 = 0 ∨ (eu.1.idx ∈ rc.dep ∧ ∃ i a, eu.1 = .expK i a)) ∧
      depFree rep' k rc.dep (freeMono (symsFQ k J) Lg g.ns) = true := by
    intro g hgm
    have := hg g hgm
    simp only [RadGen.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨⟨⟨⟨h2, -⟩, hus⟩, -⟩, -⟩, hdf⟩ := this
    refine ⟨h2, fun eu heu => ?_, hdf⟩
    rcases Bool.or_eq_true_iff.mp (hus eu heu) with h0 | h1
    · exact Or.inl (by simpa using h0)
    · right
      rw [Bool.and_eq_true] at h1
      refine ⟨List.contains_iff_mem.mp h1.1, ?_⟩
      revert h1; rcases eu.1 with ⟨i, c, b, ab⟩ | ⟨i, a⟩ <;> intro h1
      · simp at h1
      · exact ⟨i, a, rfl⟩
  have hdc : ∀ d ∈ rc.ders, d.cs.length = rc.gens.length ∧
      depFree rep' k rc.dep (freeMono (symsFQ k J) Lg d.ms) = true := by
    intro d hdm
    have := hd d hdm
    simp only [RadDer.check, Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.1.1.1, this.2⟩
  have hgn : ∀ g ∈ rc.gens, 0 < g.n := fun g hgm => by have := (hgc g hgm).1; omega
  unfold splitFrom at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, z, -, ⟨fd, hs', ks'⟩, hdd, hrest⟩ := h
  split_ifs at hrest with hguard
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrest
  obtain ⟨⟨fs, hs, ks⟩, hr, rfl⟩ := hrest
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, not_or, not_exists, not_and,
    not_not] at hguard
  obtain ⟨htail, hn0⟩ := hguard
  -- the multiplier's numerator `Z_D`
  set ZT : WP (k + J) (rc.dep.map (symVar k)) n := WP.norm ((boxIdx (rc.gens.map (·.n))).zip z |>.map fun ez =>
    (List.replicate (rc.dep.map (symVar k)).length 0 ++ ez.1, ez.2)) with hZT
  have hZTw : WfV V ZT := by
    refine wf_norm fun t ht => ?_
    obtain ⟨ez, hez, rfl⟩ := List.mem_map.mp ht
    have := ((mem_boxIdx _ _).mp (List.of_mem_zip hez).1).1
    simp [this, hV]
  set ZD : WP (k + J) (rc.dep.map (symVar k)) n := (backW Lg rc rc.dep ZT).map fun t => (t.1 ++ List.replicate rc.gens.length 0, t.2)
    with hZD
  have hZDk := backW_keys Lg rc rc.dep (D := rc.dep.map (symVar k)) (V := V) (by omega) hZTw
  have hZDw : WfV V ZD := by
    intro t ht; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; simp [hZDk u hu, hV]
  have hZDz : TZ ZD := by
    intro t ht j hj; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    show (u.1 ++ List.replicate rc.gens.length 0).getD j 0 = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hZDk u hu]; exact hj)]
    simp only [List.getElem?_replicate]; split_ifs <;> rfl
  -- the evaluation
  set c := LvlK.mapRH (subD (k + J) (rc.dep.map (symVar k))).subtype n with hc
  set vals := thVals k J Lg rc n with hvals
  have hvD : ∀ i < (rc.dep.map (symVar k)).length, vals i = embVals (m := k + J) (rc.dep.map (symVar k)) n i := fun i hi => thVals_D k J Lg rc n i hi
  obtain ⟨d1, d2, d3, d4, d5, dE⟩ := reduceW_spec c vals _ _ _ rc (by omega) hgn (wf_mul hBw hZDw) hdd
  obtain ⟨r1, r2, r3, r4, r5, rE⟩ := reduceW_spec c vals _ _ _ rc (by omega) hgn (wf_mul hZDw hAw) hr
  -- the relation sums, as the check writes them
  have hθ : ∀ i (hi : i < rc.gens.length), vals ((rc.dep.map (symVar k)).length + i) = LvlK.cst n (rc.gens[i].mono (symsFQ k J) Lg) := by
    intro i hi
    have h1 : ¬ ((rc.dep.map (symVar k)).length + i < rc.dep.length) := by simp
    simp only [hvals, thVals, h1, ↓reduceIte, show (rc.dep.map (symVar k)).length + i - rc.dep.length = i by simp,
      List.getD_eq_getElem _ _ hi]
  have hσv : ∀ i (hi : i < rc.ders.length), vals i = LvlK.cst n ((symsFQ k J).getD rc.ders[i].j 0) := by
    intro i hi
    have h1 : i < rc.dep.length := by simp [RadCert.dep]; exact hi
    simp only [hvals, thVals]
    rw [if_pos h1, symsFQ_getD, List.getD_eq_getElem _ _ h1]
    simp [RadCert.dep]
  have hcw : ∀ x, (∃ c', toKF (fun {n} y => repCanon y) (rc.dep.map (symVar k)) x = some c') →
      c (LvlK.cst n (kfv (fun {n} y => repCanon y) (rc.dep.map (symVar k)) x)) = LvlK.cst n x := by
    rintro x ⟨c', hc'⟩
    rw [hc, LvlK.mapRH_cst]
    exact congrArg _ (kfv_of_toKF hc')
  have hmono : ∀ e : List ℕ, e.length = rc.gens.length → monE vals (rc.dep.map (symVar k)).length e =
      ((rc.gens.zip e).map fun ge => LvlK.cst n (ge.1.mono (symsFQ k J) Lg) ^ ge.2).prod := by
    intro e he
    have := monE_thVals_T k J Lg rc n 0 e (by omega)
    simpa using this
  have hrels : ∀ (hs ks : List (WP (k + J) (rc.dep.map (symVar k)) n)), (∀ x ∈ hs, WfV V x) → (∀ x ∈ ks, WfV V x) →
      ((rc.gens.zipIdx.zip hs).map fun gh => (vals ((rc.dep.map (symVar k)).length + gh.1.2) ^ gh.1.1.n -
        c (LvlK.cst n (kfv (fun {n} y => repCanon y) (rc.dep.map (symVar k)) (freeMono (symsFQ k J) Lg gh.1.1.ns)))) *
          evalW c vals gh.2).sum +
      ((rc.ders.zipIdx.zip ks).map fun dk => (vals dk.1.2 -
        c (LvlK.cst n (kfv (fun {n} y => repCanon y) (rc.dep.map (symVar k)) (freeMono (symsFQ k J) Lg dk.1.1.ms))) *
          monE vals (rc.dep.map (symVar k)).length ((List.range rc.gens.length).map fun g => dk.1.1.cs.getD g 0)) *
        evalW c vals dk.2).sum =
      rels (symsFQ k J) Lg rc ((hs.map (backW Lg rc rc.dep)).map RDE.emb)
        ((ks.map (backW Lg rc rc.dep)).map RDE.emb) := by
    intro hs ks hhs hks
    unfold rels
    simp only [List.map_map, List.zip_map_right]
    congr 1
    · rw [sum_zipIdx_zip (fun g i h => (vals ((rc.dep.map (symVar k)).length + i) ^ g.n -
          c (LvlK.cst n (kfv (fun {n} y => repCanon y) (rc.dep.map (symVar k)) (freeMono (symsFQ k J) Lg g.ns)))) *
          evalW c vals h)
        (fun g h => (LvlK.cst n (g.mono (symsFQ k J) Lg) ^ g.n -
          LvlK.cst n (freeMono (symsFQ k J) Lg g.ns)) * evalW c vals h) rc.gens hs 0
        (fun i hi b => by
          rw [Nat.zero_add, hθ i hi, hcw _ (depFree_toKF (hgc _ (List.getElem_mem hi)).2.2)])]
      refine congrArg List.sum (List.map_congr_left fun gh hgh => ?_)
      simp only [Function.comp_apply, Prod.map]
      rw [backW_emb k J Lg rc (fun g hg => (hgc g hg).2.1) (hhs _ (List.of_mem_zip hgh).2)]
      rfl
    · have hrng : ∀ d ∈ rc.ders, (List.range rc.gens.length).map (fun g => d.cs.getD g 0) = d.cs := by
        intro d hdm
        have hl := (hdc d hdm).1
        apply List.ext_getElem (by simp [hl])
        intro i h1 h2
        simp [List.getElem?_eq_getElem h2]
      rw [sum_zipIdx_zip (fun d i kk => (vals i -
          c (LvlK.cst n (kfv (fun {n} y => repCanon y) (rc.dep.map (symVar k)) (freeMono (symsFQ k J) Lg d.ms))) *
            monE vals (rc.dep.map (symVar k)).length ((List.range rc.gens.length).map fun g => d.cs.getD g 0)) * evalW c vals kk)
        (fun d kk => (LvlK.cst n ((symsFQ k J).getD d.j 0) -
          ((rc.gens.zip d.cs).map fun ge => LvlK.cst n (ge.1.mono (symsFQ k J) Lg) ^ ge.2).prod *
            LvlK.cst n (freeMono (symsFQ k J) Lg d.ms)) * evalW c vals kk) rc.ders ks 0
        (fun i hi b => by
          have hm := List.getElem_mem hi
          rw [Nat.zero_add, hσv i hi, hcw _ (depFree_toKF (hdc _ hm).2), hrng _ hm,
            hmono _ (hdc _ hm).1, mul_comm (LvlK.cst n (freeMono (symsFQ k J) Lg _))])]
      refine congrArg List.sum (List.map_congr_left fun dk hdk => ?_)
      simp only [Function.comp_apply, Prod.map]
      rw [backW_emb k J Lg rc (fun g hg => (hgc g hg).2.1) (hks _ (List.of_mem_zip hdk).2)]
      rfl
  -- the box sums
  have hbox := boxIdx_head (rc.gens.map (·.n)) (fun x hx => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx; exact hgn g hg)
  have hfd : fd = fd.headD 0 :: fd.tail := by
    cases fd with
    | nil => rw [hbox] at d5; simp at d5
    | cons a l => rfl
  have hsum0 : (((boxIdx (rc.gens.map (·.n))).zip fd).map fun ef => c ef.2 * monE vals (rc.dep.map (symVar k)).length ef.1).sum =
      c (fd.headD 0) := by
    rw [hbox, hfd, List.zip_cons_cons, List.map_cons, List.sum_cons, monE_replicate, mul_one]
    have : ((((boxIdx (rc.gens.map (·.n))).tail).zip fd.tail).map
        fun ef => c ef.2 * monE vals (rc.dep.map (symVar k)).length ef.1).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨ef, hef, rfl⟩ := List.mem_map.mp hx
      rw [htail ef.2 (List.of_mem_zip hef).2, map_zero, zero_mul]
    rw [this, add_zero]
    rfl
  have hsum1 : (((boxIdx (rc.gens.map (·.n))).zip fs).map fun ef => c ef.2 * monE vals (rc.dep.map (symVar k)).length ef.1).sum =
      (((boxIdx (rc.gens.map (·.n))).zip fs).map fun ef =>
        ((rc.gens.zip ef.1).map fun ge => LvlK.cst n (ge.1.mono (symsFQ k J) Lg) ^ ge.2).prod *
          LvlK.mapF (subD (k + J) (rc.dep.map (symVar k))).subtype n ef.2).sum := by
    refine congrArg List.sum (List.map_congr_left fun ef hef => ?_)
    have hl := ((mem_boxIdx _ _).mp (List.of_mem_zip hef).1).1
    rw [hmono ef.1 (by simpa using hl), hc, LvlK.mapRH_coe, mul_comm]
  have hdZ : TZ (B.mul ZD) := zeroAt_mul hBz hZDz
  have hZA : TZ (ZD.mul A) := zeroAt_mul hZDz hAz
  have hbkw : ∀ (l : List (WP (k + J) (rc.dep.map (symVar k)) n)), (∀ x ∈ l, WfV V x) →
      ∀ x ∈ l.map (backW Lg rc rc.dep), RDE.wf x = true := by
    intro l hl x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    unfold RDE.wf
    exact List.all_eq_true.mpr fun t ht => by
      simpa using backW_keys Lg rc rc.dep (D := rc.dep.map (symVar k)) (V := V) (by omega) (hl y hy) t ht
  have hdw : RDE.wf ((B.mul ZD).map fun t => (t.1.take (rc.dep.map (symVar k)).length, t.2)) = true := by
    unfold RDE.wf
    refine List.all_eq_true.mpr fun t ht => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have := wf_mul hBw hZDw u hu
    simp [List.length_take, this, hV]
  -- the two identities
  have hI1 : RDE.emb ((B.mul ZD).map fun t => (t.1.take (rc.dep.map (symVar k)).length, t.2)) =
      LvlK.mapF (subD (k + J) (rc.dep.map (symVar k))).subtype n (fd.headD 0) +
        rels (symsFQ k J) Lg rc ((hs'.map (backW Lg rc rc.dep)).map RDE.emb)
          ((ks'.map (backW Lg rc rc.dep)).map RDE.emb) := by
    rw [wpEmb_take, ← evalW_TZ vals hvD hdZ, dE, hsum0, add_assoc, hrels hs' ks' d3 d4, hc, LvlK.mapRH_coe]
  have hI2 : RDE.emb ((B.mul ZD).map fun t => (t.1.take (rc.dep.map (symVar k)).length, t.2)) * top =
      (((boxIdx (rc.gens.map (·.n))).zip fs).map fun ef =>
        ((rc.gens.zip ef.1).map fun ge => LvlK.cst n (ge.1.mono (symsFQ k J) Lg) ^ ge.2).prod *
          LvlK.mapF (subD (k + J) (rc.dep.map (symVar k))).subtype n ef.2).sum +
        rels (symsFQ k J) Lg rc ((hs.map (backW Lg rc rc.dep)).map RDE.emb)
          ((ks.map (backW Lg rc rc.dep)).map RDE.emb) := by
    have hl : RDE.emb ((B.mul ZD).map fun t => (t.1.take (rc.dep.map (symVar k)).length, t.2)) * top =
        evalW c vals (ZD.mul A) := by
      rw [wpEmb_take, evalW_TZ vals hvD hZA, wpEmb_mul hBw hZDw, wpEmb_mul hZDw hAw, htop]
      field_simp
    rw [hl, rE, hsum1, add_assoc, hrels hs ks r3 r4]
  unfold SplitCertR.check
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.length_map,
    and_assoc, true_and]
  rw [List.length_map] at hdw hI1 hI2
  exact ⟨r5, r1, r2, d1, d2, hbkw hs r3, hbkw ks r4, hdw, hbkw hs' d3, hbkw ks' d4, hn0, hI1, hI2⟩

end Main


end Risch.S2b.RadDyn
