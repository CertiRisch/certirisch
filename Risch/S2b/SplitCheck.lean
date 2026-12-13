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

end Risch.S2b.RadDyn
