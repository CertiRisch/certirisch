import Risch.S2b.MirrorSim

/-!
# ADR 0064 N1-S4: the split's reductions succeed

`reduceW` (the untrusted reduction in `reduceTop`'s split) returns a result whenever every free factor
descends to the free tower (`toKF`) and there is one derived symbol per dependent variable: each
substitution zeroes its variable's exponent (`zeroAt_subst`), the generators' reductions keep the
dependent exponents (`zeroAt_reduce`), so the final freeness test passes.
-/

namespace Risch.S2b.RadDyn
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I
variable {m : ℕ} {D : List ℕ} {n : ℕ}

/-- Every key is zero at the positions `Z`. -/
def ZeroAt (Z : ℕ → Prop) (p : WP m D n) : Prop := ∀ t ∈ p, ∀ j, Z j → t.1.getD j 0 = 0

theorem zeroAt_norm {Z : ℕ → Prop} {p : WP m D n} (h : ZeroAt Z p) : ZeroAt Z (WP.norm p) := by
  intro u hu j hj
  obtain ⟨v, hv, hvu⟩ := keys_norm hu
  rw [← hvu]; exact h v hv j hj

theorem zeroAt_add {Z : ℕ → Prop} {p q : WP m D n} (hp : ZeroAt Z p) (hq : ZeroAt Z q) :
    ZeroAt Z (WP.add p q) := by
  intro u hu j hj
  rcases keys_add hu with ⟨v, hv, hvu⟩ | ⟨v, hv, hvu⟩
  · rw [← hvu]; exact hp v hv j hj
  · rw [← hvu]; exact hq v hv j hj

theorem getD_zipWith_add : ∀ (a b : List ℕ) (j : ℕ), a.getD j 0 = 0 → b.getD j 0 = 0 →
    (List.zipWith (· + ·) a b).getD j 0 = 0
  | [], _, _, _, _ => by simp
  | _ :: _, [], _, _, _ => by simp
  | x :: a, y :: b, 0, ha, hb => by simp_all
  | x :: a, y :: b, j + 1, ha, hb => by
    simp only [List.zipWith_cons_cons, List.getD_cons_succ] at ha hb ⊢
    exact getD_zipWith_add a b j ha hb

theorem zeroAt_mul {Z : ℕ → Prop} {p q : WP m D n} (hp : ZeroAt Z p) (hq : ZeroAt Z q) :
    ZeroAt Z (WP.mul p q) := by
  intro u hu j hj
  obtain ⟨s, hs, t, ht, he⟩ := keys_mul hu
  rw [he]; exact getD_zipWith_add _ _ j (hp s hs j hj) (hq t ht j hj)

theorem zeroAt_cst (Z : ℕ → Prop) (V : ℕ) (a : LvlK ↥(subD m D) n) : ZeroAt Z (WP.cst V a : WP m D n) := by
  intro t ht j _
  simp only [WP.cst, List.mem_singleton] at ht
  subst ht; simp

theorem zeroAt_pow {Z : ℕ → Prop} {V : ℕ} {p : WP m D n} (hp : ZeroAt Z p) :
    ∀ e, ZeroAt Z (WP.pow V p e)
  | 0 => zeroAt_cst Z V 1
  | e + 1 => zeroAt_mul (zeroAt_pow hp e) hp

theorem zeroAt_mono {Z Z' : ℕ → Prop} {p : WP m D n} (h : ZeroAt Z p) (hZ : ∀ j, Z' j → Z j) :
    ZeroAt Z' p := fun t ht j hj => h t ht j (hZ j hj)

/-- `subst` at `i` adds `i` to the zero positions, when `φ` is zero at all of them. -/
theorem zeroAt_subst {Z : ℕ → Prop} {V i : ℕ} {φ p : WP m D n} (hφ : ZeroAt (fun j => Z j ∨ j = i) φ)
    (hp : ZeroAt Z p) : ZeroAt (fun j => Z j ∨ j = i) (WP.subst V i φ p).1 := by
  unfold WP.subst
  suffices ∀ (q : WP m D n) (acc : WP m D n × WP m D n), ZeroAt Z q →
      ZeroAt (fun j => Z j ∨ j = i) acc.1 →
      ZeroAt (fun j => Z j ∨ j = i) (q.foldl (fun (acc : WP m D n × WP m D n) t =>
        let a := t.1.getD i 0
        let rest : WP m D n := [(t.1.set i 0, t.2)]
        let cof := ((List.range a).map fun l =>
          WP.mul (WP.mono (WP.unit V i (a - 1 - l))) (WP.pow V φ l)).foldl WP.add []
        (WP.add acc.1 (WP.mul rest (WP.pow V φ a)), WP.add acc.2 (WP.mul rest cof))) acc).1 from
    this p ([], []) hp (fun t ht => by simp at ht)
  intro q
  induction q with
  | nil => intro acc _ h; exact h
  | cons t q ih =>
    intro acc hq hacc
    rw [List.foldl_cons]
    refine ih _ (fun v hv => hq v (List.mem_cons_of_mem _ hv)) ?_
    refine zeroAt_add hacc (zeroAt_mul ?_ (zeroAt_pow hφ _))
    intro u hu j hj
    simp only [List.mem_singleton] at hu
    subst hu
    rcases hj with hj | rfl
    · by_cases hji : j = i
      · subst hji; simp [List.getD_eq_getElem?_getD, List.getElem?_set]
        split_ifs <;> simp
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji), ← List.getD_eq_getElem?_getD]
        exact hq t List.mem_cons_self j hj
    · simp [List.getD_eq_getElem?_getD, List.getElem?_set]
      split_ifs <;> simp

theorem zeroAt_reduce {Z : ℕ → Prop} {V i nn : ℕ} {w : LvlK ↥(subD m D) n} {p : WP m D n}
    (hp : ZeroAt Z p) (hwf : WfV V p) (hi : ¬ Z i) : ZeroAt Z (WP.reduce V i nn w p).1 := by
  intro u hu j hj
  obtain ⟨t, ht, he⟩ := keys_reduce hwf hu
  rw [he, List.getD_eq_getElem?_getD, List.getElem?_set_ne (fun h : i = j => hi (by rw [h]; exact hj)),
    ← List.getD_eq_getElem?_getD]
  exact hp t ht j hj

theorem wf_subst {V i : ℕ} (hi : i < V) {φ p : WP m D n} (hφ : WfV V φ) (hp : WfV V p) :
    WfV V (WP.subst V i φ p).1 :=
  (evalW_subst (RingHom.id _) (fun _ => (0 : LvlK ↥(subD m D) n)) hi hφ hp).1

theorem wf_reduce {V i : ℕ} (hi : i < V) (nn : ℕ) (w : LvlK ↥(subD m D) n) {p : WP m D n}
    (hp : WfV V p) : WfV V (WP.reduce V i nn w p).1 :=
  (evalW_reduce (RingHom.id _) (fun _ => (0 : LvlK ↥(subD m D) n)) hi nn w hp).1

/-- **`reduceW` succeeds** when every free factor descends (`toKF`) and there is one derived symbol
per dependent variable. -/
theorem reduceW_isSome (rep : FQRep) (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert)
    (hD : D.length = rc.ders.length) {P : WP m D n} (hP : WfV (D.length + rc.gens.length) P)
    (hder : ∀ di ∈ rc.ders, ∃ c, toKF rep D (freeMono σ Lg di.ms) = some c)
    (hgen : ∀ g ∈ rc.gens, ∃ c, toKF rep D (freeMono σ Lg g.ns) = some c) :
    ∃ r, reduceW rep σ Lg rc P = some r := by
  set V := D.length + rc.gens.length with hV
  -- the derived symbols' substitutions
  have hA : ∀ (l : List (RadDer × ℕ)), (∀ x ∈ l, x.1 ∈ rc.ders ∧ x.2 < D.length) →
      ∀ (acc : WP m D n × List (WP m D n)), WfV V acc.1 →
      ∃ Q ks, l.foldlM (fun (acc : WP m D n × List (WP m D n)) di => do
        let w' ← toKF rep D (freeMono σ Lg di.1.ms)
        let eφ := List.replicate D.length 0 ++ (List.range rc.gens.length).map fun g => di.1.cs.getD g 0
        let φ : WP m D n := [(eφ, LvlK.cst n w')]
        let (R, k) := WP.subst V di.2 φ acc.1
        pure (R, acc.2 ++ [k])) acc = some (Q, ks) ∧ WfV V Q ∧
        (ZeroAt (fun j => j ∈ l.map (·.2)) Q ∨ l = []) ∧
        (∀ Z : ℕ → Prop, (∀ j, Z j → j < D.length) → ZeroAt Z acc.1 → ZeroAt Z Q) := by
    intro l
    induction l with
    | nil => intro hl acc hacc; exact ⟨acc.1, acc.2, rfl, hacc, Or.inr rfl, fun _ _ h => h⟩
    | cons x l ih =>
      intro hl acc hacc
      obtain ⟨hx, hxi⟩ := hl x List.mem_cons_self
      obtain ⟨c, hc⟩ := hder x.1 hx
      set φ : WP m D n := [(List.replicate D.length 0 ++ (List.range rc.gens.length).map
        fun g => x.1.cs.getD g 0, LvlK.cst n c)] with hφdef
      have hφwf : WfV V φ := by
        intro t ht; simp only [hφdef, List.mem_singleton] at ht; subst ht
        simp only [List.length_append, List.length_replicate, List.length_map, List.length_range, hV]
      have hφz : ∀ Z : ℕ → Prop, (∀ j, Z j → j < D.length) → ZeroAt Z φ := by
        intro Z hZ t ht j hj
        simp only [hφdef, List.mem_singleton] at ht; subst ht
        have := hZ j hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using this)]
        simp [this]
      have hwf1 := wf_subst (show x.2 < V by omega) hφwf hacc
      obtain ⟨Q, ks, hf, hQ, hz, hkeep⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        ((WP.subst V x.2 φ acc.1).1, acc.2 ++ [(WP.subst V x.2 φ acc.1).2]) hwf1
      refine ⟨Q, ks, ?_, hQ, Or.inl ?_, fun Z hZ hZa => ?_⟩
      · rw [List.foldlM_cons]
        simp only [hc, Option.bind_eq_bind, Option.bind_some]
        exact hf
      · -- `x.2` is zeroed by the substitution and stays zero; the rest by induction
        have h1 : ZeroAt (fun j => j = x.2) (WP.subst V x.2 φ acc.1).1 := by
          have := zeroAt_subst (Z := fun _ => False) (V := V) (i := x.2) (φ := φ) (p := acc.1)
            (hφz _ (fun j hj => by rcases hj with h | rfl; exact h.elim; exact hxi))
            (fun _ _ _ h => h.elim)
          exact zeroAt_mono this (fun j hj => Or.inr hj)
        have h2 := hkeep (fun j => j = x.2) (fun j hj => hj ▸ hxi) h1
        intro t ht j hj
        simp only [List.map_cons, List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact h2 t ht _ rfl
        · rcases hz with hz | rfl
          · exact hz t ht j hj
          · simp at hj
      · refine hkeep Z hZ ?_
        have := zeroAt_subst (Z := Z) (V := V) (i := x.2) (hφz _ (fun j hj => by
          rcases hj with h | rfl; exact hZ j h; exact hxi)) hZa
        exact zeroAt_mono this (fun j hj => Or.inl hj)
  have hB : ∀ (l : List (RadGen × ℕ)), (∀ x ∈ l, x.1 ∈ rc.gens ∧ x.2 < rc.gens.length) →
      ∀ (acc : WP m D n × List (WP m D n)), WfV V acc.1 → ZeroAt (fun j => j < D.length) acc.1 →
      ∃ S hs, l.foldlM (fun (acc : WP m D n × List (WP m D n)) gi => do
        let w ← toKF rep D (freeMono σ Lg gi.1.ns)
        let (R, h) := WP.reduce V (D.length + gi.2) gi.1.n (LvlK.cst n w) acc.1
        pure (R, acc.2 ++ [h])) acc = some (S, hs) ∧ ZeroAt (fun j => j < D.length) S := by
    intro l
    induction l with
    | nil => intro _ acc _ hz; exact ⟨acc.1, acc.2, rfl, hz⟩
    | cons x l ih =>
      intro hl acc hacc hz
      obtain ⟨hx, hxi⟩ := hl x List.mem_cons_self
      obtain ⟨c, hc⟩ := hgen x.1 hx
      have hi : D.length + x.2 < V := by omega
      obtain ⟨S, hs, hf, hS⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        ((WP.reduce V (D.length + x.2) x.1.n (LvlK.cst n c) acc.1).1,
          acc.2 ++ [(WP.reduce V (D.length + x.2) x.1.n (LvlK.cst n c) acc.1).2])
        (wf_reduce hi _ _ hacc) (zeroAt_reduce hz hacc (by omega))
      refine ⟨S, hs, ?_, hS⟩
      rw [List.foldlM_cons]
      simp only [hc, Option.bind_eq_bind, Option.bind_some]
      exact hf
  obtain ⟨Q, ks, hQf, hQwf, hQz, -⟩ := hA rc.ders.zipIdx (fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.getElem_zipIdx, List.length_zipIdx] at hi ⊢
    exact ⟨List.getElem_mem _, by omega⟩) (P, []) hP
  have hQz' : ZeroAt (fun j => j < D.length) Q := by
    rcases hQz with hz | hz
    · intro t ht j hj
      exact hz t ht j (by
        show j ∈ List.map (fun x => x.2) rc.ders.zipIdx
        rw [List.mem_map]
        refine ⟨(rc.ders[j]'(by omega), j), ?_, rfl⟩
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp; omega, by simp⟩)
    · have : rc.ders = [] := by simpa using hz
      intro t ht j hj
      have h0 : D.length = 0 := by rw [hD, this]; rfl
      omega
  obtain ⟨S, hs, hSf, hSz⟩ := hB rc.gens.zipIdx (fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.getElem_zipIdx, List.length_zipIdx] at hi ⊢
    exact ⟨List.getElem_mem _, by omega⟩) (Q, []) hQwf hQz'
  have hall : S.all (fun t => (t.1.take D.length).all (· = 0)) = true := by
    refine List.all_eq_true.mpr fun t ht => List.all_eq_true.mpr fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hjD : j < D.length := by simp at hj; omega
    have := hSz t ht j hjD
    rw [List.getD_eq_getElem?_getD] at this
    simp only [List.getElem_take, decide_eq_true_eq]
    rw [List.getElem?_eq_getElem (by simp at hj; omega)] at this
    simpa using this
  refine ⟨((boxIdx (rc.gens.map (·.n))).map fun e => WP.coeffAt S (List.replicate D.length 0 ++ e),
    hs, ks), ?_⟩
  unfold reduceW
  simp only [Option.bind_eq_bind] at hQf hSf ⊢
  erw [hQf]
  simp only [Option.bind_some]
  erw [hSf]
  simp only [Option.bind_some, hall, ↓reduceIte]
  rfl

end Risch.S2b.RadDyn
