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

/-! ## The mirror's pairs have no `T` exponent -/

/-- No `T` exponent. -/
abbrev TZ {n : ℕ} (p : WP m D n) : Prop := ZeroAt (fun j => D.length ≤ j) p

theorem tz_neg {n : ℕ} {p : WP m D n} (h : TZ p) : TZ (WP.neg p) := by
  intro t ht j hj
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact h u hu j hj

theorem tz_up {n : ℕ} {p : WP m D n} (h : TZ p) : TZ (WP.up p) := by
  intro t ht j hj
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact h u hu j hj

theorem tz_fadd {n : ℕ} {a b : WP m D n × WP m D n} (h1 : TZ a.1) (h2 : TZ a.2) (h3 : TZ b.1)
    (h4 : TZ b.2) : TZ (fadd a b).1 ∧ TZ (fadd a b).2 :=
  ⟨zeroAt_add (zeroAt_mul h1 h4) (zeroAt_mul h3 h2), zeroAt_mul h2 h4⟩

theorem tz_constWP (rep : FQRep) (G n : ℕ) (y : FQ m) {a b : WP m D n}
    (h : constWP rep G n y = some (a, b)) : TZ a ∧ TZ b := by
  unfold constWP at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨r, -, a', ha', b', hb', rfl, rfl⟩ := h
  have key : ∀ (s : SP) (l : WP m D n), (splitSP D s).mapM (fun t =>
      (toKF rep D (spToFQ (m := m) t.2)).map fun c => (t.1 ++ List.replicate G 0, LvlK.cst n c)) =
        some l → TZ l := by
    intro s l hl u hu j hj
    obtain ⟨t, ht, hut⟩ := List.mem_of_mapM_eq_some _ _ l hl u hu
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp hut
    have hlen := (splitSP_spec (m := m) D s).1 t ht
    show (t.1 ++ List.replicate G 0).getD j 0 = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp only [List.getElem?_replicate]; split_ifs <;> rfl
  exact ⟨zeroAt_norm (key _ _ ha'), zeroAt_norm (key _ _ hb')⟩

/-- Every pair of the mirror's state has no `T` exponent. -/
def MTZ (s : MSt m D) : Prop := ∀ pv ∈ s.val, TZ pv.2.1 ∧ TZ pv.2.2

theorem MTZ.get {s : MSt m D} (h : MTZ s) {p : ℕ} {ab : WP m D s.n × WP m D s.n}
    (hg : s.get p = some ab) : TZ ab.1 ∧ TZ ab.2 := by
  unfold MSt.get at hg
  cases hf : s.val.find? (·.1 = p) with
  | none => rw [hf] at hg; cases hg
  | some pv =>
    rw [hf] at hg
    simp only [Option.map_some, Option.some.injEq] at hg
    subst hg
    exact h pv (List.mem_of_find?_eq_some hf)

theorem MTZ.set {s : MSt m D} (h : MTZ s) {p : ℕ} {ab : WP m D s.n × WP m D s.n}
    (h1 : TZ ab.1) (h2 : TZ ab.2) : MTZ (s.set p ab) := by
  show ∀ pv ∈ (s.val ++ [(p, ab)] : List (ℕ × WP m D s.n × WP m D s.n)), TZ pv.2.1 ∧ TZ pv.2.2
  intro pv hpv
  rw [List.mem_append, List.mem_singleton] at hpv
  rcases hpv with hpv | rfl
  · exact h pv hpv
  · exact ⟨h1, h2⟩

theorem MTZ.push {s : MSt m D} (h : MTZ s) {st : StepK ↥(subD m D) s.n} {p : ℕ}
    {f : WP m D (s.n + 1) × WP m D (s.n + 1)} (h1 : TZ f.1) (h2 : TZ f.2) :
    MTZ (s.push st p f) := by
  show ∀ pv ∈ ((s.val.map fun pv => (pv.1, (WP.up pv.2.1, WP.up pv.2.2))) ++ [(p, f)] :
      List (ℕ × WP m D (s.n + 1) × WP m D (s.n + 1))), TZ pv.2.1 ∧ TZ pv.2.2
  intro pv hpv
  rw [List.mem_append, List.mem_singleton, List.mem_map] at hpv
  rcases hpv with ⟨pv0, hpv0, rfl⟩ | rfl
  · exact ⟨tz_up (h pv0 hpv0).1, tz_up (h pv0 hpv0).2⟩
  · exact ⟨h1, h2⟩

theorem tz_cst {n : ℕ} (V : ℕ) (a : LvlK ↥(subD m D) n) : TZ (WP.cst V a : WP m D n) := zeroAt_cst _ V a

/-- **The mirror's pairs have no `T` exponent.** -/
theorem mvisitW_TZ (rep : FQRep) (G : ℕ) (σ : List (FQ m)) (L : List (LedgerE (FQ m)))
    (sub : List (ExprK (FQ m))) {s s' : MSt m D} {p : ℕ} {a : AnnC (FQ m)} (h : MTZ s)
    (hv : mvisitW rep G σ L sub s p a = some s') : MTZ s' := by
  unfold mvisitW at hv
  simp only [Option.bind_eq_bind] at hv
  cases hn : sub[p]? with
  | none => rw [hn] at hv; cases hv
  | some node =>
    rw [hn, Option.bind_some] at hv
    split at hv
    all_goals try simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
    · subst hv; exact h.set (tz_cst _ _) (tz_cst _ _)
    · obtain ⟨ab, hab, rfl⟩ := hv
      exact h.set (tz_constWP rep G _ _ hab).1 (tz_constWP rep G _ _ hab).2
    · obtain ⟨x, hx, y, hy, rfl⟩ := hv
      obtain ⟨f1, f2⟩ := tz_fadd (h.get hx).1 (h.get hx).2 (h.get hy).1 (h.get hy).2
      exact h.set f1 f2
    · obtain ⟨x, hx, y, hy, rfl⟩ := hv
      exact h.set (zeroAt_mul (h.get hx).1 (h.get hy).1) (zeroAt_mul (h.get hx).2 (h.get hy).2)
    · obtain ⟨x, hx, rfl⟩ := hv
      exact h.set (tz_neg (h.get hx).1) (h.get hx).2
    · obtain ⟨x, hx, rfl⟩ := hv
      exact h.set (h.get hx).2 (h.get hx).1
    · obtain ⟨x, hx, rfl⟩ := hv
      split_ifs
      · exact h.set (zeroAt_pow (h.get hx).1 _) (zeroAt_pow (h.get hx).2 _)
      · exact h.set (zeroAt_pow (h.get hx).2 _) (zeroAt_pow (h.get hx).1 _)
    · obtain ⟨x, -, w, -, hv⟩ := hv
      split_ifs at hv
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
      obtain ⟨hc, hhc, rfl⟩ := hv
      obtain ⟨c1, c2⟩ := tz_constWP rep G _ _ hhc
      obtain ⟨f1, f2⟩ := tz_fadd (a := ((WP.cst _ (LvlK.t _), WP.cst _ 1) : WP m D _ × WP m D _))
        (b := (WP.neg hc.1, hc.2)) (tz_cst _ _) (tz_cst _ _) (tz_neg c1) c2
      exact h.push f1 f2
    · obtain ⟨x, -, w, -, cb, hcb, rfl⟩ := hv
      obtain ⟨c1, c2⟩ := tz_constWP rep G _ _ hcb
      exact h.push (zeroAt_mul (tz_cst _ _) c1) c2
    · obtain ⟨cb, hcb, rfl⟩ := hv
      obtain ⟨c1, c2⟩ := tz_constWP rep G _ _ hcb
      exact h.set (zeroAt_mul (tz_cst _ _) c1) c2
    · obtain ⟨lam, hlam, rfl⟩ := hv
      obtain ⟨c1, c2⟩ := tz_constWP rep G _ _ hlam
      obtain ⟨f1, f2⟩ := tz_fadd (a := (WP.cst _ _, WP.cst _ 1)) (b := lam) (tz_cst _ _) (tz_cst _ _) c1 c2
      exact h.set f1 f2
    · cases hv

theorem mwalkW_TZ (rep : FQRep) (G : ℕ) (σ : List (FQ m)) (L : List (LedgerE (FQ m)))
    (sub : List (ExprK (FQ m))) : ∀ (vs : List (ℕ × AnnC (FQ m))) (s s' : MSt m D), MTZ s →
      vs.foldlM (fun s pa => mvisitW rep G σ L sub s pa.1 pa.2) s = some s' → MTZ s'
  | [], s, s', h, hv => by cases hv; exact h
  | pa :: vs, s, s', h, hv => by
    rw [List.foldlM_cons] at hv
    cases h1 : mvisitW rep G σ L sub s pa.1 pa.2 with
    | none => rw [h1] at hv; cases hv
    | some s1 =>
      rw [h1] at hv
      exact mwalkW_TZ rep G σ L sub vs s1 s' (mvisitW_TZ rep G σ L sub h h1) hv


end Risch.S2b.RadDyn
