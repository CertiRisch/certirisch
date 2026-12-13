import Risch.S2b.WPEval
import Risch.S2b.RadDyn
import Risch.TB.Spec2b

/-!
# ADR 0064 N1-S4: the mirror's constants (`constWP`) and `spToFQ`

`spToFQ` read through `toFrac` is `denK` (`toFrac_spToFQ`); so a pair `n/d` evaluates to its `FQ`
value, with `spToFQ d ≠ 0` (`mk_eq_spToFQ`).
-/

namespace Risch.S2b.RadDyn

open Risch Risch.FF Risch.TB MvPolynomial SP

variable {m : ℕ}

/-- `toFrac` as a ring hom. -/
noncomputable def toFracRH : FQ m →+* FQpair.Fk m where
  toFun := FQ.toFrac
  map_one' := FQ.toFrac_one
  map_mul' := FQ.toFrac_mul
  map_zero' := FQ.toFrac_zero
  map_add' := FQ.toFrac_add

mutual
theorem toFrac_spToFQ : ∀ s : SP,
    FQ.toFrac (spToFQ (m := m) s) = algebraMap _ (FQpair.Fk m) (denK m s)
  | .c z => by
    simp only [spToFQ, denK, SP.den]
    rw [FQ.toFrac_intCast, aeval_C]; simp
  | .p w ts => by
    simp only [spToFQ, denK, den]
    exact toFrac_spToFQT w ts
theorem toFrac_spToFQT (w : ℕ) : ∀ ts : List (ℕ × SP),
    FQ.toFrac (spToFQ.spToFQT (m := m) w ts) =
      algebraMap _ (FQpair.Fk m) (aeval (fun v : ℕ => if h : v < m + 1 then
        (X (⟨v, h⟩ : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) ℤ) else 0) (SP.den.denT w ts))
  | [] => by simp [spToFQ.spToFQT, SP.den.denT, FQ.toFrac_zero]
  | (e, a) :: ts => by
    simp only [spToFQ.spToFQT, SP.den.denT]
    have h1 := toFrac_spToFQ a
    have h2 := toFrac_spToFQT w ts
    change toFracRH _ = _
    change toFracRH _ = _ at h1 h2
    rw [map_add, map_mul, map_pow, h1, h2, map_add, map_mul, map_pow, map_add, map_mul, map_pow]
    congr 2
    by_cases hw : w < m + 1
    · simp only [hw, ↓reduceDIte, aeval_X]
      exact congrArg (· ^ e) (FQ.toFrac_fvar ⟨w, hw⟩)
    · simp only [hw, ↓reduceDIte, aeval_X, map_zero]
end

/-- A pair's denominator is nonzero in `FQ`. -/
theorem spToFQ_den_ne_zero (r : FQpair m) : spToFQ (m := m) r.d.val ≠ 0 := by
  intro h
  have h1 := toFrac_spToFQ (m := m) r.d.val
  rw [h, FQ.toFrac_zero] at h1
  exact r.d.denK_ne_zero r.hd
    ((IsFractionRing.injective (MvPolynomial (Fin (m + 1)) ℤ) (FQpair.Fk m)).eq_iff.mp
      (by rw [map_zero]; exact h1.symm))

/-- **A pair's value**: `mk r = spToFQ n / spToFQ d`. -/
theorem mk_eq_spToFQ (r : FQpair m) :
    FQ.mk r = spToFQ (m := m) r.n.val / spToFQ (m := m) r.d.val := by
  apply FQ.toFrac_injective
  have h := map_div₀ (toFracRH (m := m)) (spToFQ (m := m) r.n.val) (spToFQ (m := m) r.d.val)
  change _ = toFracRH (m := m) _
  rw [h]
  change FQ.toFrac (FQ.mk r) = FQ.toFrac _ / FQ.toFrac _
  rw [FQ.toFrac_mk, toFrac_spToFQ, toFrac_spToFQ]
  rfl

/-- A parameter's value (`0` past the last). -/
noncomputable def fv (v : ℕ) : FQ m := if h : v < m + 1 then FQ.fvar m ⟨v, h⟩ else 0

/-- A monomial over a list of values. -/
def monL {R : Type*} [CommMonoid R] (vs : List R) (e : List ℕ) : R :=
  ((vs.zip e).map fun ve => ve.1 ^ ve.2).prod

theorem monL_replicate {R : Type*} [CommMonoid R] : ∀ (vs : List R) (V : ℕ),
    monL vs (List.replicate V 0) = 1
  | [], _ => by simp [monL]
  | _ :: _, 0 => by simp [monL]
  | v :: vs, V + 1 => by
    have := monL_replicate vs V
    simp only [monL, List.replicate_succ, List.zip_cons_cons, List.map_cons, List.prod_cons,
      pow_zero, one_mul] at this ⊢
    exact this

theorem monL_modify {R : Type*} [CommMonoid R] : ∀ (vs : List R) (e : List ℕ) (i a : ℕ),
    i < vs.length → i < e.length →
    monL vs (e.modify i (· + a)) = monL vs e * vs.getD i 1 ^ a
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | v :: vs, b :: e, 0, a, _, _ => by
    simp only [monL, List.modify_zero_cons, List.zip_cons_cons, List.map_cons, List.prod_cons,
      List.getD_cons_zero, pow_add]
    ac_rfl
  | v :: vs, b :: e, i + 1, a, h1, h2 => by
    have := monL_modify vs e i a (by simpa using h1) (by simpa using h2)
    simp only [monL, List.modify_succ_cons, List.zip_cons_cons, List.map_cons, List.prod_cons,
      List.getD_cons_succ] at this ⊢
    rw [this]; ac_rfl

/-- A factored sum, by induction (FQ's own `Add`/`Zero` block `List.sum_map_mul_left`). -/
theorem sum_map_factor {α : Type*} (l : List α) (f g : α → FQ m) (r : FQ m)
    (h : ∀ x ∈ l, f x = r * g x) : (l.map f).sum = r * (l.map g).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; ring
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    ring

mutual
theorem splitSP_spec (D : List ℕ) : ∀ s : SP,
    (∀ t ∈ splitSP D s, t.1.length = D.length) ∧
    ((splitSP D s).map fun t => monL (D.map (fv (m := m))) t.1 * spToFQ (m := m) t.2).sum =
      spToFQ (m := m) s
  | .c z => by
    refine ⟨by simp [splitSP], ?_⟩
    simp only [splitSP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have : D.map (fun _ => 0) = List.replicate D.length 0 := by
      simp [List.map_const']
    rw [this, monL_replicate, one_mul]
  | .p w ts => by
    simp only [splitSP, spToFQ]
    exact splitT_spec D w ts
theorem splitT_spec (D : List ℕ) (w : ℕ) : ∀ ts : List (ℕ × SP),
    (∀ t ∈ splitSP.splitT D w ts, t.1.length = D.length) ∧
    ((splitSP.splitT D w ts).map fun t =>
      monL (D.map (fv (m := m))) t.1 * spToFQ (m := m) t.2).sum = spToFQ.spToFQT (m := m) w ts
  | [] => by simp [splitSP.splitT, spToFQ.spToFQT]
  | (e, a) :: ts => by
    obtain ⟨ha1, ha2⟩ := splitSP_spec D a
    obtain ⟨ht1, ht2⟩ := splitT_spec D w ts
    simp only [splitSP.splitT, spToFQ.spToFQT, List.map_append, List.sum_append, ht2]
    have hfv : (if h : w < m + 1 then FQ.fvar m ⟨w, h⟩ else 0) = fv (m := m) w := rfl
    rw [hfv]
    cases hi : D.idxOf? w with
    | none =>
      refine ⟨fun t ht => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_map] at ht
        rcases ht with ⟨u, hu, rfl⟩ | ht
        · exact ha1 u hu
        · exact ht1 t ht
      · congr 1
        rw [← ha2, List.map_map]
        refine sum_map_factor _ _ _ _ fun u _ => ?_
        simp only [Function.comp, spToFQ, spToFQ.spToFQT, hfv]
        ring
    | some i =>
      have hiD : i < D.length := (List.idxOf?_eq_some_iff.mp hi).1
      have hDi : D[i] = w := (List.idxOf?_eq_some_iff.mp hi).2.1
      refine ⟨fun t ht => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_map] at ht
        rcases ht with ⟨u, hu, rfl⟩ | ht
        · simp [ha1 u hu]
        · exact ht1 t ht
      · congr 1
        rw [← ha2, List.map_map]
        refine sum_map_factor _ _ _ _ fun u hu => ?_
        simp only [Function.comp]
        rw [monL_modify _ _ _ _ (by simpa using hiD) (by rw [ha1 u hu]; exact hiD)]
        have : (D.map (fv (m := m))).getD i 1 = fv w := by
          rw [List.getD_eq_getElem _ _ (by simpa using hiD)]; simp [hDi]
        rw [this]; ring
end

section Emb

variable {D : List ℕ} {n : ℕ}

/-- The variable values that read `wpEmb`: `σ_{D_i} ↦ c_{D_i}`, the `T` part `1`. -/
noncomputable def embVals (D : List ℕ) (n : ℕ) : ℕ → LvlK (FQ m) n :=
  fun i => if h : i < D.length then LvlK.cst n (fv (m := m) D[i]) else 1

theorem monE_embVals : ∀ (e : List ℕ) (i : ℕ),
    monE (embVals (m := m) D n) i e = LvlK.cst n (monL ((D.drop i).map (fv (m := m))) e)
  | [], i => by simp [monE, monL]
  | a :: e, i => by
    rw [monE, monE_embVals e (i + 1)]
    by_cases hi : i < D.length
    · rw [List.drop_eq_getElem_cons hi]
      simp only [embVals, hi, ↓reduceDIte, List.map_cons, monL, List.zip_cons_cons,
        List.prod_cons, map_mul, map_pow]
    · have h1 : D.drop i = [] := List.drop_eq_nil_of_le (by omega)
      have h2 : D.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
      simp [embVals, hi, h1, h2, monL]

/-- **`wpEmb` is an `evalW`.** -/
theorem wpEmb_eq_evalW (p : WP m D n) :
    wpEmb p = evalW (LvlK.mapRH (subD m D).subtype n) (embVals D n) p := by
  unfold wpEmb evalW
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [monE_embVals, List.drop_zero, LvlK.mapRH_coe, mul_comm]
  congr 2
  simp only [monL, List.zip_map_left, List.map_map]
  rfl

theorem zip_append_of_length {α β : Type*} : ∀ (l : List α) (r1 r2 : List β), l.length = r1.length →
    l.zip (r1 ++ r2) = l.zip r1
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by simp at h
  | a :: l, b :: r1, r2, h => by
    simp only [List.cons_append, List.zip_cons_cons, zip_append_of_length l r1 r2 (by simpa using h)]

theorem wpEmb_cons (t : List ℕ × LvlK ↥(subD m D) n) (l : WP m D n) :
    wpEmb (t :: l) = LvlK.cst n (((D.zip t.1).map fun ve =>
      (if h : ve.1 < m + 1 then FQ.fvar m ⟨ve.1, h⟩ else 0) ^ ve.2).prod) *
      LvlK.mapF (subD m D).subtype n t.2 + wpEmb l := by
  simp [wpEmb, List.map_cons, List.sum_cons]

theorem wpEmb_nil : wpEmb ([] : WP m D n) = 0 := by simp [wpEmb]

/-- The coefficient step of `constWP`. -/
theorem constWP_f_spec (rep : FQRep) (G : ℕ) : ∀ (L : List (List ℕ × SP)) (l : WP m D n),
    (∀ t ∈ L, t.1.length = D.length) →
    L.mapM (fun t => (toKF rep D (spToFQ (m := m) t.2)).map fun c =>
      (t.1 ++ List.replicate G 0, LvlK.cst n c)) = some l →
    WfV (D.length + G) l ∧
      wpEmb l = LvlK.cst n ((L.map fun t => monL (D.map (fv (m := m))) t.1 * spToFQ (m := m) t.2).sum)
  | [], l, _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨wf_nil _, by simp [wpEmb_nil]⟩
  | t :: L, l, hL, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, ⟨c, hc, rfl⟩, l', hl', rfl⟩ := h
    obtain ⟨hw, he⟩ := constWP_f_spec rep G L l' (fun x hx => hL x (List.mem_cons_of_mem _ hx)) hl'
    have hlen := hL t (List.mem_cons_self ..)
    have hcv : (c : FQ m) = spToFQ t.2 := by
      unfold toKF at hc
      split at hc
      · simp only [Option.some.injEq] at hc; rw [← hc]
      · simp at hc
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · simp [hlen]
      · exact hw x hx
    · rw [wpEmb_cons, he, List.map_cons, List.sum_cons, map_add, map_mul]
      congr 1
      rw [zip_append_of_length _ _ _ hlen.symm]
      have : LvlK.mapF (subD m D).subtype n (LvlK.cst n c) = LvlK.cst n (c : FQ m) := by
        rw [← LvlK.mapRH_coe, LvlK.mapRH_cst]; rfl
      rw [this, hcv]
      congr 2
      simp only [monL, List.zip_map_left, List.map_map]
      rfl

/-- **The mirror's constants.** `constWP` gives the representative's numerator and denominator
(well-formed), so the pair's value is `y` and its denominator is nonzero. -/
theorem constWP_spec (rep : FQRep) (G : ℕ) (y : FQ m) {a b : WP m D n}
    (h : constWP rep G n y = some (a, b)) :
    WfV (D.length + G) a ∧ WfV (D.length + G) b ∧ ∃ r, FQOps.rep? rep y = some r ∧
      wpEmb a = LvlK.cst n (spToFQ (m := m) r.n.val) ∧ wpEmb b = LvlK.cst n (spToFQ (m := m) r.d.val) ∧
      wpEmb b ≠ 0 ∧ wpEmb a = LvlK.cst n y * wpEmb b := by
  unfold constWP at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨r, hr, a', ha', b', hb', rfl, rfl⟩ := h
  obtain ⟨hwa, hea⟩ := constWP_f_spec rep G _ a' (splitSP_spec (m := m) D r.n.val).1 ha'
  obtain ⟨hwb, heb⟩ := constWP_f_spec rep G _ b' (splitSP_spec (m := m) D r.d.val).1 hb'
  rw [(splitSP_spec (m := m) D r.n.val).2] at hea
  rw [(splitSP_spec D r.d.val).2] at heb
  have hn1 : ∀ p : WP m D n, wpEmb (WP.norm p) = wpEmb p := fun p => by
    rw [wpEmb_eq_evalW, wpEmb_eq_evalW, evalW_norm]
  have hy : y = FQ.mk r := by
    have := hr; unfold FQOps.rep? at this
    dsimp only at this
    split_ifs at this with h1
    · simp only [Option.some.injEq] at this; subst this; exact h1.symm
  refine ⟨wf_norm hwa, wf_norm hwb, r, hr, by rw [hn1, hea], by rw [hn1, heb], ?_, ?_⟩
  · rw [hn1, heb]
    exact fun h0 => spToFQ_den_ne_zero r ((LvlK.cst n).injective (by rw [h0, map_zero]))
  · rw [hn1, hn1, hea, heb, ← map_mul, hy, mk_eq_spToFQ, div_mul_cancel₀ _ (spToFQ_den_ne_zero r)]

end Emb

end Risch.S2b.RadDyn
