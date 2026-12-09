import Risch.TB.OrdVal
import Risch.TB.CrossPassLog

/-!
# `splitSym` commutes with the re-basing on `FQ` (known debt 27, the restart alternative)

ADR 0051, the restart alternative (2026-12-09): the cross-pass lemma's log case needs `hsplit`.
`opsFQ`'s `splitSym` reads each exp symbol's exponent off the representative, `ordV v n − ordV v d`
at `v = varOf rep σⱼ`. Under `hrep`, `varOf` is the symbol's own variable or `none`
(`varOf_fvar`), the exponent is the valuation of the value (`ordV_pair_resp`), and the re-basing
`σᵢ ↦ σᵢ^{dᵢ}` multiplies it by `dᵢ` (`ordV_foldPair`).
-/

namespace Risch.TB.FQOps

open Risch.FF Risch.FF.SP MvPolynomial

/-- The meaning of a polynomial of `PolyK k` in `ℤ[x_ℕ]`, from a cross-multiplied equality. -/
theorem den_eq_of_mk_eq {k : ℕ} {x y : FQpair k} (h : FQ.mk x = FQ.mk y) :
    den x.n.val * den y.d.val = den y.n.val * den x.d.val := by
  have h' : denK k x.n.val * denK k y.d.val = denK k y.n.val * denK k x.d.val := Quotient.exact h
  have := congrArg (rename (fun i : Fin (k + 1) => (i : ℕ))) h'
  simpa only [map_mul, rename_denK x.n.wf x.n.bd, rename_denK y.d.wf y.d.bd,
    rename_denK y.n.wf y.n.bd, rename_denK x.d.wf x.d.bd] using this

/-- **`varOf` is right or `none`** on a parameter, for a representative with the right value. -/
theorem varOf_fvar (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) {m : ℕ}
    (w : Fin (m + 1)) {v : ℕ} (h : varOf rep (FQ.fvar m w) = some v) : v = w := by
  unfold varOf at h
  split at h
  · rename_i v' hv
    cases h
    have he := den_eq_of_mk_eq ((hrep (FQ.fvar m w)).trans rfl :
      FQ.mk (rep (FQ.fvar m w)) = FQ.mk ⟨⟨p w [(1, c 1)], ⟨⟨rfl, trivial, trivial, by simp, trivial⟩,
        ⟨1, c 1, [], rfl, by omega⟩⟩, w.isLt⟩, FQpair.pone, rfl⟩)
    rw [hv] at he
    simp only [den, den.denT, pow_one, mul_one, add_zero, FQpair.pone, map_one] at he
    have hdvd : (X (w : ℕ) : MvPolynomial ℕ ℤ) ∣ X v := ⟨_, by rw [he, mul_comm]⟩
    exact (MvPolynomial.X_dvd_X.mp hdvd).symm
  · cases h


/-- The re-basing on pairs (`opsFQ.rebase`'s pair version, along `fd`). -/
def foldPair (k J : ℕ) (fd : List (ℕ × ℕ)) (x : FQpair (k + J)) : FQpair (k + J) :=
  fd.foldr (fun jd y => if h : k + 1 + jd.1 < k + J + 1 then FQpair.rebase ⟨k + 1 + jd.1, h⟩ jd.2 y
    else y) x

theorem mk_foldPair (rep : FQRep) (k J : ℕ) (x : FQpair (k + J)) :
    ∀ fd : List (ℕ × ℕ), FQ.mk (foldPair k J fd x) = rebaseMap (cfFQ rep k J) fd (FQ.mk x)
  | [] => rfl
  | jd :: fd => by
    rw [rebaseMap_cons, ← mk_foldPair rep k J x fd]
    simp only [foldPair, List.foldr_cons]
    show _ = (opsFQ rep k J).rebase jd.1 jd.2 _
    simp only [opsFQ]
    split_ifs <;> rfl

/-- The order at `x_{k+1+i}` after the re-basing: times `dᵢ` (distinct keys, positive divisors). -/
theorem ordV_foldPow (k i : ℕ) : ∀ (fd : List (ℕ × ℕ)), (fd.map (·.1)).Nodup → (∀ jd ∈ fd, 0 < jd.2) →
    ∀ (s : SP), WF s → s.isZero = false →
      WF (fd.foldr (fun jd t => powVar (k + 1 + jd.1) jd.2 t) s) ∧
      (fd.foldr (fun jd t => powVar (k + 1 + jd.1) jd.2 t) s).isZero = false ∧
      ordV (k + 1 + i) (fd.foldr (fun jd t => powVar (k + 1 + jd.1) jd.2 t) s) =
        lookD fd i 1 * ordV (k + 1 + i) s
  | [], _, _, s, hs, h0 => by simp [lookD, hs, h0]
  | (j, d) :: fd, hnd, hpos, s, hs, h0 => by
    obtain ⟨hw, hz, ho⟩ := ordV_foldPow k i fd (List.nodup_cons.mp hnd).2
      (fun jd h => hpos jd (List.mem_cons_of_mem _ h)) s hs h0
    have hd : 0 < d := hpos (j, d) List.mem_cons_self
    simp only [List.foldr_cons]
    refine ⟨wf_powVar hd _ hw, by rw [isZero_powVar]; exact hz, ?_⟩
    rw [ordV_powVar hd hw hz, ho, lookD_cons]
    by_cases hji : j = i
    · subst hji
      have hnot : j ∉ fd.map (·.1) := (List.nodup_cons.mp hnd).1
      have h1 : lookD fd j 1 = 1 := lookD_not_mem fd j 1 (by simpa using hnot)
      rw [if_pos rfl, if_pos rfl, h1, one_mul]
    · rw [if_neg (by omega), if_neg hji, one_mul]


theorem foldPair_val (k J : ℕ) (x : FQpair (k + J)) : ∀ fd : List (ℕ × ℕ), (∀ jd ∈ fd, jd.1 < J ∧ 0 < jd.2) →
    (foldPair k J fd x).n.val = fd.foldr (fun jd t => powVar (k + 1 + jd.1) jd.2 t) x.n.val ∧
    (foldPair k J fd x).d.val = fd.foldr (fun jd t => powVar (k + 1 + jd.1) jd.2 t) x.d.val
  | [], _ => ⟨rfl, rfl⟩
  | jd :: fd, hk => by
    obtain ⟨h1, h2⟩ := foldPair_val k J x fd (fun jd' h => hk jd' (List.mem_cons_of_mem _ h))
    have hj := hk jd List.mem_cons_self
    have hlt : k + 1 + jd.1 < k + J + 1 := by omega
    have hmax : max jd.2 1 = jd.2 := max_eq_left hj.2
    have e : foldPair k J (jd :: fd) x = FQpair.rebase ⟨k + 1 + jd.1, hlt⟩ jd.2 (foldPair k J fd x) := by
      simp only [foldPair, List.foldr_cons, dif_pos hlt]
    rw [e]
    refine ⟨?_, ?_⟩
    · show powVar _ (max jd.2 1) (foldPair k J fd x).n.val = _
      rw [hmax, h1]; rfl
    · show powVar _ (max jd.2 1) (foldPair k J fd x).d.val = _
      rw [hmax, h2]; rfl

/-- A nonzero value has a nonzero numerator. -/
theorem n_ne_zero_of_mk {m : ℕ} {x : FQpair m} (h : FQ.mk x ≠ 0) : x.n.val.isZero = false := by
  cases hz : x.n.val.isZero with
  | false => rfl
  | true =>
    exfalso
    apply h
    apply Quotient.sound
    show denK m x.n.val * denK m (c 1) = denK m (c 0) * denK m x.d.val
    have h0 : denK m x.n.val = 0 := by
      apply MvPolynomial.rename_injective _ Fin.val_injective
      rw [rename_denK x.n.wf x.n.bd, den_isZero hz, map_zero]
    rw [h0, zero_mul]
    simp [denK_c]

/-- **The exponent read off a representative, after the re-basing:** times `dᵢ`. -/
theorem expo_rebase (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) (k J : ℕ)
    (fd : List (ℕ × ℕ)) (hk : ∀ jd ∈ fd, jd.1 < J ∧ 0 < jd.2) (hnd : (fd.map (·.1)).Nodup)
    {κ : FQ (k + J)} (hκ : κ ≠ 0) (i : ℕ) :
    (ordV (k + 1 + i) (rep (rebaseMap (cfFQ rep k J) fd κ)).n.val : ℤ) -
        ordV (k + 1 + i) (rep (rebaseMap (cfFQ rep k J) fd κ)).d.val =
      ((ordV (k + 1 + i) (rep κ).n.val : ℤ) - ordV (k + 1 + i) (rep κ).d.val) * (lookD fd i 1 : ℕ) := by
  set x := rep κ with hxdef
  have hmk : FQ.mk (rep (rebaseMap (cfFQ rep k J) fd κ)) = FQ.mk (foldPair k J fd x) := by
    rw [hrep, mk_foldPair, hxdef, hrep]
  have hpos : ∀ jd ∈ fd, 0 < jd.2 := fun jd h => (hk jd h).2
  obtain ⟨hvn, hvd⟩ := foldPair_val k J x fd hk
  have hx0 : x.n.val.isZero = false := n_ne_zero_of_mk (by rw [hxdef, hrep]; exact hκ)
  obtain ⟨-, hzn, hon⟩ := ordV_foldPow k i fd hnd hpos x.n.val x.n.wf hx0
  obtain ⟨-, hzd, hod⟩ := ordV_foldPow k i fd hnd hpos x.d.val x.d.wf x.hd
  have hψ0 : rebaseMap (cfFQ rep k J) fd κ ≠ 0 := by
    intro h0
    apply hκ
    have hinj := rebaseMap_injective (cf := cfFQ rep k J) (h := rebaseLawful_cfFQ rep k J) fd
    apply hinj
    rw [h0]
    obtain ⟨f, hf⟩ := rebaseMap_hom (cf := cfFQ rep k J) (h := rebaseLawful_cfFQ rep k J) fd
    rw [← hf, map_zero]
  have hy0 : (rep (rebaseMap (cfFQ rep k J) fd κ)).n.val.isZero = false :=
    n_ne_zero_of_mk (by rw [hrep]; exact hψ0)
  have hr := ordV_pair_resp (k + 1 + i) (rep (rebaseMap (cfFQ rep k J) fd κ)).n.wf
    (rep (rebaseMap (cfFQ rep k J) fd κ)).d.wf (foldPair k J fd x).n.wf (foldPair k J fd x).d.wf
    hy0 (rep (rebaseMap (cfFQ rep k J) fd κ)).hd (by rw [hvn]; exact hzn) (by rw [hvd]; exact hzd)
    (den_eq_of_mk_eq hmk)
  rw [hr, hvn, hvd, hon, hod]
  push_cast
  ring


theorem mapM_some_forall₂ {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (vs : List β), l.mapM f = some vs → List.Forall₂ (fun a b => f a = some b) l vs
  | [], vs, h => by simp at h; subst h; exact .nil
  | a :: l, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons hb (mapM_some_forall₂ f l bs hbs)

/-- The exponents after the re-basing, entry by entry: times `d`. -/
theorem expos_scale (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) (k J : ℕ)
    (fd : List (ℕ × ℕ)) (hk : ∀ jd ∈ fd, jd.1 < J ∧ 0 < jd.2) (hnd : (fd.map (·.1)).Nodup)
    {κ : FQ (k + J)} (hκ : κ ≠ 0) :
    ∀ (ex : List (ℕ × FQ (k + J))) (vs : List ℕ), (∀ e ∈ ex, e.1 < J ∧ e.2 = (symsFQ k J).getD e.1 0) →
      List.Forall₂ (fun e v => varOf rep e.2 = some v) ex vs →
      vs.map (fun v => (ordV v (rep (rebaseMap (cfFQ rep k J) fd κ)).n.val : ℤ) -
          ordV v (rep (rebaseMap (cfFQ rep k J) fd κ)).d.val) =
        scaleEx fd ex (vs.map fun v => (ordV v (rep κ).n.val : ℤ) - ordV v (rep κ).d.val)
  | [], [], _, _ => by simp [scaleEx]
  | e :: ex, v :: vs, hex, .cons hv hrest => by
    have he := hex e List.mem_cons_self
    rw [he.2, symsFQ_getD k J _ he.1] at hv
    have hv' : v = k + 1 + e.1 := varOf_fvar rep hrep _ hv
    simp only [List.map_cons, scaleEx_cons]
    rw [expos_scale rep hrep k J fd hk hnd hκ ex vs (fun e' h => hex e' (List.mem_cons_of_mem _ h)) hrest,
      hv', expo_rebase rep hrep k J fd hk hnd hκ e.1]

/-- **`hsplit` for `cfFQ`** (nonzero constants; the exp entries' symbols; distinct keys). -/
theorem hsplit_FQ (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) (k J : ℕ)
    (fd : List (ℕ × ℕ)) (hk : ∀ jd ∈ fd, jd.1 < J ∧ 0 < jd.2) (hnd : (fd.map (·.1)).Nodup)
    (ex : List (ℕ × FQ (k + J))) (hex : ∀ e ∈ ex, e.1 < J ∧ e.2 = (symsFQ k J).getD e.1 0)
    (κ : FQ (k + J)) (hκ : κ ≠ 0) :
    (cfFQ rep k J).ops.splitSym (ex.map (·.2)) (rebaseMap (cfFQ rep k J) fd κ) =
      ((cfFQ rep k J).ops.splitSym (ex.map (·.2)) κ).map
        (fun r => (rebaseMap (cfFQ rep k J) fd r.1, scaleEx fd ex r.2)) := by
  have hrep? : ∀ x : FQ (k + J), rep? rep x = some (rep x) := fun x => by
    unfold rep?; simp [hrep]
  show (opsFQ rep k J).splitSym _ _ = ((opsFQ rep k J).splitSym _ _).map _
  simp only [opsFQ, hrep?, Option.bind_eq_bind, Option.bind_some]
  cases hm : (ex.map (·.2)).mapM (varOf rep) with
  | none => simp
  | some vs =>
    simp only [Option.bind_some, Option.pure_def, Option.map_some, Option.some.injEq, Prod.mk.injEq]
    have h2 : List.Forall₂ (fun e v => varOf rep e.2 = some v) ex vs := by
      have := mapM_some_forall₂ (varOf rep) _ vs hm
      rw [List.forall₂_map_left_iff] at this
      exact this
    have hsc := expos_scale rep hrep k J fd hk hnd hκ ex vs hex h2
    refine ⟨?_, hsc⟩
    rw [hsc]
    obtain ⟨f, hf⟩ := rebaseMap_hom (cf := cfFQ rep k J) (h := rebaseLawful_cfFQ rep k J) fd
    have hσ : ∀ e ∈ ex, rebaseMap (cfFQ rep k J) fd e.2 = e.2 ^ lookD fd e.1 1 := by
      intro e he
      obtain ⟨h1, h2⟩ := hex e he
      rw [h2]
      exact rebaseMap_sym (cf := cfFQ rep k J) (rebaseLawful_cfFQ rep k J) fd hnd
        (fun jd h => ⟨by simp [cfFQ, symsFQ_length]; exact (hk jd h).1, (hk jd h).2⟩) e.1
        (by simp [cfFQ, symsFQ_length]; exact h1)
    have hp := prodE_scaleEx _ ⟨f, hf⟩ fd ex
      (vs.map fun v => (ordV v (rep κ).n.val : ℤ) - ordV v (rep κ).d.val) hσ
    rw [List.zip_map_left, List.foldr_map, List.zip_map_left, List.foldr_map]
    simp only [Prod.map, id] at hp ⊢
    rw [hp, ← hf, map_div₀]

end Risch.TB.FQOps
