import Risch.Spec.Tower.P11bFields

/-!
# The integrator's transcendental core (S1), M3: `refines`, and `p11bLevel`

`refines` at `rdeE`/`dv` (P11a's exp step), by a restatement of `rdeExp`'s tail in
continuation-passing form (`rdeExpK`, `rdeExpTail`; `rdeExp_eq_K` by `rfl`), so the congruence over
the lower answers is proved stage by stage without unfolding `rdeExp` in one goal; the induction over
the tower (`implComp_lib`); the outcome kinds (`ioutKind_libOut`); `p11bLevel : P11bLevel`.

ADR 0036 (signed off by the lead 2026-11-16), M3; amendments B (§13) and C (§14).
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.Rde Risch.QLog
open CompPoly (CPolynomial)
open scoped Differential

universe u

/-! ## `rdeExp`'s tail, restated (M3's own code; P11a's body is unchanged) -/

section Tail

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

/-- The continuation `rdeExp` hands its tail: `a'`, `b`, `c`, the bound, the pending questions,
and the final solution check. -/
abbrev RdeExpCont := Poly (Lvl n) → Poly (Lvl n) → Poly (Lvl n) → ℤ →
    List (PLDQ (T'.snoc (.exp b0))) → (Poly (Lvl n) → RdeOutX (T'.snoc (.exp b0))) →
    RdeOutX (T'.snoc (.exp b0))

/-- **`rdeExp`'s head**, verbatim, with its tail abstracted as a continuation `k`. -/
def rdeExpK (elem : Lvl n → ExpLogDerivAns (Lvl n)) (k : RdeExpCont T' b0)
    (f g : Lvl (n + 1)) : RdeOutX (T'.snoc (.exp b0)) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  let tp : Poly (Lvl n) := CPolynomial.C η₀ * CPolynomial.X
  let w := weakNormWit η₀ (ofL f)
  let q₀ := w.1
  let fb : Frac (Lvl n) := ofL f - ofP (Poly.polyDM tp q₀) / ofP q₀
  let gb : Frac (Lvl n) := ofP q₀ * ofL g
  if !w.2.check tp fb then .err else
  let nd := ndWitExp η₀ fb gb
  if !nd.check tp fb gb then .err else
  if CPolynomial.modU (nd.sd.dn * nd.h ^ 2) nd.se.dn ≠ 0 then .no else
  let a := nd.sd.dn * nd.h
  let b : Frac (Lvl n) := ofP a * fb - ofP (nd.sd.dn * Poly.polyDM tp nd.h)
  let c : Frac (Lvl n) := ofP (nd.sd.dn * nd.h ^ 2) * gb
  let ask₁ := decide (b ≠ 0 ∧ ordTX b = 0)
  let α₁ := alphaSDX a b
  let ans₁ : ExpLogDerivAns (Lvl n) := if ask₁ then elem α₁ else .no
  match specialDenomExpX η₀ a b c ans₁ with
  | none => .err
  | some (a', b', c', nsd) =>
    let pend₁ : List (PLDQ (T'.snoc (.exp b0))) :=
      if ask₁ && ans₁.isUndec then [askAt T' b0 α₁ .specialDenom nsd] else []
    match asPoly b', asPoly c' with
    | some bP, some cP =>
      let ask₂ := decide (bP ≠ 0 ∧ a'.natDegree = bP.natDegree)
      let α₂ := -bP.leadingCoeff / a'.leadingCoeff
      let ans₂ : ExpLogDerivAns (Lvl n) := if ask₂ then elem α₂ else .no
      match boundExpX η₀ a' bP cP ans₂ with
      | none => .err
      | some B =>
        let pend₂ : List (PLDQ (T'.snoc (.exp b0))) :=
          if ask₂ && ans₂.isUndec then [askAt T' b0 α₂ .degreeBound B (some (a', bP, cP))] else []
        k a' bP cP B (pend₁ ++ pend₂) fun q =>
          let r : Frac (Lvl n) := ofP q / ofP (CPolynomial.X ^ (-nsd).toNat)
          let y : Lvl (n + 1) := toL ((r / ofP nd.h) / ofP q₀)
          if (T'.snoc (.exp b0)).D y + f * y = g then .sol y else .err
    | _, _ => .err

/-- **`rdeExp`'s tail**, verbatim: the SPDE loop with the cancellation stages, finished. -/
def rdeExpTail (elem : Lvl n → ExpLogDerivAns (Lvl n))
    (rde' : Lvl n → Lvl n → Ans3 (Lvl n) (PLDQ (T'.snoc (.exp b0))))
    (deriv' : Lvl n → Ans3 (Lvl n) (PLDQ (T'.snoc (.exp b0)))) : RdeExpCont T' b0 :=
  fun a' bP cP B pend fin =>
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  let tp : Poly (Lvl n) := CPolynomial.C η₀ * CPolynomial.X
  let term (b c : Poly (Lvl n)) (m : ℤ) : SolOutU (Poly (Lvl n)) (PLDQ (T'.snoc (.exp b0))) :=
    if b = 0 then cancelExpZeroX η₀ rde' deriv' c m
    else if b.natDegree = 0 then
      let β := b.coeff 0
      let ansb := elem β
      let intAns := match ansb with
        | .yes m' z => intExpX η₀ β m' z rde' deriv' c m
        | _ => .none
      cancelExpStageX (fun β => askAt T' b0 β .cancel m) η₀ β ansb intAns rde' c m
    else match noCancel1X η₀ b c m with | some q => .sol q | none => .no
  match finishWith pend (spdeLoop tp term (B.toNat + 2) a' bP cP B) with
  | .sol q => fin q
  | .no => .no
  | .undecided qs => .undecided qs
  | .reject => .err

/-- **The restatement is `rdeExp`** (definitionally). -/
theorem rdeExp_eq_K (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n))
    (rB : Lvl n → Lvl n → RdeOutX T') (dB : Lvl n → Ans3 (Lvl n) (PLDQ T')) (f g : Lvl (n + 1)) :
    rdeExp T' b0 elem rB dB f g =
      rdeExpK T' b0 (elem (T'.D b0)) (rdeExpTail T' b0 (elem (T'.D b0))
        (fun β γ => rdeAns (.exp b0) (rB β γ)) (fun γ => derivAns (.exp b0) (dB γ))) f g :=
  rfl

end Tail

/-! ## The congruence over the lower answers -/

section CongrK

variable {n : ℕ}

/-- Equal, or `undecided` on both sides (P11a's RDE output). -/
def RX {T : Tower n} (x y : RdeOutX T) : Prop := x = y ∨ ∃ q q', x = .undecided q ∧ y = .undecided q'

theorem rdeAns_R3 {T : Tower n} (s : Step n) {x y : RdeOutX T} (h : RX x y) :
    R3 (rdeAns s x) (rdeAns s y) := by
  rcases h with rfl | ⟨q, q', rfl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_, _, rfl, rfl⟩

theorem derivAns_R3 {T : Tower n} (s : Step n) {x y : Ans3 (Lvl n) (PLDQ T)} (h : R3 x y) :
    R3 (derivAns s x) (derivAns s y) := by
  rcases h with rfl | ⟨q, q', rfl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_, _, rfl, rfl⟩

variable (T' : Tower n) (b0 : Lvl n)

theorem rdeExpK_congr (e : Lvl n → ExpLogDerivAns (Lvl n)) (k1 k2 : RdeExpCont T' b0)
    (hk : ∀ a b c B p fin, RX (k1 a b c B p fin) (k2 a b c B p fin)) (f g : Lvl (n + 1)) :
    RX (rdeExpK T' b0 e k1 f g) (rdeExpK T' b0 e k2 f g) := by
  unfold rdeExpK
  dsimp only
  split_ifs
  all_goals (try split)
  all_goals (try split)
  all_goals (try split)
  all_goals first | exact .inl rfl | exact hk _ _ _ _ _ _

theorem rdeExpTail_congr (e : Lvl n → ExpLogDerivAns (Lvl n))
    (r1 r2 : Lvl n → Lvl n → Ans3 (Lvl n) (PLDQ (T'.snoc (.exp b0))))
    (hr : ∀ x y, R3 (r1 x y) (r2 x y))
    (d1 d2 : Lvl n → Ans3 (Lvl n) (PLDQ (T'.snoc (.exp b0)))) (hd : ∀ x, R3 (d1 x) (d2 x)) :
    ∀ a b c B p fin, RX (rdeExpTail T' b0 e r1 d1 a b c B p fin)
      (rdeExpTail T' b0 e r2 d2 a b c B p fin) := by
  intro a b c B p fin
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold rdeExpTail
  dsimp only
  have ht : ∀ (b c : Poly (Lvl n)) (m : ℤ), RS
      (if b = 0 then cancelExpZeroX (T'.D b0) r1 d1 c m
        else if b.natDegree = 0 then
          cancelExpStageX (fun β => askAt T' b0 β .cancel m) (T'.D b0) (b.coeff 0) (e (b.coeff 0))
            (match e (b.coeff 0) with
              | .yes m' z => intExpX (T'.D b0) (b.coeff 0) m' z r1 d1 c m
              | _ => .none) r1 c m
        else match noCancel1X (T'.D b0) b c m with | some q => .sol q | none => .no)
      (if b = 0 then cancelExpZeroX (T'.D b0) r2 d2 c m
        else if b.natDegree = 0 then
          cancelExpStageX (fun β => askAt T' b0 β .cancel m) (T'.D b0) (b.coeff 0) (e (b.coeff 0))
            (match e (b.coeff 0) with
              | .yes m' z => intExpX (T'.D b0) (b.coeff 0) m' z r2 d2 c m
              | _ => .none) r2 c m
        else match noCancel1X (T'.D b0) b c m with | some q => .sol q | none => .no) := by
    intro b c m
    split_ifs
    · exact cancelExpZeroX_congr _ r1 r2 hr d1 d2 hd c m
    · refine cancelExpStageX_congr _ _ _ _ _ _ ?_ r1 r2 hr c m
      rcases e (b.coeff 0) with ⟨m', z⟩ | _ | _
      · exact intExpX_congr _ _ _ _ r1 r2 hr d1 d2 hd c m
      · exact R3.refl _
      · exact R3.refl _
    · exact RS.refl _
  rcases finishWith_congr p _ _ (spdeLoop_congr _ _ _ ht (B.toNat + 2) a b c B) with
    he | ⟨q, q', h1, h2⟩
  · rw [he]; exact .inl rfl
  · rw [h1, h2]; exact .inr ⟨_, _, rfl, rfl⟩

/-- **`rdeExp` is insensitive to which questions a lower `undecided` cites** (and reads its leaf
oracle only at `η₀ = Db₀`). -/
theorem rdeExp_congr (e1 e2 : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (he : e1 (T'.D b0) = e2 (T'.D b0))
    (r1 r2 : Lvl n → Lvl n → RdeOutX T') (hr : ∀ x y, RX (r1 x y) (r2 x y))
    (d1 d2 : Lvl n → Ans3 (Lvl n) (PLDQ T')) (hd : ∀ x, R3 (d1 x) (d2 x)) (f g : Lvl (n + 1)) :
    RX (rdeExp T' b0 e1 r1 d1 f g) (rdeExp T' b0 e2 r2 d2 f g) := by
  rw [rdeExp_eq_K, rdeExp_eq_K, he]
  exact rdeExpK_congr T' b0 _ _ _ (rdeExpTail_congr T' b0 _ _ _
    (fun x y => rdeAns_R3 _ (hr x y)) _ _ (fun x => derivAns_R3 _ (hd x))) f g

theorem all_R3 {A Q : Type} : ∀ {l1 l2 : List (Ans3 A Q)}, List.Forall₂ R3 l1 l2 →
    R3 (Ans3.all l1) (Ans3.all l2)
  | [], [], .nil => .inl rfl
  | x :: xs, y :: ys, .cons hxy hs => by
    have ih := all_R3 hs
    simp only [Ans3.all]
    rcases hxy with rfl | ⟨q, q', rfl, rfl⟩
    · rcases ih with he | ⟨r, r', h1, h2⟩
      · rw [he]; exact .inl rfl
      · rw [h1, h2]
        rcases x with _ | _ | _ <;> simp only [] <;>
          first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩
    · rcases ih with he | ⟨r, r', h1, h2⟩
      · rw [he]
        rcases Ans3.all ys with _ | _ | _ <;> simp only [] <;>
          first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩
      · rw [h1, h2]; exact .inr ⟨_, _, rfl, rfl⟩

theorem map_R3 {A B Q : Type} (f : A → B) {x y : Ans3 A Q} (h : R3 x y) :
    R3 (Ans3.map f x) (Ans3.map f y) := by
  rcases h with rfl | ⟨q, q', rfl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_, _, rfl, rfl⟩

theorem forall₂_map_append {ι A Q : Type} (c1 c2 : ι → Ans3 A Q) (h : ∀ i, R3 (c1 i) (c2 i))
    {x y : Ans3 A Q} : ∀ (l : List ι), R3 x y → List.Forall₂ R3 (l.map c1 ++ [x]) (l.map c2 ++ [y])
  | [], hxy => .cons hxy .nil
  | i :: l, hxy => .cons (h i) (forall₂_map_append c1 c2 h l hxy)

/-- **`derivExp` likewise.** -/
theorem derivExp_congr (r1 r2 : Lvl n → Lvl n → RdeOutX T') (hr : ∀ x y, RX (r1 x y) (r2 x y))
    (d1 d2 : Lvl n → Ans3 (Lvl n) (PLDQ T')) (hd : ∀ x, R3 (d1 x) (d2 x)) (γ : Lvl (n + 1)) :
    R3 (derivExp T' b0 r1 d1 γ) (derivExp T' b0 r2 d2 γ) := by
  unfold derivExp
  dsimp only
  split
  · exact map_R3 _ (all_R3 (forall₂_map_append _ _ (fun i => map_R3 _ (rdeAns_R3 _ (hr _ _))) _
      (map_R3 _ (derivAns_R3 _ (hd _)))))
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl

end CongrK

/-! ## `refines` at `rdeE`/`dv` -/

section RefinesC

variable {n : ℕ} (T : Tower n)

/-- Under `libS`, the `rdeE` callback is P11a's driver, up to which questions an `undecided` cites. -/
theorem rdeEOf_libS (hT : T.IsLogBelowExp) (hreg : IsRegularTower T) (x y : Lvl n) :
    RX (rdeEOf T (libS.{u} T) x y) (rdeXWith combFam T x y) := by
  unfold rdeEOf
  have hb := (isLogBelowExpB_iff T).mpr hT
  cases hl : rdeELib T x y with
  | some a =>
    rw [libS_ans T hreg (show libOut T (.rdeE x y) = .ans (some a) by simp [libOut, rdeELeaf, hl])]
    unfold rdeELib at hl
    simp only [hb, ↓reduceIte] at hl
    revert hl
    rcases rdeXWith combFam T x y with z | _ | qs | _ <;> simp [rdeERet] <;>
      intro h <;> subst h <;> exact .inl rfl
  | none =>
    rw [libS_open T (show libOut T (.rdeE x y) = .open_ by simp [libOut, rdeELeaf, hl])]
    have hne := rdeXWith_ne_err combFam combFam_oc T hT hreg x y
    unfold rdeELib at hl
    simp only [hb, ↓reduceIte] at hl
    revert hl hne
    rcases rdeXWith combFam T x y with z | _ | qs | _ <;> simp [rdeERet, stratOf, levelOracle]
    all_goals exact .inr ⟨_, _, rfl, rfl⟩

/-- Under `libS`, the `dv` callback is P11a's derivative oracle, likewise. -/
theorem dvOf_libS (hT : T.IsLogBelowExp) (hreg : IsRegularTower T) (x : Lvl n) :
    R3 (dvOf T (libS.{u} T) x) (derivXWith combFam T x) := by
  unfold dvOf
  have hb := (isLogBelowExpB_iff T).mpr hT
  cases hl : dvLib T x with
  | some a =>
    rw [libS_ans T hreg (show libOut T (.dv x) = .ans (some a) by simp [libOut, dvLeaf, hl])]
    unfold dvLib at hl
    simp only [hb, ↓reduceIte] at hl
    revert hl
    rcases derivXWith combFam T x with z | _ | qs <;> simp [dvRet] <;>
      intro h <;> subst h <;> exact .inl rfl
  | none =>
    rw [libS_open T (show libOut T (.dv x) = .open_ by simp [libOut, dvLeaf, hl])]
    unfold dvLib at hl
    simp only [hb, ↓reduceIte] at hl
    revert hl
    rcases derivXWith combFam T x with z | _ | qs <;> simp [dvRet, stratOf, levelOracle]
    all_goals exact .inr ⟨_, _, rfl, rfl⟩

/-- **`rdeE`'s step under `libS` is the library's answer.** -/
theorem stepImpl_rdeE_lib (s : Step n) (hreg : IsRegularTower (T.snoc s)) (β γ : Lvl (n + 1)) :
    (stepImpl.{u} T s (.rdeE β γ)).eval (libS.{u} T) = libOut (T.snoc s) (.rdeE β γ) := by
  have hreg' : IsRegularTower T := IsRegularTower.of_snoc hreg
  cases s with
  | log u hu => rfl
  | exp b0 =>
    by_cases hb : (T.snoc (.exp b0)).isLogBelowExpB = true
    · have hT : T.IsLogBelowExp := (isLogBelowExpB_iff _).mp hb
      have e : stepImpl.{u} T (.exp b0) (.rdeE β γ) =
          (rdeExpProg T b0 (pldT.{u} T) (rdeET.{u} T) (dvT.{u} T) β γ).bind
            fun r => .ret (rdeEOut r) := by simp [stepImpl, hb]; rfl
      rw [e]
      refine (Prog.eval_bind _ _ _).trans ?_
      rw [rdeExpProg_eval (σ := libS.{u} T) T b0 (elem := pldOf T (libS.{u} T))
        (rdeBelow := rdeEOf T (libS.{u} T)) (derivBelow := dvOf T (libS.{u} T))
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)]
      have hR := rdeExp_congr T b0 _ (combFam T) (funext (pldOf_libS T b0 hreg)) _ _
        (rdeEOf_libS T hT hreg') _ _ (dvOf_libS T hT hreg') β γ
      have hne := rdeXWith_ne_err combFam combFam_oc (T.snoc (.exp b0)) hT hreg β γ
      have hx : rdeXWith combFam (T.snoc (.exp b0)) β γ =
          rdeExp T b0 (combFam T) (rdeXWith combFam T) (derivXWith combFam T) β γ := rfl
      show _ = rdeELeaf (T.snoc (.exp b0)) β γ
      unfold rdeELeaf rdeELib
      simp only [hb, ↓reduceIte]
      rw [hx] at hne ⊢
      rcases hR with he | ⟨q, q', h1, h2⟩
      · rw [he]
        revert hne
        rcases rdeExp T b0 (combFam T) (rdeXWith combFam T) (derivXWith combFam T) β γ with
          z | _ | qs | _ <;> simp [rdeEOut] <;> rfl
      · rw [h1, h2]; rfl
    · have hb' : (T.snoc (.exp b0)).isLogBelowExpB = false := by simpa using hb
      simp [stepImpl, hb', Prog.eval, libOut, rdeELeaf, rdeELib]; rfl

/-- **`dv`'s step under `libS` is the library's answer.** -/
theorem stepImpl_dv_lib (s : Step n) (hreg : IsRegularTower (T.snoc s)) (γ : Lvl (n + 1)) :
    (stepImpl.{u} T s (.dv γ)).eval (libS.{u} T) = libOut (T.snoc s) (.dv γ) := by
  have hreg' : IsRegularTower T := IsRegularTower.of_snoc hreg
  cases s with
  | log u hu => rfl
  | exp b0 =>
    by_cases hb : (T.snoc (.exp b0)).isLogBelowExpB = true
    · have hT : T.IsLogBelowExp := (isLogBelowExpB_iff _).mp hb
      have e : stepImpl.{u} T (.exp b0) (.dv γ) =
          (derivExpProg T b0 (rdeET.{u} T) (dvT.{u} T) γ).bind fun r => .ret (dvOut r) := by
        simp [stepImpl, hb]; rfl
      rw [e]
      refine (Prog.eval_bind _ _ _).trans ?_
      rw [derivExpProg_eval (σ := libS.{u} T) T b0
        (rdeBelow := rdeEOf T (libS.{u} T)) (derivBelow := dvOf T (libS.{u} T))
        (fun _ _ => rfl) (fun _ => rfl)]
      have hR := derivExp_congr T b0 _ _ (rdeEOf_libS T hT hreg') _ _ (dvOf_libS T hT hreg') γ
      have hx : derivXWith combFam (T.snoc (.exp b0)) γ =
          derivExp T b0 (rdeXWith combFam T) (derivXWith combFam T) γ := rfl
      show _ = dvLeaf (T.snoc (.exp b0)) γ
      unfold dvLeaf dvLib
      simp only [hb, ↓reduceIte]
      rw [hx]
      rcases hR with he | ⟨q, q', h1, h2⟩
      · rw [he]
        rcases derivExp T b0 (rdeXWith combFam T) (derivXWith combFam T) γ with z | _ | qs <;>
          simp [dvOut] <;> rfl
      · rw [h1, h2]; rfl
    · have hb' : (T.snoc (.exp b0)).isLogBelowExpB = false := by simpa using hb
      simp [stepImpl, hb', Prog.eval, libOut, dvLeaf, dvLib]; rfl

end RefinesC

/-! ## The induction, the outcome kinds, and `p11bLevel` -/

section Assemble

/-- **Under the library oracle, every composed tree computes the library's outcome** (by induction
on the tower: `implComp_snoc_eval` and the per-class step lemmas). -/
theorem implComp_lib : ∀ {n : ℕ} (T : Tower n), IsRegularTower T → ∀ q : LQ n,
    (implComp p11bImpl.{u} T q).eval (stratOf (oracleBelow.{u} T)) = libOut T q
  | 0, .base, _, _ => rfl
  | _, .snoc T s, hreg, q => by
    refine (implComp_snoc_eval T s (implComp_lib T hreg.of_snoc) q).trans ?_
    cases q with
    | int a => exact stepImpl_int_lib T s hreg a
    | li α η => exact stepImpl_li_lib T s hreg α η
    | rde c hs g' => exact stepImpl_rde_lib T s hreg c hs g'
    | pld η α => cases s <;> rfl
    | prde g M rhs => exact stepImpl_prde_lib T s hreg g M rhs
    | ld α => exact stepImpl_ld_lib T s hreg α
    | rdeE β γ => exact stepImpl_rdeE_lib T s hreg β γ
    | dv γ => exact stepImpl_dv_lib T s hreg γ

/-- **The library's outcome has `libKind`'s kind** (on a regular tower the drivers'
LimitedIntegrate cites nothing, `drvs_li_nil`). -/
theorem ioutKind_libOut {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (q : LQ n) :
    ioutKind (libOut T q) = libKind T q := by
  cases q with
  | int a => simp only [libOut, libKind]; cases runUW combFam T a <;> rfl
  | li α η =>
    simp only [libOut, libKind]
    cases h : (drvs combFam T).li α η with
    | none => rfl
    | some r =>
      obtain ⟨r, qs⟩ := r
      have hq := drvs_li_nil T hreg α η r qs h
      subst hq
      cases r <;> rfl
  | rde c hs g' => simp only [libOut, libKind]; cases rdeFromParam _ _ _ <;> rfl
  | pld η α => rfl
  | prde g M rhs => simp only [libOut, libKind]; cases prdeLib T g M rhs <;> rfl
  | ld α => simp only [libOut, libKind]; cases ldLib T α <;> rfl
  | rdeE β γ => simp only [libOut, libKind, rdeELeaf]; cases rdeELib T β γ <;> rfl
  | dv γ => simp only [libOut, libKind, dvLeaf]; cases dvLib T γ <;> rfl

/-- **`p11bLevel`: the concrete implementation** (E5g): the trees of the P11b provenance bodies and
P11a's exp-level RDE, with every field proved. -/
def p11bLevel : P11bLevel.{u} where
  toLevelImpl := p11bImpl.{u}
  step_qlog := fun T s hreg q hq σ _ => stepImpl_qlogq T σ s hreg q hq
  step_qlog_coeff := fun T s hreg q hq σ q' hq' _ => stepImpl_qlogq T σ s hreg q hq q' hq'
  refines := fun T hreg q => by
    show ioutKind ((implComp p11bImpl.{u} T q).eval _) = _
    rw [implComp_lib T hreg q]
    exact ioutKind_libOut T hreg q

end Assemble

end Risch.S1
