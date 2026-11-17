import Risch.Spec.Tower.Drivers
import Risch.Spec.Tower.Descent

/-!
# The integrator's transcendental core (S1), M3: amendment B's obligations 1, 2 and 5

ADR 0036 §13.7, per tree (before `p11bLevel` and `implComp` exist):
- **Obligation 1** (value-level `step_decides` for `prde`): under every checked strategy decisive on
  it, `paramPrimX`'s and `paramExpX`'s trees evaluate to their value under the library's own checked
  answers `libStrat` (`paramPrimXProg_inv`, `paramExpXProg_inv`), whose uncited part is exactly
  `prdeLib`'s (`paramPrimXProg_decides`, `paramExpXProg_decides`). The bodies read each checked
  answer only through its canonical part: `li`'s `c` (unique at a regular log step, `li_rel`),
  `ld`'s `z` up to a constant factor (`ld_scale_inv`, `ld_rel`), the leaf's `s` (unique at a
  regular exp step, `pld_rel`), and `prde`'s whole answer (D12, `belowOf_extendL`). Trigger 8 does
  not fire for these trees. The proof: a decisive σ agrees on its path with `extendL σ` (σ's
  answers, the library's elsewhere; `eval_extendL`), whose callbacks are related pointwise to the
  library's; the bodies are congruent under the relations (`paramPrimX_congr`, `paramExpXE_congr`).
- **Obligation 2** (`ld`'s `no`): a `no` from `logDeriv3`'s step trees under a checked (and, at an
  exp step, decisive) strategy cites nothing and is `ldLib`'s (`ldLogProg_no`, `ldExpProg_no`).
- **Obligation 5** (`refines` at `prde`/`ld`, per tree): under `libStrat` each tree's uncited
  answer is the library's (`paramPrimXProg_lib`, `paramExpXProg_lib`, `ldLogProg_lib`,
  `ldExpProg_lib`): the bodies pass every callback's citation into their result (`coreG_cut`,
  `paramPrimX_cut`, `paramExpXE_cut`), so dropping cited callback answers drops cited results.

ADR 0036 (signed off by the lead 2026-11-16); amendment B (§13, signed off 2026-11-16).
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.Rde
open CompPoly (CPolynomial)
open scoped Differential

section Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}

def LiRel (x y : Option (LIAnswer K × List Q)) : Prop :=
  x = y ∨ ∃ b b' c, x = some (.sol b c, []) ∧ y = some (.sol b' c, [])

def LdRel (x y : Option (LogDerivAns K × List Q)) : Prop :=
  x = y ∨ ∃ z c : K, c′ = 0 ∧ c ≠ 0 ∧ x = some (.yes z, []) ∧ y = some (.yes (c * z), [])

def IntRel (x y : Option (IntLimAns K × List Q)) : Prop :=
  x = y ∨ ∃ m z z', x = some (.yes m z, []) ∧ y = some (.yes m z', [])

omit [Field K] [DecidableEq K] [CharZero K] [Differential K] in
theorem intLimFrom_rel {li li' : K → K → Option (LIAnswer K × List Q)} {α η₀ : K}
    (h : LiRel (li α η₀) (li' α η₀)) :
    IntRel (intLimFrom li α η₀) (intLimFrom li' α η₀) := by
  rcases h with h | ⟨b, b', c, h1, h2⟩
  · left; simp only [intLimFrom, h]
  · simp only [intLimFrom, h1, h2]
    split
    · split_ifs
      · exact .inr ⟨_, _, _, rfl, rfl⟩
      · exact .inl rfl
    · exact .inl rfl

/-- The part of an `IntLimAns` that `boundPrimX` reads: `m` of a `yes`. -/
def intM : IntLimAns K → Option ℤ
  | .yes m _ => some m
  | .no => none

def ldKind : LogDerivAns K → Bool
  | .yes _ => true
  | .no => false

omit [CharZero K] [ToRat K] in
omit [Differential K] in
theorem boundPrimX_kind (a b : Poly K) (dc : ℕ) (x x' y y' : IntLimAns K) (L L' : LogDerivAns K)
    (hx : intM x = intM x') (hy : intM y = intM y') (hL : ldKind L = ldKind L') :
    boundPrimX a b dc x L y = boundPrimX a b dc x' L' y' := by
  cases x <;> cases x' <;> cases y <;> cases y' <;> cases L <;> cases L' <;>
    simp_all [intM, ldKind, boundPrimX]

omit [CharZero K] [ToRat K] in
theorem polyDM_C_mul (η p : Poly K) (c : K) (hc : c′ = 0) :
    Poly.polyDM η (CPolynomial.C c * p) = CPolynomial.C c * Poly.polyDM η p := by
  apply pm_injective (RingHom.id K)
  have hD : ∀ x : K, (RingHom.id K) x′ = ((RingHom.id K) x)′ := fun _ => rfl
  rw [pm_polyDM _ hD, pm_mul, pm_mul, pm_polyDM _ hD, pm_C, Derivation.leibniz,
    Differential.implicitDeriv_C]
  simp [hc]


omit [CharZero K] [ToRat K] [Differential K] in
theorem C_mul' (c z : K) : (CPolynomial.C (c * z) : Poly K) = CPolynomial.C c * CPolynomial.C z := by
  apply pm_injective (RingHom.id K)
  simp

omit [CharZero K] [ToRat K] in
/-- **`paramPrimX0` reads `ld`'s `z` only up to a constant factor** (§13.7, obligation 1): the
guard `r₁ = z′/z` and the second limited integration's argument `−lcq/(z·lc a)` are invariant
under `z ↦ c·z`, `c′ = 0`, `c ≠ 0`. -/
theorem ld_scale_inv (η₀ r₁ z c : K) (a b : Poly K) (hc : c′ = 0) (hc0 : c ≠ 0) :
    ((c * z ≠ 0 ∧ r₁ = (c * z)′ / (c * z)) ↔ (z ≠ 0 ∧ r₁ = z′ / z)) ∧
    -(a * Poly.polyDM (CPolynomial.C η₀) (CPolynomial.C (c * z)) + b * CPolynomial.C (c * z)).leadingCoeff
        / (c * z * a.leadingCoeff) =
      -(a * Poly.polyDM (CPolynomial.C η₀) (CPolynomial.C z) + b * CPolynomial.C z).leadingCoeff
        / (z * a.leadingCoeff) := by
  have hd : (c * z)′ = c * z′ := by rw [Derivation.leibniz, hc]; simp
  refine ⟨?_, ?_⟩
  · rw [hd]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨right_ne_zero_of_mul h1, ?_⟩
      rw [h2, mul_div_mul_left _ _ hc0]
    · rintro ⟨h1, h2⟩
      refine ⟨mul_ne_zero hc0 h1, ?_⟩
      rw [h2, mul_div_mul_left _ _ hc0]
  · have hC : CPolynomial.C (c * z) = CPolynomial.C c * (CPolynomial.C z : Poly K) := C_mul' c z
    rw [hC, polyDM_C_mul _ _ c hc]
    have : a * (CPolynomial.C c * Poly.polyDM (CPolynomial.C η₀) (CPolynomial.C z)) +
        b * (CPolynomial.C c * CPolynomial.C z) =
        CPolynomial.C c * (a * Poly.polyDM (CPolynomial.C η₀) (CPolynomial.C z) +
          b * CPolynomial.C z) := by ring
    rw [this, CPolynomial.leadingCoeff_mul, CPolynomial.leadingCoeff_C, mul_assoc,
      neg_div, neg_div, mul_div_mul_left _ _ hc0]

/-- `paramPrimX0` from its LimitedIntegrate and log-derivative answers on (the bound's tail). -/
def ppTail (η₀ : K) (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (a b : Poly K) (G : Fin m → RatFn K) (h : Poly K)
    (qp : Fin m → Poly K) (r₁ : K) (o1 : Option (IntLimAns K × List Q))
    (oL : Option (LogDerivAns K × List Q)) (il : K → Option (IntLimAns K × List Q)) :
    Option (ParamRdeAns (Frac K) m × List Q) :=
  let tp : Poly K := CPolynomial.C η₀
  match o1, oL with
  | some (ans1, q1), some (ansL, qL) =>
    let o2 : Option (IntLimAns K × List Q) := match ansL with
      | .yes z =>
        if ¬ (z ≠ 0 ∧ r₁ = z′ / z) then none else
        let lcq := (a * Poly.polyDM tp (CPolynomial.C z) + b * CPolynomial.C z).leadingCoeff
        il (-lcq / (z * a.leadingCoeff))
      | .no => some (.no, [])
    match o2 with
    | some (ans2, q2) =>
      let nB := boundPrimX a b (maxDeg qp) ans1 ansL ans2
      (coreG .prim η₀ below f g ⟨a, b, G, h, nB.toNat⟩).map fun r => (r.1, q1 ++ qL ++ q2 ++ r.2)
    | none => none
  | _, _ => none

theorem paramPrimX0_eq_tail (η₀ : K) (li : K → K → Option (LIAnswer K × List Q))
    (ld : K → Option (LogDerivAns K × List Q))
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) :
    paramPrimX0 η₀ li ld below f g =
      let tp : Poly K := CPolynomial.C η₀
      let fr := f.1
      let dn := fr.den
      let en := lcmL fun i => (g i).1.den
      let p := CPolynomial.gcdU dn en
      let h := monicP (CPolynomial.divR (CPolynomial.gcdU en (CPolynomial.derivative en))
        (CPolynomial.gcdU p (CPolynomial.derivative p)))
      if h = 0 then none else
      let a := dn * h
      let b := h * fr.num - dn * Poly.polyDM tp h
      let G : Fin m → RatFn K := fun i => ⟨dn * h ^ 2 * (g i).1.num, (g i).1.den, (g i).1.den_ne_zero⟩
      let d := lcmL fun i => (G i).den
      let qp : Fin m → Poly K := fun i => CPolynomial.divR ((G i).num * CPolynomial.divR d (G i).den) d
      let r₁ := -b.leadingCoeff / a.leadingCoeff
      ppTail η₀ below f g a b G h qp r₁
        (if b ≠ 0 ∧ (b.natDegree : ℤ) = a.natDegree - 1 then intLimFrom li r₁ η₀ else some (.no, []))
        (if b ≠ 0 ∧ b.natDegree = a.natDegree then ld r₁ else some (.no, []))
        (fun x => intLimFrom li x η₀) := rfl

theorem ppTail_congr (η₀ : K) (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (a b : Poly K) (G : Fin m → RatFn K) (h : Poly K)
    (qp : Fin m → Poly K) (r₁ : K) (o1 o1' : Option (IntLimAns K × List Q))
    (oL oL' : Option (LogDerivAns K × List Q)) (il il' : K → Option (IntLimAns K × List Q))
    (h1 : IntRel o1 o1') (hL : LdRel oL oL') (hil : ∀ x, IntRel (il x) (il' x)) :
    ppTail η₀ below f g a b G h qp r₁ o1 oL il = ppTail η₀ below f g a b G h qp r₁ o1' oL' il' := by
  -- the tail after `o2`, for related answers
  have key : ∀ (ans1 ans1' : IntLimAns K) (q1 : List Q), intM ans1 = intM ans1' →
      ∀ (ansL ansL' : LogDerivAns K) (qL : List Q), ldKind ansL = ldKind ansL' →
      ∀ (o2 o2' : Option (IntLimAns K × List Q)), IntRel o2 o2' →
      (match o2 with
        | some (ans2, q2) =>
          (coreG .prim η₀ below f g ⟨a, b, G, h, (boundPrimX a b (maxDeg qp) ans1 ansL ans2).toNat⟩).map
            fun (r : ParamRdeAns (Frac K) m × List Q) => (r.1, q1 ++ qL ++ q2 ++ r.2)
        | none => none) =
      (match o2' with
        | some (ans2, q2) =>
          (coreG .prim η₀ below f g ⟨a, b, G, h, (boundPrimX a b (maxDeg qp) ans1' ansL' ans2).toNat⟩).map
            fun (r : ParamRdeAns (Frac K) m × List Q) => (r.1, q1 ++ qL ++ q2 ++ r.2)
        | none => none) := by
    intro ans1 ans1' q1 hm ansL ansL' qL hk o2 o2' ho
    rcases ho with rfl | ⟨m2, z, z', rfl, rfl⟩
    · rcases o2 with _ | ⟨ans2, q2⟩
      · rfl
      · simp only [boundPrimX_kind a b _ ans1 ans1' ans2 ans2 ansL ansL' hm rfl hk]
    · simp only [boundPrimX_kind a b _ ans1 ans1' (.yes m2 z) (.yes m2 z') ansL ansL' hm rfl hk]
  -- `o2` for related `ld` answers
  have ho2 : ∀ (ansL ansL' : LogDerivAns K), (ansL = ansL' ∨ ∃ z c : K, c′ = 0 ∧ c ≠ 0 ∧
      ansL = .yes z ∧ ansL' = .yes (c * z)) →
      IntRel (match ansL with
        | .yes z =>
          if ¬ (z ≠ 0 ∧ r₁ = z′ / z) then none else
          il (-(a * Poly.polyDM (CPolynomial.C η₀) (CPolynomial.C z) + b * CPolynomial.C z).leadingCoeff
            / (z * a.leadingCoeff))
        | .no => some (.no, []))
        (match ansL' with
        | .yes z =>
          if ¬ (z ≠ 0 ∧ r₁ = z′ / z) then none else
          il' (-(a * Poly.polyDM (CPolynomial.C η₀) (CPolynomial.C z) + b * CPolynomial.C z).leadingCoeff
            / (z * a.leadingCoeff))
        | .no => some (.no, [])) := by
    rintro ansL ansL' (rfl | ⟨z, c, hc, hc0, rfl, rfl⟩)
    · cases ansL with
      | no => exact .inl rfl
      | yes z =>
        simp only
        split_ifs
        all_goals first | exact .inl rfl | exact hil _
    · obtain ⟨hg, hv⟩ := ld_scale_inv η₀ r₁ z c a b hc hc0
      simp only [hg, hv]
      split_ifs
      all_goals first | exact .inl rfl | exact hil _
  unfold ppTail
  rcases h1 with rfl | ⟨m1, z1, z1', rfl, rfl⟩
  · rcases hL with rfl | ⟨z, c, hc, hc0, rfl, rfl⟩
    · rcases o1 with _ | ⟨ans1, q1⟩
      · rfl
      rcases oL with _ | ⟨ansL, qL⟩
      · rfl
      exact key ans1 ans1 q1 rfl ansL ansL qL rfl _ _ (ho2 ansL ansL (.inl rfl))
    · rcases o1 with _ | ⟨ans1, q1⟩
      · rfl
      exact key ans1 ans1 q1 rfl (.yes z) (.yes (c * z)) [] rfl _ _ (ho2 _ _ (.inr ⟨z, c, hc, hc0, rfl, rfl⟩))
  · rcases hL with rfl | ⟨z, c, hc, hc0, rfl, rfl⟩
    · rcases oL with _ | ⟨ansL, qL⟩
      · rfl
      exact key (.yes m1 z1) (.yes m1 z1') [] rfl ansL ansL qL rfl _ _ (ho2 ansL ansL (.inl rfl))
    · exact key (.yes m1 z1) (.yes m1 z1') [] rfl (.yes z) (.yes (c * z)) [] rfl _ _
        (ho2 _ _ (.inr ⟨z, c, hc, hc0, rfl, rfl⟩))

/-- **`paramPrimX0` congruence** (obligation 1's core at a log level): `li` answers that agree but
for the integral part `b` (at `η₀`), `ld` answers that agree up to a constant factor of `z`, and the
same `below`, give the same result. -/
theorem paramPrimX0_congr (η₀ : K) (li li' : K → K → Option (LIAnswer K × List Q))
    (ld ld' : K → Option (LogDerivAns K × List Q))
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hli : ∀ α, LiRel (li α η₀) (li' α η₀)) (hld : ∀ α, LdRel (ld α) (ld' α))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) :
    paramPrimX0 η₀ li ld below f g = paramPrimX0 η₀ li' ld' below f g := by
  rw [paramPrimX0_eq_tail, paramPrimX0_eq_tail]
  simp only
  split_ifs
  all_goals first
    | rfl
    | (apply ppTail_congr <;> first | exact intLimFrom_rel (hli _) | exact Or.inl rfl | exact hld _ | exact fun x => intLimFrom_rel (hli x))

/-- **`paramPrimX` congruence** (weak normalization passes the solver through). -/
theorem paramPrimX_congr [FastResultant K] (η₀ : K) (li li' : K → K → Option (LIAnswer K × List Q))
    (ld ld' : K → Option (LogDerivAns K × List Q))
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hli : ∀ α, LiRel (li α η₀) (li' α η₀)) (hld : ∀ α, LdRel (ld α) (ld' α))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) :
    paramPrimX η₀ li ld below f g = paramPrimX η₀ li' ld' below f g := by
  simp only [paramPrimX]
  congr 1
  funext f' _ g'
  exact paramPrimX0_congr η₀ li li' ld ld' below hli hld f' g'


/-- Two leaf answers that agree but for the `z` of a correct `yes` (`s` is unique on a regular exp
step, `expLogDeriv_m_unique`). -/
def PldRel (η α : K) (x y : ExpLogDerivAns K) : Prop :=
  x = y ∨ ∃ s z z', x = .yes s z ∧ y = .yes s z' ∧ yesOkX η α x = true ∧ yesOkX η α y = true

end Generic

/-! ## An exp level: the leaf's `z` is not read -/

section ExpCongr

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

theorem sdStageE_congr (elem elem' : Lvl n → Lvl n → ExpLogDerivAns (Lvl n))
    (he : ∀ α, letI : Differential (Lvl n) := ⟨T'.D⟩; PldRel (T'.D b0) α (elem (T'.D b0) α)
      (elem' (T'.D b0) α)) {m : ℕ} (F : ExpND n m) :
    sdStageE T' b0 elem F = sdStageE T' b0 elem' F := by
  unfold sdStageE
  split
  · rename_i α _
    rcases he α with h | ⟨s, z, z', h1, h2, h3, h4⟩
    · rw [h]
    · rw [h1] at h3; rw [h2] at h4; rw [h1, h2]; simp only [h3, h4]
  · rfl

theorem bdStageE_congr (elem elem' : Lvl n → Lvl n → ExpLogDerivAns (Lvl n))
    (he : ∀ α, letI : Differential (Lvl n) := ⟨T'.D⟩; PldRel (T'.D b0) α (elem (T'.D b0) α)
      (elem' (T'.D b0) α)) {m : ℕ} (E : ExpBD n m) :
    bdStageE T' b0 elem E = bdStageE T' b0 elem' E := by
  unfold bdStageE
  split
  · rename_i α _
    rcases he α with h | ⟨s, z, z', h1, h2, h3, h4⟩
    · rw [h]
    · rw [h1] at h3; rw [h2] at h4; rw [h1, h2]; simp only [h3, h4]
  · rfl

theorem paramExpX0E_congr (elem elem' : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (below : BelowP T')
    (he : ∀ α, letI : Differential (Lvl n) := ⟨T'.D⟩; PldRel (T'.D b0) α (elem (T'.D b0) α)
      (elem' (T'.D b0) α)) {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    paramExpX0E T' b0 elem below f g = paramExpX0E T' b0 elem' below f g := by
  unfold paramExpX0E
  simp only [sdStageE_congr T' b0 elem elem' he, bdStageE_congr T' b0 elem elem' he]

theorem paramExpXE_congr (elem elem' : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (below : BelowP T')
    (he : ∀ α, letI : Differential (Lvl n) := ⟨T'.D⟩; PldRel (T'.D b0) α (elem (T'.D b0) α)
      (elem' (T'.D b0) α)) {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    paramExpXE T' b0 elem below f g = paramExpXE T' b0 elem' below f g := by
  unfold paramExpXE
  simp only [paramExpX0E_congr T' b0 elem elem' below he]

end ExpCongr

/-! ## Citations: an answer that cites a question is passed through (obligation 5)

`cutO` drops a cited answer (`some (a, qs)` with `qs ≠ []` becomes `none`), as `ldLib`/`prdeLib` do
and as the strategy-built callbacks see the library. The bodies propagate every `below`/`ld`
citation into their own result, so cutting the callbacks cuts the result. -/

section Cut

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}

/-- The uncited answer. -/
def uncited {X : Type} : Option (X × List Q) → Option X
  | some (a, []) => some a
  | _ => none

/-- An answer with its citations cut: uncited answers kept, cited ones dropped. -/
def cutO {X : Type} (x : Option (X × List Q)) : Option (X × List Q) := (uncited x).map (·, [])

omit [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] in
theorem uncited_cutO {X : Type} (x : Option (X × List Q)) : uncited (cutO x) = uncited x := by
  rcases x with _ | ⟨a, _ | ⟨q, qs⟩⟩ <;> rfl

omit [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] in
theorem cutO_map_append {X Y : Type} (f : X → Y) (qs : List Q) (x : Option (X × List Q)) :
    cutO ((cutO x).map fun r => (f r.1, qs ++ r.2)) = cutO (x.map fun r => (f r.1, qs ++ r.2)) := by
  rcases x with _ | ⟨a, _ | ⟨q, l⟩⟩ <;> rcases qs with _ | ⟨q', l'⟩ <;> rfl

omit [CharZero K] [ToRat K] in
theorem expRounds_cut (η₀ b₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) {m : ℕ} :
    ∀ (j : ℕ) (S : LStateX K m),
      expRounds η₀ b₀ (fun g M rhs => cutO (below g M rhs)) j S = cutO (expRounds η₀ b₀ below j S)
  | 0, S => rfl
  | j + 1, S => by
    simp only [expRounds]
    rcases hb : below (b₀ + (j : K) * η₀) S.M (fun l => (S.Q l).coeff j) with _ | ⟨a, _ | ⟨q, qs⟩⟩
    · rfl
    · simp only [cutO, uncited, Option.map_some]
      split_ifs
      · have ih := expRounds_cut η₀ b₀ below j (nextExp S j a)
        simp only [cutO, uncited] at ih
        rw [ih]
        rcases expRounds η₀ b₀ below j _ with _ | ⟨r, _ | ⟨q', l⟩⟩ <;> rfl
      · rfl
    · simp only [cutO, uncited, Option.map_none]
      split_ifs
      · rcases expRounds η₀ b₀ below j _ with _ | ⟨r, l⟩ <;> rfl
      · rfl

omit [CharZero K] [ToRat K] in
theorem primRounds_cut (η₀ b₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) {m : ℕ} :
    ∀ (j : ℕ) (S : LStateX K m),
      primRounds η₀ b₀ (fun g M rhs => cutO (below g M rhs)) j S = cutO (primRounds η₀ b₀ below j S)
  | 0, S => rfl
  | j + 1, S => by
    simp only [primRounds]
    rcases hb : below b₀ S.M (fun l => (S.Q l).coeff j) with _ | ⟨a, _ | ⟨q, qs⟩⟩
    · rfl
    · simp only [cutO, uncited, Option.map_some]
      split_ifs
      · have ih := primRounds_cut η₀ b₀ below j (LStateX.next η₀ S j a)
        simp only [cutO, uncited] at ih
        rw [ih]
        rcases primRounds η₀ b₀ below j _ with _ | ⟨r, _ | ⟨q', l⟩⟩ <;> rfl
      · rfl
    · simp only [cutO, uncited, Option.map_none]
      split_ifs
      · rcases primRounds η₀ b₀ below j _ with _ | ⟨r, l⟩ <;> rfl
      · rfl

/-- `coreG`'s rounds, as a function of the bound and the SPDE end state. -/
def roundsOf (κ : Kind) (η₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) {m : ℕ}
    (nBz : ℤ) (nB : ℕ) (fin : Poly K × Poly K × (Fin m → Poly K)) : Option (LStateX K m × List Q) :=
  if nBz < 0 then some (zeroStateX fin.2.2, [])
  else if 0 < fin.2.1.natDegree then some (noCancel1G (κ.tp η₀) fin.2.1 nB fin.2.2, [])
  else match κ with
    | .exp => expRounds η₀ (fin.2.1.coeff 0) below (nB + 1) (liouInitX fin.2.2 nB)
    | .prim => primRounds η₀ (fin.2.1.coeff 0) below (nB + 1) (liouInitX fin.2.2 nB)

omit [CharZero K] [ToRat K] in
theorem roundsOf_cut (κ : Kind) (η₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) {m : ℕ}
    (nBz : ℤ) (nB : ℕ) (fin : Poly K × Poly K × (Fin m → Poly K)) :
    roundsOf κ η₀ (fun g M rhs => cutO (below g M rhs)) nBz nB fin =
      cutO (roundsOf κ η₀ below nBz nB fin) := by
  unfold roundsOf
  split_ifs
  · rfl
  · rfl
  · cases κ
    · exact expRounds_cut _ _ _ _ _
    · exact primRounds_cut _ _ _ _ _

/-- `coreG` after its rounds (the basis and the constraint solve), from the rounds' state `S` and
citations `qs`. -/
def coreGPost (κ : Kind) (η₀ : K) {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (ci : CoreIn K m)
    (steps : List (ChainStepX K m)) (a b : Poly K) (q r : Fin m → Poly K) (S : LStateX K m)
    (qs : List Q) : Option (ParamRdeAns (Frac K) m × List Q) :=
  letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
  let η : Poly K := κ.tp η₀
  if hH : ci.H = 0 then none else
  let back := stepsBackX η steps a b q
  let rows := ansRowsX S r steps
  let basis : Fin (m + S.M) → Frac K :=
    Fin.append (fun i => Frac.mk ⟨back.1 i, ci.H, hH⟩)
      (fun j => Frac.mk ⟨back.2 * S.P j, ci.H, hH⟩)
  let vec : Fin (m + (m + S.M)) → Frac K :=
    Fin.addCases (fun i => -g i) (fun j => (basis j)′ + f * basis j)
  match Risch.Linear.solveSel (Rat.castHom (Frac K)) ToRat.toRat? (m + (m + S.M)) rows.length
      (Risch.Linear.Arr.ofMatrix fun j l => Frac.C (rows.get l j)) (Array.ofFn vec) with
  | .inr _ => none
  | .inl W =>
    let ans : ParamRdeAns (Frac K) m :=
      ⟨m + S.M, basis, rows.length, fun l j => Frac.C (rows.get l j),
        Risch.Linear.Arr.toVec _ W⟩
    if ansCheckX f g ans then some (ans, qs) else none

omit [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] in
theorem cutO_map_pair {X : Type} (x : Option X) (qs : List Q) :
    cutO (x.map (·, qs)) = if qs = [] then x.map (·, qs) else none := by
  rcases x with _ | a <;> rcases qs with _ | ⟨q, l⟩ <;> rfl

theorem coreGPost_qs (κ : Kind) (η₀ : K) {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (ci : CoreIn K m)
    (steps : List (ChainStepX K m)) (a b : Poly K) (q r : Fin m → Poly K) (S : LStateX K m)
    (qs : List Q) :
    coreGPost κ η₀ f g ci steps a b q r S qs =
      ((coreGPost (Q := Q) κ η₀ f g ci steps a b q r S []).map Prod.fst).map (·, qs) := by
  unfold coreGPost
  simp only
  split_ifs
  · rfl
  · split
    · rfl
    · split_ifs <;> rfl

/-- `coreG` with its rounds abstracted (`coreG_eq_T`). -/
def coreGT (κ : Kind) (η₀ : K) {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (ci : CoreIn K m)
    (R : ℤ → ℕ → Poly K × Poly K × (Fin m → Poly K) → Option (LStateX K m × List Q)) :
    Option (ParamRdeAns (Frac K) m × List Q) :=
  let η : Poly K := κ.tp η₀
  if ci.a = 0 then none else
  let d := lcmL fun i => (ci.G i).den
  let qd : Fin m → Poly K := fun i => CPolynomial.divR d (ci.G i).den
  let q0 : Fin m → Poly K := fun i => CPolynomial.divR ((ci.G i).num * qd i) d
  let r : Fin m → Poly K := fun i => (ci.G i).num * qd i - d * q0 i
  let la := ci.a.leadingCoeff
  let a := ci.a * CPolynomial.C la⁻¹
  let b := ci.b * CPolynomial.C la⁻¹
  let q : Fin m → Poly K := fun i => q0 i * CPolynomial.C la⁻¹
  let steps := stepsWitB η (2 * a.natDegree + ci.N + 3) (ci.N : ℤ) a b q
  if !(linConsCheckX d ci.G qd q0 r && stepsOkX η steps a b q) then none else
  let fin := stepsEndX η steps a b q
  let nBz : ℤ := (ci.N : ℤ) - stepsDropX steps a
  let nB : ℕ := nBz.toNat
  if fin.1 ≠ 1 ∧ 0 ≤ nBz then none else
  match R nBz nB fin with
  | none => none
  | some (S, qs) => coreGPost κ η₀ f g ci steps a b q r S qs

theorem coreG_eq_T (κ : Kind) (η₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (ci : CoreIn K m) :
    coreG κ η₀ below f g ci = coreGT κ η₀ f g ci (roundsOf κ η₀ below) := rfl

theorem coreGT_cut (κ : Kind) (η₀ : K) {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (ci : CoreIn K m)
    (R : ℤ → ℕ → Poly K × Poly K × (Fin m → Poly K) → Option (LStateX K m × List Q)) :
    coreGT κ η₀ f g ci (fun a b c => cutO (R a b c)) = cutO (coreGT κ η₀ f g ci R) := by
  unfold coreGT
  simp only
  split_ifs
  all_goals first
    | rfl
    | (generalize R _ _ _ = x
       rcases x with _ | ⟨S, _ | ⟨q₁, qs⟩⟩
       · rfl
       · rw [show cutO (some (S, ([] : List Q))) = some (S, []) from rfl]
         simp only
         rw [coreGPost_qs, cutO_map_pair]; simp
       · rw [show cutO (some (S, q₁ :: qs)) = none from rfl]
         simp only
         rw [coreGPost_qs, cutO_map_pair]; simp)

/-- **`coreG` passes citations through**: cutting `below`'s citations cuts its result's. -/
theorem coreG_cut (κ : Kind) (η₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (ci : CoreIn K m) :
    coreG κ η₀ (fun g M rhs => cutO (below g M rhs)) f g ci = cutO (coreG κ η₀ below f g ci) := by
  rw [coreG_eq_T, coreG_eq_T, ← coreGT_cut]
  congr 1
  funext a b c
  exact roundsOf_cut κ η₀ below a b c

omit [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] in
theorem cutO_eq_self {X : Type} {x : Option (X × List Q)} (h : cutO x = x) :
    ∀ a qs, x = some (a, qs) → qs = [] := by
  rintro a qs rfl
  rcases qs with _ | ⟨q, l⟩
  · rfl
  · cases h

theorem ppTail_cut (η₀ : K) (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (a b : Poly K) (G : Fin m → RatFn K) (h : Poly K)
    (qp : Fin m → Poly K) (r₁ : K) (o1 : Option (IntLimAns K × List Q))
    (oL : Option (LogDerivAns K × List Q)) (il : K → Option (IntLimAns K × List Q))
    (ho1 : cutO o1 = o1) (hil : ∀ x, cutO (il x) = il x) :
    ppTail η₀ (fun g M rhs => cutO (below g M rhs)) f g a b G h qp r₁ o1 (cutO oL) il =
      cutO (ppTail η₀ below f g a b G h qp r₁ o1 oL il) := by
  unfold ppTail
  rcases o1 with _ | ⟨ans1, q1⟩
  · rcases oL with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  have hq1 := cutO_eq_self ho1 ans1 q1 rfl
  subst hq1
  rcases oL with _ | ⟨ansL, _ | ⟨qL, qLs⟩⟩
  · rfl
  · simp only [show cutO (some (ansL, ([] : List Q))) = some (ansL, []) from rfl]
    -- the same `o2` on both sides
    generalize ho2 : (match ansL with
      | .yes z =>
        if ¬ (z ≠ 0 ∧ r₁ = z′ / z) then none else
        il (-(a * Poly.polyDM (CPolynomial.C η₀) (CPolynomial.C z) + b * CPolynomial.C z).leadingCoeff
          / (z * a.leadingCoeff))
      | .no => (some (.no, []) : Option (IntLimAns K × List Q))) = o2
    have hc2 : cutO o2 = o2 := by
      rw [← ho2]; cases ansL with
      | no => rfl
      | yes z => simp only; split_ifs <;> first | rfl | exact hil _
    rcases o2 with _ | ⟨ans2, q2⟩
    · rfl
    · have hq2 := cutO_eq_self hc2 ans2 q2 rfl
      subst hq2
      simp only [List.append_nil, List.nil_append, coreG_cut]
      rcases coreG .prim η₀ below f g _ with _ | ⟨r, _ | ⟨q, l⟩⟩ <;> rfl
  · rw [show cutO (some (ansL, qL :: qLs)) = none from rfl]
    simp only
    split
    · rename_i ans2 q2 _
      rcases coreG .prim η₀ below f g _ with _ | ⟨r, l⟩ <;> rfl
    · rfl

theorem ppTail_cut' (η₀ : K) (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (a b : Poly K) (G : Fin m → RatFn K) (h : Poly K)
    (qp : Fin m → Poly K) (r₁ : K) (o1 : Option (IntLimAns K × List Q))
    (oL oL' : Option (LogDerivAns K × List Q)) (il : K → Option (IntLimAns K × List Q))
    (ho1 : cutO o1 = o1) (hil : ∀ x, cutO (il x) = il x) (hL : oL' = cutO oL) :
    ppTail η₀ (fun g M rhs => cutO (below g M rhs)) f g a b G h qp r₁ o1 oL' il =
      cutO (ppTail η₀ below f g a b G h qp r₁ o1 oL il) := by
  subst hL; exact ppTail_cut η₀ below f g a b G h qp r₁ o1 oL il ho1 hil

omit [Field K] [DecidableEq K] [CharZero K] [Differential K] in
theorem intLimFrom_nc (li : K → K → Option (LIAnswer K × List Q))
    (hli : ∀ α η, cutO (li α η) = li α η) (α η₀ : K) :
    cutO (intLimFrom li α η₀) = intLimFrom li α η₀ := by
  unfold intLimFrom
  have h := hli α η₀
  rcases hx : li α η₀ with _ | ⟨_ | _ | _, qs⟩
  · rfl
  · rw [hx] at h
    have := cutO_eq_self h _ qs rfl
    subst this
    simp only
    split
    · split_ifs <;> rfl
    · rfl
  · rw [hx] at h
    have := cutO_eq_self h _ qs rfl
    subst this; rfl
  · rfl

/-- **`paramPrimX0` passes citations through** (`li` cites nothing). -/
theorem paramPrimX0_cut (η₀ : K) (li : K → K → Option (LIAnswer K × List Q))
    (ld : K → Option (LogDerivAns K × List Q))
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hli : ∀ α η, cutO (li α η) = li α η) {m : ℕ} (f : Frac K) (g : Fin m → Frac K) :
    paramPrimX0 η₀ li (fun α => cutO (ld α)) (fun g M rhs => cutO (below g M rhs)) f g =
      cutO (paramPrimX0 η₀ li ld below f g) := by
  rw [paramPrimX0_eq_tail, paramPrimX0_eq_tail]
  simp only
  split_ifs
  all_goals first
    | rfl
    | (apply ppTail_cut'
       · first | exact intLimFrom_nc li hli _ _ | rfl
       · exact fun x => intLimFrom_nc li hli _ _
       · rfl)

omit [CharZero K] [ToRat K] in
/-- **Weak normalization passes citations through.** -/
theorem viaWeak_cut (tp q : Poly K)
    (solve : Frac K → {m : ℕ} → (Fin m → Frac K) → Option (ParamRdeAns (Frac K) m × List Q))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) :
    viaWeak tp q (fun f' _ g' => cutO (solve f' g')) f g = cutO (viaWeak tp q solve f g) := by
  unfold viaWeak
  simp only
  split_ifs
  · rfl
  · rfl
  · generalize solve _ _ = x
    rcases x with _ | ⟨a, _ | ⟨q₁, qs⟩⟩
    · rfl
    · simp only [show cutO (some (a, ([] : List Q))) = some (a, []) from rfl]
      split_ifs <;> rfl
    · simp only [show cutO (some (a, q₁ :: qs)) = none from rfl]
      split_ifs <;> rfl

theorem paramPrimX_cut [FastResultant K] (η₀ : K) (li : K → K → Option (LIAnswer K × List Q))
    (ld : K → Option (LogDerivAns K × List Q))
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hli : ∀ α η, cutO (li α η) = li α η) {m : ℕ} (f : Frac K) (g : Fin m → Frac K) :
    paramPrimX η₀ li (fun α => cutO (ld α)) (fun g M rhs => cutO (below g M rhs)) f g =
      cutO (paramPrimX η₀ li ld below f g) := by
  simp only [paramPrimX]
  rw [← viaWeak_cut]
  congr 1
  funext f' _ g'
  exact paramPrimX0_cut η₀ li ld below hli f' g'

end Cut

/-! ### An exp level -/

section ExpCut

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

theorem uncited_map_cutO {X Y Q₁ Q₂ : Type} (f : X → Y) (L : List Q₂) (φ : Q₁ → Q₂)
    (x : Option (X × List Q₁)) :
    uncited ((cutO x).map fun r => (f r.1, L ++ r.2.map φ)) =
      uncited (x.map fun r => (f r.1, L ++ r.2.map φ)) := by
  rcases x with _ | ⟨a, _ | ⟨q, l⟩⟩ <;> rcases L with _ | ⟨q', l'⟩ <;> rfl

/-- **`paramExpX0` passes `below`'s citations through** (as an uncited answer). -/
theorem paramExpX0E_cut (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (below : BelowP T')
    {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    uncited (paramExpX0E T' b0 elem (fun g M rhs => cutO (below g M rhs)) f g) =
      uncited (paramExpX0E T' b0 elem below f g) := by
  unfold paramExpX0E
  split
  · rfl
  · split
    · rfl
    · simp only
      split
      · rfl
      · simp only [coreG_cut]
        exact uncited_map_cutO id _ _ _

theorem viaWeak_uncited {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
    {Q : Type} (tp q : Poly K)
    (solve solve' : Frac K → {m : ℕ} → (Fin m → Frac K) → Option (ParamRdeAns (Frac K) m × List Q))
    (hs : ∀ (f : Frac K) {m : ℕ} (g : Fin m → Frac K), uncited (solve f g) = uncited (solve' f g))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) :
    uncited (viaWeak tp q solve f g) = uncited (viaWeak tp q solve' f g) := by
  rw [← uncited_cutO (viaWeak tp q solve f g), ← uncited_cutO (viaWeak tp q solve' f g),
    ← viaWeak_cut, ← viaWeak_cut]
  congr 2
  funext f' _ g'
  simp only [cutO, hs]

theorem paramExpXE_cut (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (below : BelowP T')
    {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    uncited (paramExpXE T' b0 elem (fun g M rhs => cutO (below g M rhs)) f g) =
      uncited (paramExpXE T' b0 elem below f g) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold paramExpXE
  exact viaWeak_uncited _ _ _ _ (fun f' _ g' => paramExpX0E_cut T' b0 elem below _ _) _ _

end ExpCut

/-! ## At a tower level: checked answers are related to the library's -/

universe u

section TowerLvl

variable {n : ℕ} (T' : Tower n) {Q : Type}

/-- **The library's checked answers as a strategy** (obligation 1's canonical point): `li` by
`drvs`'s LimitedIntegrate when it cites nothing, `ld`/`prde` by `ldLib`/`prdeLib`, the leaf by
`combFam`. -/
def libStrat : Strategy (levelClass.{u} T') := fun q => match q with
  | .li α η => match (drvs combFam T').li α η with
    | some (.sol b c, []) => some (some (b, c))
    | _ => none
  | .ld α => (ldLib T' α).map some
  | .prde g M rhs => (prdeLib T' g M rhs).map some
  | .pld η α => some (combFam T' η α)
  | _ => none

/-- σ's answers, and the library's where σ passes. -/
def extendL (σ : Strategy (levelClass.{u} T')) : Strategy (levelClass.{u} T') := fun q =>
  match σ q with
  | some a => some a
  | none => libStrat.{u} T' q

/-- **On a decisive σ, extending it changes nothing** (it agrees with σ on σ's path). -/
theorem eval_extendL {R : Type} (σ : Strategy (levelClass.{u} T')) (p : Prog (levelClass.{u} T') R)
    (hd : DecisiveOn σ p) : p.eval σ = p.eval (extendL.{u} T' σ) :=
  (Prog.eval_path_congr σ _ p fun q hq => by
    unfold extendL
    cases h : σ q with
    | none => exact absurd h (hd q hq)
    | some a => rfl).1

theorem extendL_of_some {σ : Strategy (levelClass.{u} T')} {q : LQ n} {a} (h : σ q = some a) :
    extendL.{u} T' σ q = some a := by simp [extendL, h]

theorem extendL_of_none {σ : Strategy (levelClass.{u} T')} {q : LQ n} (h : σ q = none) :
    extendL.{u} T' σ q = libStrat.{u} T' q := by unfold extendL; rw [h]

/-- **`prde`: a checked answer is the library's** (D12), so `below` is the library strategy's. -/
theorem belowOf_extendL [Differential (Lvl n)] (σ : Strategy (levelClass.{u} T')) (hσ : Checked σ) :
    belowOf (Q := Q) T' (extendL.{u} T' σ) = belowOf T' (libStrat.{u} T') := by
  funext g M rhs
  unfold belowOf
  cases h : σ (LQ.prde g M rhs) with
  | none => rw [extendL_of_none T' h]
  | some a =>
    rw [extendL_of_some T' h]
    have hc : LChk T' (.prde g M rhs) a = true := hσ _ a h
    rcases a with _ | a
    · simp [LChk] at hc
    · simp only [LChk, decide_eq_true_eq] at hc
      simp only [libStrat, ← hc]
      rfl

/-- `c` is unique in `α = b′ + c·η` when `η` is not a derivative. -/
theorem li_c_unique {K : Type} [Field K] [Differential K] {η α b b₁ c c₁ : K}
    (hη : ∀ v : K, v′ ≠ η) (hc : c′ = 0) (hc₁ : c₁′ = 0) (h : α = b′ + c * η)
    (h₁ : α = b₁′ + c₁ * η) : c = c₁ := by
  by_contra hne
  have hk : c₁ - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  apply hη ((b - b₁) / (c₁ - c))
  have hd : (c₁ - c)′ = 0 := by rw [map_sub, hc, hc₁, sub_zero]
  have e : (b - b₁)′ = (c₁ - c) * η := by rw [map_sub]; linear_combination h₁ - h
  rw [Derivation.leibniz_div, hd, e]
  simp only [smul_eq_mul, mul_zero, sub_zero]
  field_simp


/-- **`li` at a regular log step's `η₀ = u′/u`: a checked answer agrees with the library's but for
`b`** (`c` unique: `η₀` is not a derivative; the library answers, cites nothing, and its `no` is
true in every model). -/
theorem li_rel (u : Lvl n) (hu : u ≠ 0) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (σ : Strategy (levelClass.{u} T')) (hσ : Checked σ) (α : Lvl n) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    LiRel (liOf (Q := Q) T' (extendL.{u} T' σ) α (T'.D u / u))
      (liOf T' (libStrat.{u} T') α (T'.D u / u)) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  have hreg' := hreg.of_snoc
  unfold liOf
  cases h : σ (LQ.li α (T'.D u / u)) with
  | none => rw [extendL_of_none T' h]; exact .inl rfl
  | some a =>
    rw [extendL_of_some T' h]
    have hc : LChk T' (.li α (T'.D u / u)) a = true := hσ _ a h
    rcases a with _ | ⟨b, c⟩
    · simp [LChk] at hc
    simp only [LChk, decide_eq_true_eq] at hc
    obtain ⟨hc0, he⟩ := hc
    obtain ⟨r, qs, hli, hr⟩ := drvs_li_total combFam combFam_correct T' hreg' α (T'.D u / u)
    have hnil : qs = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq =>
      not_cited_of_qlog T' hreg' q ((QLog.drvs_qlog combFam T' hreg').2.1 _ _ r qs hli q hq)
        ((drvs_allCited combFam T').2.1 _ _ r qs hli q hq)
    subst hnil
    have hspec := drvs_li_spec (AlgebraicClosure ℚ) combFam combFam_correct T' hreg' α (T'.D u / u)
    rw [hli] at hspec
    cases r with
    | sol b₁ c₁ =>
      obtain ⟨hc₁, he₁⟩ := hspec
      have hcc : c = c₁ := li_c_unique ((IsRegularTower.snoc_log_iff hreg' hu).mp hreg) hc0 hc₁ he he₁
      subst hcc
      refine .inr ⟨b, b₁, c, rfl, ?_⟩
      simp only [libStrat, hli]
      rfl
    | no =>
      exfalso
      refine hspec (fun q hq => by cases hq) ⟨emb (AlgebraicClosure ℚ) n b,
        emb (AlgebraicClosure ℚ) n c, ?_, ?_⟩
      · show MD _ T' _ = 0
        rw [← emb_D, hc0, map_zero]
      · show emb _ n α = MD _ T' _ + _ * _
        rw [← emb_D, he, map_add, map_mul]
    | fail => exact absurd rfl hr

/-- **`ld`: a checked answer agrees with the library's up to a constant factor of `z`** (a correct
`yes z` makes `α` ℚ-log, so `ldLib` answers `yes z'` with `(z'/z)′ = 0`; a checked `no` is
`ldLib`'s). -/
theorem ld_rel (hreg : IsRegularTower T') (σ : Strategy (levelClass.{u} T')) (hσ : Checked σ)
    (α : Lvl n) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    LdRel (ldOf (Q := Q) T' (extendL.{u} T' σ) α) (ldOf T' (libStrat.{u} T') α) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold ldOf
  cases h : σ (LQ.ld α) with
  | none => rw [extendL_of_none T' h]; exact .inl rfl
  | some a =>
    rw [extendL_of_some T' h]
    have hc : LChk T' (.ld α) a = true := hσ _ a h
    rcases a with _ | (z | _)
    · simp [LChk] at hc
    · simp only [LChk, decide_eq_true_eq] at hc
      obtain ⟨hz, he⟩ := hc
      have hq : QLog.IsQLogForm α := by
        have h2 := QLog.IsQLogForm.logDeriv (k := Lvl n) (1 : ℚ) hz
        simp only [Rat.cast_one, one_mul] at h2
        rw [he]; exact h2
      obtain ⟨a', ha', hm⟩ := ldLib_spec T' hreg α hq
      cases a' with
      | no => exact absurd ⟨z, hz, he⟩ hm
      | yes z' =>
        obtain ⟨hz', he'⟩ := hm
        have hk : z' / z ≠ 0 := div_ne_zero hz' hz
        have hd : (z' / z)′ = 0 := by
          have hl := Differential.logDeriv_div z' z hz' hz
          simp only [Differential.logDeriv] at hl
          have h0 : z'′ / z' - z′ / z = 0 := by
            show T'.D z' / z' - T'.D z / z = 0
            rw [← he, ← he', sub_self]
          rw [h0, div_eq_zero_iff] at hl
          exact hl.resolve_right hk
        refine .inr ⟨z, z' / z, hd, hk, rfl, ?_⟩
        simp only [libStrat, ha', div_mul_cancel₀ z' hz]
        rfl
    · simp only [LChk, decide_eq_true_eq] at hc
      refine .inl ?_
      simp only [libStrat, hc]
      rfl

/-- **The leaf at a regular exp step's `η₀ = b₀′`: a checked answer agrees with `combFam`'s but
for `z`** (a checked `yes` excludes `combFam`'s `undecided`, `pld_undecided_unanswerable`, and its
`no`, `combFam_correct`; `s` is unique, `expLogDeriv_m_unique`; a checked `no` is `combFam`'s). -/
theorem pld_rel (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (σ : Strategy (levelClass.{u} T')) (hσ : Checked σ) (α : Lvl n) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    PldRel (T'.D b0) α (pldOf T' (extendL.{u} T' σ) (T'.D b0) α)
      (pldOf T' (libStrat.{u} T') (T'.D b0) α) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  have hreg' := hreg.of_snoc
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  unfold pldOf
  cases h : σ (LQ.pld (T'.D b0) α) with
  | none => rw [extendL_of_none T' h]; exact .inl rfl
  | some a =>
    rw [extendL_of_some T' h]
    have hc : LChk T' (.pld (T'.D b0) α) a = true := hσ _ a h
    cases a with
    | yes s z =>
      have hc' := hc
      simp only [LChk, decide_eq_true_eq] at hc'
      obtain ⟨hz, he⟩ := hc'
      have hcor := combFam_correct T' hreg' (T'.D b0) α hη
      dsimp only at hcor
      cases hcf : combFam T' (T'.D b0) α with
      | undecided =>
        rw [pld_undecided_unanswerable T' hreg' b0 α hcf] at hc; cases hc
      | no =>
        rw [hcf] at hcor
        exact absurd ⟨s, z, hz, he⟩ hcor
      | yes s₁ z₁ =>
        rw [hcf] at hcor
        obtain ⟨hz₁, he₁⟩ := hcor
        have hs : s = s₁ := expLogDeriv_m_unique _ hη hz hz₁ he he₁
        subst hs
        refine .inr ⟨s, z, z₁, rfl, ?_, ?_, ?_⟩
        · simp only [libStrat, hcf, pldRet]
        · exact decide_eq_true (show z ≠ 0 ∧ α = (s : Lvl n) * T'.D b0 + z′ / z from ⟨hz, he⟩)
        · simp only [libStrat, hcf, pldRet]
          exact decide_eq_true (show z₁ ≠ 0 ∧ α = (s : Lvl n) * T'.D b0 + z₁′ / z₁ from ⟨hz₁, he₁⟩)
    | no =>
      refine .inl ?_
      simp only [LChk] at hc
      split at hc
      · rename_i hcf; simp only [libStrat, pldRet, hcf]
      · cases hc
    | undecided => cases hc

/-! ### Obligation 1: value-level invariance of the parametric trees -/

/-- **Obligation 1 at a log level** (ADR 0036 §13.7): under every checked strategy decisive on it,
`paramPrimX`'s tree evaluates to its value under the library's own checked answers (`libStrat`).
So its value depends on the checked answers only through their canonical parts (`li`'s `c`, `ld`'s
`z` up to a constant factor, `prde`'s whole answer): trigger 8 does not fire here. -/
theorem paramPrimXProg_inv (u : Lvl n) (hu : u ≠ 0) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (σ : Strategy (levelClass.{u} T')) (hσ : Checked σ) {m : ℕ} (f : Frac (Lvl n))
    (g : Fin m → Frac (Lvl n)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    DecisiveOn σ (paramPrimXProg (Q := Q) (fun {_} => askPrde T') (fun {_} => askLiT T')
        (fun {_} => askLdT T') (T'.D u / u) f g) →
    (paramPrimXProg (Q := Q) (fun {_} => askPrde T') (fun {_} => askLiT T')
        (fun {_} => askLdT T') (T'.D u / u) f g).eval σ =
      (paramPrimXProg (Q := Q) (fun {_} => askPrde T') (fun {_} => askLiT T')
        (fun {_} => askLdT T') (T'.D u / u) f g).eval (libStrat.{u} T') := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  intro hd
  rw [eval_extendL T' σ _ hd]
  rw [paramPrimXProg_eval (fun {_} => askPrde T') (fun {_} => askLiT T') (fun {_} => askLdT T')
      (li := liOf T' (extendL.{u} T' σ)) (ld := ldOf T' (extendL.{u} T' σ))
      (askPrde_asksBelow T' _) (fun _ _ _ => rfl) (fun _ _ => rfl),
    paramPrimXProg_eval (fun {_} => askPrde T') (fun {_} => askLiT T') (fun {_} => askLdT T')
      (li := liOf T' (libStrat.{u} T')) (ld := ldOf T' (libStrat.{u} T'))
      (askPrde_asksBelow T' _) (fun _ _ _ => rfl) (fun _ _ => rfl),
    belowOf_extendL T' σ hσ]
  exact paramPrimX_congr _ _ _ _ _ _ (li_rel T' u hu hreg σ hσ) (ld_rel T' hreg.of_snoc σ hσ) f g

/-- **Obligation 1 at an exp level**: the same for `paramExpX`'s tree (the leaf's `z` is not read;
`s` is unique; `prde` answers are the library's). -/
theorem paramExpXProg_inv (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (σ : Strategy (levelClass.{u} T')) (hσ : Checked σ) {m : ℕ} (f : Lvl (n + 1))
    (g : Fin m → Lvl (n + 1)) :
    DecisiveOn σ (paramExpXProg T' b0 (fun {_} => askPldT T') (fun {_} => askPrde T') f g) →
    (paramExpXProg T' b0 (fun {_} => askPldT T') (fun {_} => askPrde T') f g).eval σ =
      (paramExpXProg T' b0 (fun {_} => askPldT T') (fun {_} => askPrde T') f g).eval
        (libStrat.{u} T') := by
  intro hd
  rw [eval_extendL T' σ _ hd]
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  rw [paramExpXProg_eval T' b0 (fun {_} => askPldT T') (fun {_} => askPrde T')
      (askPldT_asksPld T' _) (askPrde_asksBelow T' _),
    paramExpXProg_eval T' b0 (fun {_} => askPldT T') (fun {_} => askPrde T')
      (askPldT_asksPld T' _) (askPrde_asksBelow T' _),
    belowOf_extendL T' σ hσ]
  exact paramExpXE_congr T' b0 _ _ _ (pld_rel T' b0 hreg σ hσ) f g

/-! ### Obligation 2: `ld`'s `no` -/

/-- **Obligation 2 at a log level**: under every checked strategy, a `no` from `logDeriv3`'s
log-step tree cites nothing and is `ldLib`'s `no` (a checked `no` one level down is `ldLib`'s). -/
theorem ldLogProg_no (u : Lvl n) (hu : u ≠ 0) (σ : Strategy (levelClass.{u} T')) (hσ : Checked σ)
    (α : Lvl (n + 1)) (qs : List (PLDQ (T'.snoc (.log u hu))))
    (h : (ldLogProg T' u hu (fun {_} => askLdT T') α).eval σ = some (.no, qs)) :
    qs = [] ∧ ldLib (T'.snoc (.log u hu)) α = some .no := by
  rw [ldLogProg_eval T' u hu (fun {_} => askLdT T') (ld := ldOf T' σ) (fun _ _ => rfl)] at h
  unfold ldLib
  rw [logDeriv3_log]
  unfold ldLogStep at h ⊢
  split at h
  · rename_i z₁ r hs
    simp only
    split_ifs at h ⊢ with hr
    · cases h; exact ⟨rfl, rfl⟩
    · unfold ldOf at h
      cases hσq : σ (LQ.ld (r.coeff 0)) with
      | none => simp [hσq, ldRet] at h
      | some a =>
        have hc : LChk T' (.ld (r.coeff 0)) a = true := hσ _ a hσq
        rcases a with _ | (z₀ | _)
        · simp [LChk] at hc
        · simp only [hσq, ldRet] at h
          split_ifs at h; simp at h
        · simp only [LChk, decide_eq_true_eq] at hc
          unfold ldLib at hc
          split at hc
          · rename_i a hl
            cases hc
            simp only [hσq, ldRet] at h
            cases h
            rw [hl]
            simp
          · cases hc
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- **Obligation 2 at an exp level**: under every checked strategy decisive on it, a `no` from
`logDeriv3`'s exp-step tree cites nothing and is `ldLib`'s `no` (the leaf is answered, so not
`undecided`; a checked `no` is `combFam`'s). -/
theorem ldExpProg_no (b0 : Lvl n) (σ : Strategy (levelClass.{u} T')) (hσ : Checked σ)
    (α : Lvl (n + 1)) (qs : List (PLDQ (T'.snoc (.exp b0))))
    (hd : DecisiveOn σ (ldExpProg T' b0 (fun {_} => askPldT T') α))
    (h : (ldExpProg T' b0 (fun {_} => askPldT T') α).eval σ = some (.no, qs)) :
    qs = [] ∧ ldLib (T'.snoc (.exp b0)) α = some .no := by
  unfold ldLib
  rw [logDeriv3_exp]
  unfold ldExpProg at h hd
  unfold ldExpStep
  split at h
  · rename_i z₁ r hs
    rw [hs] at hd
    simp only at hd ⊢
    split_ifs at h hd ⊢ with hr
    · cases h; exact ⟨rfl, rfl⟩
    · have hq := hd (LQ.pld (T'.D b0) (r.coeff 0))
        (by simp only [askPldT, Prog.path]; exact List.mem_cons_self ..)
      simp only [askPldT, Prog.eval] at h
      cases hσq : σ (LQ.pld (T'.D b0) (r.coeff 0)) with
      | none => exact absurd hσq hq
      | some a =>
        have hc : LChk T' (.pld (T'.D b0) (r.coeff 0)) a = true := hσ _ a hσq
        rw [hσq] at h
        cases a with
        | yes s w => simp only [pldRet] at h; split_ifs at h; simp at h
        | no =>
          simp only [LChk] at hc
          split at hc
          · rename_i hcf
            simp only [pldRet] at h
            cases h
            simp only
            rw [hcf]
            simp
          · cases hc
        | undecided => cases hc
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-! ### Obligation 5: the trees under the library's checked answers give the library's answers -/

theorem liOf_libStrat (hreg : IsRegularTower T') (α η : Lvl n) :
    liOf (Q := PLDQ T') T' (libStrat.{u} T') α η = (drvs combFam T').li α η := by
  obtain ⟨r, qs, hli, hr⟩ := drvs_li_total combFam combFam_correct T' hreg α η
  have hnil : qs = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq =>
    not_cited_of_qlog T' hreg q ((QLog.drvs_qlog combFam T' hreg).2.1 _ _ r qs hli q hq)
      ((drvs_allCited combFam T').2.1 _ _ r qs hli q hq)
  subst hnil
  rw [hli]
  unfold liOf libStrat
  simp only [hli]
  cases r with
  | sol b c => rfl
  | no => rfl
  | fail => exact absurd rfl hr

theorem ldOf_libStrat (α : Lvl n) :
    ldOf (Q := PLDQ T') T' (libStrat.{u} T') α = cutO (logDeriv3 combFam T' α) := by
  show ldRet ((ldLib T' α).map some) = cutO (logDeriv3 combFam T' α)
  unfold ldLib cutO uncited
  rcases logDeriv3 combFam T' α with _ | ⟨a, _ | ⟨q, l⟩⟩ <;> rfl

theorem belowOf_libStrat [Differential (Lvl n)] (g : Lvl n) (M : ℕ) (rhs : Fin M → Lvl n) :
    belowOf (Q := PLDQ T') T' (libStrat.{u} T') g M rhs = cutO ((drvs combFam T').param g M rhs) := by
  show prdeRet ((prdeLib T' g M rhs).map some) = cutO ((drvs combFam T').param g M rhs)
  unfold prdeLib cutO uncited
  rcases (drvs combFam T').param g M rhs with _ | ⟨a, _ | ⟨q, l⟩⟩ <;> rfl

/-- **Obligation 5 at a log level** (per tree, before `implComp`): under the library's checked
answers, `paramPrimX`'s tree's uncited answer is the library's (`drvs`'s, cited answers dropped). -/
theorem paramPrimXProg_lib (u : Lvl n) (hreg : IsRegularTower T') {m : ℕ}
    (f : Frac (Lvl n)) (g : Fin m → Frac (Lvl n)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    uncited ((paramPrimXProg (Q := PLDQ T') (fun {_} => askPrde T') (fun {_} => askLiT T')
        (fun {_} => askLdT T') (T'.D u / u) f g).eval (libStrat.{u} T')) =
      uncited (paramPrimX (T'.D u / u) (drvs combFam T').li (logDeriv3 combFam T')
        (drvs combFam T').param f g) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  rw [paramPrimXProg_eval (fun {_} => askPrde T') (fun {_} => askLiT T') (fun {_} => askLdT T')
      (li := liOf T' (libStrat.{u} T')) (ld := ldOf T' (libStrat.{u} T'))
      (askPrde_asksBelow T' _) (fun _ _ _ => rfl) (fun _ _ => rfl)]
  have e1 : liOf (Q := PLDQ T') T' (libStrat.{u} T') = (drvs combFam T').li :=
    funext fun α => funext fun η => liOf_libStrat T' hreg α η
  have e2 : ldOf (Q := PLDQ T') T' (libStrat.{u} T') = fun α => cutO (logDeriv3 combFam T' α) :=
    funext fun α => ldOf_libStrat T' α
  have e3 : belowOf (Q := PLDQ T') T' (libStrat.{u} T') =
      fun g M rhs => cutO ((drvs combFam T').param g M rhs) :=
    funext fun g => funext fun M => funext fun rhs => belowOf_libStrat T' g M rhs
  rw [e1, e2, e3, paramPrimX_cut, uncited_cutO]
  intro α η
  rw [← liOf_libStrat.{u} T' hreg]
  unfold liOf cutO uncited
  rcases libStrat.{u} T' (LQ.li α η) with _ | (_ | ⟨b, c⟩) <;> rfl

/-- **Obligation 5 at an exp level**: under the library's checked answers, `paramExpX`'s tree's
uncited answer is `prdeLib`'s. -/
theorem paramExpXProg_lib (b0 : Lvl n) {M : ℕ} (f : Lvl (n + 1)) (g : Fin M → Lvl (n + 1)) :
    uncited ((paramExpXProg T' b0 (fun {_} => askPldT T') (fun {_} => askPrde T') f g).eval
      (libStrat.{u} T')) = prdeLib (T'.snoc (.exp b0)) f M g := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  rw [paramExpXProg_eval T' b0 (fun {_} => askPldT T') (fun {_} => askPrde T')
      (askPldT_asksPld T' _) (askPrde_asksBelow T' _)]
  have e3 : belowOf (Q := PLDQ T') T' (libStrat.{u} T') =
      fun g M rhs => cutO ((drvs combFam T').param g M rhs) :=
    funext fun g => funext fun M => funext fun rhs => belowOf_libStrat T' g M rhs
  have e4 : pldOf T' (libStrat.{u} T') = combFam T' := rfl
  rw [e3, e4, paramExpXE_cut, ← paramExpX_eq]
  unfold prdeLib
  rw [show (drvs combFam (T'.snoc (.exp b0))).param f M g =
    paramExpX combFam T' b0 (drvs combFam T').param f g from rfl]
  rcases paramExpX combFam T' b0 (drvs combFam T').param f g with _ | ⟨a, _ | ⟨q, l⟩⟩ <;> rfl

/-- `logDeriv3`'s `yes` cites nothing. -/
theorem logDeriv3_yes_nil : ∀ {n : ℕ} (T : Tower n) (α : Lvl n) (z : Lvl n) (qs : List (PLDQ T)),
    logDeriv3 combFam T α = some (.yes z, qs) → qs = []
  | 0, .base, α, z, qs, h => by
    simp only [logDeriv3] at h
    rcases hl : logDerivO Tower.base α with _ | a <;> rw [hl] at h <;> cases h; rfl
  | _, .snoc T' (.log u hu), α, z, qs, h => by
    rw [logDeriv3_log] at h
    unfold ldLogStep at h
    simp only at h
    repeat' split at h
    all_goals (simp at h; try exact h.2)
  | _, .snoc T' (.exp b0), α, z, qs, h => by
    rw [logDeriv3_exp] at h
    unfold ldExpStep at h
    simp only at h
    repeat' split at h
    all_goals (simp at h; try exact h.2)

/-- **Obligation 5 for `ld` at a log level**: under the library's checked answers, the log-step
tree's uncited answer is `ldLib`'s. -/
theorem ldLogProg_lib (u : Lvl n) (hu : u ≠ 0) (α : Lvl (n + 1)) :
    uncited ((ldLogProg T' u hu (fun {_} => askLdT T') α).eval (libStrat.{u} T')) =
      ldLib (T'.snoc (.log u hu)) α := by
  rw [ldLogProg_eval T' u hu (fun {_} => askLdT T') (ld := ldOf T' (libStrat.{u} T')) (fun _ _ => rfl)]
  unfold ldLib
  rw [logDeriv3_log]
  unfold ldLogStep
  split
  · split_ifs
    · rfl
    · rw [ldOf_libStrat]
      rcases hl : logDeriv3 combFam T' _ with _ | ⟨a, qs⟩
      · rfl
      · cases a with
        | yes z₀ =>
          have := logDeriv3_yes_nil T' _ z₀ qs hl
          subst this
          simp only [cutO, uncited, Option.map]
          split_ifs <;> rfl
        | no => rcases qs with _ | ⟨q, l⟩ <;> simp only [cutO, uncited, Option.map] <;> rfl
  · rfl
  · rfl

/-- **Obligation 5 for `ld` at an exp level.** -/
theorem ldExpProg_lib (b0 : Lvl n) (α : Lvl (n + 1)) :
    uncited ((ldExpProg T' b0 (fun {_} => askPldT T') α).eval (libStrat.{u} T')) =
      ldLib (T'.snoc (.exp b0)) α := by
  rw [ldExpProg_eval T' b0 (fun {_} => askPldT T') (askPldT_asksPld T' _),
    show pldOf T' (libStrat.{u} T') = combFam T' from rfl]
  unfold ldLib
  rw [logDeriv3_exp]
  rcases ldExpStep T' b0 (combFam T') α with _ | ⟨a, _ | ⟨q, l⟩⟩ <;> rfl

/-- `prdeLib` at a log level is `paramPrimX` with the library's callbacks, uncited. -/
theorem prdeLib_log (u : Lvl n) (hu : u ≠ 0) (F : Lvl (n + 1)) {M : ℕ} (G : Fin M → Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    prdeLib (T'.snoc (.log u hu)) F M G =
      uncited (paramPrimX (T'.D u / u) (drvs combFam T').li (logDeriv3 combFam T')
        (drvs combFam T').param (ofL F) (fun i => ofL (G i))) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold prdeLib
  rw [show (drvs combFam (T'.snoc (.log u hu))).param F M G =
    (paramPrimX (T'.D u / u) (drvs combFam T').li (logDeriv3 combFam T') (drvs combFam T').param
      (ofL F) (fun i => ofL (G i))).map fun r => (r.1, r.2.map (PLDQ.lift (.log u hu))) from rfl]
  rcases paramPrimX (T'.D u / u) (drvs combFam T').li (logDeriv3 combFam T') (drvs combFam T').param
    (ofL F) (fun i => ofL (G i)) with _ | ⟨a, _ | ⟨q, l⟩⟩ <;> rfl

/-- **Obligation 1, value level, at a log level** (ADR 0036 §13.7): under every checked strategy
decisive on it, `paramPrimX`'s tree's uncited answer is exactly `prdeLib`'s. -/
theorem paramPrimXProg_decides (u : Lvl n) (hu : u ≠ 0)
    (hreg : IsRegularTower (T'.snoc (.log u hu))) (σ : Strategy (levelClass.{u} T'))
    (hσ : Checked σ) (F : Lvl (n + 1)) {M : ℕ} (G : Fin M → Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    DecisiveOn σ (paramPrimXProg (Q := PLDQ T') (fun {_} => askPrde T') (fun {_} => askLiT T')
        (fun {_} => askLdT T') (T'.D u / u) (ofL F) (fun i => ofL (G i))) →
    uncited ((paramPrimXProg (Q := PLDQ T') (fun {_} => askPrde T') (fun {_} => askLiT T')
        (fun {_} => askLdT T') (T'.D u / u) (ofL F) (fun i => ofL (G i))).eval σ) =
      prdeLib (T'.snoc (.log u hu)) F M G := by
  intro hd
  rw [paramPrimXProg_inv T' u hu hreg σ hσ _ _ hd, paramPrimXProg_lib T' u hreg.of_snoc,
    prdeLib_log T' u hu]

/-- **Obligation 1, value level, at an exp level**: under every checked strategy decisive on it,
`paramExpX`'s tree's uncited answer is exactly `prdeLib`'s. -/
theorem paramExpXProg_decides (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (σ : Strategy (levelClass.{u} T')) (hσ : Checked σ) (f : Lvl (n + 1)) {M : ℕ}
    (g : Fin M → Lvl (n + 1)) :
    DecisiveOn σ (paramExpXProg T' b0 (fun {_} => askPldT T') (fun {_} => askPrde T') f g) →
    uncited ((paramExpXProg T' b0 (fun {_} => askPldT T') (fun {_} => askPrde T') f g).eval σ) =
      prdeLib (T'.snoc (.exp b0)) f M g := by
  intro hd
  rw [paramExpXProg_inv T' b0 hreg σ hσ f g hd, paramExpXProg_lib]

end TowerLvl
end Risch.S1
