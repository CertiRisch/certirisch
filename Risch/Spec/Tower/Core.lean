import Risch.Spec.Tower.Descent

/-!
# The integrator's transcendental core (S1), M2: the polynomial core's trees

The decision trees of the P11b provenance bodies `expRounds`, `primRounds` and `coreG`
(`Risch/P11b/Exec.lean`, signed off 2026-11-05) over the level's question classes, and their
refinement lemmas (ADR 0034 D7): for EVERY strategy σ, the tree evaluates to the body applied to
the `below` callback built from σ (`belowOf`). The bodies ask only `below`, i.e. the `prde`
question one level down (ADR 0036 §13); the trees ask exactly where the bodies call it, in the same
order, so a passed-through question is one the body itself asked (rule 9c provenance).

ADR 0036 (signed off by the lead 2026-11-16), M2; amendment B (§13) for the `prde` class.
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.Rde
open CompPoly (CPolynomial)
open scoped Differential

universe u

variable {n : ℕ} (T : Tower n) {Q R : Type}

/-! ## The `below` callback and the `prde` question -/

/-- The answer to a `prde` question as the bodies' `below` returns it: a checked answer `some a`
(which cites nothing), else `none` (the question is passed through). -/
def prdeRet {M : ℕ} : Option (Option (ParamRdeAns (Lvl n) M)) → Option (ParamRdeAns (Lvl n) M × List Q)
  | some (some a) => some (a, [])
  | _ => none

/-- **The `below` callback built from a strategy** (the pilots' `rdeOf`, for `prde`). -/
def belowOf (σ : Strategy (levelClass.{u} T)) :
    Lvl n → (M : ℕ) → (Fin M → Lvl n) → Option (ParamRdeAns (Lvl n) M × List Q) :=
  fun g M rhs => prdeRet (σ (LQ.prde g M rhs))

/-- Ask `prde g M rhs` and continue with the answer as `below` returns it. -/
def askPrde (g : Lvl n) (M : ℕ) (rhs : Fin M → Lvl n)
    (k : Option (ParamRdeAns (Lvl n) M × List Q) → Prog (levelClass.{u} T) R) :
    Prog (levelClass.{u} T) R :=
  .ask (LQ.prde g M rhs) fun o => k (prdeRet o)

theorem eval_askPrde (σ : Strategy (levelClass.{u} T)) (g : Lvl n) (M : ℕ) (rhs : Fin M → Lvl n)
    (k : Option (ParamRdeAns (Lvl n) M × List Q) → Prog (levelClass.{u} T) R) :
    (askPrde T g M rhs k).eval σ = (k (belowOf T σ g M rhs)).eval σ := rfl

theorem eval_ret {P : Problems} (σ : Strategy P) (r : R) : (Prog.ret r : Prog P R).eval σ = r := rfl

theorem eval_ite {P : Problems} (σ : Strategy P) (c : Prop) [Decidable c] (p q : Prog P R) :
    (if c then p else q).eval σ = if c then p.eval σ else q.eval σ := by
  split <;> rfl

theorem eval_dite {P : Problems} (σ : Strategy P) (c : Prop) [Decidable c] (p : c → Prog P R)
    (q : ¬ c → Prog P R) :
    (if h : c then p h else q h).eval σ = if h : c then (p h).eval σ else (q h).eval σ := by
  split <;> rfl

/-! ## The trees, generic in the field and the question class

The trees are written over any field `K` with `coreG`'s instance arguments, and any class `P` with
an `ask` primitive `askB` for the `below` question; `AsksBelow` says that `askB` continues with the
answer `below` gives under σ. So the trees are `coreG`'s code with the same instances, and
`askPrde` instantiates them at a tower level. -/

section Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  {P : Problems}

/-- The `below` question as a tree primitive. -/
abbrev AskB (K : Type) [Field K] (P : Problems) (Q : Type) : Type 1 :=
  ∀ {R : Type}, K → (M : ℕ) → (Fin M → K) → (Option (ParamRdeAns K M × List Q) → Prog P R) →
    Prog P R

/-- `askB` continues with `below`'s answer under σ. -/
def AsksBelow (askB : AskB K P Q) (σ : Strategy P)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) : Prop :=
  ∀ {R : Type} (g : K) (M : ℕ) (rhs : Fin M → K) (k : Option (ParamRdeAns K M × List Q) → Prog P R),
    (askB g M rhs k).eval σ = (k (below g M rhs)).eval σ

variable (askB : AskB K P Q) {σ : Strategy P}
  {below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)}

/-- **`expRounds`' tree** (p.241, (7.23)). -/
def expRoundsProg (η₀ b₀ : K) {m : ℕ} : ℕ → LStateX K m → Prog P (Option (LStateX K m × List Q))
  | 0, S => .ret (some (S, []))
  | j + 1, S =>
    let rhs : Fin S.M → K := fun l => (S.Q l).coeff j
    askB (b₀ + (j : K) * η₀) S.M rhs fun
      | none => .ret none
      | some (a, qs) =>
        if ansCheckX (b₀ + (j : K) * η₀) rhs a then
          (expRoundsProg η₀ b₀ j (nextExp S j a)).bind fun r =>
            .ret (r.map fun r => (r.1, qs ++ r.2))
        else .ret none

omit [CharZero K] [ToRat K] in
/-- **Refinement of `expRounds`**, for every strategy whose `askB` answers as `below`. -/
theorem expRoundsProg_eval (hb : AsksBelow askB σ below) (η₀ b₀ : K) {m : ℕ} :
    ∀ (j : ℕ) (S : LStateX K m), (expRoundsProg askB η₀ b₀ j S).eval σ = expRounds η₀ b₀ below j S
  | 0, S => rfl
  | j + 1, S => by
    simp only [expRoundsProg, expRounds]
    rw [hb]
    cases below (b₀ + (j : K) * η₀) S.M (fun l => (S.Q l).coeff j) with
    | none => rfl
    | some aq =>
      obtain ⟨a, qs⟩ := aq
      simp only [eval_ite]
      split
      · rw [Prog.eval_bind, expRoundsProg_eval hb η₀ b₀ j]; rfl
      · rfl

/-- **`primRounds`' tree** (p.241, (7.22)). -/
def primRoundsProg (η₀ b₀ : K) {m : ℕ} : ℕ → LStateX K m → Prog P (Option (LStateX K m × List Q))
  | 0, S => .ret (some (S, []))
  | j + 1, S =>
    let rhs : Fin S.M → K := fun l => (S.Q l).coeff j
    askB b₀ S.M rhs fun
      | none => .ret none
      | some (a, qs) =>
        if ansCheckX b₀ rhs a then
          (primRoundsProg η₀ b₀ j (S.next η₀ j a)).bind fun r =>
            .ret (r.map fun r => (r.1, qs ++ r.2))
        else .ret none

omit [CharZero K] [ToRat K] in
/-- **Refinement of `primRounds`**, for every strategy whose `askB` answers as `below`. -/
theorem primRoundsProg_eval (hb : AsksBelow askB σ below) (η₀ b₀ : K) {m : ℕ} :
    ∀ (j : ℕ) (S : LStateX K m), (primRoundsProg askB η₀ b₀ j S).eval σ = primRounds η₀ b₀ below j S
  | 0, S => rfl
  | j + 1, S => by
    simp only [primRoundsProg, primRounds]
    rw [hb]
    cases below b₀ S.M (fun l => (S.Q l).coeff j) with
    | none => rfl
    | some aq =>
      obtain ⟨a, qs⟩ := aq
      simp only [eval_ite]
      split
      · rw [Prog.eval_bind, primRoundsProg_eval hb η₀ b₀ j]; rfl
      · rfl

/-- The rounds of `coreG` (its `rounds`), as a tree. -/
def coreRoundsProg (κ : Kind) (η₀ : K) {m : ℕ} (nBz : ℤ) (nB : ℕ)
    (fin : Poly K × Poly K × (Fin m → Poly K)) : Prog P (Option (LStateX K m × List Q)) :=
  if nBz < 0 then .ret (some (zeroStateX fin.2.2, []))
  else if 0 < fin.2.1.natDegree then .ret (some (noCancel1G (κ.tp η₀) fin.2.1 nB fin.2.2, []))
  else match κ with
    | .exp => expRoundsProg askB η₀ (fin.2.1.coeff 0) (nB + 1) (liouInitX fin.2.2 nB)
    | .prim => primRoundsProg askB η₀ (fin.2.1.coeff 0) (nB + 1) (liouInitX fin.2.2 nB)

omit [CharZero K] [ToRat K] in
theorem coreRoundsProg_eval (hb : AsksBelow askB σ below) (κ : Kind) (η₀ : K) {m : ℕ}
    (nBz : ℤ) (nB : ℕ) (fin : Poly K × Poly K × (Fin m → Poly K)) :
    (coreRoundsProg askB κ η₀ nBz nB fin).eval σ =
      if nBz < 0 then some (zeroStateX fin.2.2, [])
      else if 0 < fin.2.1.natDegree then some (noCancel1G (κ.tp η₀) fin.2.1 nB fin.2.2, [])
      else match κ with
        | .exp => expRounds η₀ (fin.2.1.coeff 0) below (nB + 1) (liouInitX fin.2.2 nB)
        | .prim => primRounds η₀ (fin.2.1.coeff 0) below (nB + 1) (liouInitX fin.2.2 nB) := by
  simp only [coreRoundsProg, eval_ite]
  split_ifs <;> try rfl
  cases κ
  · exact expRoundsProg_eval askB hb _ _ _ _
  · exact primRoundsProg_eval askB hb _ _ _ _

/-- **`coreG`'s tree**: `coreG`'s computation verbatim, with the rounds (the only place it calls
`below`) as their trees; the gates before the rounds are kept, so the tree asks only where `coreG`
calls `below`. -/
def coreGProg (κ : Kind) (η₀ : K) {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (ci : CoreIn K m) :
    Prog P (Option (ParamRdeAns (Frac K) m × List Q)) :=
  letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
  let η : Poly K := κ.tp η₀
  if ci.a = 0 then .ret none else
  let d := lcmL fun i => (ci.G i).den
  let qd : Fin m → Poly K := fun i => CPolynomial.divR d (ci.G i).den
  let q0 : Fin m → Poly K := fun i => CPolynomial.divR ((ci.G i).num * qd i) d
  let r : Fin m → Poly K := fun i => (ci.G i).num * qd i - d * q0 i
  let la := ci.a.leadingCoeff
  let a := ci.a * CPolynomial.C la⁻¹
  let b := ci.b * CPolynomial.C la⁻¹
  let q : Fin m → Poly K := fun i => q0 i * CPolynomial.C la⁻¹
  let steps := stepsWitB η (2 * a.natDegree + ci.N + 3) (ci.N : ℤ) a b q
  if !(linConsCheckX d ci.G qd q0 r && stepsOkX η steps a b q) then .ret none else
  let fin := stepsEndX η steps a b q
  let nBz : ℤ := (ci.N : ℤ) - stepsDropX steps a
  let nB : ℕ := nBz.toNat
  if fin.1 ≠ 1 ∧ 0 ≤ nBz then .ret none else
  (coreRoundsProg askB κ η₀ nBz nB fin).bind fun rounds => .ret <|
  match rounds with
  | none => none
  | some (S, qs) =>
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

/-- **Refinement of `coreG`**, for every strategy whose `askB` answers as `below` (ADR 0034 D7;
the pilots' `eval_eq`). -/
theorem coreGProg_eval (hb : AsksBelow askB σ below) (κ : Kind) (η₀ : K) {m : ℕ}
    (f : Frac K) (g : Fin m → Frac K) (ci : CoreIn K m) :
    (coreGProg askB κ η₀ f g ci).eval σ = coreG κ η₀ below f g ci := by
  cases κ <;>
  · simp only [coreGProg, coreG, eval_ite, Prog.eval_bind, coreRoundsProg_eval askB hb, eval_ret]
    split_ifs <;> try rfl
    all_goals
      split <;> rename_i heq <;> simp only [heq]
      all_goals (try split) <;> (try (rename_i heq'; simp only [heq']))

/-! ### `paramPrimX0`: the bound's questions (`li`, `ld`), then the core -/

/-- The `li` question as a tree primitive. -/
abbrev AskLi (K : Type) (P : Problems) (Q : Type) : Type 1 :=
  ∀ {R : Type}, K → K → (Option (LIAnswer K × List Q) → Prog P R) → Prog P R

/-- The `ld` question as a tree primitive. -/
abbrev AskLd (K : Type) [Field K] (P : Problems) (Q : Type) : Type 1 :=
  ∀ {R : Type}, K → (Option (LogDerivAns K × List Q) → Prog P R) → Prog P R

/-- `askLi` continues with `li`'s answer under σ. -/
def AsksLi (askLi : AskLi K P Q) (σ : Strategy P) (li : K → K → Option (LIAnswer K × List Q)) :
    Prop :=
  ∀ {R : Type} (α η : K) (k : Option (LIAnswer K × List Q) → Prog P R),
    (askLi α η k).eval σ = (k (li α η)).eval σ

/-- `askLd` continues with `ld`'s answer under σ. -/
def AsksLd (askLd : AskLd K P Q) (σ : Strategy P) (ld : K → Option (LogDerivAns K × List Q)) :
    Prop :=
  ∀ {R : Type} (α : K) (k : Option (LogDerivAns K × List Q) → Prog P R),
    (askLd α k).eval σ = (k (ld α)).eval σ

variable (askLi : AskLi K P Q) (askLd : AskLd K P Q)
  {li : K → K → Option (LIAnswer K × List Q)} {ld : K → Option (LogDerivAns K × List Q)}

/-- `intLimFrom li α η₀` as a tree: one `li` question. -/
def intLimProg (α η₀ : K) : Prog P (Option (IntLimAns K × List Q)) :=
  askLi α η₀ fun x => .ret (intLimFrom (fun _ _ => x) α η₀)

omit [Field K] [DecidableEq K] [CharZero K] [Differential K] in
theorem intLimProg_eval (hl : AsksLi askLi σ li) (α η₀ : K) :
    (intLimProg askLi α η₀).eval σ = intLimFrom li α η₀ := by
  rw [intLimProg, hl]; rfl

/-- **`paramPrimX0`'s tree**: its computation verbatim; the bound's questions (p.227) asked where
`paramPrimX0` calls `li` and `ld`, in its order (`o1`, `oL`, `o2`), then `coreG`'s tree. -/
def paramPrimX0Prog (η₀ : K) {m : ℕ} (f : Frac K) (g : Fin m → Frac K) :
    Prog P (Option (ParamRdeAns (Frac K) m × List Q)) :=
  let tp : Poly K := CPolynomial.C η₀
  let fr := f.1
  let dn := fr.den
  let en := lcmL fun i => (g i).1.den
  let p := CPolynomial.gcdU dn en
  let h := monicP (CPolynomial.divR (CPolynomial.gcdU en (CPolynomial.derivative en))
    (CPolynomial.gcdU p (CPolynomial.derivative p)))
  if h = 0 then .ret none else
  let a := dn * h
  let b := h * fr.num - dn * Poly.polyDM tp h
  let G : Fin m → RatFn K := fun i => ⟨dn * h ^ 2 * (g i).1.num, (g i).1.den, (g i).1.den_ne_zero⟩
  let d := lcmL fun i => (G i).den
  let qp : Fin m → Poly K := fun i => CPolynomial.divR ((G i).num * CPolynomial.divR d (G i).den) d
  let r₁ := -b.leadingCoeff / a.leadingCoeff
  (if b ≠ 0 ∧ (b.natDegree : ℤ) = a.natDegree - 1 then intLimProg askLi r₁ η₀
    else .ret (some (.no, []))).bind fun o1 =>
  (if b ≠ 0 ∧ b.natDegree = a.natDegree then askLd r₁ (fun x => Prog.ret x) else .ret (some (.no, []))).bind
    fun (oL : Option (LogDerivAns K × List Q)) =>
  match o1, oL with
  | some (ans1, q1), some (ansL, qL) =>
    let cont : Option (IntLimAns K × List Q) → Prog P (Option (ParamRdeAns (Frac K) m × List Q)) :=
      fun o2 => match o2 with
        | some (ans2, q2) =>
          let nB := boundPrimX a b (maxDeg qp) ans1 ansL ans2
          (coreGProg askB .prim η₀ f g ⟨a, b, G, h, nB.toNat⟩).bind
            fun (r : Option (ParamRdeAns (Frac K) m × List Q)) =>
            .ret (r.map fun r => (r.1, q1 ++ qL ++ q2 ++ r.2))
        | none => .ret none
    match ansL with
    | .yes z =>
      if ¬ (z ≠ 0 ∧ r₁ = z′ / z) then cont none else
      let lcq := (a * Poly.polyDM tp (CPolynomial.C z) + b * CPolynomial.C z).leadingCoeff
      (intLimProg askLi (-lcq / (z * a.leadingCoeff)) η₀).bind cont
    | .no => cont (some (.no, []))
  | _, _ => .ret none

/-- **Refinement of `paramPrimX0`**, for every strategy whose primitives answer as `li`, `ld` and
`below`. -/
theorem paramPrimX0Prog_eval (hb : AsksBelow askB σ below) (hl : AsksLi askLi σ li)
    (hd : AsksLd askLd σ ld) (η₀ : K) {m : ℕ} (f : Frac K) (g : Fin m → Frac K) :
    (paramPrimX0Prog askB askLi askLd η₀ f g).eval σ = paramPrimX0 η₀ li ld below f g := by
  have hd' : ∀ α, (askLd α (fun x => Prog.ret x)).eval σ = ld α := fun α => hd α _
  simp only [paramPrimX0Prog, paramPrimX0, eval_ite, Prog.eval_bind, eval_ret, hd',
    intLimProg_eval askLi hl]
  repeat' (split <;>
    try simp only [*, Prog.eval_bind, eval_ret, eval_ite, intLimProg_eval askLi hl,
      coreGProg_eval askB hb])

end Generic

/-! ## At a tower level: the `prde` question -/

theorem askPrde_asksBelow [Differential (Lvl n)] (σ : Strategy (levelClass.{u} T)) :
    AsksBelow (K := Lvl n) (Q := Q) (fun {_} => askPrde T) σ (belowOf T σ) :=
  fun _ _ _ _ => rfl

/-- **`coreG`'s refinement at a tower level** (ADR 0034 D7): under EVERY strategy σ of the level
below, `coreG`'s tree asking `prde` evaluates to `coreG` with `below := belowOf T σ`. -/
theorem coreGProg_refines [Differential (Lvl n)] (κ : Kind) (η₀ : Lvl n) {m : ℕ}
    (f : Frac (Lvl n)) (g : Fin m → Frac (Lvl n)) (ci : CoreIn (Lvl n) m) :
    Refines (coreGProg (Q := Q) (fun {_} => askPrde T) κ η₀ f g ci)
      (fun σ => coreG κ η₀ (belowOf T σ) f g ci) :=
  fun σ _ _ => coreGProg_eval _ (askPrde_asksBelow T σ) κ η₀ f g ci

/-- The answer to an `li` question as the bodies' `li` returns it: a checked solution `some (b, c)`;
otherwise a negative (passed-through-no rule 2: a missing answer and the semantic no `some none`
are read as `no`). -/
def liRet : Option (Option (Lvl n × Lvl n)) → Option (LIAnswer (Lvl n) × List Q)
  | some (some (b, c)) => some (.sol b c, [])
  | _ => some (.no, [])

/-- The answer to an `ld` question as the bodies' `ld` returns it: a checked answer, else `none`
(passed through). -/
def ldRet : Option (Option (LogDerivAns (Lvl n))) → Option (LogDerivAns (Lvl n) × List Q)
  | some (some a) => some (a, [])
  | _ => none

/-- The `li` callback built from a strategy. -/
def liOf (σ : Strategy (levelClass.{u} T)) : Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List Q) :=
  fun α η => liRet (σ (LQ.li α η))

/-- The `ld` callback built from a strategy. -/
def ldOf (σ : Strategy (levelClass.{u} T)) : Lvl n → Option (LogDerivAns (Lvl n) × List Q) :=
  fun α => ldRet (σ (LQ.ld α))

/-- Ask `li α η`. -/
def askLiT (α η : Lvl n) (k : Option (LIAnswer (Lvl n) × List Q) → Prog (levelClass.{u} T) R) :
    Prog (levelClass.{u} T) R :=
  .ask (LQ.li α η) fun o => k (liRet o)

/-- Ask `ld α`. -/
def askLdT (α : Lvl n) (k : Option (LogDerivAns (Lvl n) × List Q) → Prog (levelClass.{u} T) R) :
    Prog (levelClass.{u} T) R :=
  .ask (LQ.ld α) fun o => k (ldRet o)

/-- **`paramPrimX0`'s refinement at a tower level** (ADR 0034 D7): under EVERY strategy σ of the
level below, its tree (asking `li`, `ld` and `prde`) evaluates to `paramPrimX0` with the callbacks
built from σ. -/
theorem paramPrimX0Prog_refines [Differential (Lvl n)] (η₀ : Lvl n) {m : ℕ}
    (f : Frac (Lvl n)) (g : Fin m → Frac (Lvl n)) :
    Refines (paramPrimX0Prog (Q := Q) (fun {_} => askPrde T) (fun {_} => askLiT T)
        (fun {_} => askLdT T) η₀ f g)
      (fun σ => paramPrimX0 η₀ (liOf T σ) (ldOf T σ) (belowOf T σ) f g) :=
  fun σ _ _ => paramPrimX0Prog_eval (fun {_} => askPrde T) (fun {_} => askLiT T)
    (fun {_} => askLdT T) (li := liOf T σ) (ld := ldOf T σ) (askPrde_asksBelow T σ)
    (fun _ _ _ => rfl) (fun _ _ => rfl) η₀ f g

end Risch.S1
