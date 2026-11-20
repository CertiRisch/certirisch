import Risch.Hyp.Defs

/-!
# ADR 0019 S1: definitions E1′–E7′ (signed off, draft v2, 2026-11-11)

Residue-free integrands on superelliptic curves `yⁿ = T(x)`, `n ≥ 3`. The definitions are
ADR 0019's Appendix A, verbatim (E1′ the elements and `toS`; E2′ the input and witness; E3′ the
checkers; E4′–E5′ the answer and `rischSup`; E6′–E7′ the realization and the meaning):
- the integrand `Σ_{k<n} a_k·y^k` (`a_k ∈ ℚ(x)`) is stored and tied to the user's source by
  `checkSrcS`;
- each component `k = 1 … n−1` has a witness: a Hermite part `h_k` and a linear-system witness. The
  run computes `c_k = (a_k − (h_k′ + (k/n)·h_k·T′/T))·T`, checks it is a polynomial (no finite
  residues), and checks the system `n·T·b′ + k·T′·b = n·c_k`, `deg b ≤ deg c_k + 1 − deg T`;
- a component with an accepted inconsistency vector is **refuted** only if `n ∤ k·deg T`;
  otherwise it is refused (`residueAtInfinity`);
- `integral` when every component has a solution; `notElementary` when some component is refuted.
-/

universe u

namespace Risch.Super

open Risch Risch.Run Risch.G0 Risch.Hyp
open scoped Differential

/-! ## E1′: elements of `ℚ(x)[y]/(yⁿ − T)` and the source -/

/-- **E1′.** `Σ_{k<n} u_k·y^k`, as the list `[u₀, …, u_{n−1}]` (missing entries read as `0`). -/
abbrev SElt := List (Lvl 0)

/-- The coefficient of `y^k`. -/
def SElt.get (u : SElt) (k : ℕ) : Lvl 0 := u.getD k 0

/-- `a·y^k` (`k < n`). -/
def SElt.mono (n k : ℕ) (a : Lvl 0) : SElt := (List.range n).map fun j => if j = k then a else 0

/-- **E1′.** Arithmetic modulo `yⁿ − T`. -/
def SElt.add (n : ℕ) (u v : SElt) : SElt := (List.range n).map fun j => u.get j + v.get j
def SElt.neg (n : ℕ) (u : SElt) : SElt := (List.range n).map fun j => -u.get j
/-- The product: `y^i·y^j = y^{i+j}` for `i + j < n`, `T·y^{i+j−n}` otherwise. -/
def SElt.mul (n : ℕ) (T : Lvl 0) (u v : SElt) : SElt :=
  (List.range n).map fun m =>
    ((List.range (m + 1)).map fun i => u.get i * v.get (m - i)).sum +
      T * ((List.range n).map fun i => if m < i then u.get i * v.get (m + n - i) else 0).sum
/-- The indices of the nonzero coefficients. -/
def SElt.supp (n : ℕ) (u : SElt) : List ℕ := (List.range n).filter fun j => u.get j ≠ 0
/-- The inverse of a **monomial** `a·y^k` (`a ≠ 0`): `a⁻¹` for `k = 0`, `(a⁻¹/T)·y^{n−k}`
otherwise; `none` for `0` and for every element with two or more nonzero coefficients (the lead's
decision 3 on the scoping note). -/
def SElt.inv? (n : ℕ) (T : Lvl 0) (u : SElt) : Option SElt :=
  match u.supp n with
  | [k] => if k = 0 then some (SElt.mono n 0 (u.get 0)⁻¹)
           else some (SElt.mono n (n - k) ((u.get k)⁻¹ / T))
  | _ => none
def SElt.pow (n : ℕ) (T : Lvl 0) (u : SElt) : ℕ → SElt
  | 0 => SElt.mono n 0 1
  | k + 1 => SElt.mul n T (SElt.pow n T u k) u

/-- **E1′.** A source expression (ADR 0009's `XYExpr`) in the basis `{1, y, …, y^{n−1}}`; `none`
on a generator or on the inverse of anything but a nonzero monomial. -/
def toS (n : ℕ) (T : Lvl 0) : XYExpr → Option SElt
  | .x => some (SElt.mono n 0 (Lvl.x 0))
  | .y => some (SElt.mono n 1 1)
  | .gen _ => none
  | .rat q => some (SElt.mono n 0 (q : Lvl 0))
  | .add a b => do pure (SElt.add n (← toS n T a) (← toS n T b))
  | .neg a => do pure (SElt.neg n (← toS n T a))
  | .mul a b => do pure (SElt.mul n T (← toS n T a) (← toS n T b))
  | .inv a => do SElt.inv? n T (← toS n T a)
  | .pow a k => do pure (SElt.pow n T (← toS n T a) k)

/-! ## E2′: the input and the witness -/

/-- **E2′.** The problem: the curve `yⁿ = T`, the user's source `src` (in `x`, `y`), and the
stored components `a = [a₀, …, a_{n−1}]`. All problem data, written by an untrusted front end. -/
structure SupInput where
  n : ℕ
  T : Lvl 0
  src : XYExpr
  a : List (Lvl 0)

/-- **E2′.** One component's witness: the Hermite part `h` and the linear-system witness (ADR
0011's `LinWit`). -/
structure CompWit where
  h : Lvl 0
  lin : LinWit

/-- **E2′.** The witness: a Bézout pair for `gcd(T, T′) = 1` and one `CompWit` per component
`k = 1 … n−1` (at index `k − 1`; a missing one reads as `⟨0, sol 0⟩`, which is then checked like
any other). Witnesses only (rule 9c): `c_k`, the system and the degree bound are computed by the
run. -/
structure SupCert where
  s : Lvl 0
  t : Lvl 0
  comps : List CompWit

/-- The witness of component `k`. -/
def SupCert.comp (c : SupCert) (k : ℕ) : CompWit := c.comps.getD (k - 1) ⟨0, .sol 0⟩

/-- The components the run decides: `k = 1 … n−1`. -/
def ks (inp : SupInput) : List ℕ := List.range' 1 (inp.n - 1)

/-! ## E3′: the checkers -/

/-- **E3′.** The curve: `n ≥ 3`; `T` a polynomial of degree `≥ 2` with `s·T + t·T′ = 1`, `s`, `t`
polynomials (`T` squarefree; genus `≥ 1`). -/
def checkCurve (inp : SupInput) (c : SupCert) : Bool :=
  decide (3 ≤ inp.n) && isPoly inp.T && decide (2 ≤ pdeg inp.T) && isPoly c.s && isPoly c.t &&
    decide (c.s * inp.T + c.t * D0 inp.T = 1)

/-- **E3′.** The stored components are the source, in the basis `{1, y, …, y^{n−1}}`. -/
def checkSrcS (inp : SupInput) : Bool :=
  match toS inp.n inp.T inp.src with
  | some u => decide (u = inp.a)
  | none => false

/-- **E3′.** Component `k`'s remainder numerator `c_k = (a_k − (h′ + (k/n)·h·T′/T))·T`, so that
`a_k·y^k − (h·y^k)′ = (c_k/T)·y^k`. Computed from the input and the witness `h`. -/
def crK (inp : SupInput) (c : SupCert) (k : ℕ) : Lvl 0 :=
  let h := (c.comp k).h
  (inp.a.getD k 0 - (D0 h + ((k : ℚ) / (inp.n : ℚ) : ℚ) * h * D0 inp.T / inp.T)) * inp.T

/-- The operator `b ↦ n·T·b′ + k·T′·b`. -/
def LopK (n k : ℕ) (T b : Lvl 0) : Lvl 0 := ((n : ℚ) : Lvl 0) * T * D0 b + ((k : ℚ) : Lvl 0) * D0 T * b

/-- The degree bound `deg c_k + 1 − deg T`. -/
def degBoundK (inp : SupInput) (c : SupCert) (k : ℕ) : ℤ :=
  (pdeg (crK inp c k) : ℤ) + 1 - pdeg inp.T

/-- **E3′.** Component `k`'s system `LopK b = n·c_k`, `b` a polynomial of degree `≤ N`
(ADR 0011's `checkLin` with `2P·b′ + P′·b = 2c_r` replaced):
- `sol b`: `b` a polynomial of degree `≤ N` (or `0`) and the identity holds;
- `incons λ`: `λ` annihilates every column `LopK xʲ` (`j ≤ N`) and not the right side. -/
def checkLinK (inp : SupInput) (c : SupCert) (k : ℕ) : Bool :=
  let cr := crK inp c k
  match (c.comp k).lin with
  | .sol b => isPoly b && decide ((pdeg b : ℤ) ≤ degBoundK inp c k ∨ b = 0) &&
      decide (LopK inp.n k inp.T b = ((inp.n : ℚ) : Lvl 0) * cr)
  | .incons lam =>
      let ev := fun g : Lvl 0 => ((lam.zipIdx).map fun p => p.1 * pcoeff g p.2).sum
      (List.range (degBoundK inp c k).toNat.succ).all (fun j =>
        decide (degBoundK inp c k < 0) || ev (LopK inp.n k inp.T (xpow j)) == 0) &&
      ev (((inp.n : ℚ) : Lvl 0) * cr) != 0

/-- **E3′.** Component `k` has no residue at the places over infinity, by ramification:
`n ∤ k·deg T` (scoping note §3.3; no residue is computed). -/
def infFree (inp : SupInput) (k : ℕ) : Bool := (k * pdeg inp.T) % inp.n != 0

/-! ## E4′–E5′: the answer and the run -/

/-- Why `rischSup` refused. A refusal makes no claim about the integrand. -/
inductive SupRefuse where
  | noCertificate
  | notCurve
  | sourceMismatch
  | hermiteRejected
  | linRejected
  | residueAtInfinity
  deriving DecidableEq, Repr

/-- **E4′.** A component's verdict, in the run's check order: the Hermite remainder, the system,
then (for an inconsistency vector) the residue at infinity. -/
inductive CompV where
  | integral
  | refuted
  | refused (why : SupRefuse)
  deriving DecidableEq, Repr

/-- **E4′.** Component `k`'s verdict. -/
def compV (inp : SupInput) (c : SupCert) (k : ℕ) : CompV :=
  if isPoly (crK inp c k) = false then .refused .hermiteRejected
  else if checkLinK inp c k = false then .refused .linRejected
  else match (c.comp k).lin with
    | .sol _ => .integral
    | .incons _ => if infFree inp k then .refuted else .refused .residueAtInfinity

/-- The first refusal among the components, if any. -/
def firstRefusal (inp : SupInput) (c : SupCert) : Option SupRefuse :=
  (ks inp).findSome? fun k => match compV inp c k with
    | .refused r => some r
    | _ => none

/-- **E4′.** The answer. `integral` carries every component's check; `notElementary` the refuted
component `k`. -/
inductive SupResult (inp : SupInput) where
  | integral (c : SupCert)
      (h : checkCurve inp c && checkSrcS inp && (ks inp).all (fun k => compV inp c k == .integral)
        = true)
  | notElementary (c : SupCert) (k : ℕ)
      (h : (checkCurve inp c && checkSrcS inp) = true ∧ k ∈ ks inp ∧ compV inp c k = .refuted)
  | refused (why : SupRefuse)

/-- **E5′.** The run, for any (untrusted) producer. A refuted component wins (H4′); otherwise every
component must be integral; otherwise the first component refusal. The order of the checks fixes
the refusal reason (H9′). -/
def rischSup (prod : SupInput → Option SupCert) (inp : SupInput) : SupResult inp :=
  match prod inp with
  | none => .refused .noCertificate
  | some c =>
    if hcur : checkCurve inp c = true then
      if hsrc : checkSrcS inp = true then
        match hf : (ks inp).find? (fun k => compV inp c k == .refuted) with
        | some k => .notElementary c k ⟨by simp [hcur, hsrc], List.mem_of_find?_eq_some hf,
            by simpa using List.find?_some hf⟩
        | none =>
          if hall : (ks inp).all (fun k => compV inp c k == .integral) = true then
            .integral c (by simp [hcur, hsrc, hall])
          else .refused ((firstRefusal inp c).getD .linRejected)
      else .refused .sourceMismatch
    else .refused .notCurve

/-! ## E6′–E7′: meaning -/

/-- **E6′.** A realization of the curve in `L` over the constants `C`: `x′ = 1`, `yⁿ = T(x)`,
`L = C(x, y)`. -/
structure SupRealization (inp : SupInput) (C L : Type u) [Field C] [Field L] [Differential L]
    [Algebra C L] where
  ev : Lvl 0 →+* L
  y : L
  x_deriv : (ev (Lvl.x 0))′ = 1
  rad : y ^ inp.n = ev inp.T
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ev ∪ {y}) = ⊤

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- The source integrand's value in a realization. -/
def SupRealization.srcVal {inp : SupInput} (R : SupRealization inp C L) : L :=
  inp.src.eval (R.ev (Lvl.x 0)) R.y (fun _ => 0)

/-- The certificate's antiderivative of the non-rational part: `Σ_k (h_k + b_k)·y^k`. -/
def SupRealization.antideriv {inp : SupInput} (R : SupRealization inp C L) (c : SupCert) : L :=
  ((ks inp).map fun k => (R.ev (c.comp k).h + R.ev (c.comp k).lin.solVal) * R.y ^ k).sum

/-- **D-S1** (ADR 0011 amendment B). The complete certificate of a Super `integral` answer: the
rational component's antiderivative certificate (`baseInt (a[0])`, v1's `risch` on `ℚ(x)`) and,
per component `k`, the antiderivative coefficient `h_k + b_k`; the antiderivative is
`∫a₀ + Σ_k (h_k + b_k)·y^k`. -/
structure SupFull (inp : SupInput) where
  base : TowerIntegralCert Tower.base (inp.a.getD 0 0)
  coeffs : List (ℕ × Lvl 0)

/-- **D-S1** (amendment B). The value in a realization of a complete certificate's
antiderivative, differentiated: `(∫a₀)′ + (Σ_k c_k·y^k)′`. -/
noncomputable def SupFull.val {inp : SupInput} (R : SupRealization inp C L) (f : SupFull inp) : L :=
  certVal C R.ev f.base + ((f.coeffs.map fun kc => R.ev kc.2 * R.y ^ kc.1).sum)′

/-- **D-S1** (amendment B). The complete certificate built from an `integral` answer's witness. -/
def SupFull.ofCert (inp : SupInput) (c : SupCert) : SupFull inp :=
  ⟨Risch.Hyp.EvenPart.baseInt (inp.a.getD 0 0),
    (ks inp).map fun k => (k, (c.comp k).h + (c.comp k).lin.solVal)⟩

/-- **D-S1** (amendment B). A Super answer's complete certificate (`integral` only). -/
def SupResult.fullCert {inp : SupInput} : SupResult inp → Option (SupFull inp)
  | .integral c _ => some (SupFull.ofCert inp c)
  | _ => none

/-- **E7′.** What an answer means, about the **source** integrand evaluated in `x` and `y`
(ADR 0011's E7 as amended by F3; the no-generator conjunct as ADR 0013's F5-gen; **amended by ADR
0011 amendment B, D-S2: the rational component `a₀` is integrated by `baseInt`, no longer left as
an integrand; signature change: `[CharZero C]`, required by `certVal`**):
`integral`: no generator, and the source is the derivative of the complete certificate's
antiderivative `∫a₀ + Σ_k (h_k + b_k)·y^k` (`HasElementaryIntegral` is the corollary H8″);
`notElementary`: no generator, and no elementary integral with any constants. Refusals claim
nothing. -/
def SupResult.Holds {inp : SupInput} (R : SupRealization inp C L) : SupResult inp → Prop
  | .integral c .. =>
      inp.src.hasGen = false ∧ R.srcVal = SupFull.val R (SupFull.ofCert inp c)
  | .notElementary .. =>
      inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused _ => True

/-- E7′'s body as signed off before amendment B (ADR 0019): the rational component `a₀` left as an
integrand. Kept for the equivalence S-S3 (`SupResult.holds_iff_holdsPre`) and the proofs. -/
def SupResult.HoldsPre {inp : SupInput} (R : SupRealization inp C L) : SupResult inp → Prop
  | .integral c .. =>
      inp.src.hasGen = false ∧ R.srcVal = R.ev (inp.a.getD 0 0) + (R.antideriv c)′
  | .notElementary .. =>
      inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused _ => True

end Risch.Super
