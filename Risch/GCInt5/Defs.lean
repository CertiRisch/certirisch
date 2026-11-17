import Risch.GCInt.GIS7

/-!
# ADR 0035 draft (GI5a): integration with rational residues on general curves

The definitions of `notes/decisions/0035-gc-rational-residues.md` (signed off as draft v4,
2026-11-16), verbatim from its Appendix A; the statements are proved in the other `Risch/GCInt5/`
modules.

* **GI5-D1, residues read off G2's place witnesses:** at every listed place (finite and over `∞`),
  the residue of `r dx` is read from a quotient-series witness (`resFinAt`, `resInfAt`); the
  run computes the values. `readRes` also checks that `r`'s denominator is supported on the
  listed fibres.
* **GI5-D2, the log part:** terms `(a, m, pc)` with `a ∈ ℚ`. The run checks only each `u`'s
  inverse (`checkInv`: `checkPrin`'s product `u·u⁻¹ = δδ'`, so `u ≠ 0`). The remainder
  `g₁ = g − Σ a·u′/u` is **computed by the run** (`ldElt`, `remG`) from `g` and the `u`s, in G1's
  basis. **The characterization check** `charLog` (`checkPrin` in full, with the orders `(u) = m`,
  and the residue identity: the read residues equal `Σ a·m` at every listed place) is consulted
  only after a refusal (v2: review H-2, the lead's decision).
* **GI5-D3, the run `rischGC5`** (a provenance body): ADR 0032's run first. On a residue
  refusal it reads the residues, refuses irrational ones, checks the inverses, and runs ADR 0032's
  run on the computed `g₁`. Answers gate only on `checkInv` and that run. After a refusal,
  `charLog = false` gives `logPartUnproved D`, `charLog = true` gives `remainder r`.
* **GI5-D4, meaning:** `integral` states the certificate's identity in the realization (F3):
  `g = (antiderivative)′ + Σ a·logDeriv(u)` with every `u ≠ 0`; `notElementary` as ADR 0032.
  `GReal.ThroughAt`/`Through`: a place of the realization through a listed witness (for GI5-S6,
  S7).
* **GI5-D5 (for S3/G5; no GI5a statement uses it):** `PessTorsion`, G5's pessimistic answer to the
  torsion question on the cited `D`, over ADR 0029's `wdivFun`.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC

deriving instance DecidableEq for Mults

/-! ## GI5-D1: residues read at listed places -/

/-- **GI5-D1.** The residue of `r dx` at a listed **finite** place (`x = α + c·tᵉ`), read from the
quotient series `q`. With `φ(r) = num/den`, `o = ord_t den` and `den = tᵒ·D̃` (`D̃(0) ≠ 0`), the
residue is `e·c·[t^{o−e}](num/D̃)`; `q` is checked by `q·D̃ ≡ num` below `o − e + 1 ≤ |ys|`.
`some 0` when `o < e` (no pole of `r dx`); `none` if a check fails. -/
def resFinAt (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) (q : List PQ) : Option PQ :=
  let N := w.ys.length
  let Qd := R.d * denExcept B C.n C.n
  let T := w.e * Qd.natDegree + N + 1
  let num := (w.elemSeries C B T R.c).1
  let den := sevalQ w.μ T Qd (w.xs T)
  let o := sord w.μ T den
  let K : ℤ := (o : ℤ) - w.e
  let dsh := den.drop o
  if !(decide (o < T)) then none
  else if K < 0 then some 0
  else if decide (K < N) && (List.range (K.toNat + 1)).all (fun j =>
      nred w.μ (lget (smul' w.μ T q dsh) j - lget num j) == 0)
    then some (nred w.μ (pC (w.e : ℚ) * w.c * lget q K.toNat))
    else none

/-- `c^{-1-S}` in `ℚ(θ)`, from `c` and its checked inverse `cinv`. -/
def cPowNeg (w : PlaceW) (S : ℤ) : PQ :=
  if 0 ≤ -1 - S then w.c ^ (-1 - S).toNat else w.cinv ^ (1 + S).toNat

/-- **GI5-D1.** The residue of `r dx` at a listed place **over `∞`** (`t = 1/x = c·sᵉ`), read
from `q` as in `checkResInfAt` (ADR 0032 GI-D2), now with its value: `res_at_inf`'s
`−e·c⁻¹·c^{−S}·[s^{e+eS}](A/Q̃)`. -/
def resInfAt (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) (q : List PQ) : Option PQ :=
  let (S, As) := infCoords C B (R.c.map fun c => [c]) R.d [0]
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powB C.n) T (As.getD 0 [])).1
  let Qd := R.d * denExcept B C.n C.n
  let den := sevalQ w.μ T (recip Qd Qd.natDegree) (w.xs T)
  let K : ℤ := w.e + w.e * S
  if K < 0 then some 0
  else if decide (K < N) && (List.range (K.toNat + 1)).all (fun j =>
      nred w.μ (lget (smul' w.μ T q den) j - lget num j) == 0)
    then some (nred w.μ (pC (-(w.e : ℚ)) * cPowNeg w S * lget q K.toNat))
    else none

/-- **GI5-D1.** The residue witnesses: one quotient series per listed place, in `WSupp` order. -/
structure ResW where
  fin : List (List (List PQ))
  inf : List (List PQ)
deriving Inhabited

/-- Values per listed place (residues in `ℚ(θ)`, or rationals), in `WSupp` order. -/
structure RVals (α : Type) where
  fin : List (List α)
  inf : List α
deriving Inhabited

/-- The listed places as indices `(isInf, fibre, place)`, as ADR 0029's `WSupp.placeAt`. -/
def _root_.Risch.GC.WSupp.idx (s : WSupp) : List (Bool × ℕ × ℕ) :=
  ((List.range s.fins.length).flatMap fun i =>
    (List.range (s.fins.getD i default).places.length).map fun j => (false, i, j)) ++
  (List.range s.inf.places.length).map fun j => (true, 0, j)

def RVals.at {α : Type} [Inhabited α] (v : RVals α) (A : Bool × ℕ × ℕ) : α :=
  if A.1 then v.inf.getD A.2.2 default else (v.fin.getD A.2.1 []).getD A.2.2 default

def _root_.Risch.GC.Mults.at (m : Mults) (A : Bool × ℕ × ℕ) : ℤ :=
  if A.1 then m.inf.getD A.2.2 0 else (m.fin.getD A.2.1 []).getD A.2.2 0

/-- `d` is supported on the listed fibres: `d ≠ 0` and `d ∣ Π πₖ` (for squarefree `d`, every
irreducible factor is a listed `π`). -/
def supported (s : WSupp) (d : PQ) : Bool :=
  d != 0 && piPow (s.fins.map (·.π)) (s.fins.map fun _ => 1) % d == 0

/-- **GI5-D1. The residues of `r dx` at every listed place**, computed by the run from the
witnesses (`none` if a witness fails, the shapes differ, or `r.d` is not supported on the listed
fibres, so that `r` has no pole at an unlisted finite place). -/
def readRes (C : Curve) (c : GCert) (rw : ResW) : Option (RVals PQ) :=
  let R := c.hw.r
  if !(supported c.s R.d) || rw.fin.length != c.s.fins.length ||
      rw.inf.length != c.s.inf.places.length then none
  else do
    let fins ← (c.s.fins.zip rw.fin).mapM fun fq =>
      if fq.2.length != fq.1.places.length then none
      else (fq.1.places.zip fq.2).mapM fun wq => resFinAt C c.B R wq.1 wq.2
    let infs ← (c.s.inf.places.zip rw.inf).mapM fun wq => resInfAt C c.B R wq.1 wq.2
    pure ⟨fins, infs⟩

/-- A residue value is rational: its reduction mod `μ` is a constant. -/
def isRat (μ v : PQ) : Bool := (nred μ v).natDegree == 0

/-- The first listed place whose residue is not rational (computed). -/
def firstIrr (s : WSupp) (v : RVals PQ) : Option (Bool × ℕ × ℕ) :=
  s.idx.find? fun A => !isRat (s.placeAt A).μ (v.at A)

/-- The rational residues. -/
def ratRes (s : WSupp) (v : RVals PQ) : RVals ℚ :=
  ⟨(s.fins.zip v.fin).map (fun fv => (fv.1.places.zip fv.2).map fun wv => (nred wv.1.μ wv.2).coeff 0),
   (s.inf.places.zip v.inf).map fun wv => (nred wv.1.μ wv.2).coeff 0⟩

/-- The least common denominator of the rational residues. -/
def denLcm (ρ : RVals ℚ) : ℕ :=
  (ρ.fin.flatten ++ ρ.inf).foldl (fun a q => Nat.lcm a q.den) 1

/-- **The cited divisor** `D = N·ρ` (integral; `N = denLcm ρ`), computed by the run. -/
def scaleD (N : ℕ) (ρ : RVals ℚ) : Mults :=
  ⟨ρ.fin.map (·.map fun q => (q * (N : ℚ)).num), ρ.inf.map fun q => (q * (N : ℚ)).num⟩

/-! ## GI5-D2: the log part and the remainder -/

/-- **GI5-D2.** A log term `a·log u`: `a ∈ ℚ`, and `u = aElem pc` with divisor `m` (ADR 0029's
`checkPrin` with `mD := m`, `mE := 0`). -/
structure LogTerm where
  a : ℚ
  m : Mults
  pc : PCert
deriving Inhabited

/-- **GI5-D2. What an answer carries of a log term** (v3, re-review L-1): `(a, pc)`, the coefficient
and `u`'s witness, both checked on the answer path (`checkInv` and the remainder's run). The claimed
divisor `m` is read by `charLog` only, after a refusal, so it is not carried (rule 9c). -/
def LogTerm.out (t : LogTerm) : ℚ × PCert := (t.a, t.pc)

/-- The zero multiplicities on a support. -/
def _root_.Risch.GC.Mults.zeroOn (s : WSupp) : Mults :=
  ⟨s.fins.map (fun fw => fw.places.map fun _ => 0), s.inf.places.map fun _ => 0⟩

/-- **GI5-D2. The inverse check (in the run):** `checkPrin`'s support, shapes and product
`u·u⁻¹ = δδ'`, without its order checks. It gives `u ≠ 0` (GI5-S2). -/
def checkInv (C : Curve) (c : GCert) (pc : PCert) : Bool :=
  let n := C.n
  let ps := c.s.fins.map (·.π)
  let δ := piPow ps pc.aexp
  let δ' := piPow ps pc.aexp'
  checkSupp C c.B c.mc c.Bi c.mci c.s &&
  pc.u.length == n && pc.u'.length == n && pc.aexp.length == ps.length &&
  pc.aexp'.length == ps.length &&
  leqN n (prodCoords n c.mc pc.u pc.u') (lscale (δ * δ') c.mc.one)

/-- **GI5-D2. The characterization check** (consulted only after a refusal): every term's divisor
is certified (`checkPrin` in full, so `(u) = m` exactly and the inverse), and the read residues
equal `Σ a·m` at every listed place. `charLog = true` implies every `checkInv` (`checkPrin`
contains its conjuncts). -/
def charLog (C : Curve) (c : GCert) (ρ : RVals ℚ) (ts : List LogTerm) : Bool :=
  ts.all (fun t => checkPrin C c.B c.mc c.Bi c.mci c.s t.m (Mults.zeroOn c.s) t.pc) &&
  c.s.idx.all fun A => ρ.at A == (ts.map fun t => t.a * (t.m.at A : ℚ)).sum

/-- **GI5-D2.** `u′/u` in G1's basis: `u′` by the derivative matrix (`dcoord`, over `δ²E`), times
`u⁻¹ = δ'⁻¹ Σ u'ₖ bₖ` (`prodCoords`): coordinates over `δ²·E·δ'`. -/
def ldElt (n : ℕ) (c : GCert) (pc : PCert) : BElt :=
  let ps := c.s.fins.map (·.π)
  let δ := piPow ps pc.aexp
  let δ' := piPow ps pc.aexp'
  ⟨prodCoords n c.mc ((List.range n).map (dcoord n c.dw ⟨pc.u, δ⟩)) pc.u', δ * δ * c.dw.E * δ'⟩

/-- `g − a·e` in the basis (cross-multiplied denominators). -/
def bsub (n : ℕ) (g e : BElt) (a : ℚ) : BElt :=
  ⟨(List.range n).map fun k => lget g.c k * e.d - pC a * lget e.c k * g.d, g.d * e.d⟩

/-- **GI5-D2. The remainder** `g₁ = g − Σ a·u′/u`, computed by the run from the source's basis
coordinates and the log terms' `u`s (rule 9c: no remainder is supplied). -/
def remG (n : ℕ) (c : GCert) (ts : List LogTerm) : BElt :=
  ts.foldl (fun g t => bsub n g (ldElt n c t.pc) t.a) c.g

/-- The remainder as problem data for ADR 0032's run: `Σ gⱼ bⱼ / g.d` in `y`-powers. -/
def toInput (C : Curve) (B : OrderBasis) (g : BElt) : GInput :=
  ⟨C, lsum C.n (fun j => lscale (lget g.c j * denExcept B C.n j) (B.num.getD j [])),
   g.d * denExcept B C.n C.n⟩

/-! ## GI5-D3: the certificate, the answers, the run -/

/-- **GI5-D3.** The remainder's witnesses for ADR 0032's run (its `g` is computed, not supplied). -/
structure RemW where
  hw : HermW
  k : ℕ
  Q : List PQ
  qs : List (List PQ)
  lc : LCert
  lin : LinW
deriving Inhabited

/-- The remainder's certificate: the base's curve witnesses, the computed `g₁`, the remainder's
witnesses. -/
def GCert.withRem (c : GCert) (g : BElt) (w : RemW) : GCert :=
  { c with g := g, hw := w.hw, k := w.k, Q := w.Q, qs := w.qs, lc := w.lc, lin := w.lin }

/-- **GI5-D3. The certificate** (witnesses only, rule 9c): ADR 0032's certificate for `g`; the
residue witnesses; the log terms; the remainder's witnesses. -/
structure GCert5 where
  base : GCert
  rw : ResW
  logs : List LogTerm
  rem : RemW
deriving Inhabited

/-- **GI5-D3.** Refusals. `base` carries ADR 0032's refusals other than the two residue ones;
`remainder` those of ADR 0032's run on the computed remainder. `residuesIrrational` names the
first listed place with an irrational residue; `logPartUnproved` cites the divisor
`D = N·ρ` computed by the run (G5's input). -/
inductive GRefuse5 where
  | base (r : GRefuse)
  | residueCheckFailed
  | residuesIrrational (A : Bool × ℕ × ℕ)
  | logPartUnproved (D : Mults)
  | remainder (r : GRefuse)
deriving DecidableEq, Inhabited

/-- **GI5-D3.** Answers. `integral c ts`: the antiderivative `antider c + Σ a·log u` (`ts = []` on
ADR 0032's path). Each term is `(a, pc)` (`LogTerm.out`; v3, re-review L-1: no unchecked `m`). -/
inductive GResult5 (inp : GInput) where
  | integral (c : GCert) (ts : List (ℚ × PCert))
  | notElementary (c : GCert) (ts : List (ℚ × PCert))
  | refused (r : GRefuse5)
deriving Inhabited

/-- **GI5-D3. The run** (a provenance body, rule 9c; v2). ADR 0032's run on the base certificate;
on a residue refusal: read the residues (computed), refuse an irrational one, check each log term's
inverse (`checkInv`), and run ADR 0032's run on the remainder `g₁` the run computes. Answers gate
only on `checkInv` and that run. **After a refusal** (an inverse fails, or the remainder's run
refuses) the characterization check decides the reason: `charLog = false` gives
`logPartUnproved D` (`D` computed from the read residues), `charLog = true` gives `remainder r`
(the log part is certified complete; the refusal is the remainder producer's). When an inverse
fails, `charLog` is false (it contains `checkInv`). -/
def rischGC5 (prod : GInput → GCert5) (inp : GInput) : GResult5 inp :=
  let c5 := prod inp
  let c := c5.base
  let n := inp.C.n
  match rischGC (fun _ => c) inp with
  | .integral c' => .integral c' []
  | .notElementary c' => .notElementary c' []
  | .refused r =>
    if r = .residueFinite ∨ r = .residueAtInfinity then
      match readRes inp.C c c5.rw with
      | none => .refused .residueCheckFailed
      | some v =>
        match firstIrr c.s v with
        | some A => .refused (.residuesIrrational A)
        | none =>
          let ρ := ratRes c.s v
          let unproved : GResult5 inp := .refused (.logPartUnproved (scaleD (denLcm ρ) ρ))
          if !(c5.logs.all fun t => checkInv inp.C c t.pc) then unproved
          else
            let g₁ := remG n c c5.logs
            match rischGC (fun _ => c.withRem g₁ c5.rem) (toInput inp.C c.B g₁) with
            | .integral c' => .integral c' (c5.logs.map LogTerm.out)
            | .notElementary c' => .notElementary c' (c5.logs.map LogTerm.out)
            | .refused r' => if charLog inp.C c ρ c5.logs then .refused (.remainder r') else unproved
    else .refused (.base r)

/-! ## GI5-D4: meaning -/

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- The value of a log term's `u = δₐ⁻¹ Σ uₖ bₖ` in `L`. -/
noncomputable def GReal.uVal (R : GReal inp Ck L) (B : OrderBasis) (s : WSupp) (pc : PCert) : L :=
  R.eVal B ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩

/-- The log part `Σ a·u′/u` in `L` (terms `(a, pc)`). -/
noncomputable def GReal.logPart (R : GReal inp Ck L) (c : GCert) (ts : List (ℚ × PCert)) : L :=
  (ts.map fun t => algebraMap ℚ L t.1 * Differential.logDeriv (R.uVal c.B c.s t.2)).sum

/-- **GI5-D4. A place of the realization through the listed place `A`'s witness**, under the
embedding `θ ↦ Ck` (`θ` a root of the witness's `μ`): G2's expansion at the witness, composed with
`phiInf` over `∞` (as ADR 0032's `GReal.Fam` and GI5-S1a/b's `hp`). -/
def GReal.ThroughAt [Fact (Irreducible inp.C.toPolyK)] (R : GReal inp Ck L) (s : WSupp)
    (A : Bool × ℕ × ℕ) (θ : Ck)
    (hθ : (CPolynomial.toPoly (s.placeAt A).μ).eval₂ (algebraMap ℚ Ck) θ = 0) (p : DPlace Ck L) :
    Prop :=
  ∃ (_ : Fact (Irreducible (CPolynomial.toPoly (s.placeAt A).μ))),
    if A.1 then
      ∃ ε : FF inp.C.atInf →+* LaurentSeries (Kμ (s.placeAt A).μ),
        IsExpansion inp.C.atInf (s.placeAt A) (RingEquiv.refl _) ε ∧
        p.φ.comp R.toFF =
          ((lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε).comp (phiInf inp.C).toRingHom
    else
      ∃ ε : FF inp.C →+* LaurentSeries (Kμ (s.placeAt A).μ),
        IsExpansion inp.C (s.placeAt A) (RingEquiv.refl _) ε ∧
        p.φ.comp R.toFF = (lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε

/-- **GI5-D4.** `p` goes through `A`'s witness under some embedding. -/
def GReal.Through [Fact (Irreducible inp.C.toPolyK)] (R : GReal inp Ck L) (s : WSupp)
    (A : Bool × ℕ × ℕ) (p : DPlace Ck L) : Prop :=
  ∃ θ hθ, R.ThroughAt s A θ hθ p

/-- **GI5-D4.** `n` distinct embeddings of `L` over `τ`, each a substitution `lsub` after a place
through a listed witness (the embedding form (ii″e), v4: brief check M-1). -/
def GReal.EmbThrough [Fact (Irreducible inp.C.toPolyK)] (R : GReal inp Ck L) (s : WSupp)
    (τ : R.Kx →+* LaurentSeries Ck) : Prop :=
  ∃ σ : Fin inp.C.n → (L →+* LaurentSeries Ck), Function.Injective σ ∧
    (∀ i, (σ i).comp (algebraMap R.Kx L) = τ) ∧
    ∀ i, ∃ A ∈ s.idx, ∃ q : DPlace Ck L, R.Through s A q ∧
      ∃ (l : Ck) (hl : l ≠ 0) (k : ℕ) (hk : 0 < k), σ i = (lsub l hl k hk).comp q.φ

/-- **GI5-D4. (ii″e)** over every root of every listed finite fibre and over `∞`: some `K > 0` and
`EmbThrough` over `τ_fin α K` (resp. `τ_inf K`). -/
def GReal.ListedEmb [Fact (Irreducible inp.C.toPolyK)] (R : GReal inp Ck L) (s : WSupp) : Prop :=
  (∀ fw ∈ s.fins, ∀ α ∈ rootsπ Ck fw, ∃ (K : ℕ) (hK : 0 < K), R.EmbThrough s (R.τfin α K hK)) ∧
    ∃ (K : ℕ) (hK : 0 < K), R.EmbThrough s (R.τinf K hK)

/-- **GI5-D4. What an answer means** (F3: the certificate's identity read through the realization).
`integral c ts`: every `u ≠ 0` and `g = (antider c)′ + Σ a·u′/u`. `notElementary`: no elementary
integral, new constants allowed. Refusals claim nothing (their data are characterized by GI5-S5–S7). -/
def GResult5.Holds (R : GReal inp Ck L) : GResult5 inp → Prop
  | .integral c ts =>
      (∀ t ∈ ts, R.uVal c.B c.s t.2 ≠ 0) ∧ R.gVal = (R.antider c)′ + R.logPart c ts
  | .notElementary _ _ => ¬ HasElementaryIntegralAnyConstants L R.gVal
  | .refused _ => True

/-! ## GI5-D5 (for S3 and G5; no GI5a statement uses it) -/

/-- **GI5-D5. G5's pessimistic answer to the torsion question on the cited `D`** (§Shape): no
positive multiple of the divisor `wdivFun C s D` (ADR 0029's witnessed divisor) is principal.
Realization-independent: a statement about `FF C`. -/
def PessTorsion (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp) (D : Mults) : Prop :=
  ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ (E : Divisor C) (a : FF C),
    ⇑E = (fun P => (k : ℤ) * wdivFun C s D P) ∧ PrincipalRel C E 0 a

end Risch.GCInt
