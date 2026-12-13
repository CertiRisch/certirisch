import Risch.GC.K.BaseChange
import Risch.GC.Generic
import Risch.AlgC.Interfaces

/-!
# ADR 0058 part A, S3: base change of the witness data (for bridge B2)

Coefficients mapped along `ℚ → K` (`mapP`): order bases (`OrderBasis.bc`), maximality certificates
(`MaxCert.bc`, every field), and place witnesses at a `K`-irreducible factor `μk` of their `μ` over a
`K`-factor `πj` of their fibre polynomial (`PlaceWK.bcAt`; certificates from the `K`-system `S`).
Untrusted helpers (no signed statement uses them).
-/

namespace Risch.AlgC.M2

open CompPoly Risch.GC

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- Coefficients along `ℚ → K`. -/
abbrev mapP : Poly ℚ →+* Poly K := CPolynomial.mapRingHom (Rat.castHom K)

/-- An order basis over `K`: coefficients mapped. -/
def OrderBasis.bc (B : OrderBasis) : OrderBasis K := ⟨B.num.map (·.map mapP), B.den.map mapP⟩

/-- A maximality certificate over `K`: every field mapped. -/
def MaxCert.bc (c : MaxCert) : MaxCert K where
  one := c.one.map mapP
  m := c.m.map (·.map (·.map mapP))
  p := mapP c.p
  e := c.e
  a := mapP c.a
  a₂ := mapP c.a₂
  w := mapP c.w
  al' := mapP c.al'
  be' := mapP c.be'
  s := mapP c.s
  t := mapP c.t
  U := c.U.map (·.map mapP)
  V := c.V.map (·.map mapP)
  Vi := c.Vi.map (·.map mapP)
  d := c.d.map mapP
  g := c.g.map mapP
  h := c.h.map mapP
  al := c.al.map mapP
  be := c.be.map mapP
  k := c.k
  ch := c.ch.map (·.map (·.map mapP))
  chW := c.chW.map (·.map (·.map (·.map mapP)))
  Cw := c.Cw.map (·.map (·.map mapP))
  Psi := c.Psi.map (·.map mapP)
  R := c.R.map (·.map mapP)

/-- A place witness over `K` at the factor `μk` of its `μ`, in the fibre of `πj` (certificates from `S`). -/
def PlaceWK.bcAt {W₀ W : Type} (S : Risch.AlgC.IrrCertSystem K W) (w : Risch.GC.K.PlaceWK ℚ W₀)
    (μk πj : Poly K) : Risch.GC.K.PlaceWK K W where
  πIrr := S.produce πj
  μ := μk
  μIrr := S.produce μk
  α := mapP w.α
  e := w.e
  c := mapP w.c
  cinv := mapP w.cinv
  ys := w.ys.map mapP
  M := w.M
  z0 := mapP w.z0
  dinv := mapP w.dinv
  unif := w.unif.map mapP
  resgen := w.resgen.map mapP

end Risch.AlgC.M2
