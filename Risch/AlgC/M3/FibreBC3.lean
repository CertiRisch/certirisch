import Risch.AlgC.M2.RB.ResDivKSuppOk
import Risch.AlgC.M3.FibreNamed
import Risch.GK.BC.FibreBC3

/-!
# ADR 0060 stage S3: part A's base change of a checked ℚ-fibre, with `sepFK`'s separators (general)

**General (carries to class P).** For any ℚ-curve `D` with a basis `B` (`BasisFacts` over ℚ and, base
changed, over `K`), a checked ℚ-fibre `z` and a `K`-factor `πj` of its `π`: the `K`-fibre of part A's
base-changed witnesses with the separators `sepFK` checks, given its sum condition. No span and no points:
each witness's place is the one `lb_exists_place_bc` constructs (with `LiesOver` the ℚ place), and the
separators are read there (`checkFibreK_of_named`; `mapSep_mem_iff` across ℚ-places, `polyAt_mem_iff`
within one, distinct factors by `plK`'s nodup). Used at infinity on K1 (`D = C.atInf`, `B = biInf`).
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField IsDedekindDomain
open scoped Risch.GK.BC.RatInst

namespace Risch.AlgC.M2
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

lemma plK_nodup (Fs : FactorSystem K) (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (πj : Poly K)
    (hnd : ∀ p ∈ z.1.places.zip z.2, (b2_facs Fs (mapP p.1.μ)).Nodup) : (plK Fs z πj).Nodup :=
  Risch.GK.BC.plK_nodup (Rat.castHom K) Fs z πj hnd

theorem sepFK_fibre_named (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K) (D : Curve) [Fact (Irreducible D.toPolyK)]
    [Fact (Irreducible (D.baseChange K).toPolyK)] (hn : 1 ≤ D.n)
    {B : OrderBasis} {mc : MaxCert} (hB0 : Risch.GC.K.BasisFacts D B mc)
    (hBK : Risch.GC.K.BasisFacts (D.baseChange K) (OrderBasis.bc (K := K) B) (MaxCert.bc mc))
    (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (hlen : z.2.length = z.1.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ D B z.1 = true)
    (πj : Poly K) (hπj : πj ∈ b2_facs Fs (mapP z.1.π))
    (hsum : (((b2_H S Fs z πj).map Prod.fst).map fun w => w.e * (w.μ.natDegree / πj.natDegree)).sum = D.n)
    (hdvdμ : ∀ w ∈ (b2_H S Fs z πj).map Prod.fst, w.μ.natDegree % πj.natDegree = 0) :
    Risch.GC.K.checkFibreK S (D.baseChange K) (OrderBasis.bc B)
      ⟨πj, (b2_H S Fs z πj).map Prod.fst, sepFK Fs D.n (MaxCert.bc mc) z πj⟩ = true :=
  Risch.GK.BC.sepFK_fibre_named (Rat.castHom K) S₀ S Fs D hn hB0 hBK z hlen hfw πj hπj hsum hdvdμ

end Risch.AlgC.M2
