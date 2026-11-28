import Risch.G5.S1Deg
import Risch.G5.RouteBDefs
import Risch.G5.Base.Kprime5
import Risch.K0.G5Compat

/-!
# ADR 0038 G5-S1: Theorem K′ (single disc, superelliptic)

`kprime5`, the signed-off statement, proved verbatim. If `N·X = div φ` (`X = E − d·A`), Lemma S′
(`lemmaS5`) gives `ψ = (x − x_A)^{Nd}·φ/c₀ = Q(x, y)` with `Q ≡ (x − x_A)^{Nd} (mod p)`. On sheet `0`,
`ψ₀ = W^N·h` (`sheet0_div`, `unit_split`) with `W = Π π_w(x_A + t)^{E(w)}` distinguished of degree
`d`, `h` a unit and `ψ₀ − t^{Nd} = p·G₁`: one tiny-Abel disc per holomorphic differential
`xⁱ y^{−j} dx` (`disc5`). The residue step (`res_step`, with `qk_deg` from infinity and the sheets
`r ≠ 0` from `sheet_vanish`) gives tiny Abel's hypotheses, `leftInvP` the rank
(`rank_of_leftInvP`, `taylorRow_spec`), so `W = t^d` (`disc_kernel5`): every place of `E` lies over
`x_A` in `A`'s disc, so is `A` (`disc_place_base`), contradicting `E ≠ d·A` (`notDA`).

Debt 21 S5: `kprime5` is proved from its generic version (K0-G1 `kprime5K`) at `K = ℚ`, `S = irrQZ`,
`D = degOnePrimeQ`; the ℚ proof (`rank5`, `all_at_base_of`, `all_at_base`, `res_sheet`, `kprime5_of`)
is deleted.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt CompPoly IsDedekindDomain Polynomial

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

open Risch.K0.G5C in
/-- **G5-S1 (Theorem K′, single disc, superelliptic).** -/
theorem kprime5 (c : KCert5) (h : discRank5 inp c = true) (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ (Y : Divisor inp.C) (a : FF inp.C),
      ⇑Y = (fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
        (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P) ∧ PrincipalRel inp.C Y 0 a := by
  have : Fact (Irreducible (TorInput5.toK inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  rw [← kprimeClaim_iff inp c N]
  exact Risch.G5.K.kprime5K Risch.GC.K.irrQZ Risch.GC.K.degOnePrimeQ (TorInput5.toK inp)
    (KCert5.toK c) (discRank5K_toK inp c h) N hN

end Risch.G5
