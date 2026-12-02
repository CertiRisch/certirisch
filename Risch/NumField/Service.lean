import Risch.G5.K.ServiceQ
import Risch.NumField.Field
import Risch.NumField.RootModFast

/-!
# ADR 0058 part A, S1: `NF P`'s degree-1-prime service (ADR 0057 Appendix D.1, K0-R8)

ADR 0057 Appendix D.1's signed texts, verbatim (amendment D, draft v3; deferred to milestone 2 by
the lead, 2026-11-26; built in ADR 0058 part A's S1): `NF P`'s service primes (`isDegOnePrime`), the
simple root mod `p`, Hensel's lift (`henselRoot`, D-R9) and the reading `nfAt` (K0-R8). K0-R10
(`nfAt_realizes`), K0-P4 (`exists_degOnePrimeNF`) and the instance `degOnePrimeNF` follow with their
proofs.
-/

namespace Risch.GC.K

/-! ### `NF P`'s service (K0-R8)

A degree-1 prime of `NF P = ℚ[θ]/(P)` (`P` monic, its lower coefficients `P.lower`) is a prime `p`
with `p ∤` every denominator of `P.lower`, and a **simple** root `r` of `P` mod `p` (`P′(r) ≠ 0`), so
that Hensel lifts `r` to a root of `P` in `ℤ_p`: `σ_p(θ)` is that root. `isInt` reads the
coordinates' denominators, `res` evaluates the coordinates at `r`. -/

section NF

open Risch.NumField CompPoly.Extension

variable (P : ExtensionParams ℚ) [Fact (Irreducible P.poly)]

/-- `P`'s coefficients mod `p` (the implicit leading `1` included). -/
def nfCoeffsMod (p : ℕ) : List (ZMod p) :=
  (List.finRange P.d).map (fun i => ratRes p (P.lower.get i)) ++ [1]

def evalMod (p : ℕ) (cs : List (ZMod p)) (r : ZMod p) : ZMod p :=
  cs.foldr (fun c acc => c + r * acc) 0

def derivMod (p : ℕ) (cs : List (ZMod p)) : List (ZMod p) :=
  (cs.drop 1).zipIdx.map fun (c, k) => ((k + 1 : ℕ) : ZMod p) * c

/-- A simple root of `P` mod `p`, the least one, if any. -/
def simpleRootMod (p : ℕ) : Option ℕ :=
  (List.range p).find? fun r =>
    evalMod p (nfCoeffsMod P p) r == 0 && evalMod p (derivMod p (nfCoeffsMod P p)) r != 0

/-- `simpleRootMod` by checked witnesses (`RootFast.fastAny`; ADR 0058 B4, the lead 2026-12-01). Not
signed text: the compiler uses it in place of `simpleRootMod` through `simpleRootMod_eq_fast`. -/
def simpleRootModFast (p : ℕ) : Option ℕ :=
  Risch.NumField.RootFast.fastAny p (nfCoeffsMod P p) (derivMod p (nfCoeffsMod P p))

/-- The scan and the fast path agree (`RootFast.fastAny_eq`), so compiled code runs the fast one. -/
@[csimp] theorem simpleRootMod_eq_fast : @simpleRootMod = @simpleRootModFast := by
  funext P p
  exact (Risch.NumField.RootFast.fastAny_eq p _ _).symm

/-- `p` is a service prime for `n`: prime, `≡ 1 (mod max n 1)`, prime to `P.lower`'s denominators,
with a simple root of `P` mod `p`. -/
def isDegOnePrime (n p : ℕ) : Bool :=
  decide p.Prime && p % max n 1 == 1 % max n 1 &&
  (List.finRange P.d).all (fun i => (P.lower.get i).den % p != 0) && (simpleRootMod P p).isSome

/-- `v_p(n)` (`0` for `n = 0`), by repeated division. -/
def vpNat (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if 1 < p ∧ n ≠ 0 ∧ n % p = 0 then 1 + vpNat p fuel (n / p) else 0

/-- A rational with `p ∤ den` read in `ZMod M` (`M` a power of `p`). -/
def ratModM (M : ℕ) (q : ℚ) : ZMod M := (q.num : ZMod M) * ((q.den : ZMod M))⁻¹

/-- `P`'s coefficients in `ZMod M` (the implicit leading `1` included). -/
def nfCoeffsModM (M : ℕ) : List (ZMod M) :=
  (List.finRange P.d).map (fun i => ratModM M (P.lower.get i)) ++ [1]

/-- **D-R9 (v2, review H-1).** Hensel's lift of the simple root `r` of `P` mod `p` to `ρ_k` mod
`M = p^(k+1)`: `k + 1` Newton steps `ρ ← ρ − P(ρ)·P′(ρ)⁻¹` in `ZMod M` (`P′(ρ)` is a unit mod `p`,
hence mod `M`). `σ_p(θ)` is the limit `ρ ∈ ℤ_p`, and `ρ ≡ ρ_k (mod p^(k+1))`. -/
def henselRoot (p k r : ℕ) : ZMod (p ^ (k + 1)) :=
  let cs := nfCoeffsModM P (p ^ (k + 1))
  (List.range (k + 1)).foldl (fun ρ _ => ρ - evalMod _ cs ρ * (evalMod _ (derivMod _ cs) ρ)⁻¹) (r : ZMod _)

/-- The `p`-part exponent of `a`'s coordinate denominators: `p^k·a` has `p`-integral coordinates. -/
def nfK (p : ℕ) (a : NF P) : ℕ :=
  (List.finRange P.d).foldl (fun m i => max m (vpNat p (a.coord i).den (a.coord i).den)) 0

/-- `p^k · σ_p(a)` mod `p^(k+1)`, with `k = nfK p a`: the scaled coordinates are `p`-integral. -/
def nfScaled (p r : ℕ) (a : NF P) : ZMod (p ^ (nfK P p a + 1)) :=
  let k := nfK P p a
  let ρ := henselRoot P p k r
  ((List.finRange P.d).map fun i => ratModM (p ^ (k + 1)) ((p : ℚ) ^ k * a.coord i) * ρ ^ (i : ℕ)).sum

/-- **K0-R8 (v2, review H-1 option (a)).** `NF P`'s reading at a service prime `p` with simple root
`r`: `σ_p(a) ∈ ℤ_p` iff `p^k ∣ p^k·σ_p(a)` (read mod `p^(k+1)`, which needs `ρ` mod `p^(k+1)`);
the residue is the quotient's, mod `p`. Exact, so A.1's `isInt_iff` and `res_eq` hold as signed off. -/
def nfAt (p : ℕ) : DegOnePrime (NF P) :=
  let r := (simpleRootMod P p).getD 0
  ⟨p, fun a => (nfScaled P p r a).val % p ^ nfK P p a == 0,
    fun a => (((nfScaled P p r a).val / p ^ nfK P p a : ℕ) : ZMod p)⟩

end NF

end Risch.GC.K
