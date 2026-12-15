import Risch.GC.C5b.Defs
import Risch.GC.C5b.TabAlg
import Risch.GC.C5b.TabTr
import Risch.K0.G5Compat

/-!
# ADR 0065 C5b: tests of the definitions D1–D6 (§18.6)

The signed-off draft's tests and degenerate-setting checks, unchanged except for the namespace.

* C1's certificate from `absIrrDecide` on four curves; `A`'s characters solved from the fibre algebra (§18.6).
* D1 `discB` and D6 `holoIdxC` values; D2 `checkPtA` on both branches over the node of
  `(y² − x²)(y² + 1) + x⁵`, with forgeries (zero vector, truncated list, wrong `x`).
* D4 `checkTube`: `A`'s tube mod 3 and 5 is the only passing vector (exhaustive); zero, unit and two-block idempotents
  refused. D5 `checkSep`: `θ = w₁`; the non-integral `w₁ + (1/3)w₂` (a valid residue) refused; `θ = w₂ + 1` has no `η̄`.
* `A` at `x_A = 2` on `y² = x²(x³ + 1)`; HC6 independent of A's check (`x = −1`).
* Degenerate: genus 0 (HC9 unsatisfiable for `d ≥ 1`), `d = 0`, a non-`p`-integral left inverse.
-/


namespace C5bTests
open CompPoly Risch Risch.GC Risch.GC.C5b
open Risch.GC.K (DegOnePrime leftInvPK)

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))
def cs (p : Poly ℚ) : List ℚ := (List.range (p.natDegree + 1)).map p.coeff

/-- `y² = x³ + 1` (genus 1, smooth over `x = 0`). -/
def Cell : Curve := ⟨2, [oz [-1, 0, 0, -1], 0]⟩
/-- `y² = x²(x³ + 1)`: a node at the origin; C1's basis is `{1, y/x}`. -/
def Cn5 : Curve := ⟨2, [oz [0, 0, -1, 0, 0, -1], 0]⟩
/-- `y³ + y = x⁴` (smooth plane quartic, genus 3). -/
def C3a : Curve := ⟨3, [oz [0, 0, 0, 0, -1], oz [1], 0]⟩
/-- `(y² − x²)(y² + 1) + x⁵`: a node at the origin (branches `y = ±x`) and the degree-2 point `y² = −1` over `x = 0`.
C1's basis: `{1, (y + y³)/x, y², −y}`; A = `(1, 1, 0, 0)`, the branch `y = x`. -/
def Cq : Curve := ⟨4, [oz [0, 0, -1, 0, 0, 1], 0, oz [1, 0, -1], 0]⟩

def R3 : Risch.GC.K.DegOnePrime ℚ := Risch.K0.G5C.Rp 3
def R5 : Risch.GC.K.DegOnePrime ℚ := Risch.K0.G5C.Rp 5

/-- Every vector of `𝔽_p^n` (for the "no witness exists" controls). -/
def allVecs (p n : ℕ) : List (List (ZMod p)) :=
  (List.range n).foldr (fun _ acc => (List.range p).flatMap fun c => acc.map ((c : ZMod p) :: ·)) [[]]

/-- One run of the producer per curve; every check reads the same certificate. -/
def onCert (C : Curve) (f : MaxCert ℚ → List ℤ → List Bool) : List Bool :=
  match Risch.GC.R2.absIrrDecide C with
  | .accept _ mc _ _ δ => f mc δ
  | _ => []

/-! ## D1 `discB` and D6 `holoIdxC` (value guards) -/

#guard onCert Cell (fun mc δ => [cs (discB 2 mc) == [4, 0, 0, 4], (holoIdxC 2 δ).length == 1]) == [true, true]
#guard onCert Cn5 (fun mc δ => [cs (discB 2 mc) == [4, 0, 0, 4], (holoIdxC 2 δ).length == 1]) == [true, true]
#guard onCert C3a (fun mc δ => [cs (discB 3 mc) == [-4, 0, 0, 0, 0, 0, 0, 0, -27],
  holoIdxC 3 δ == [(1, 0), (2, 0), (2, 1)]]) == [true, true]

/-! ## The quartic `Cq`: D1, D2, D4, D5 on one certificate -/

def a : List ℚ := [1, 1, 0, 0]
def εA3 : List (ZMod 3) := [2, 2, 2, 0]
def εB3 : List (ZMod 3) := [2, 1, 2, 0]   -- the other branch's tube
def εC3 : List (ZMod 3) := [0, 0, 2, 0]   -- the degree-2 point's block
def θ1 : List (Poly ℚ) := [0, CPolynomial.X ^ 0, 0, 0]
def θbad : List (Poly ℚ) := [1, 0, CPolynomial.X ^ 0, 0]   -- w₂ + 1: equal on both branches

#guard onCert Cq (fun mc δ => [
  -- D1 (HC6): D(0) = −16
  (discB 4 mc).eval 0 == -16,
  holoIdxC 4 δ == [(1, 0), (1, 1), (2, 0), (2, 1), (3, 0)],
  -- D2 (HC5): both rational branches over the node
  checkPtA 4 mc 0 a, checkPtA 4 mc 0 [1, -1, 0, 0],
  -- D2 controls: a perturbed character, a₀ ≠ 1, the zero vector (satisfies every product equation), a truncated
  -- list (`getD`'s default 0 supplies the right a₃), A's character at another x
  checkPtA 4 mc 0 [1, 1, 0, 1], checkPtA 4 mc 0 [2, 2, 0, 0], checkPtA 4 mc 0 [0, 0, 0, 0],
  checkPtA 4 mc 0 [1, 1, 0], checkPtA 4 mc 1 a,
  -- D4 (HC10): A's tube mod 3
  checkTube R3 4 mc 0 a εA3,
  -- D4 controls: ε = 0 (idempotent, satisfies wᵢε = aᵢε), ε = 1, the other branch's tube, two tubes, a degree-2
  -- block, a non-idempotent multiple, a truncated ε
  checkTube R3 4 mc 0 a [0, 0, 0, 0], checkTube R3 4 mc 0 a [1, 0, 0, 0], checkTube R3 4 mc 0 a εB3,
  checkTube R3 4 mc 0 a (List.zipWith (· + ·) εA3 εB3), checkTube R3 4 mc 0 a εC3,
  checkTube R3 4 mc 0 a (εA3.map (2 * ·)), checkTube R3 4 mc 0 a [2, 2, 2],
  -- D4: no ε̄ other than A's tube passes (all 81 vectors)
  (allVecs 3 4).filter (checkTube R3 4 mc 0 a) == [εA3],
  -- D5 (Lemma C8's separator): θ = w₁ with η = (0, 2, 1, 0)
  checkSep R3 4 mc 0 a εA3 θ1 [0, 2, 1, 0],
  -- D5 controls: a wrong η; θ = 1 (θ − θ(A) = 0); θ not 3-integral; a short θ list; and θ = w₂ + 1 has no η at all
  checkSep R3 4 mc 0 a εA3 θ1 [0, 0, 1, 0], checkSep R3 4 mc 0 a εA3 [CPolynomial.X ^ 0, 0, 0, 0] [0, 2, 1, 0],
  checkSep R3 4 mc 0 a εA3 [0, CPolynomial.X ^ 0, CPolynomial.C (1/3 : ℚ), 0] [0, 2, 1, 0], checkSep R3 4 mc 0 a εA3 [0, CPolynomial.X ^ 0] [0, 2, 1, 0],
  (allVecs 3 4).any (checkSep R3 4 mc 0 a εA3 θbad)]) ==
  [true, true, true, true, false, false, false, false, false, true, false, false, false, false, false, false, false,
   true, true, false, false, false, false, false]

/-! ## `Cq` mod 5: the degree-2 point splits; ε̄ with two nonzero blocks is rejected -/

#guard onCert Cq (fun mc _ => [
  checkTube R5 4 mc 0 a [3, 3, 3, 0],
  checkTube R5 4 mc 0 a [3, 3, 3 + 2, 1],   -- A's tube plus one split point of the degree-2 pair
  (allVecs 5 4).filter (checkTube R5 4 mc 0 a) == [[3, 3, 3, 0]]]) == [true, false, true]

/-! ## HC6 is not implied by A's check: on `Cn5` at the ramified `x = −1`, `(1, 0)` passes `checkPtA` and `D(−1) = 0` -/

#guard onCert Cn5 (fun mc _ => [checkPtA 2 mc (-1) [1, 0], (discB 2 mc).eval (-1) == 0, checkPtA 2 mc 0 [1, 1]]) ==
  [true, true, true]

/-! ## A away from `x = 0`: `Cn5` at `x_A = 2` (`w² = 9`, A = `(1, 3)`), mod 5: ε̄ = `(3, 1)`; θ = `x + w₁`,
`θ(A) = 5`, η̄ = `(4, 0)` -/

#guard onCert Cn5 (fun mc _ => [
  checkPtA 2 mc 2 [1, 3], checkPtA 2 mc 2 [1, 1],
  (allVecs 5 2).filter (checkTube R5 2 mc 2 [1, 3]) == [[3, 1]],
  checkSep R5 2 mc 2 [1, 3] [3, 1] [CPolynomial.X, CPolynomial.X ^ 0] [4, 0],
  checkSep R5 2 mc 2 [1, 3] [3, 1] [CPolynomial.X, CPolynomial.X ^ 0] [1, 0]]) ==
  [true, false, true, true, false]

/-! ## D6 on witness data outside the call-site shape (`δ₀ ≠ 0`; `δᵢ ≤ 1`) -/

#guard holoIdxC 2 [3, 2] == [(1, 0)]
#guard holoIdxC 3 [0, 1, 0] == []

end C5bTests

/-! ## Degenerate settings (§18.6 item 2) -/

namespace C5bDegenerate
open CompPoly Risch Risch.GC Risch.GC.C5b
open Risch.GC.K (DegOnePrime leftInvPK)

def R3 : DegOnePrime ℚ := Risch.K0.G5C.Rp 3

-- Genus 0 (every `δᵢ ≤ 1`): no `ω_{i,a}`, so `taylorC = []`, and HC9 fails for every `L` and every `d ≥ 1`
-- (the `(0, 0)` entry of `L·M − I` is `−1`). T1 is vacuous there, as it must be: on a genus-0 curve every degree-0
-- divisor is principal.
#guard holoIdxC 3 [0, 1, 1] == []
#guard [([] : List (List ℚ)), [[]], [[1]], [[1, 0]], [[1], [0]]].all fun L =>
  (List.range 3).all fun d => !leftInvPK R3 L [] (d + 1)
-- `d = 0` would make HC9 trivially true (`L = []`); T1 excludes it by `hd : 1 ≤ d`.
#guard leftInvPK R3 [] [] 0
-- A non-`p`-integral left inverse is refused even when `L·M = I` exactly (genus 1, `d = 1`).
#guard !leftInvPK R3 [[1/3]] [[3]] 1 && leftInvPK R3 [[1]] [[1]] 1

end C5bDegenerate

/-! ## C5b-2: the table algebra (`TabAlg`) on a toy table, with a negative control -/

namespace C5bTabTests
open Risch.GC.C5b

/-- `ℤ[i]`: `w₁² = −w₀`. -/
def gT : Fin 2 → Fin 2 → Fin 2 → ℤ := fun i j k =>
  if i = 0 then (if j = k then 1 else 0) else if j = 0 then (if k = 1 then 1 else 0) else (if k = 0 then -1 else 0)

theorem gT_isTab : IsTab gT 0 := ⟨by decide, by decide, by decide⟩
def gTab : Table ℤ 2 := ⟨gT, 0, gT_isTab⟩

-- (1 + i)(1 − i) = 2, i·i = −1, 1·u = u
#guard TabAlg.coord ((TabAlg.ofCoord ![1, 1] : TabAlg gTab) * TabAlg.ofCoord ![1, -1]) = ![2, 0]
#guard TabAlg.coord ((TabAlg.ofCoord ![0, 1] : TabAlg gTab) * TabAlg.ofCoord ![0, 1]) = ![-1, 0]
#guard TabAlg.coord ((1 : TabAlg gTab) * TabAlg.ofCoord ![3, 5]) = ![3, 5]
-- base change along `ℤ → ZMod 2`: (1 + i)² = 2i ≡ 0
#guard TabAlg.coord (TabAlg.map (Int.castRingHom (ZMod 2)) ((TabAlg.ofCoord ![1, 1] : TabAlg gTab) ^ 2)) = ![0, 0]

/-- Negative control: a table that is not commutative (`w₁w₀ = 2w₁`, `w₀w₁ = w₁`) fails `IsTab.comm`. -/
def badT : Fin 2 → Fin 2 → Fin 2 → ℤ := fun i j k => if i = 1 ∧ j = 0 ∧ k = 1 then 2 else gT i j k
example : ¬ ∀ i j k : Fin 2, badT i j k = badT j i k := by decide

/-! ## C5b-3: the trace of a table algebra (`TabTr`), Lemma C9's identities on toy tables -/

-- `ℤ[i]`: `Tr(1) = 2`, `Tr(i) = 0`, trace form `diag(2, −2)` (det `−4`)
#guard TabAlg.tr (1 : TabAlg gTab) = 2
#guard TabAlg.tr (TabAlg.ofCoord ![0, 1] : TabAlg gTab) = 0
#guard TabAlg.trMat gTab = !![2, 0; 0, -2]
-- Lemma C3 with the denominator cleared, by hand: `v₁ = adj(T)₁ⱼ·wⱼ = 2·w₁`, `Tr(v₁·(3 + 5i)) = det·5 = −20`
#guard TabAlg.tr ((TabAlg.ofCoord ![0, 2] : TabAlg gTab) * TabAlg.ofCoord ![3, 5]) = -20

/-- `ℤ × ℤ` in the basis `w₀ = 1`, `w₁ = e` (`e² = e`). -/
def sT : Fin 2 → Fin 2 → Fin 2 → ℤ := fun i j k =>
  if i = 0 then (if j = k then 1 else 0) else if j = 0 then (if k = 1 then 1 else 0) else (if k = 1 then 1 else 0)

theorem sT_isTab : IsTab sT 0 := ⟨by decide, by decide, by decide⟩
def sTab : Table ℤ 2 := ⟨sT, 0, sT_isTab⟩

-- `ε = e` is a rank-one idempotent with `κ(u) = u₀ + u₁`: `u·e = κ(u)·e` and `Tr(u·e) = κ(u)·κ(e) = u₀ + u₁`
#guard (List.range 5).all fun a => (List.range 5).all fun b =>
  let u : TabAlg sTab := TabAlg.ofCoord ![(a : ℤ) - 2, (b : ℤ) - 2]
  TabAlg.coord (u * TabAlg.ofCoord ![0, 1]) = ![0, (a : ℤ) - 2 + ((b : ℤ) - 2)] &&
    TabAlg.tr (u * TabAlg.ofCoord ![0, 1]) = (a : ℤ) - 2 + ((b : ℤ) - 2)
-- negative control: `ε = 1` is idempotent but not rank one (`Tr(1·1) = 2`, while a rank-one `κ` would give `1`)
#guard TabAlg.tr ((1 : TabAlg sTab) * 1) = 2

end C5bTabTests
