import Risch.AlgC.M3.PrinOfInf3
import Risch.AlgC.M3.FibreInf3
import Risch.AlgC.M1.GCert
import Risch.AlgC.M1.LP

/-!
# ADR 0060 stage S5b2: M3-D13 v2 `gcertOf3` (option G1, §11ag; signed off 2026-12-05, §11aj)

The `L(D∞)` certificate by Hess's reduction at infinity on K1's fibre at infinity at precision `max (P₁(r), P(D∞))`.
`d_j` is read by truncated band tests (`memCol`, review M-1), upward from the previous read with the other columns at
their current reads (§11al); while `Ψ∞` is singular, a kernel vector `c` and the pivot
`k` of least `d` give the unimodular update `colₖ ← Σ cₜ x^{dₜ−dₖ} colₜ` (`N ← N·E`, `S ← E⁻¹·S`). The fuel is
`n·(B′ + n·E) + 1`, `B′ = ⌊g·max m/n⌋`. The loop reads only the checked fibre's expansions; the cyclic structure enters
the start basis (`powB`) and the bounds (`B′`, `d_j⁰ ≥ −n·E`, the precisions).
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5

/-- `xⁱ vⱼ` meets `D∞` at every place: `memInf`'s band test (the truncated read, §11ag M-1). Column `j` is read at
exponent `i` with the other columns at their current reads `d` (`d.set j i`, §11al, signed off 2026-12-06), so the
common shift is `≤ max (Kⱼ + i, maxⱼ′ (Kⱼ′ + dⱼ′))`. -/
def memCol (C : Curve) (W : FibreW) (ms : List ℤ) (N : Mat) (d : List ℤ) (j : ℕ) (i : ℤ) : Bool :=
  let SA := infCoords C (powB C.n) N 1 (d.set j i)
  (W.places.zip ms).all fun wm => memInf C SA.1 wm.1 wm.2 (SA.2.getD j [])

/-- The truncated read, searching upward from column `j`'s previous read `dⱼ` (`dⱼ` only increases; §11al): the
largest `i ∈ [dⱼ, hi]` with `memCol` at every exponent in `(dⱼ, i]` (`max dⱼ hi` if none fails). -/
def readD (C : Curve) (W : FibreW) (ms : List ℤ) (N : Mat) (d : List ℤ) (j : ℕ) (hi : ℤ) : ℤ :=
  let dj := d.getD j 0
  match (List.range (hi - dj).toNat).find? fun k => !memCol C W ms N d j (dj + k + 1) with
  | some k => dj + k
  | none => max dj hi

/-- A nonzero `c` with `Σⱼ cⱼ ψⱼ = 0`, if any (`Ψ` has one row per column `j`). -/
def kerVec (n : ℕ) (Ψ : List (List ℚ)) : Option (Fin n → ℚ) :=
  let M : Matrix (Fin n) (Fin n) ℚ := fun k j => (Ψ.getD j []).getD k 0
  (Risch.Linear.kernelF n n M).find? fun v => decide (v ≠ 0)

/-- `N ← N·E`: column `k` becomes `Σₜ cₜ x^{dₜ−dₖ} colₜ`. -/
def colUpd (n : ℕ) (N : Mat) (c : Fin n → ℚ) (d : List ℤ) (k : ℕ) : Mat :=
  (List.range n).map fun i => (List.range n).map fun j =>
    if j = k then ((List.range n).map fun t =>
      pC (if h : t < n then c ⟨t, h⟩ else 0) * pX ^ (d.getD t 0 - d.getD k 0).toNat * mget N i t).sum
    else mget N i j

/-- `S ← E⁻¹·S`. -/
def rowUpd (n : ℕ) (S : Mat) (c : Fin n → ℚ) (d : List ℤ) (k : ℕ) : Mat :=
  let cc : ℕ → ℚ := fun t => if h : t < n then c ⟨t, h⟩ else 0
  (List.range n).map fun j => (List.range n).map fun l =>
    if j = k then pC (1 / cc k) * mget S k l
    else mget S j l - pC (cc j / cc k) * pX ^ (d.getD j 0 - d.getD k 0).toNat * mget S k l

/-- The pivot: an index of least `d` on `c`'s support. -/
def pivot (n : ℕ) (c : Fin n → ℚ) (d : List ℤ) : ℕ :=
  let sup := (List.range n).filter fun t => if h : t < n then c ⟨t, h⟩ ≠ 0 else false
  sup.foldl (fun a t => if d.getD t 0 < d.getD a 0 then t else a) (sup.headD 0)

/-- **The reduction loop at infinity (G1).** `d₀` is the previous iteration's reads (lower bounds for the current ones). -/
def g1Loop (C : Curve) (W : FibreW) (ms : List ℤ) (hi : ℤ) : ℕ → Mat → Mat → List ℤ → LCert
  | fuel, N, S, d₀ =>
    let n := C.n
    let d := (List.range n).map fun j => readD C W ms N d₀ j hi
    let SA := infCoords C (powB n) N 1 d
    let Ψ := psiInf C SA.1 SA.2 W ms
    let L := leftInvOf Ψ
    match fuel with
    | 0 => ⟨N, d, S, [], [], [], [], L⟩
    | fuel + 1 =>
      if leftInv L Ψ then ⟨N, d, S, [], [], [], [], L⟩ else
      match kerVec n Ψ with
      | none => ⟨N, d, S, [], [], [], [], L⟩
      | some c =>
        let k := pivot n c d
        g1Loop C W ms hi fuel (colUpd n N c d k) (rowUpd n S c d k) d

/-- `B′ = ⌊g·M/n⌋`, `M = max_w m_w` (§11ag, Risk 2). -/
def bnd (C : Curve) (ms : List ℤ) : ℤ :=
  let d := ((superF C).getD 0).natDegree
  (Nat.gcd C.n d : ℤ) * max 0 (maxInf ms) / C.n

/-- **The `L(D∞)` certificate by G1.** -/
def lcG1 (C : Curve) (W : FibreW) (mD : Mults) : LCert :=
  let n := C.n
  let E := C.infExp
  let B' := bnd C mD.inf
  g1Loop C W mD.inf B' (n * (B'.toNat + n * E) + 1) (mid n) (mid n) (List.replicate n (-(n * E : ℕ)))

/-- `P(D∞)`: the band precision (§11ag). -/
def precD (C : Curve) (mD : Mults) : ℕ :=
  let d := ((superF C).getD 0).natDegree
  let e := C.n / Nat.gcd C.n d
  let M := (max 0 (maxInf mD.inf)).toNat
  (e * infReadK' C.n d C.infExp 0 (-((M + e : ℕ) : ℤ))).toNat + M + e + 1

/-- `P₁(r)`: `dInf`'s exact readings of `r` (`ord_w r ≤ n²K + n·deg d`, read at index `≤ ord + n·K`). -/
def precR (C : Curve) (r : BElt) : ℕ :=
  let K := (List.range C.n).foldl (fun a i => max a ((lget r.c i).natDegree + C.infExp * i)) 0
  C.n * C.n * K + C.n * r.d.natDegree + C.n * K + 1

def gcert0At (inp : AlgInput) (P : ℕ) : GCert := { gcert0 inp with s := ⟨[], fibreInfAt3 inp.C P⟩ }

/-- The certificate with `L(D∞)` (M3-D13 v2's core). -/
def gcertL3 (inp : AlgInput) : GCert :=
  let P₁ := precR inp.C (hermOf inp.C (gOf inp)).r
  match dInf inp.C (gcert0At inp P₁) with
  | some mD =>
    let P := max P₁ (precD inp.C mD)
    { gcert0At inp P with lc := lcG1 inp.C (fibreInfAt3 inp.C P) mD }
  | none => gcert0At inp P₁

/-- **M3-D13 v2 (§11aj, signed off 2026-12-05). K1's run certificate for the residue-free branch:** milestone 1's
bases and Hermite data on the support `⟨[], fibreInfAt3 C P⟩` (`P = max (P₁(r), P(D∞))`), and `L(D∞)` by Hess's
reduction at infinity (`lcG1`, §11ag). -/
def gcertOf3 (inp : AlgInput) : GCert := { gcertL3 inp with lin := linOf inp.C.n (gcertL3 inp) }

end Risch.AlgC.M3
