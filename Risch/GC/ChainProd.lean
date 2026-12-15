import Risch.GC.DiagPoly

/-!
# (c4′) chain witnesses: an untrusted producer (ADR 0065 C1, D-C1-1)

`MaxCert.withChain c n` fills a certificate's chain fields `k`, `ch`, `chW` for `checkMaxAt`'s (c4′)
(`checkChain`, `Risch/GC/Defs.lean`). Level 1 is the trace-radical generators `G`; level `j + 1` is a `K[x]`-module
basis of the span of the products `G_a · L_j[b]` reduced by `p` (`remP`), together with the rows `p·eᵢ`, i.e. of
`Iʲ⁺¹ + pΛ` (ADR 0065 amendment C, F1), computed with D1's diagonalization (`Risch.Diag.diag`). A product's witness
is the coordinates of its reduction plus `(vᵢ / p)` times those of `p·eᵢ` (`witP`). It is still a chain for (c4′):
`G·(Iʲ + pΛ) ⊆ Iʲ⁺¹ + pΛ`, and `Iᵏ + pΛ = pΛ` once `Iᵏ ⊆ pΛ`. Unreduced, the products' span made coefficients of tens
of thousands of bits on a quartic (known-debt 44). The chain stops at the first level all of whose generators are
divisible by `c.p`. Nothing here is trusted: `checkMaxAt` decides.

Basis of the column span of `M` (`n × m`, columns `P_q`): with `U·Mᵀ·V = D` (`Vi·V = 1`), `M = Viᵀ·Dᵀ·U⁻ᵀ`, so
the columns `dᵢ·(row i of Vi)` span the same module, and `v`'s coordinates are `(Vᵀ v)ᵢ / dᵢ`.
-/

namespace Risch.GC
open CompPoly

variable {K : Type} [Field K] [DecidableEq K]

/-- The trace-radical generators `G_j` exactly as `checkMaxAt` computes them. -/
def chainGens (c : MaxCert K) (n : ℕ) : List (List (Poly K)) :=
  (List.range n).map fun j => (List.range n).map fun r => mget c.V r j * lget c.h j

/-- A `K[x]`-basis of the span of the coordinate vectors `P`, and a coordinate map into it. -/
def spanBasis (n : ℕ) (P : List (List (Poly K))) :
    List (List (Poly K)) × (List (Poly K) → List (Poly K)) :=
  let m := P.length
  let s := Risch.Diag.diag eucPoly (Matrix.of fun (q : Fin m) (i : Fin n) => lget (P.getD q []) i)
  let d : Fin n → Poly K := fun i => if h : i.1 < m then s.A ⟨i.1, h⟩ i else 0
  let idx := (List.finRange n).filter fun i => d i != 0
  (idx.map fun i => (List.finRange n).map fun r => s.Vi i r * d i,
   fun v => idx.map fun i => ((List.finRange n).map fun r => s.V r i * lget v r).sum / d i)

/-- `x` reduced by `p`: `x − (x / p)·p` (ADR 0065 amendment C, F1). Written with `/`, not `%`: CompPoly's `%`
scales the remainder by `lc(p)⁻¹`, so `remP x + (x / p)·p = x` holds for every `p`. -/
def remP (p x : Poly K) : Poly K := x - (x / p) * p

/-- The rows `p·eᵢ`, `i < n`. -/
def pRows (p : Poly K) (n : ℕ) : List (List (Poly K)) :=
  (List.range n).map fun i => (List.range n).map fun j => if i = j then p else 0

/-- The vectors a chain level spans: the products reduced by `p`, then `p·eᵢ` (level `Iʲ⁺¹ + pΛ`). -/
def modpList (p : Poly K) (n : ℕ) (P : List (List (Poly K))) : List (List (Poly K)) :=
  P.map (·.map (remP p)) ++ pRows p n

/-- The witness of `v` over a level built from `modpList`: `f (v reduced) + Σᵢ (vᵢ / p)·cPᵢ`, where `f` gives
coordinates over the level and `cPᵢ = f (p·eᵢ)`. -/
def witP (p : Poly K) (n : ℕ) (f : List (Poly K) → List (Poly K)) (cP : List (List (Poly K))) (m : ℕ)
    (v : List (Poly K)) : List (Poly K) :=
  (List.range m).map fun u =>
    lget (f (v.map (remP p))) u + ((List.range n).map fun i => (lget v i / p) * lget (cP.getD i []) u).sum

/-- Build the chain from level `L` on (`fuel` levels at most). Returns `(k, ch, chW)`. Level `j + 1` is a basis of
the products `G_a·L_j[b]` reduced by `p`, together with `pΛ` (amendment C, F1: the reduction keeps the entries'
degrees below `deg p`; the exact span's coefficients grew to tens of thousands of bits on a quartic). -/
def mkChain (c : MaxCert K) (n : ℕ) (G : List (List (Poly K))) :
    ℕ → List (List (Poly K)) → List (List (List (Poly K))) → List (List (List (List (Poly K)))) →
      Option (ℕ × List (List (List (Poly K))) × List (List (List (List (Poly K)))))
  | fuel, L, acc, accW =>
    if L.all (fun v => v.all fun x => x % c.p == 0) then some (acc.length + 1, acc.reverse, accW.reverse)
    else match fuel with
      | 0 => none
      | f + 1 =>
        let prods := (List.range n).flatMap fun a => (List.range L.length).map fun b =>
          cmul c n (G.getD a []) (L.getD b [])
        let bc := spanBasis n (modpList c.p n prods)
        let cP := (pRows c.p n).map bc.2
        let W := (List.range n).map fun a => (List.range L.length).map fun b =>
          witP c.p n bc.2 cP bc.1.length (cmul c n (G.getD a []) (L.getD b []))
        mkChain c n G f bc.1 (bc.1 :: acc) (W :: accW)

/-- The certificate with its (c4′) chain filled in (unchanged if no chain is found within `n² + 2` levels: by T5, `prod_mem_of_traceRadP`, a product of more than `n(n − 1)` generators is in `pO`). -/
def MaxCert.withChain (c : MaxCert K) (n : ℕ) : MaxCert K :=
  match mkChain c n (chainGens c n) (n * n + 2) (chainGens c n) [] [] with
  | some (k, ch, chW) => { c with k := k, ch := ch, chW := chW }
  | none => c

end Risch.GC
