import Risch.AlgC.M1.OrdBound
import Risch.AlgC.M1.PrimeB
import Risch.JacK.Defs
import Risch.Linear.SolveF

/-!
# ADR 0054 M1-D10: the order search `ordRed`, its computation

The least `N ∈ [1, fuel]` for which the fixed-denominator system for `N·D̄` over `𝔽_p` has a nonzero
solution (PLAN: the linear system over `ZMod p`).

* The denominator `q = Π_fw π̄^{a_fw}`, `a_fw = max_w ⌈max(0, −N·m_w)/e_w⌉`.
* The ordUnknowns: the coefficients of `b_k ∈ 𝔽_p[x]` with `n·deg b_k + k·d ≤ n·deg q − N·m_∞`.
* An unramified place (`e = 1`): the first `c = a_fw + N·m_w` coefficients of
  `Σ_k b_k(ᾱ + t)·Y(t)ᵏ` vanish in `𝔽_p[θ]/(μ̄)`, `Y` the branch with `Y(0) = Ȳ₀`
  (Newton's recursion with `(n·Ȳ₀^{n−1})⁻¹` from `normXgcd`).
* A ramified place (`e = n`): `π̄^{⌈(n·a_fw + N·m_w − k)/n⌉} ∣ b_k`.

All arithmetic is in `Poly (ZMod p)` (CompPoly), reduced mod `μ̄` coefficientwise.
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.G5

section OrdRedComp

variable (p : ℕ) [Fact p.Prime]

/-- Polynomials over `𝔽_p`. -/
abbrev PF := CompPoly.CPolynomial (ZMod p)

/-- `q mod p` for a `p`-integral rational (`0`'s denominator is `1`). -/
def oRedQ (q : ℚ) : ZMod p := (q.num : ZMod p) * ((q.den : ℕ) : ZMod p)⁻¹

/-- Coefficientwise reduction mod `p`. -/
def oRedP (a : PQ) : PF p :=
  Risch.JacK.ofList ((List.range (a.natDegree + 1)).map fun i => oRedQ p (a.coeff i))

/-! ### Truncated power series over `𝔽_p[θ]/(μ̄)` (lists of residues, lowest first) -/

/-- The product, truncated to `c` terms, coefficients reduced mod `μ̄`. -/
def oMul (c : ℕ) (μ : PF p) (a b : List (PF p)) : List (PF p) :=
  (List.range c).map fun i =>
    (((List.range (i + 1)).map fun j => a.getD j 0 * b.getD (i - j) 0).sum).modByMonic μ

/-- `oMul` reading its inputs through arrays (`List.getD` is linear; `Array.getD` constant), summing over `b`'s
indices only (`bₗ = 0` for `l ≥ b.length`) and skipping zero products (ADR 0062 §2.29.23 (b): `x(t) = α + t` has two
terms, and truncated powers are mostly zero): the same values. -/
def oMulF (c : ℕ) (μ : PF p) (a b : List (PF p)) : List (PF p) :=
  let A := a.toArray
  let B := b.toArray
  (List.range c).map fun i =>
    (((List.range (min (i + 1) B.size)).map fun l =>
      let x := A.getD (i - l) 0
      let y := B.getD l 0
      if x = 0 ∨ y = 0 then 0 else x * y).sum).modByMonic μ

lemma array_getD_toArray {α : Type*} (l : List α) (j : ℕ) (d : α) : l.toArray.getD j d = l.getD j d := by
  simp only [Array.getD, List.getD_eq_getElem?_getD, List.size_toArray]
  split_ifs with h
  · rw [List.getElem?_eq_getElem h, Option.getD_some]; rfl
  · rw [List.getElem?_eq_none (by omega), Option.getD_none]

lemma listSum_range_reflect {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map fun j => f (n - 1 - j)).sum = ((List.range n).map f).sum := by
  have : ((List.range n).map fun j => f (n - 1 - j)) = ((List.range n).map f).reverse := by
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_map, List.length_range]
  rw [this, List.sum_reverse]

lemma listSum_range_trunc {M : Type*} [AddCommMonoid M] (n m : ℕ) (f : ℕ → M) (h : ∀ l, m ≤ l → l < n → f l = 0) :
    ((List.range (min n m)).map f).sum = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.lt_or_ge n m with hn | hn
    · rw [Nat.min_eq_left (by omega)]
    · rw [Nat.min_eq_right (by omega), List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, h n hn (by omega), add_zero, ← ih fun l h1 h2 => h l h1 (by omega),
        Nat.min_eq_right hn]

/-- **`oMul = oMulF`** (ADR 0062 §2.29.17, §2.29.23 (b): the order search's speed; compiled code only). -/
@[csimp] theorem oMul_eq_oMulF : @oMul = @oMulF := by
  funext p _ c μ a b
  simp only [oMul, oMulF, array_getD_toArray]
  refine List.map_congr_left fun i _ => ?_
  congr 1
  have h1 : ((List.range (i + 1)).map fun j => a.getD j 0 * b.getD (i - j) 0).sum =
      ((List.range (i + 1)).map fun l => a.getD (i - l) 0 * b.getD l 0).sum := by
    rw [← listSum_range_reflect (i + 1) (fun l => a.getD (i - l) 0 * b.getD l 0)]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    congr 2
    omega
  rw [h1, ← listSum_range_trunc (i + 1) b.length]
  · congr 1
    refine List.map_congr_left fun l _ => ?_
    split_ifs with h
    · rcases h with h | h <;> rw [h] <;> simp
    · rfl
  · intro l hl _
    rw [List.getD_eq_default _ _ hl, mul_zero]

/-- `aᵏ` truncated to `c` terms. -/
def oPow (c : ℕ) (μ : PF p) (a : List (PF p)) : ℕ → List (PF p)
  | 0 => (List.range c).map fun i => if i = 0 then (1 : PF p).modByMonic μ else 0
  | k + 1 => oMul p c μ (oPow c μ a k) a

/-- `F(α + t) = Σ_j F_j·(α + t)ʲ` truncated to `c` terms. -/
def oTaylor (c : ℕ) (μ : PF p) (F : PF p) (α : PF p) : List (PF p) :=
  (List.range c).map fun i =>
    (((List.range (F.natDegree + 1)).map fun j =>
      CPolynomial.C (F.coeff j) * (oPow p c μ [α, 1] j).getD i 0).sum).modByMonic μ

/-- `(n·y₀^{n−1})⁻¹` in `𝔽_p[θ]/(μ̄)` (`normXgcd`'s first cofactor). -/
def oInv (n : ℕ) (μ y₀ : PF p) : PF p :=
  (CPolynomial.normXgcd (CPolynomial.C (n : ZMod p) * y₀ ^ (n - 1)) μ 0).2.1.modByMonic μ

/-- One step of Newton's recursion: append `yᵢ = (n·y₀^{n−1})⁻¹·(Gᵢ − [tⁱ](Σ_{j<i} yⱼ tʲ)ⁿ)`. -/
def oStep (n : ℕ) (μ y₀ : PF p) (G : List (PF p)) (Y : List (PF p)) (i : ℕ) : List (PF p) :=
  if i = 0 then [y₀.modByMonic μ] else
    Y ++ [(oInv p n μ y₀ * (G.getD i 0 - (oPow p (i + 1) μ Y n).getD i 0)).modByMonic μ]

/-- The branch `Y` with `Yⁿ = F(α + t)` and `Y(0) = y₀`, to `c` terms. -/
def oBranch (n c : ℕ) (μ : PF p) (F α y₀ : PF p) : List (PF p) :=
  (List.range c).foldl (oStep p n μ y₀ (oTaylor p c μ F α)) []

/-! ### The linear system for `N` -/

/-- `⌈a/b⌉` for `b > 0`, and `0` for `a ≤ 0`. -/
def ceilPos (a : ℤ) (b : ℕ) : ℕ := if a ≤ 0 then 0 else ((a + b - 1) / b).toNat

/-- The denominator exponent of each fibre for `N·D`. -/
def denExp (s : WSupp) (m : Mults) (N : ℕ) : List ℕ :=
  (List.range s.fins.length).map fun i =>
    let fw := s.fins.getD i default
    ((List.range fw.places.length).map fun j =>
      ceilPos (-(N : ℤ) * ((m.fin.getD i []).getD j 0)) (fw.places.getD j default).e).foldl max 0

/-- The ordUnknowns `(k, l)`: the coefficient of `xˡ` in `b_k`, under the degree bound at `∞`. -/
def ordUnknowns (n d : ℕ) (s : WSupp) (m : Mults) (N : ℕ) : List (ℕ × ℕ) :=
  let dq : ℤ := ((List.range s.fins.length).map fun i =>
    ((denExp s m N).getD i 0 * ((s.fins.getD i default).π.natDegree) : ℕ)).sum
  let top : ℤ := n * dq - N * (m.inf.getD 0 0)
  (List.range n).flatMap fun (k : ℕ) =>
    if top - (k : ℤ) * d < 0 then [] else
      (List.range ((top - (k : ℤ) * d) / n).toNat.succ).map fun (l : ℕ) => ((k, l) : ℕ × ℕ)

/-- The rows of an unramified place: coordinates in `𝔽_p[θ]/(μ̄)` of the first `c` coefficients. -/
def rowsUnram (n : ℕ) (F : PF p) (w : PlaceW) (c : ℕ) (U : List (ℕ × ℕ)) : List (List (ZMod p)) :=
  let μ := oRedP p w.μ
  let α := (oRedP p w.α).modByMonic μ
  let Y := oBranch p n c μ F α (oRedP p (lget w.ys 0))
  let cols := U.map fun kl => oMul p c μ (oPow p c μ [α, 1] kl.2) (oPow p c μ Y kl.1)
  (List.range c).flatMap fun i => (List.range μ.natDegree).map fun r =>
    cols.map fun S => (S.getD i 0).coeff r

/-- The rows of a ramified place: `b_k ≡ 0 mod π̄^{⌈(c − k)/n⌉}`. -/
def rowsRam (n : ℕ) (π : PF p) (c : ℤ) (U : List (ℕ × ℕ)) : List (List (ZMod p)) :=
  (List.range n).flatMap fun (k : ℕ) =>
    let πk := π ^ ceilPos (c - (k : ℤ)) n
    (List.range πk.natDegree).map fun r =>
      U.map fun kl => if kl.1 = k then ((CPolynomial.X ^ kl.2 : PF p).modByMonic πk).coeff r else 0

/-- All rows for `N·D`. -/
def rowsAll (n : ℕ) (F : PF p) (s : WSupp) (m : Mults) (N : ℕ) (U : List (ℕ × ℕ)) :
    List (List (ZMod p)) :=
  (List.range s.fins.length).flatMap fun i =>
    let fw := s.fins.getD i default
    let a := (denExp s m N).getD i 0
    (List.range fw.places.length).flatMap fun j =>
      let w := fw.places.getD j default
      let mw := (m.fin.getD i []).getD j 0
      if w.e = 1 then rowsUnram p n F w (a + N * mw).toNat U
      else rowsRam p n (oRedP p fw.π) (n * a + N * mw) U

/-- The system for `N·D` has a nonzero solution. -/
def solvableN (C : Curve) (f : PQ) (s : WSupp) (m : Mults) (N : ℕ) : Bool :=
  let U := ordUnknowns C.n f.natDegree s m N
  let R := rowsAll p C.n (oRedP p f) s m N U
  let A : Matrix (Fin R.length) (Fin U.length) (ZMod p) := fun i j => (R.getD i []).getD j 0
  (Risch.Linear.kernelF R.length U.length A).any fun v => decide (v ≠ 0)

/-- The lazy order search (review M-1): try `N, N + 1, …` for at most `k` steps, stopping at the
first `N` whose system is solvable. Its cost grows with the order found, not with `k`. -/
def ordSearch (C : Curve) (f : PQ) (s : WSupp) (m : Mults) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | N, k + 1 => if solvableN p C f s m N then some N else ordSearch C f s m (N + 1) k

/-- An answer of the search is solvable and in range. -/
lemma ordSearch_some (C : Curve) (f : PQ) (s : WSupp) (m : Mults) :
    ∀ (k N M : ℕ), ordSearch p C f s m N k = some M →
      N ≤ M ∧ M < N + k ∧ solvableN p C f s m M = true := by
  intro k
  induction k with
  | zero => intro N M h; simp [ordSearch] at h
  | succ k ih =>
    intro N M h
    unfold ordSearch at h
    split_ifs at h with hs
    · cases h; exact ⟨le_rfl, by omega, hs⟩
    · obtain ⟨h1, h2, h3⟩ := ih (N + 1) M h
      exact ⟨by omega, by omega, h3⟩

/-- A solvable `M` in range makes the search answer. -/
lemma ordSearch_isSome (C : Curve) (f : PQ) (s : WSupp) (m : Mults) :
    ∀ (k N M : ℕ), N ≤ M → M < N + k → solvableN p C f s m M = true →
      ∃ M', ordSearch p C f s m N k = some M' := by
  intro k
  induction k with
  | zero => intro N M h1 h2; omega
  | succ k ih =>
    intro N M h1 h2 hM
    unfold ordSearch
    split_ifs with hs
    · exact ⟨N, rfl⟩
    · have hNM : N ≠ M := fun h => hs (h ▸ hM)
      exact ih (N + 1) M (by omega) (by omega) hM

end OrdRedComp

/-- **M1-D10. The order of `D̄`** on the reduced curve: the least `N ≤ fuel` with `N·D̄` principal
over `𝔽_p`, or `none`. The search is lazy (`ordSearch`, review M-1): it stops at the first
solvable `N`, so its cost grows with the order, not with `fuel`. For each `N` it solves a fixed-denominator linear system over `ZMod p`
(`solvableN`; this ADR's design, not Hess's algorithm, which is basis reduction over `k[x]`,
Hess 2002 §4). Background: Hess's Theorem 5.1 (p. 431) gives `L(D)`'s structure as a
`k[x]`-module (a `k`-basis `{xʲvᵢ : 0 ≤ j ≤ dᵢ + r}` of `L(D + r(x)∞)` for every `r`). -/
def ordRed (p : ℕ) [Fact p.Prime] (C : Curve) (s : WSupp) (m : Mults) (fuel : ℕ) : Option ℕ :=
  match superF C with
  | none => none
  | some f => ordSearch p C f s m 1 fuel

end Risch.AlgC.M1
