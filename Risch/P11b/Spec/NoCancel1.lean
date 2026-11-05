import Risch.Rde.Liouvillian
import Risch.Monomial.Hermite

/-!
# P11b: ParamPolyRischDENoCancel1 (p.234) is exact (the model statement for `noCancel1G`)

For a derivation on `k[t]` that does not raise degrees (`Dt = η₀` or `η₀·t`), and `deg b > 0`, the
leading coefficient of `Dq + b·q` is `lc(b)·lc(q)`. The loop over `n = N, …, 0`
(`sᵢ = coeff(qᵢ, n + deg b)/lc b`, `hᵢ += sᵢtⁿ`, `qᵢ −= D(sᵢtⁿ) + b·sᵢtⁿ`) then keeps this invariant:
the solutions `q`, `deg q ≤ N`, of `Dq + b·q = Σ cᵢ·qᵢ` are `q = Σ cᵢ·hᵢ + q'` with `deg q' ≤ n − 1`
and `Dq' + b·q' = Σ cᵢ·(current qᵢ)`. At the end `q' = 0`: the solutions are `Σ cᵢ·hᵢ` subject to
`Σ cᵢ·qᵢ = 0`.
-/

namespace Risch.P11b

open Polynomial Risch.Rde
open scoped Differential

local notation "𝒟" η => Differential.implicitDeriv η

variable {k : Type*} [Field k] [Differential k]

/-- One pass of the loop (the model of `noCancel1G`'s `step`). -/
noncomputable def nc1Step (η b : k[X]) {m : ℕ} (hq : (Fin m → k[X]) × (Fin m → k[X])) (n : ℕ) :
    (Fin m → k[X]) × (Fin m → k[X]) :=
  let s : Fin m → k[X] := fun i => C ((hq.2 i).coeff (n + b.natDegree) / b.leadingCoeff) * X ^ n
  (fun i => hq.1 i + s i, fun i => hq.2 i - ((𝒟 η) (s i) + b * s i))

/-- The invariant at budget `B` (the remaining `q'` has degree `< B`). -/
def NC1Inv (η b : k[X]) {m : ℕ} (q₀ : Fin m → k[X]) (N : ℕ) (hq : (Fin m → k[X]) × (Fin m → k[X]))
    (B : ℕ) : Prop :=
  ∀ c : Fin m → k, IsConstVec c → ∀ q : k[X], q.degree ≤ N →
    ((𝒟 η) q + b * q = ∑ i, C (c i) * q₀ i ↔
      ∃ q' : k[X], q'.degree < B ∧ q = ∑ i, C (c i) * hq.1 i + q' ∧
        (𝒟 η) q' + b * q' = ∑ i, C (c i) * hq.2 i)

/-- Constants pass through `𝒟 η`. -/
theorem implicitDeriv_C_mul_const (η : k[X]) {c : k} (hc : c′ = 0) (p : k[X]) :
    (𝒟 η) (C c * p) = C c * (𝒟 η) p := by
  rw [Risch.implicitDeriv_mul, Differential.implicitDeriv_C, hc, map_zero, mul_zero, add_zero]

/-- The loop, processing the degrees `n − 1, …, 0` (fuel `n`). -/
noncomputable def nc1Loop (η b : k[X]) {m : ℕ} :
    ℕ → (Fin m → k[X]) × (Fin m → k[X]) → (Fin m → k[X]) × (Fin m → k[X])
  | 0, hq => hq
  | n + 1, hq => nc1Loop η b n (nc1Step η b hq n)

variable {η b : k[X]}

/-- The leading coefficient at `tⁿ⁺ᵈᵉᵍᵇ`: `D` does not raise degrees and `deg b > 0`. -/
theorem coeff_lead (hη : ∀ p : k[X], ((𝒟 η) p).degree ≤ p.degree) (hb : 0 < b.natDegree)
    {q : k[X]} {n : ℕ} (hq : q.degree < (n + 1 : ℕ)) :
    ((𝒟 η) q + b * q).coeff (n + b.natDegree) = b.leadingCoeff * q.coeff n := by
  have hqn : q.natDegree ≤ n := natDegree_le_of_degree_le (Order.le_of_lt_succ (by exact_mod_cast hq))
  have h1 : ((𝒟 η) q).coeff (n + b.natDegree) = 0 :=
    coeff_eq_zero_of_degree_lt ((hη q).trans_lt (hq.trans_le
      (by exact_mod_cast (by omega : n + 1 ≤ n + b.natDegree))))
  rw [coeff_add, h1, zero_add, add_comm n, coeff_mul_add_eq_of_natDegree_le le_rfl hqn]
  rfl

/-- **One pass keeps the invariant.** -/
theorem nc1Step_inv (hη : ∀ p : k[X], ((𝒟 η) p).degree ≤ p.degree) (hb : 0 < b.natDegree)
    {m : ℕ} (q₀ : Fin m → k[X]) (N : ℕ) (hq : (Fin m → k[X]) × (Fin m → k[X])) (n : ℕ)
    (h : NC1Inv η b q₀ N hq (n + 1)) : NC1Inv η b q₀ N (nc1Step η b hq n) n := by
  intro c hc q hqN
  rw [h c hc q hqN]
  have hlb : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hb)
  set s : Fin m → k[X] := fun i =>
    C ((hq.2 i).coeff (n + b.natDegree) / b.leadingCoeff) * X ^ n with hs
  have hsum : ∑ i, C (c i) * s i =
      C ((∑ i, c i * (hq.2 i).coeff (n + b.natDegree)) / b.leadingCoeff) * X ^ n := by
    simp only [hs, ← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, Finset.sum_div]
    congr 2; exact Finset.sum_congr rfl fun i _ => by ring
  have hDs : (𝒟 η) (∑ i, C (c i) * s i) + b * ∑ i, C (c i) * s i =
      ∑ i, C (c i) * ((𝒟 η) (s i) + b * s i) := by
    rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [implicitDeriv_C_mul_const η (hc i)]; ring
  have hstep2 : ∀ i, (nc1Step η b hq n).2 i = hq.2 i - ((𝒟 η) (s i) + b * s i) := fun i => rfl
  have hstep1 : ∀ i, (nc1Step η b hq n).1 i = hq.1 i + s i := fun i => rfl
  constructor
  · rintro ⟨q', hq'd, rfl, hD⟩
    have hco := coeff_lead hη hb hq'd
    rw [hD, coeff_sum_C_mul] at hco
    have ha : q'.coeff n = (∑ i, c i * (hq.2 i).coeff (n + b.natDegree)) / b.leadingCoeff := by
      rw [hco]; field_simp
    refine ⟨q' - ∑ i, C (c i) * s i, ?_, ?_, ?_⟩
    · rw [hsum, ← ha]; exact degree_sub_C_coeff_lt hq'd
    · simp only [hstep1, mul_add, Finset.sum_add_distrib]; ring
    · simp only [hstep2, mul_sub, Finset.sum_sub_distrib]
      rw [← hDs, map_sub, ← hD]; ring
  · rintro ⟨q'', hq''d, rfl, hD⟩
    refine ⟨∑ i, C (c i) * s i + q'', ?_, ?_, ?_⟩
    · have hn : ((n : ℕ) : WithBot ℕ) < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
      refine (degree_add_le _ _).trans_lt (max_lt ?_ (hq''d.trans hn))
      rw [hsum]
      exact (degree_C_mul_X_pow_le _ _).trans_lt hn
    · simp only [hstep1, mul_add, Finset.sum_add_distrib]; ring
    · rw [map_add, mul_add]
      have e : (𝒟 η) (∑ i, C (c i) * s i) + (𝒟 η) q'' + (b * ∑ i, C (c i) * s i + b * q'') =
          ((𝒟 η) (∑ i, C (c i) * s i) + b * ∑ i, C (c i) * s i) + ((𝒟 η) q'' + b * q'') := by ring
      rw [e, hD, hDs]
      simp only [hstep2, mul_sub, Finset.sum_sub_distrib]
      ring

/-- **The loop keeps the invariant down to budget `0`.** -/
theorem nc1Loop_inv (hη : ∀ p : k[X], ((𝒟 η) p).degree ≤ p.degree) (hb : 0 < b.natDegree)
    {m : ℕ} (q₀ : Fin m → k[X]) (N : ℕ) :
    ∀ (n : ℕ) (hq : (Fin m → k[X]) × (Fin m → k[X])), NC1Inv η b q₀ N hq n →
      NC1Inv η b q₀ N (nc1Loop η b n hq) 0
  | 0, _, h => h
  | n + 1, hq, h => nc1Loop_inv hη hb q₀ N n _ (nc1Step_inv hη hb q₀ N hq n h)

/-- **ParamPolyRischDENoCancel1 is exact** (p.234): with `h, r` the loop's output from `(0, q₀)`
over `n = N, …, 0`, the solutions of degree `≤ N` are exactly `Σ cᵢ·hᵢ` with `Σ cᵢ·rᵢ = 0`. -/
theorem nc1_exact (hη : ∀ p : k[X], ((𝒟 η) p).degree ≤ p.degree) (hb : 0 < b.natDegree)
    {m : ℕ} (q₀ : Fin m → k[X]) (N : ℕ) (c : Fin m → k) (hc : IsConstVec c) (q : k[X])
    (hqN : q.degree ≤ N) :
    (𝒟 η) q + b * q = ∑ i, C (c i) * q₀ i ↔
      q = ∑ i, C (c i) * (nc1Loop η b (N + 1) (0, q₀)).1 i ∧
        ∑ i, C (c i) * (nc1Loop η b (N + 1) (0, q₀)).2 i = 0 := by
  have h0 : NC1Inv η b q₀ N (0, q₀) (N + 1) := by
    intro c hc q hqN
    constructor
    · intro hD
      exact ⟨q, hqN.trans_lt (by exact_mod_cast Nat.lt_succ_self N), by simp, hD⟩
    · rintro ⟨q', -, rfl, hD⟩; simpa using hD
  rw [nc1Loop_inv hη hb q₀ N (N + 1) _ h0 c hc q hqN]
  constructor
  · rintro ⟨q', hq', rfl, hD⟩
    have : q' = 0 := by
      by_contra hne
      rw [degree_eq_natDegree hne] at hq'
      exact absurd hq' (by exact_mod_cast Nat.not_lt_zero _)
    subst this
    simp only [add_zero, map_zero, mul_zero] at hD ⊢
    exact ⟨trivial, hD.symm⟩
  · rintro ⟨rfl, hr⟩
    exact ⟨0, by simp, by simp, by simp [hr]⟩

end Risch.P11b
