import Risch.JacK.CentreExists
import Risch.JacK.KernelAssembly
import Risch.JacK.Partition

/-!
# ADR 0027 K5: the `p`-adic core of Theorem K

`kernel_core_padic`: over `ℤ_p` (`p` odd), a primitive `(A, B)` whose norm is `κ·U^N` with the
divisor facts F1–F4, the K1 pattern, and every integral root of `U` near a `ℤ_p`-point (`hcen`), forces
`deg U = 0`. Assembly: WLOG `N` even and `≥ 2g + 2` (`double_facts`); the centres `Z` (`centreSet`); a
package per centre by its kind (`wdisc_centre_exists`, `pair_centre_exists`, `conj_centre_exists`);
Lemma S globally (`global_spec`); the disc at `∞` (`inf_exists`); `kernel_assembly`.
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

open Classical in
/-- A chosen centre for each integral root. -/
noncomputable def cenOf (U : 𝕂[X]) (hcen : ∀ α ∈ U.roots, ‖α‖ ≤ 1 → ∃ c : ℤ_[p], ‖α - ψ c‖ < 1)
    (α : 𝕂) : ℤ_[p] :=
  if h : α ∈ U.roots ∧ ‖α‖ ≤ 1 then Classical.choose (hcen α h.1 h.2) else 0

open Classical in
/-- The centres (in `F_p`) of the integral roots of `U`. -/
noncomputable def centreSet (U : 𝕂[X])
    (hcen : ∀ α ∈ U.roots, ‖α‖ ≤ 1 → ∃ c : ℤ_[p], ‖α - ψ c‖ < 1) : Finset (ZMod p) :=
  (finRoots U).toFinset.image fun α => red (cenOf U hcen α)

lemma cenOf_spec {U : 𝕂[X]} (hcen : ∀ α ∈ U.roots, ‖α‖ ≤ 1 → ∃ c : ℤ_[p], ‖α - ψ c‖ < 1) {α : 𝕂}
    (hα : α ∈ finRoots U) : ‖α - ψ (cenOf U hcen α)‖ < 1 := by
  have h := Multiset.mem_filter.1 hα
  rw [cenOf, dif_pos ⟨h.1, h.2⟩]
  exact Classical.choose_spec (hcen α h.1 h.2)

lemma centreSet_spec (U : 𝕂[X]) (hcen : ∀ α ∈ U.roots, ‖α‖ ≤ 1 → ∃ c : ℤ_[p], ‖α - ψ c‖ < 1) :
    ∀ α ∈ finRoots U, ∃ c : ℤ_[p], ‖α - ψ c‖ < 1 ∧ red c ∈ centreSet U hcen := by
  classical
  intro α hα
  exact ⟨cenOf U hcen α, cenOf_spec hcen hα, Finset.mem_image.2 ⟨α, Multiset.mem_toFinset.2 hα, rfl⟩⟩

lemma norm_sub_lt_trans {α β γ : 𝕂} (h1 : ‖α - β‖ < 1) (h2 : ‖β - γ‖ < 1) : ‖α - γ‖ < 1 := by
  have e : α - γ = (α - β) + (β - γ) := by ring
  rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)

/-- Every lift of a centre has a root of `U` in its disc. -/
lemma centreSet_near {U : 𝕂[X]} (hcen : ∀ α ∈ U.roots, ‖α‖ ≤ 1 → ∃ c : ℤ_[p], ‖α - ψ c‖ < 1)
    {ζ : ZMod p} (hζ : ζ ∈ centreSet U hcen) (c : ℤ_[p]) (hc : red c = ζ) :
    ∃ α ∈ U.roots, ‖α - ψ c‖ < 1 := by
  classical
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hζ
  have hα' := Multiset.mem_toFinset.1 hα
  exact ⟨α, (Multiset.mem_filter.1 hα').1,
    norm_sub_lt_trans (cenOf_spec hcen hα') (norm_ψ_sub_lt_iff.2 hc.symm)⟩

lemma norm_le_one_of_near {α : 𝕂} {c : ℤ_[p]} (h : ‖α - ψ c‖ < 1) : ‖α‖ ≤ 1 := by
  have e : α = (α - ψ c) + ψ c := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le ?_)
  rw [norm_algebraMap_zp]; exact PadicInt.norm_le_one _

/-- **The `p`-adic core of Theorem K**, for `N` even and `N ≥ 2g + 2`. -/
theorem kernel_core_even (hp2 : p ≠ 2) {g : ℕ} (hg : 1 ≤ g) {f A B : ℤ_[p][X]}
    (hfdeg : f.natDegree = 2 * g + 1) (hflc : IsUnit f.leadingCoeff) (hsq : Squarefree (f.map red))
    (hAB : A.map red ≠ 0 ∨ B.map red ≠ 0) {U V : 𝕂[X]} (hU : U.Monic)
    (hdeg1 : 1 ≤ U.natDegree) (hdegg : U.natDegree ≤ g) (hV : V.natDegree ≤ g + 1)
    (hUV : U ∣ f.map ψ - V ^ 2) {κ : 𝕂} (hκ : κ ≠ 0) {N : ℕ} (hNe : Even N) (hNg : 2 * g + 2 ≤ N)
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map ψ).eval α + (B.map ψ).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A.map ψ).eval α = 0 ∧ (B.map ψ).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α)
    (hK1 : K1Pattern (f.map ψ) U V)
    (hcen : ∀ α ∈ U.roots, ‖α‖ ≤ 1 → ∃ c : ℤ_[p], ‖α - ψ c‖ < 1) : False := by
  classical
  have hN : 1 ≤ N := by omega
  -- degrees
  have hfred : (f.map red).natDegree = 2 * g + 1 := by
    rw [natDegree_map_of_leadingCoeff_ne_zero _ (isUnit_iff_red.1 hflc), hfdeg]
  have hf : Odd (f.map red).natDegree := by rw [hfred]; exact odd_two_mul_add_one g
  have hfodd : Odd (f.map ψ).natDegree := by
    rw [natDegree_map_eq_of_injective psi_injective, hfdeg]; exact odd_two_mul_add_one g
  obtain ⟨K, hK2⟩ := hNe.mul_right U.natDegree
  have hUK : N * U.natDegree = 2 * K := by omega
  have hQ := norm_red_ne_zero hf hAB
  have hQ0 : A ^ 2 - B ^ 2 * f ≠ 0 := fun h => hQ (by rw [h, Polynomial.map_zero])
  have hQdeg : (A ^ 2 - B ^ 2 * f).natDegree = 2 * K := by
    rw [← natDegree_map_eq_of_injective psi_injective, hF1, natDegree_C_mul hκ, hU.natDegree_pow, hUK]
  obtain ⟨hA, hB⟩ := deg_bounds hfdeg hQdeg hQ0
  have hK : g + 1 ≤ K := by
    have : N ≤ N * U.natDegree := Nat.le_mul_of_pos_right N hdeg1
    omega
  -- the centres and a package at each
  set Z := centreSet U hcen with hZ
  have hpkg : ∀ ζ : ZMod p, ∃ (z : ℤ_[p]) (e : ℕ) (G : ℤ_[p][X]), red z = ζ ∧ (ζ ∈ Z →
      G.Monic ∧ G.map red = (X - C ζ) ^ e ∧
      (X - C ζ) ^ e ∣ A.map red ∧ (X - C ζ) ^ e ∣ B.map red ∧
      N * (U.roots.filter fun α => ‖α - ψ z‖ < 1).card = 2 * e ∧
      ∀ (a : ℤ_[p]) (A₁ B₁ Wo : ℤ_[p][X]), IsUnit a → A = C a * (G * Wo) + C (p : ℤ_[p]) * A₁ →
        B = C (p : ℤ_[p]) * B₁ → IsUnit (Wo.eval z) →
        ∃ co : CentreOut f A₁ B₁ a N g U G Wo, co.z0 = z) := by
    intro ζ
    by_cases hζZ : ζ ∈ Z
    · have key : ∃ (z : ℤ_[p]) (e : ℕ) (G : ℤ_[p][X]), red z = ζ ∧ G.Monic ∧
          G.map red = (X - C ζ) ^ e ∧ (X - C ζ) ^ e ∣ A.map red ∧ (X - C ζ) ^ e ∣ B.map red ∧
          N * (U.roots.filter fun α => ‖α - ψ z‖ < 1).card = 2 * e ∧
          ∀ (a : ℤ_[p]) (A₁ B₁ Wo : ℤ_[p][X]), IsUnit a → A = C a * (G * Wo) + C (p : ℤ_[p]) * A₁ →
            B = C (p : ℤ_[p]) * B₁ → IsUnit (Wo.eval z) →
            ∃ co : CentreOut f A₁ B₁ a N g U G Wo, co.z0 = z := by
        by_cases h0 : (f.map red).eval ζ = 0
        · exact wdisc_centre_exists hp2 hf hfodd hsq hAB hU hκ hN hUV hF1 hF2 hF3 hF4 hK1 h0
            (centreSet_near hcen hζZ)
        · by_cases hs : IsSquare ((f.map red).eval ζ)
          · obtain ⟨b, hb⟩ := hs
            have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hb; exact h0 hb
            exact pair_centre_exists hp2 hf hAB hU hκ hN hF1 hF2 hF3 hF4 hK1 hb0 (by rw [hb, sq])
          · exact conj_centre_exists hp2 hAB hU hκ hN hF1 hF2 hF3 hF4 h0 hs
      obtain ⟨z, e, G, h1, h2⟩ := key
      exact ⟨z, e, G, h1, fun _ => h2⟩
    · exact ⟨_, 0, 1, lift_zmod ζ, fun h => absurd h hζZ⟩
  choose z e G hz hP using hpkg
  -- Lemma S globally
  obtain ⟨a, A₁, B₁, ha, hAeq, hBeq⟩ := global_spec hf hAB hU hF1 Z z e G hz
    (fun ζ hζ => (hP ζ hζ).2.1) (fun ζ hζ => ⟨(hP ζ hζ).2.2.1, (hP ζ hζ).2.2.2.1⟩)
    (fun ζ hζ => (hP ζ hζ).2.2.2.2.1) (centreSet_spec U hcen)
  -- re-index the centres by `Fin r`
  let eqv : Fin Z.card ≃ Z := Z.equivFin.symm
  let ζi : Fin Z.card → ZMod p := fun i => (eqv i : ZMod p)
  have hmem : ∀ i, ζi i ∈ Z := fun i => (eqv i).2
  have hζinj : Function.Injective ζi := fun i k h => eqv.injective (Subtype.ext h)
  let Gi : Fin Z.card → ℤ_[p][X] := fun i => G (ζi i)
  let Wo : Fin Z.card → ℤ_[p][X] := fun i => ∏ k ∈ Finset.univ.erase i, Gi k
  have hGm : ∀ i, (Gi i).Monic := fun i => (hP _ (hmem i)).1
  have hDenZ : ∏ i, Gi i = ∏ ζ ∈ Z, G ζ := by
    rw [← Finset.prod_coe_sort Z G]; exact Equiv.prod_comp eqv (fun x => G x)
  have hAeq' : ∀ i, A = C a * (Gi i * Wo i) + C (p : ℤ_[p]) * A₁ := fun i => by
    rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i), hDenZ]; exact hAeq
  have hWu : ∀ i, IsUnit ((Wo i).eval (z (ζi i))) := fun i => by
    rw [isUnit_iff_red, ← eval₂_hom, ← eval_map, Polynomial.map_prod, eval_prod, hz]
    refine Finset.prod_ne_zero_iff.2 fun k hk => ?_
    rw [(hP _ (hmem k)).2.1, eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hk (hζinj h.symm))
  have hCO : ∀ i, ∃ co : CentreOut f A₁ B₁ a N g U (Gi i) (Wo i), co.z0 = z (ζi i) := fun i =>
    (hP _ (hmem i)).2.2.2.2.2 a A₁ B₁ (Wo i) ha (hAeq' i) hBeq (hWu i)
  choose CO hCOz using hCO
  have hGc : ∀ i k, i ≠ k → IsCoprime (Gi i) (Gi k) := fun i k hik => by
    refine isCoprime_of_red (hGm i) (hGm k) ?_
    rw [(hP _ (hmem i)).2.1, (hP _ (hmem k)).2.1]
    refine IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub ?_)
    exact (sub_ne_zero.2 fun h => hik (hζinj h)).isUnit
  have hzinj : Function.Injective fun i => PadicInt.toZMod (CO i).z0 := fun i k h => by
    simp only [hCOz, hz] at h; exact hζinj h
  -- the partition of the roots: the centres' discs and `∞`
  have hpart : U.roots = ∑ i, U.roots.filter (fun α => ‖α - ψ (CO i).z0‖ < 1) +
      U.roots.filter (fun α => 1 < ‖α‖) := by
    let P : Option (Fin Z.card) → 𝕂 → Prop := fun o α => match o with
      | none => 1 < ‖α‖
      | some i => ‖α - ψ (CO i).z0‖ < 1
    have huniq : ∀ α ∈ U.roots, ∃! o, o ∈ (Finset.univ : Finset (Option (Fin Z.card))) ∧ P o α := by
      intro α hα
      by_cases h1 : ‖α‖ ≤ 1
      · obtain ⟨c, hc, hcZ⟩ := centreSet_spec U hcen α (Multiset.mem_filter.2 ⟨hα, h1⟩)
        let i := eqv.symm ⟨red c, hcZ⟩
        have hi : ζi i = red c := by simp [ζi, i]
        refine ⟨some i, ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · show ‖α - ψ (CO i).z0‖ < 1
          rw [hCOz]
          exact norm_sub_lt_trans hc (norm_ψ_sub_lt_iff.2 (by rw [hz, hi]))
        · rintro (_ | k) ⟨-, hk⟩
          · exact absurd hk (not_lt.2 h1)
          · have hk' : ‖α - ψ (CO k).z0‖ < 1 := hk
            rw [hCOz] at hk'
            have := norm_ψ_sub_lt_iff.1 (norm_sub_lt_trans (by rw [← norm_neg, neg_sub]; exact hk') hc)
            rw [hz, ← hi] at this
            rw [hζinj this]
      · refine ⟨none, ⟨Finset.mem_univ _, (not_le.1 h1 : 1 < ‖α‖)⟩, ?_⟩
        rintro (_ | k) ⟨-, hk⟩
        · rfl
        · exact absurd (norm_le_one_of_near (hk : ‖α - ψ (CO k).z0‖ < 1)) h1
    refine (multiset_eq_sum_filter Finset.univ P U.roots huniq).trans ?_
    rw [Fintype.sum_option, add_comm]
  -- degrees of the centres' factors
  have hdegG : ∀ i, 2 * (Gi i).natDegree = N * (U.roots.filter fun α => ‖α - ψ (CO i).z0‖ < 1).card :=
    fun i => by
      rw [hCOz, (hP _ (hmem i)).2.2.2.2.1, ← (hGm i).natDegree_map red, (hP _ (hmem i)).2.1,
        natDegree_pow, natDegree_X_sub_C, mul_one]
  have hDdeg : 2 * (∏ i, Gi i).natDegree =
      N * (∑ i, U.roots.filter (fun α => ‖α - ψ (CO i).z0‖ < 1)).card := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => hGm i), Finset.mul_sum, Multiset.card_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hdegG i
  have hcard : U.natDegree = (∑ i, U.roots.filter (fun α => ‖α - ψ (CO i).z0‖ < 1)).card +
      (U.roots.filter (fun α => 1 < ‖α‖)).card := by
    rw [← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.card_add, ← hpart]
  have hmul : N * U.natDegree = N * (∑ i, U.roots.filter (fun α => ‖α - ψ (CO i).z0‖ < 1)).card +
      N * (U.roots.filter (fun α => 1 < ‖α‖)).card := by rw [hcard, mul_add]
  have hDle : (∏ i, Gi i).natDegree ≤ K := by omega
  have hDK : 2 * (K - (∏ i, Gi i).natDegree) = N * (U.roots.filter fun α => 1 < ‖α‖).card := by
    omega
  obtain ⟨Io⟩ := inf_exists hp2 hg hfdeg hflc hQ hK hA hB hU hV hN hUK hκ hF1 hF2 hF3 hF4 ha
    (by rw [hDenZ]; exact hAeq) hBeq (monic_prod_of_monic _ _ fun i _ => hGm i) hDle hDK
  exact kernel_assembly hg hN hdeg1 hdegg Gi Wo hGm hGc (fun i => rfl) rfl CO Io hzinj hpart

/-- **The `p`-adic core of Theorem K.** Over `ℤ_p` (`p` odd), a primitive `(A, B)` whose norm is
`κ·U^N` with the divisor facts F1–F4, the K1 pattern, and `hcen`, cannot have `1 ≤ deg U ≤ g`.
WLOG `N` even and `≥ 2g + 2`: `double_facts` replaces `(A, B, κ, N)` by
`(A² + B²f, 2AB, κ², 2N)`. -/
theorem kernel_core_padic (hp2 : p ≠ 2) {g : ℕ} (hg : 1 ≤ g) {f A B : ℤ_[p][X]}
    (hfdeg : f.natDegree = 2 * g + 1) (hflc : IsUnit f.leadingCoeff) (hsq : Squarefree (f.map red))
    (hAB : A.map red ≠ 0 ∨ B.map red ≠ 0) {U V : 𝕂[X]} (hU : U.Monic)
    (hdeg1 : 1 ≤ U.natDegree) (hdegg : U.natDegree ≤ g) (hV : V.natDegree ≤ g + 1)
    (hUV : U ∣ f.map ψ - V ^ 2) {κ : 𝕂} (hκ : κ ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map ψ).eval α + (B.map ψ).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A.map ψ).eval α = 0 ∧ (B.map ψ).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α)
    (hK1 : K1Pattern (f.map ψ) U V)
    (hcen : ∀ α ∈ U.roots, ‖α‖ ≤ 1 → ∃ c : ℤ_[p], ‖α - ψ c‖ < 1) : False := by
  have hf : Odd (f.map red).natDegree := by
    rw [natDegree_map_of_leadingCoeff_ne_zero _ (isUnit_iff_red.1 hflc), hfdeg]
    exact odd_two_mul_add_one g
  have step : ∀ m : ℕ, ∃ (A' B' : ℤ_[p][X]) (κ' : 𝕂), κ' ≠ 0 ∧ (A'.map red ≠ 0 ∨ B'.map red ≠ 0) ∧
      (A' ^ 2 - B' ^ 2 * f).map ψ = C κ' * U ^ (N * 2 ^ m) ∧
      (∀ α ∈ U.roots, (A'.map ψ).eval α + (B'.map ψ).eval α * V.eval α = 0) ∧
      (∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A'.map ψ).eval α = 0 ∧ (B'.map ψ).eval α = 0)) := by
    intro m
    induction m with
    | zero => exact ⟨A, B, κ, hκ, hAB, by rw [pow_zero, mul_one]; exact hF1, hF2, hF3⟩
    | succ m ih =>
      obtain ⟨A', B', κ', hκ', hAB', h1, h2, h3⟩ := ih
      obtain ⟨d1, d2, d3, d4⟩ := double_facts hf hAB' h1 h2 h3 hF4
      refine ⟨_, _, κ' ^ 2, pow_ne_zero 2 hκ', d1, ?_, d3, d4⟩
      rw [d2, show N * 2 ^ (m + 1) = 2 * (N * 2 ^ m) by ring]
  obtain ⟨A', B', κ', hκ', hAB', h1, h2, h3⟩ := step (2 * g + 2)
  have hpow : 2 * g + 2 ≤ 2 ^ (2 * g + 2) := Nat.lt_two_pow_self.le
  have hle : 2 ^ (2 * g + 2) ≤ N * 2 ^ (2 * g + 2) := Nat.le_mul_of_pos_left _ hN
  exact kernel_core_even hp2 hg hfdeg hflc hsq hAB' hU hdeg1 hdegg hV hUV hκ'
    ((Nat.even_pow.2 ⟨even_two, by omega⟩).mul_left N) (by omega) h1 h2 h3 hF4 hK1 hcen

end Risch.JacK
