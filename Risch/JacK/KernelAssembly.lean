import Risch.JacK.T6Assembly
import Risch.JacK.Cp.Assembly
import Risch.JacK.Columns

/-!
# ADR 0027 K5 (T8): the assembly

`CentreOut` and `InfOut` collect what each disc contributes (its tiny-Abel discs, residue identity,
`λ` in T6's form, the T6 data with standard-form columns, Step 8 and the count); `kernel_assembly`
combines them: tiny Abel for each differential (`tiny_abel_assembled`, centres padded to two discs
with `dummyDisc`) gives T6's `hΛ`, `t6_assembly` gives `Δ = 0`, Step 8 empties every disc, so `U` has
no roots, contradicting `deg U ≥ 1`.
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "PSQ" => PowerSeries ℚ_[p]

open Risch.JacK.Cp (jq jz)


/-- A trivial disc (`ω = 0`, no zeros or poles): it pads a centre to two discs. -/
noncomputable def dummyDisc : Cp.Disc p := ⟨0, 0, 1, 1, 1, 1, 0⟩

lemma dummyDisc_hyp : (dummyDisc (p := p)).Hyp := by
  refine ⟨fun n => by simp [dummyDisc], by simp [dummyDisc], Cp.dist_one, Cp.dist_one,
    fun n => ?_, fun n => ?_, by simp [dummyDisc], fun n => by simp [dummyDisc], ?_⟩
  · simp only [dummyDisc, PowerSeries.coeff_one]; split_ifs <;> simp
  · simp only [dummyDisc, PowerSeries.coeff_one]; split_ifs <;> simp
  · simp [dummyDisc]

lemma res_zero_right (W : (Cp.OCp p)[X]) : Cp.res W 0 = 0 := by simp [Cp.res]

lemma dummyDisc_res (j : ℕ) :
    Cp.res ((dummyDisc (p := p)).D ^ j) ((dummyDisc (p := p)).ω * (dummyDisc (p := p)).B ^ j) = 0 := by
  simp [dummyDisc, res_zero_right]

lemma dummyDisc_lam : (dummyDisc (p := p)).lam = 0 := by
  simp [Cp.Disc.lam, dummyDisc, res_zero_right]

/-- **A finite centre's outputs** for T8's assembly: its tiny-Abel discs (one or two) for each
differential numerator `H`, their residue identity, `λ` in T6's form, the T6 data with the columns in
standard form, Step 8 and the count. -/
structure CentreOut (f A₁ B₁ : ℤ_[p][X]) (a : ℤ_[p]) (N g : ℕ) (U : 𝕂[X]) (G Wo : ℤ_[p][X]) where
  z0 : ℤ_[p]
  nd : ℕ
  hnd : nd ≤ 2
  disc : ℤ_[p][X] → Fin 2 → Cp.Disc p
  hyp : ∀ H (d : Fin 2), d.val < nd → (disc H d).Hyp
  res : ∀ H (j : ℕ), 1 ≤ j → ∀ rr : ℤ_[p][X],
    G ^ j ∣ C 2 * H * (Risch.Jac.Padic.tr A₁ B₁ f j).2 - rr * Wo ^ j →
    ∑ d ∈ (Finset.univ : Finset (Fin 2)).filter (fun d => d.val < nd),
      Cp.res ((disc H d).D ^ j) ((disc H d).ω * (disc H d).B ^ j) =
        (jq (a : ℚ_[p]))⁻¹ ^ j * jz (Risch.Jac.Padic.resP (G ^ j) rr)
  κ : ℚ_[p]
  hκ : ‖κ‖ = 1
  ℓ : PSQ
  Δ : PSQ
  m : ℕ
  pos : ℕ → ℕ
  hpos : Function.Injective pos
  col : ℤ_[p][X] → ℕ → ℚ_[p]
  hcol : ∀ (j n : ℕ), ‖col (X ^ j) n‖ ≤ 1
  hsupp : ∀ n, n ∉ (Finset.range m).image pos → PowerSeries.coeff n Δ = 0
  hΔ1 : Risch.Jac.Padic.Bdd (p : ℝ)⁻¹ Δ
  hcong : ∀ μ : ℕ, 1 ≤ μ → Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-(μ : ℤ))) Δ →
    Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (ℓ + Δ)
  hsum : ∀ j : ℕ, Summable fun n => col (X ^ j) n * PowerSeries.coeff n ℓ
  lam : ∀ j : ℕ, ∑ d ∈ (Finset.univ : Finset (Fin 2)).filter (fun d => d.val < nd), (disc (X ^ j) d).lam =
    N * jq (κ * ∑' n, col (X ^ j) n * PowerSeries.coeff n ℓ)
  U0 : PowerSeries ℤ_[p]
  u : PowerSeries ℤ_[p]
  hU0 : IsUnit (PowerSeries.constantCoeff U0)
  hu : IsUnit (PowerSeries.constantCoeff u)
  hstd : ∀ (j : ℕ) (l : ℕ), l < m → col (X ^ j) (pos l) = ((colF z0 U0 u l (X ^ j) : ℤ_[p]) : ℚ_[p])
  count : (U.roots.filter fun α => ‖α - ψ z0‖ < 1).card = 2 * m
  step8 : Δ = 0 → (U.roots.filter fun α => ‖α - ψ z0‖ < 1) = 0

/-- **The disc at `∞`'s outputs.** -/
structure InfOut (f A₁ B₁ : ℤ_[p][X]) (a : ℤ_[p]) (N g : ℕ) (U : 𝕂[X]) (Den : ℤ_[p][X]) where
  disc : ℤ_[p][X] → Cp.Disc p
  hyp : ∀ H, (disc H).Hyp
  res : ∀ j₀ : ℕ, j₀ < g → ∀ (j : ℕ), 1 ≤ j →
    Cp.res ((disc (X ^ j₀)).D ^ j) ((disc (X ^ j₀)).ω * (disc (X ^ j₀)).B ^ j) =
      -((jq (a : ℚ_[p]))⁻¹ ^ j *
        jz (Risch.Jac.Padic.resP (Den ^ j) (C 2 * X ^ j₀ * (Risch.Jac.Padic.tr A₁ B₁ f j).2)))
  κ : ℚ_[p]
  hκ : ‖κ‖ = 1
  ℓ : PSQ
  Δ : PSQ
  t : ℕ
  pos : ℕ → ℕ
  hpos : Function.Injective pos
  col : ℤ_[p][X] → ℕ → ℚ_[p]
  hcol : ∀ (j n : ℕ), ‖col (X ^ j) n‖ ≤ 1
  hsupp : ∀ n, n ∉ (Finset.range t).image pos → PowerSeries.coeff n Δ = 0
  hΔ1 : Risch.Jac.Padic.Bdd (p : ℝ)⁻¹ Δ
  hcong : ∀ μ : ℕ, 1 ≤ μ → Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-(μ : ℤ))) Δ →
    Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (ℓ + Δ)
  hsum : ∀ j : ℕ, Summable fun n => col (X ^ j) n * PowerSeries.coeff n ℓ
  lam : ∀ j : ℕ, (disc (X ^ j)).lam = N * jq (κ * ∑' n, col (X ^ j) n * PowerSeries.coeff n ℓ)
  U0 : PowerSeries ℤ_[p]
  u : PowerSeries ℤ_[p]
  hU0 : IsUnit (PowerSeries.constantCoeff U0)
  hu : IsUnit (PowerSeries.constantCoeff u)
  hstd : ∀ (j : ℕ) (l : ℕ), l < t → col (X ^ j) (pos l) = ((colInf (g - 1) U0 u l (X ^ j) : ℤ_[p]) : ℚ_[p])
  count : t ≤ (U.roots.filter fun α => 1 < ‖α‖).card
  step8 : Δ = 0 → (U.roots.filter fun α => 1 < ‖α‖) = 0

/-- **T8's assembly**: finite centres `Fin r` (pairwise coprime monic pole factors `G i`, distinct
centres mod `p`) and the disc at `∞`; tiny Abel for each differential (`tiny_abel_assembled`) gives
T6's `hLam`, T6 with Lemma R (`t6_assembly`) gives `Δ = 0`, Step 8 empties every disc, so `U` has no
roots: contradiction with `deg U ≥ 1`. -/
theorem kernel_assembly {f A₁ B₁ : ℤ_[p][X]} {a : ℤ_[p]} {N g r : ℕ} (hg : 1 ≤ g) (hN : 1 ≤ N)
    {U : 𝕂[X]} (hdeg1 : 1 ≤ U.natDegree) (hdegg : U.natDegree ≤ g)
    (G Wo : Fin r → ℤ_[p][X]) (hGm : ∀ i, (G i).Monic)
    (hGc : ∀ i k, i ≠ k → IsCoprime (G i) (G k))
    (hWo : ∀ i, Wo i = ∏ k ∈ Finset.univ.erase i, G k) {Den : ℤ_[p][X]} (hDen : Den = ∏ i, G i)
    (CO : ∀ i, CentreOut f A₁ B₁ a N g U (G i) (Wo i)) (Io : InfOut f A₁ B₁ a N g U Den)
    (hz : Function.Injective fun i => PadicInt.toZMod (CO i).z0)
    (hpart : U.roots = ∑ i, U.roots.filter (fun α => ‖α - ψ (CO i).z0‖ < 1) +
      U.roots.filter (fun α => 1 < ‖α‖)) : False := by
  classical
  -- the padded discs, for a differential `H`
  let δ : ℤ_[p][X] → Option (Fin r × Fin 2) → Cp.Disc p := fun H d => match d with
    | none => Io.disc H
    | some (i, x) => if x.val < (CO i).nd then (CO i).disc H x else dummyDisc
  have hδ : ∀ H d, (δ H d).Hyp := by
    intro H d
    rcases d with _ | ⟨i, x⟩
    · exact Io.hyp H
    · show (if x.val < (CO i).nd then (CO i).disc H x else dummyDisc).Hyp
      split_ifs with hx
      · exact (CO i).hyp H x hx
      · exact dummyDisc_hyp
  let owner : Option (Fin r × Fin 2) → Option (Fin r) := fun d => d.map Prod.fst
  -- sums over the padded discs
  have hsum_owner : ∀ (F : Option (Fin r × Fin 2) → ℂ_[p]) (i : Fin r),
      ∑ d ∈ Finset.univ.filter (fun d => owner d = some i), F d = ∑ x : Fin 2, F (some (i, x)) := by
    intro F i
    rw [Finset.sum_filter, Fintype.sum_option, Fintype.sum_prod_type]
    simp only [owner, Option.map_none, reduceCtorEq, if_false, zero_add, Option.map_some,
      Option.some.injEq]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ i) h)]
    simp
  have hsum_none : ∀ F : Option (Fin r × Fin 2) → ℂ_[p],
      ∑ d ∈ Finset.univ.filter (fun d => owner d = none), F d = F none := by
    intro F
    rw [Finset.sum_filter, Fintype.sum_option, Fintype.sum_prod_type]
    simp [owner]
  have hpad : ∀ (F : Fin 2 → ℂ_[p]) (G' : Fin 2 → ℂ_[p]) (i : Fin r),
      (∀ x : Fin 2, x.val < (CO i).nd → F x = G' x) → (∀ x : Fin 2, ¬ x.val < (CO i).nd → F x = 0) →
      ∑ x : Fin 2, F x = ∑ x ∈ Finset.univ.filter (fun x : Fin 2 => x.val < (CO i).nd), G' x := by
    intro F G' i h1 h2
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by
      split_ifs with hx
      · exact h1 x hx
      · exact h2 x hx
  -- tiny Abel, for each differential `x^j`
  have hlamsum : ∀ j : ℕ, j < g → ∑ d, (δ (X ^ j) d).lam = 0 := by
    intro j hjg
    have := Cp.tiny_abel_assembled (Finset.univ : Finset (Fin r)) G (fun i _ => hGm i)
      (fun i _ k _ hik => hGc i k hik) Finset.univ (δ (X ^ j)) (fun d _ => hδ _ d) owner
      (fun d _ i _ => Finset.mem_univ _)
      (fun jj => C 2 * X ^ j * (Risch.Jac.Padic.tr A₁ B₁ f jj).2) (jq (a : ℚ_[p]))⁻¹
      (fun jj hjj i _ rr hrr => by
        rw [hsum_owner]
        rw [hpad _ (fun x => Cp.res (((CO i).disc (X ^ j) x).D ^ jj)
          (((CO i).disc (X ^ j) x).ω * ((CO i).disc (X ^ j) x).B ^ jj)) i
          (fun x hx => by simp only [δ, if_pos hx]) (fun x hx => by
            simp only [δ, if_neg hx]; exact dummyDisc_res jj)]
        refine (CO i).res (X ^ j) jj hjj rr ?_
        rwa [hWo i, ← Finset.prod_pow])
      (fun jj hjj => by
        rw [hsum_none, Finset.prod_pow, ← hDen]
        exact Io.res j hjg jj hjj)
    exact this
  -- Lambda_j = 0
  have hLam : ∀ j : ℕ, j < g → Io.κ * (∑' n, Io.col (X ^ j) n * PowerSeries.coeff n Io.ℓ) +
      ∑ i, (CO i).κ * (∑' n, (CO i).col (X ^ j) n * PowerSeries.coeff n (CO i).ℓ) = 0 := by
    intro j hjg
    have h := hlamsum j hjg
    rw [Fintype.sum_option, Fintype.sum_prod_type] at h
    have hi : ∀ i, ∑ x : Fin 2, (δ (X ^ j) (some (i, x))).lam =
        N * jq ((CO i).κ * ∑' n, (CO i).col (X ^ j) n * PowerSeries.coeff n (CO i).ℓ) := by
      intro i
      rw [← (CO i).lam j]
      exact hpad _ _ i (fun x hx => by simp only [δ, if_pos hx])
        (fun x hx => by simp only [δ, if_neg hx]; exact dummyDisc_lam)
    simp only [hi] at h
    rw [show (δ (X ^ j) none).lam = (Io.disc (X ^ j)).lam from rfl, Io.lam j, ← Finset.mul_sum,
      ← mul_add, ← map_sum, ← map_add] at h
    have hN0 : (N : ℂ_[p]) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    exact (map_eq_zero_iff jq (jq (p := p)).injective).1 ((mul_eq_zero.1 h).resolve_left hN0)
  -- T6 with Lemma R
  have hcard : U.roots.card = U.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hcount := congrArg Multiset.card hpart
  rw [Multiset.card_add, Multiset.card_sum] at hcount
  have hm : ∑ i, (CO i).m + Io.t ≤ g := by
    have h1 : ∑ i, (CO i).m ≤ ∑ i, (U.roots.filter fun α => ‖α - ψ (CO i).z0‖ < 1).card :=
      Finset.sum_le_sum fun i _ => by rw [(CO i).count]; omega
    have h2 := Io.count
    omega
  have hΔ := t6_assembly (r := r) (t := Io.t) hg (Sum.elim (fun i => (CO i).κ) fun _ => Io.κ)
    (fun i => by rcases i with i | _ <;> simp [(CO _).hκ, Io.hκ])
    (Sum.elim (fun i => (CO i).ℓ) fun _ => Io.ℓ) (Sum.elim (fun i => (CO i).Δ) fun _ => Io.Δ)
    (fun i => (CO i).m) (Sum.elim (fun i => (CO i).pos) fun _ => Io.pos)
    (fun i => by rcases i with i | _ <;> simp [(CO _).hpos, Io.hpos])
    (fun i j n => Sum.elim (fun i => (CO i).col (X ^ (j : ℕ)) n) (fun _ => Io.col (X ^ (j : ℕ)) n) i)
    (fun i j n => by rcases i with i | _ <;> simp [(CO _).hcol, Io.hcol])
    (fun i n hn => by rcases i with i | _ <;> [exact (CO i).hsupp n hn; exact Io.hsupp n hn])
    (fun i => by rcases i with i | _ <;> [exact (CO i).hΔ1; exact Io.hΔ1])
    (fun μ hμ i => by rcases i with i | _ <;> [exact (CO i).hcong μ hμ; exact Io.hcong μ hμ])
    (fun i j => by rcases i with i | _ <;> [exact (CO i).hsum j; exact Io.hsum j])
    (fun j => by
      have := hLam j j.2
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
        Finset.sum_singleton]
      rw [add_comm]; exact this)
    (fun i => (CO i).z0) hz (fun i => (CO i).U0) (fun i => (CO i).u) (fun i => (CO i).hU0)
    (fun i => (CO i).hu) Io.U0 Io.u Io.hU0 Io.hu
    (fun i j l => (CO i).hstd j l l.2) (fun j l => Io.hstd j l l.2) hm
  -- Step 8: every disc is empty
  have hempty : U.roots = 0 := by
    rw [hpart, (Io.step8 (hΔ (Sum.inr ()))), add_zero]
    exact Finset.sum_eq_zero fun i _ => (CO i).step8 (hΔ (Sum.inl i))
  rw [hempty, Multiset.card_zero] at hcard
  omega

end Risch.JacK
