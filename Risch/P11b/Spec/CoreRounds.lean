import Risch.P11b.Exec
import Risch.P11b.Spec.CoreFinal

/-!
# P11b: the cancellation rounds of `coreG`, forward (for S1's spanning)

`expRounds_fwd`, `primRounds_fwd`: along a successful run of the executable rounds, every
solution of the initial state's relation with budget `j` is a solution of the final state's
relation with budget `0`, provided each level-below answer spans when the questions it cited
fail. The per-round step is `expRound` / `primRound`; `nextExp_agree` identifies the executable
exp round with the model's `nextE`.
-/

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Run
open scoped Differential

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}
  {L : Type*} [Field L] [Differential L]

/-- **The exp round agrees with its model.** -/
theorem nextExp_agree (φ : K →+* L) {m : ℕ} (S : LStateX K m) (j : ℕ) (ans : ParamRdeAns K S.M) :
    (nextExp S j ans).toModel φ = nextE (S.toModel φ) j (ParamRdeAns.map φ ans) := by
  simp only [nextExp, LStateX.toModel, nextE, ParamRdeAns.map]
  congr 1
  · funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp
    · simp [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
        CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly]
  · funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp only [Fin.append_left, CompPoly.CPolynomial.toPoly_sub,
        CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
        CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        ← CompPoly.CPolynomial.coeff_toPoly, Polynomial.coeff_map]
    · simp
  · simp only [List.map_append, List.map_map, Function.comp_def, List.map_ofFn]
    congr 1
    · refine List.map_congr_left fun v _ => ?_
      funext l
      refine Fin.addCases (fun i => ?_) (fun i => ?_) l
      · show φ (Fin.append v (0 : Fin ans.r → K) (Fin.castAdd ans.r i)) =
          Fin.append (fun j => φ (v j)) (0 : Fin ans.r → L) (Fin.castAdd ans.r i)
        rw [Fin.append_left, Fin.append_left]
      · show φ (Fin.append v (0 : Fin ans.r → K) (Fin.natAdd S.M i)) =
          Fin.append (fun j => φ (v j)) (0 : Fin ans.r → L) (Fin.natAdd S.M i)
        rw [Fin.append_right, Fin.append_right]
        simp

/-- **The exp rounds, forward.** -/
theorem expRounds_fwd (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η₀ b₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) (Good : Q → Prop)
    (hbelow : ∀ b' M rhs a qs, below b' M rhs = some (a, qs) → (∀ q ∈ qs, Good q) →
      (ParamRdeAns.map φ a).Spans (φ b') (fun l => φ (rhs l))) {m : ℕ} :
    ∀ (j : ℕ) (S S' : LStateX K m) (qs : List Q), expRounds η₀ b₀ below j S = some (S', qs) →
      (∀ q ∈ qs, Good q) → (∀ l, ((S.toModel φ).Q l).degree < j) →
      ∀ c p, RelE (φ η₀) (φ b₀) (S.toModel φ) j c p → RelE (φ η₀) (φ b₀) (S'.toModel φ) 0 c p
  | 0, S, S', qs, h, _, _, c, p, hr => by
    simp only [expRounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact hr
  | j + 1, S, S', qs, h, hg, hQ, c, p, hr => by
    simp only [expRounds] at h
    split at h
    · cases h
    rename_i a qs₀ ha
    split_ifs at h with hc
    obtain ⟨⟨S'', r⟩, hrest, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hg₀ : ∀ q ∈ qs₀, Good q := fun q hq => hg q (List.mem_append_left _ hq)
    have hgr : ∀ q ∈ r, Good q := fun q hq => hg q (List.mem_append_right _ hq)
    have hq : (S.toModel φ).query j = fun l => φ ((S.Q l).coeff j) := toModel_query φ S j
    have hb : φ (b₀ + (j : K) * η₀) = φ b₀ + (j : L) * φ η₀ := by
      rw [map_add, map_mul, map_natCast]
    have hchk : (ParamRdeAns.map φ a).Check (φ b₀ + (j : L) * φ η₀) ((S.toModel φ).query j) := by
      rw [hq, ← hb]
      exact (ParamRdeAns.check_map_iff φ hD _ _ a).mpr ((ansCheckX_iff _ _ _).mp hc)
    have hsp : (ParamRdeAns.map φ a).Spans (φ b₀ + (j : L) * φ η₀) ((S.toModel φ).query j) := by
      rw [hq, ← hb]
      exact hbelow _ _ _ a qs₀ ha hg₀
    obtain ⟨hiff, hdeg⟩ := expRound (φ η₀) (φ b₀) (S.toModel φ) j (ParamRdeAns.map φ a)
      (fun l => by exact_mod_cast hQ l) hchk hsp
    rw [← nextExp_agree] at hiff hdeg
    exact expRounds_fwd φ hD η₀ b₀ below Good hbelow j _ S'' r hrest hgr hdeg c p
      ((hiff c p).mp hr)

/-- **The primitive rounds, forward.** -/
theorem primRounds_fwd (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η₀ b₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) (Good : Q → Prop)
    (hbelow : ∀ b' M rhs a qs, below b' M rhs = some (a, qs) → (∀ q ∈ qs, Good q) →
      (ParamRdeAns.map φ a).Spans (φ b') (fun l => φ (rhs l))) {m : ℕ} :
    ∀ (j : ℕ) (S S' : LStateX K m) (qs : List Q), primRounds η₀ b₀ below j S = some (S', qs) →
      (∀ q ∈ qs, Good q) → (∀ l, ((S.toModel φ).Q l).degree < j) →
      ∀ c p, RelP (φ η₀) (φ b₀) (S.toModel φ) j c p → RelP (φ η₀) (φ b₀) (S'.toModel φ) 0 c p
  | 0, S, S', qs, h, _, _, c, p, hr => by
    simp only [primRounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact hr
  | j + 1, S, S', qs, h, hg, hQ, c, p, hr => by
    simp only [primRounds] at h
    split at h
    · cases h
    rename_i a qs₀ ha
    split_ifs at h with hc
    obtain ⟨⟨S'', r⟩, hrest, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hg₀ : ∀ q ∈ qs₀, Good q := fun q hq => hg q (List.mem_append_left _ hq)
    have hgr : ∀ q ∈ r, Good q := fun q hq => hg q (List.mem_append_right _ hq)
    have hq : (S.toModel φ).query j = fun l => φ ((S.Q l).coeff j) := toModel_query φ S j
    have hchk : (ParamRdeAns.map φ a).Check (φ b₀) ((S.toModel φ).query j) := by
      rw [hq]
      exact (ParamRdeAns.check_map_iff φ hD _ _ a).mpr ((ansCheckX_iff _ _ _).mp hc)
    have hsp : (ParamRdeAns.map φ a).Spans (φ b₀) ((S.toModel φ).query j) := by
      rw [hq]
      exact hbelow _ _ _ a qs₀ ha hg₀
    obtain ⟨hiff, hdeg⟩ := primRound (φ η₀) (φ b₀) (S.toModel φ) j (ParamRdeAns.map φ a)
      (fun l => by exact_mod_cast hQ l) hchk hsp
    rw [← LStateX.next_agree] at hiff hdeg
    exact primRounds_fwd φ hD η₀ b₀ below Good hbelow j _ S'' r hrest hgr hdeg c p
      ((hiff c p).mp hr)

end Risch.P11b
