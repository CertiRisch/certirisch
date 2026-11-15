import Risch.JacK.FinPart
import Risch.JacK.Precision

/-!
# ADR 0027 K6 (F9): `finPart` succeeds at a precise enough embedding

`finPart_isSome`: if every coefficient of the monic `u`, and every coefficient scaled by
`p^{−v}` for each coefficient valuation `v`, is read precisely at `e` (`PrecAt`), then `finPart e u`
returns a value (whose meaning is `finPart_spec`).
-/

open Polynomial Valued

namespace Risch.JacK

open Risch Risch.Tor Risch.Jac CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

lemma mapM_isSome {α β : Type*} (f : α → Option β) :
    ∀ l : List α, (∀ x ∈ l, ∃ y, f x = some y) → ∃ r, l.mapM f = some r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨r, hr⟩ := mapM_isSome f l fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨b :: r, by simp [List.mapM_cons, hb, hr]⟩

section AtE

variable {d : ℚ} [Fact (¬ IsSquare d)] {e : PEmb} [he : Fact (Nat.Prime e.p)]

local notation "𝕂" => PadicAlgCl e.p

/-- `z` is read precisely at `e`. -/
def PrecAt (e : PEmb) [Fact (Nat.Prime e.p)] (σ : QF d →+* PadicAlgCl e.p) (z : QF d) : Prop :=
  AgreesAt σ e z ∧ (z.im = 0 ∨ (1 ≤ vq e.p z.im + e.k ∧
    (z ≠ 0 → ‖((z.im : ℚ) : PadicAlgCl e.p)‖ * (e.p : ℝ) ^ (-(e.k : ℤ)) < ‖σ z‖)))

/-- **`finPart` succeeds** when its inputs are read precisely. -/
theorem finPart_isSome {u : Poly (QF d)} (hmon : u.leadingCoeff = 1) (σ : QF d →+* 𝕂)
    (hc : ∀ j, PrecAt e σ (u.coeff j))
    (hs : ∀ j (v : ℤ), (∃ i, u.coeff i ≠ 0 ∧ ‖σ (u.coeff i)‖ = (e.p : ℝ) ^ (-v)) →
      PrecAt e σ (u.coeff j * (((e.p : ℚ) ^ (-v) : ℚ) : QF d))) :
    ∃ r, finPart e u = some r := by
  have hp1 : (1 : ℝ) < e.p := by exact_mod_cast he.out.one_lt
  set cs := coeffs u
  have hcs : ∀ j, cs.getD j 0 = u.coeff j := coeffs_getD u
  set L := (List.range cs.length).filter (fun j => cs.getD j 0 ≠ 0)
  set f1 := fun j => (vEmb e (cs.getD j 0)).map fun v => (j, v)
  obtain ⟨vs, hvs⟩ := mapM_isSome f1 L fun j hj => by
    have hne : u.coeff j ≠ 0 := by
      have := (List.mem_filter.1 hj).2
      rwa [decide_eq_true_eq, hcs] at this
    obtain ⟨v, hv, -⟩ := vEmb_eq_some σ hne (hc j).1
      ((hc j).2.imp id fun h => h.2 hne)
    exact ⟨(j, v), by simp only [f1, hcs, hv, Option.map_some]⟩
  -- the entries of `vs` are valuations of nonzero coefficients
  obtain ⟨hvs1, -⟩ := mapM_some_mem _ _ _ hvs
  have hent : ∀ jv ∈ vs, u.coeff jv.1 ≠ 0 ∧ ‖σ (u.coeff jv.1)‖ = (e.p : ℝ) ^ (-jv.2) := by
    intro jv hjv
    obtain ⟨j, hj, hf⟩ := hvs1 jv hjv
    have hne : u.coeff j ≠ 0 := by
      have := (List.mem_filter.1 hj).2
      rwa [decide_eq_true_eq, hcs] at this
    simp only [f1, hcs] at hf
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hf
    obtain ⟨v', hv', hn⟩ := vEmb_eq_some σ hne (hc j).1 ((hc j).2.imp id fun h => h.2 hne)
    rw [hv] at hv'
    cases hv'
    exact ⟨hne, hn⟩
  have hcov : ∀ j, u.coeff j ≠ 0 → ∃ v, (j, v) ∈ vs ∧ ‖σ (u.coeff j)‖ = (e.p : ℝ) ^ (-v) := by
    intro j hj
    have hjn : j ≤ u.natDegree := by
      by_contra hlt
      apply hj
      rw [CPolynomial.coeff_toPoly]
      exact coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)
    obtain ⟨-, h2⟩ := mapM_some_mem _ _ _ hvs
    obtain ⟨y, hy, hf⟩ := h2 j (List.mem_filter.2 ⟨List.mem_range.2 (by
      rw [coeffs_length]; omega), by rw [decide_eq_true_eq, hcs]; exact hj⟩)
    simp only [f1, hcs] at hf
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hf
    exact ⟨v, hy, (hent _ hy).2⟩
  set vmin := (vs.map Prod.snd).foldl min (vq e.p 1)
  obtain ⟨hmin0, hminle⟩ := foldl_min_le (vs.map Prod.snd) (vq e.p 1)
  have hvq1 : vq e.p 1 = 0 := by rw [vq_eq]; simp
  have hlc : u.coeff u.natDegree = 1 := hmon
  have hσ1 : ‖σ (u.coeff u.natDegree)‖ = (e.p : ℝ) ^ (-(0 : ℤ)) := by simp [hlc]
  -- `vmin` is a valuation of a nonzero coefficient
  have hvmin : ∃ i, u.coeff i ≠ 0 ∧ ‖σ (u.coeff i)‖ = (e.p : ℝ) ^ (-vmin) := by
    rcases foldl_min_mem (vs.map Prod.snd) (vq e.p 1) with h0 | hm
    · refine ⟨u.natDegree, by rw [hlc]; exact one_ne_zero, ?_⟩
      rw [hσ1]; simp only [vmin, h0, hvq1]
    · obtain ⟨jv, hjv, hjv2⟩ := List.mem_map.1 hm
      exact ⟨jv.1, (hent jv hjv).1, by rw [(hent jv hjv).2, hjv2]⟩
  set j0 := ((vs.filter fun jv => decide (jv.2 = vmin)).foldl (fun acc jv => max acc jv.1) 0)
  set f2 := fun j => redEmb e (cs.getD j 0 * (((e.p : ℚ) ^ (-vmin) : ℚ) : QF d))
  obtain ⟨red, hred⟩ := mapM_isSome f2 (List.range (j0 + 1)) fun j _ => by
    simp only [f2, hcs]
    have hP := hs j vmin hvmin
    refine redEmb_isSome σ hP.1 ?_ (hP.2.imp id fun h => h.1)
    rw [map_mul, map_ratCast, norm_mul, norm_p_zpow, neg_neg]
    by_cases hz : u.coeff j = 0
    · rw [hz, map_zero, norm_zero, zero_mul]; exact zero_le_one
    · obtain ⟨v, hv, hn⟩ := hcov j hz
      rw [hn, ← zpow_add₀ (by positivity)]
      refine zpow_le_one_of_nonpos₀ hp1.le ?_
      have := hminle v (List.mem_map.2 ⟨_, hv, rfl⟩)
      omega
  refine ⟨(j0, monicize (ofList red)), ?_⟩
  unfold finPart
  simp only [Option.bind_eq_bind, Option.pure_def]
  simp only [f1, L, cs] at hvs
  rw [hvs, Option.bind_some]
  simp only [f2, j0, vmin, cs] at hred
  rw [hred, Option.bind_some]

end AtE

end Risch.JacK
