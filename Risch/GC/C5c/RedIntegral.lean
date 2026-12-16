import Risch.GC.C5c.RedBasic

/-!
# ADR 0065 C5c-3: `goodRedC` gives `p`-integral data, reduced coefficientwise

C5a's reductions (`redRat`, `redP`, `redL`, `redM`, `redM3`, `redB`, `redC`, `redMC`) succeed exactly on `p`-integral
data, and then they are C5a's `rc` maps (`redP_eq`, `redB_eq`, …). Here, the converse: a successful reduction means
the data is integral (`IC`, `IB`, `I3` on the multiplication table). So `goodRedC p` gives the integrality behind the
lattice `⊕ ℤ_(p)[x]·wᵢ` being a ring (HC2), with the reduced basis and table the `rc` images.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime]

lemma mapM_isSome {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' → ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | a :: l, l', h, x, hx => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, l'', hl'', -⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y, hy⟩
    · exact mapM_isSome f l l'' hl'' x hx

lemma mem_Zq_of_redRat {r : ℚ} {y : ZMod q} (h : redRat q r = some y) : r ∈ Zq q := by
  unfold redRat at h
  split_ifs at h with h0
  exact (mem_Zq q).2 h0

lemma mem_PI_of_redP {a : Poly ℚ} {y : Poly (ZMod q)} (h : redP q a = some y) : a ∈ PI q := by
  unfold redP at h
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
  obtain ⟨cs, hcs, -⟩ := h
  refine mem_PI_of_coeff q fun i => ?_
  by_cases hi : i ≤ a.natDegree
  · obtain ⟨y', hy'⟩ := mapM_isSome (redRat q) _ cs hcs (a.coeff i)
      (List.mem_map.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩)
    rw [← CPolynomial.coeff_toPoly]
    exact mem_Zq_of_redRat q hy'
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)]
    exact (Zq q).zero_mem

lemma IL_of_redL {l : List (Poly ℚ)} {l' : List (Poly (ZMod q))} (h : redL q l = some l') : IL q l := fun x hx => by
  obtain ⟨y, hy⟩ := mapM_isSome (redP q) l l' h x hx
  exact mem_PI_of_redP q hy

lemma IM_of_redM {A : Mat ℚ} {A' : Mat (ZMod q)} (h : redM q A = some A') : IM q A := fun r hr => by
  obtain ⟨y, hy⟩ := mapM_isSome (redL q) A A' h r hr
  exact IL_of_redL q hy

lemma I3_of_redM3 {T : List (Mat ℚ)} {T' : List (Mat (ZMod q))} (h : redM3 q T = some T') : I3 q T := fun A hA => by
  obtain ⟨y, hy⟩ := mapM_isSome (redM q) T T' h A hA
  exact IM_of_redM q hy

lemma redMC_m {c : MaxCert ℚ} {c' : MaxCert (ZMod q)} (h : redMC q c = some c') : redM3 q c.m = some c'.m := by
  unfold redMC at h
  repeat (first | (rw [Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h) | (rw [Option.bind_eq_bind] at h))
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  assumption

lemma redB_parts {B : OrderBasis ℚ} {B' : OrderBasis (ZMod q)} (h : redB q B = some B') : IB q B ∧ B' = rcB q B := by
  have hI : IB q B := by
    unfold redB at h
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, d, hd, -⟩ := h
    exact ⟨IM_of_redM q hn, IL_of_redL q hd⟩
  refine ⟨hI, ?_⟩
  rw [redB_eq q hI] at h
  exact (Option.some.inj h).symm

lemma redC_parts {C : Curve ℚ} {C' : Curve (ZMod q)} (h : redC q C = some C') : IC q C ∧ C' = rcC q C := by
  have hI : IC q C := by
    unfold redC at h
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
    obtain ⟨l, hl, -⟩ := h
    exact IL_of_redL q hl
  refine ⟨hI, ?_⟩
  rw [redC_eq q hI] at h
  exact (Option.some.inj h).symm

/-- **What `goodRedC` gives**: the curve, both bases and both multiplication tables are `p`-integral, and the reduced
curve and bases are their `rc` images mapped to `𝔽̄_p`. -/
theorem goodRedC_integral {C : Curve ℚ} {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (h : goodRedC q C B mc Bi mci δ = true) :
    IC q C ∧ IB q B ∧ IB q Bi ∧ I3 q mc.m ∧ I3 q mci.m ∧
      redCurve q C = CM.mapC (algebraMap (ZMod q) (Kbar q)) (rcC q C) ∧
      redBasis q B = CM.mapB (algebraMap (ZMod q) (Kbar q)) (rcB q B) ∧
      redBasis q Bi = CM.mapB (algebraMap (ZMod q) (Kbar q)) (rcB q Bi) := by
  unfold goodRedC at h
  rcases hC : redC q C with _ | C' <;> rcases hB : redB q B with _ | B' <;> rcases hmc : redMC q mc with _ | mc' <;>
    rcases hBi : redB q Bi with _ | Bi' <;> rcases hmci : redMC q mci with _ | mci' <;>
    simp only [hC, hB, hmc, hBi, hmci, reduceCtorEq] at h
  obtain ⟨hIC, rfl⟩ := redC_parts q hC
  obtain ⟨hIB, rfl⟩ := redB_parts q hB
  obtain ⟨hIBi, rfl⟩ := redB_parts q hBi
  refine ⟨hIC, hIB, hIBi, I3_of_redM3 q (redMC_m q hmc), I3_of_redM3 q (redMC_m q hmci), ?_, ?_, ?_⟩
  · simp only [redCurve, hC]
  · simp only [redBasis, hB]
  · simp only [redBasis, hBi]

end Risch.GC.C5c
