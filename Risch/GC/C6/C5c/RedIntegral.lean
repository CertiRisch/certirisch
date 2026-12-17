import Risch.GC.C5c.RedIntegral
import Risch.GC.C6.C5c.RedBasic

/-!
# ADR 0065 C6-7c: `goodRedCK` gives `R`-integral data, reduced coefficientwise (C5c's `RedIntegral` over `K`)

The converse of C6-7a's `redC_eq`/`redB_eq` (any `RedData`): a successful reduction means integral data. With
`redCK R = redCG (RedData.ofPrime R hR)` this gives `goodRedC_integral` over `K`. `mapM_isSome` is C5c's.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open CompPoly Risch Risch.GC Risch.GC.C6 Risch.GC.C5c

local notation "tp" => CPolynomial.toPoly

section G

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

lemma mem_S_of_redRatG {r : K} {y : Fk} (h : redRatG q r = some y) : r ∈ q.S := by
  unfold redRatG at h
  split_ifs at h with h0
  exact (q.isIn_iff r).1 h0

lemma mem_PI_of_redPG {a : Poly K} {y : Poly Fk} (h : redPG q a = some y) : a ∈ PI q := by
  unfold redPG at h
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
  obtain ⟨cs, hcs, -⟩ := h
  refine mem_PI_of_coeff q fun i => ?_
  by_cases hi : i ≤ a.natDegree
  · obtain ⟨y', hy'⟩ := mapM_isSome (redRatG q) _ cs hcs (a.coeff i)
      (List.mem_map.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩)
    rw [← CPolynomial.coeff_toPoly]
    exact mem_S_of_redRatG q hy'
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)]
    exact q.S.zero_mem

lemma IL_of_redLG {l : List (Poly K)} {l' : List (Poly Fk)} (h : redLG q l = some l') : IL q l := fun x hx => by
  obtain ⟨y, hy⟩ := mapM_isSome (redPG q) l l' h x hx
  exact mem_PI_of_redPG q hy

lemma IM_of_redMG {A : Mat K} {A' : Mat Fk} (h : redMG q A = some A') : IM q A := fun r hr => by
  obtain ⟨y, hy⟩ := mapM_isSome (redLG q) A A' h r hr
  exact IL_of_redLG q hy

lemma I3_of_redM3G {T : List (Mat K)} {T' : List (Mat Fk)} (h : redM3G q T = some T') : I3 q T := fun A hA => by
  obtain ⟨y, hy⟩ := mapM_isSome (redMG q) T T' h A hA
  exact IM_of_redMG q hy

lemma redMCG_m {c : MaxCert K} {c' : MaxCert Fk} (h : redMCG q c = some c') : redM3G q c.m = some c'.m := by
  unfold redMCG at h
  repeat (first | (rw [Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h) | (rw [Option.bind_eq_bind] at h))
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  assumption

lemma redBG_parts {B : OrderBasis K} {B' : OrderBasis Fk} (h : redBG q B = some B') : IB q B ∧ B' = rcB q B := by
  have hI : IB q B := by
    unfold redBG at h
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, d, hd, -⟩ := h
    exact ⟨IM_of_redMG q hn, IL_of_redLG q hd⟩
  refine ⟨hI, ?_⟩
  rw [redB_eq q hI] at h
  exact (Option.some.inj h).symm

lemma redCG_parts {C : Curve K} {C' : Curve Fk} (h : redCG q C = some C') : IC q C ∧ C' = rcC q C := by
  have hI : IC q C := by
    unfold redCG at h
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
    obtain ⟨l, hl, -⟩ := h
    exact IL_of_redLG q hl
  refine ⟨hI, ?_⟩
  rw [redC_eq q hI] at h
  exact (Option.some.inj h).symm

end G

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
  {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

local notation "qR" => RedData.ofPrime R hR

lemma redPK_eq_G : redPK R = redPG qR := by funext a; rfl
lemma redLK_eq_G : redLK R = redLG qR := by funext l; simp only [redLK, redLG, redPK_eq_G hR]
lemma redMK_eq_G : redMK R = redMG qR := by funext m; simp only [redMK, redMG, redLK_eq_G hR]
lemma redM3K_eq_G : redM3K R = redM3G qR := by funext m; simp only [redM3K, redM3G, redMK_eq_G hR]
lemma redCK_eq_G (C : Curve K) : redCK R C = redCG qR C := by simp only [redCK, redCG, redLK_eq_G hR]
lemma redBK_eq_G (B : OrderBasis K) : redBK R B = redBG qR B := by
  simp only [redBK, redBG, redLK_eq_G hR, redMK_eq_G hR]
lemma redMCK_m {c : MaxCert K} {c' : MaxCert (ZMod R.p)} (h : redMCK R c = some c') : redM3K R c.m = some c'.m := by
  unfold redMCK at h
  repeat (first | (rw [Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h) | (rw [Option.bind_eq_bind] at h))
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  assumption

/-- **What `goodRedCK` gives**: the curve, both bases and both multiplication tables are `R`-integral, and the
reduced curve and bases are their `rc` images mapped to `𝔽̄_p`. -/
theorem goodRedC_integral {C : Curve K} {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (h : goodRedCK R C B mc Bi mci δ = true) :
    IC qR C ∧ IB qR B ∧ IB qR Bi ∧ I3 qR mc.m ∧ I3 qR mci.m ∧
      redCurveK R C = CM.mapC (algebraMap (ZMod R.p) (Kbar R.p)) (rcC qR C) ∧
      redBasisK R B = CM.mapB (algebraMap (ZMod R.p) (Kbar R.p)) (rcB qR B) ∧
      redBasisK R Bi = CM.mapB (algebraMap (ZMod R.p) (Kbar R.p)) (rcB qR Bi) := by
  unfold goodRedCK at h
  rcases hC : redCK R C with _ | C' <;> rcases hB : redBK R B with _ | B' <;> rcases hmc : redMCK R mc with _ | mc' <;>
    rcases hBi : redBK R Bi with _ | Bi' <;> rcases hmci : redMCK R mci with _ | mci' <;>
    simp only [hC, hB, hmc, hBi, hmci, reduceCtorEq] at h
  obtain ⟨hIC, hC'⟩ := redCG_parts qR (by rw [← redCK_eq_G hR]; exact hC)
  obtain ⟨hIB, hB'⟩ := redBG_parts qR (by rw [← redBK_eq_G hR]; exact hB)
  obtain ⟨hIBi, hBi'⟩ := redBG_parts qR (by rw [← redBK_eq_G hR]; exact hBi)
  refine ⟨hIC, hIB, hIBi, I3_of_redM3G qR (by rw [← redM3K_eq_G hR]; exact redMCK_m hmc),
    I3_of_redM3G qR (by rw [← redM3K_eq_G hR]; exact redMCK_m hmci), ?_, ?_, ?_⟩
  · simp only [redCurveK, hC, hC']
  · simp only [redBasisK, hB, hB']
  · simp only [redBasisK, hBi, hBi']

end Risch.GC.C5c.OverK
