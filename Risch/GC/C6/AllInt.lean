import Risch.GC.C6.Search

/-!
# ADR 0065 C6-7a: `AllInt` is "every reduction is `some`" (the lead's note 1, 2026-12-16)

S1's `AllInt` (the generic integrality predicates at `RedData.ofPrime`) holds iff every reduction `redCK`, `redBK`,
`redMCK` succeeds, which was §22.2's draft text. So §22.7's departure changes the form, not the meaning.
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Risch.GC.K

namespace Risch.GC.C6

local notation "tp" => CPolynomial.toPoly

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

lemma mapM_isSome {α β : Type*} (f : α → Option β) : ∀ l : List α, (l.mapM f).isSome → ∀ x ∈ l, (f x).isSome
  | [], _, x, hx => absurd hx List.not_mem_nil
  | a :: l, h, x, hx => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.pure_def] at h
    rcases hfa : f a with _ | b
    · rw [hfa] at h; simp at h
    · rw [hfa] at h
      simp only [Option.bind_some] at h
      rcases hml : l.mapM f with _ | bs
      · rw [hml] at h; simp at h
      · rcases List.mem_cons.1 hx with rfl | hx
        · rw [hfa]; rfl
        · exact mapM_isSome f l (by rw [hml]; rfl) x hx

lemma mem_S_of_redRatG {r : K} (h : (redRatG q r).isSome) : r ∈ q.S := by
  unfold redRatG at h
  split_ifs at h with hr
  · exact (q.isIn_iff r).1 hr
  · simp at h

lemma mem_PI_of_redPG {a : Poly K} (h : (redPG q a).isSome) : a ∈ PI q := by
  unfold redPG at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  rcases hm : ((List.range (a.natDegree + 1)).map a.coeff).mapM (redRatG q) with _ | cs
  · rw [hm] at h; simp at h
  · have hall := mapM_isSome (redRatG q) _ (by rw [hm]; rfl)
    refine mem_PI_of_coeff q fun i => ?_
    rw [← CPolynomial.coeff_toPoly]
    by_cases hi : i ≤ a.natDegree
    · exact mem_S_of_redRatG q (hall _ (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩))
    · rw [CPolynomial.coeff_toPoly, Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [← CPolynomial.natDegree_toPoly]; omega)]
      exact q.S.zero_mem

lemma IL_of_redLG {l : List (Poly K)} (h : (redLG q l).isSome) : IL q l := fun x hx =>
  mem_PI_of_redPG q (mapM_isSome _ l h x hx)

lemma IM_of_redMG {A : Mat K} (h : (redMG q A).isSome) : IM q A := fun r hr =>
  IL_of_redLG q (mapM_isSome _ A h r hr)

lemma I3_of_redM3G {T : List (Mat K)} (h : (redM3G q T).isSome) : I3 q T := fun A hA =>
  IM_of_redMG q (mapM_isSome _ T h A hA)

lemma isSome_bind {α β : Type*} {o : Option α} {f : α → Option β} (h : (o.bind f).isSome) :
    o.isSome ∧ ∀ a, o = some a → (f a).isSome := by
  rcases o with _ | a
  · simp at h
  · exact ⟨rfl, fun b hb => by cases hb; exact h⟩

lemma IC_of_redCG {C : Curve K} (h : (redCG q C).isSome) : IC q C := by
  unfold redCG at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  exact IL_of_redLG q (isSome_bind h).1

lemma IB_of_redBG {B : OrderBasis K} (h : (redBG q B).isSome) : IB q B := by
  unfold redBG at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  obtain ⟨h1, h2⟩ := isSome_bind h
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 h1
  exact ⟨IM_of_redMG q h1, IL_of_redLG q (isSome_bind (h2 m hm)).1⟩

lemma IMC_of_redMCG {c : MaxCert K} (h : (redMCG q c).isSome) : IMC q c := by
  unfold redMCG at h
  -- peel the binds in order: each one is `some`
  have step : ∀ {α : Type} {o : Option α} {f : α → Option (MaxCert Fk)}, (o.bind f).isSome →
      o.isSome ∧ ∃ a, o = some a ∧ (f a).isSome := fun h => by
    obtain ⟨h1, h2⟩ := isSome_bind h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h1
    exact ⟨h1, a, ha, h2 a ha⟩
  obtain ⟨s1, _, _, h⟩ := step h
  obtain ⟨s2, _, _, h⟩ := step h
  obtain ⟨s3, _, _, h⟩ := step h
  obtain ⟨s4, _, _, h⟩ := step h
  obtain ⟨s5, _, _, h⟩ := step h
  obtain ⟨s6, _, _, h⟩ := step h
  obtain ⟨s7, _, _, h⟩ := step h
  obtain ⟨s8, _, _, h⟩ := step h
  obtain ⟨s9, _, _, h⟩ := step h
  obtain ⟨s10, _, _, h⟩ := step h
  obtain ⟨s11, _, _, h⟩ := step h
  obtain ⟨s12, _, _, h⟩ := step h
  obtain ⟨s13, _, _, h⟩ := step h
  obtain ⟨s14, _, _, h⟩ := step h
  obtain ⟨s15, _, _, h⟩ := step h
  obtain ⟨s16, _, _, h⟩ := step h
  obtain ⟨s17, _, _, h⟩ := step h
  obtain ⟨s18, _, _, h⟩ := step h
  obtain ⟨s19, _, _, h⟩ := step h
  obtain ⟨s20, _, _, h⟩ := step h
  obtain ⟨s21, _, _, h⟩ := step h
  obtain ⟨s22, _, _, h⟩ := step h
  obtain ⟨s23, _, _, -⟩ := step h
  exact ⟨IL_of_redLG q s1, I3_of_redM3G q s2, mem_PI_of_redPG q s3, mem_PI_of_redPG q s4, mem_PI_of_redPG q s5,
    mem_PI_of_redPG q s6, mem_PI_of_redPG q s7, mem_PI_of_redPG q s8, mem_PI_of_redPG q s9, mem_PI_of_redPG q s10,
    IM_of_redMG q s11, IM_of_redMG q s12, IM_of_redMG q s13, IL_of_redLG q s14, IL_of_redLG q s15,
    IL_of_redLG q s16, IL_of_redLG q s17, IL_of_redLG q s18, I3_of_redM3G q s19,
    fun T hT => I3_of_redM3G q (mapM_isSome _ c.chW s20 T hT), I3_of_redM3G q s21, IM_of_redMG q s22,
    IM_of_redMG q s23⟩

/-- **`AllInt` is "every reduction is `some`".** -/
theorem allInt_iff (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)
    (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) :
    AllInt R hR C B mc Bi mci ↔ (redCK R C).isSome ∧ (redBK R B).isSome ∧ (redMCK R mc).isSome ∧
      (redBK R Bi).isSome ∧ (redMCK R mci).isSome := by
  set q := RedData.ofPrime R hR
  have eC : ∀ C, redCK R C = redCG q C := fun C => rfl
  have eB : ∀ B, redBK R B = redBG q B := fun B => rfl
  have eM : ∀ c, redMCK R c = redMCG q c := fun c => rfl
  constructor
  · rintro ⟨hC, hB, hmc, hBi, hmci⟩
    rw [eC, eB, eM, eB, eM, redC_eq q hC, redB_eq q hB, redMC_eq q hmc, redB_eq q hBi, redMC_eq q hmci]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨hC, hB, hmc, hBi, hmci⟩
    rw [eC] at hC; rw [eB] at hB hBi; rw [eM] at hmc hmci
    exact ⟨IC_of_redCG q hC, IB_of_redBG q hB, IMC_of_redMCG q hmc, IB_of_redBG q hBi, IMC_of_redMCG q hmci⟩

end Risch.GC.C6
