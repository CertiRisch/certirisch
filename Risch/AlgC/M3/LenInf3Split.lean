import Risch.AlgC.M3.ResDivNF3Basic
import Risch.AlgC.M3.LenInf3
import Risch.AlgC.M2.RB.PrinKInfVal

/-!
# ADR 0060 S6a, call-site item (a): `lenInf3` on the split witnesses over `Kᵢ`

The R-B path's prime search (`primeRBS3`) needs `lenInf3` on `resDivNFU3'`'s support over `Kᵢ`. Its places at
infinity are `b2_H`'s base changes (`PlaceWK.bcAt`) of `fibreInfOf3`'s places, and `bcAt` maps `ys` coefficientwise,
so each keeps its ℚ-place's `#ys = infN3`, which exceeds `r'` (`lenInf3_fibreInfOf3`); `mapP` keeps `deg f`.
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2

/-- `resDivOf3`'s fibre at infinity is `fibreInfOf3`'s. -/
lemma resDivOf3_inf (F : FactorDeliverable) (inp : AlgInput) : (resDivOf3 F inp).2.1.inf = fibreInfOf3 inp.C := rfl

/-- **Call-site item (a).** `resDivNFU3'`'s support over `Kᵢ` passes `lenInf3`. -/
theorem lenInf3_resDivNFU3 (F : FactorDeliverable) (inp : AlgInput) (i : ℕ)
    [Fact (Irreducible (resField3 inp i).poly)] (h : kumSqf inp.C = true) {f : PQ} (hf : superF inp.C = some f) :
    lenInf3 inp.C.n (resDivNFU3' F inp i).2.1 (mapP f) = true := by
  have hQ := lenInf3_fibreInfOf3 h hf (resDivOf3 F inp).2.1.fins
  unfold lenInf3 at hQ ⊢
  rw [List.all_eq_true] at hQ ⊢
  intro w hw
  rw [resDivNFU3'_inf] at hw
  simp only [List.mem_map] at hw
  obtain ⟨pr, hpr, rfl⟩ := hw
  simp only [b2_H, List.mem_flatMap, List.mem_map, List.mem_filter] at hpr
  obtain ⟨p, hp, μk, -, rfl⟩ := hpr
  have hp1 : p.1 ∈ (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.places := (List.of_mem_zip hp).1
  have := hQ p.1 (by
    simpa [Risch.GC.K.WSupp.toK, resDivOf3_inf] using hp1)
  simp only [decide_eq_true_eq, PlaceWK.bcAt, List.length_map, natDegree_mapP] at this ⊢
  exact this

/-- The same for the cached core the run calls. -/
theorem lenInf3_resDivNFC3 (F : FactorDeliverable) (inp : AlgInput) (i : ℕ)
    [Fact (Irreducible (resField3 inp i).poly)] (h : kumSqf inp.C = true) {f : PQ} (hf : superF inp.C = some f) :
    lenInf3 inp.C.n (resDivNFC3 F inp i).2.1 (mapP f) = true := by
  rw [resDivNFC3_eq]; exact lenInf3_resDivNFU3 F inp i h hf

end Risch.AlgC.M3

/-! ## Call-site item (b): the run's precision covers every coordinate's `precNK3` -/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2

theorem le_foldl_max_map {α : Type*} (g : α → ℕ) : ∀ (l : List α) (a : ℕ),
    a ≤ (l.map g).foldl max a ∧ ∀ x ∈ l, g x ≤ (l.map g).foldl max a
  | [], a => ⟨le_rfl, by simp⟩
  | x :: l, a => by
    obtain ⟨h1, h2⟩ := le_foldl_max_map g l (max a (g x))
    simp only [List.map_cons, List.foldl_cons]
    refine ⟨(le_max_left _ _).trans h1, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact (le_max_right _ _).trans h1
    · exact h2 y hy

/-- **Call-site item (b).** The R-B factor's precision (the largest `precNK3` over the scaled coordinates, over
`Kᵢ`'s base-changed curve) is at least each coordinate's `precNK3` for the ℚ curve's `n` and `E`. -/
theorem precNK3_le_run {K : Type} [Field K] [DecidableEq K] [CharZero K] (C₀ : Curve) (N : ℤ)
    (ds : List (ℕ × Mults)) (gd : ℕ × Mults) (hgd : gd ∈ ds) :
    precNK3 C₀.n C₀.infExp (M1.Mults.smul N gd.2) ≤
      (ds.map fun gd => precNK3 (C₀.baseChange K).n (C₀.baseChange K).infExp (M1.Mults.smul N gd.2)).foldl max 0 := by
  have := (le_foldl_max_map (fun gd => precNK3 (C₀.baseChange K).n (C₀.baseChange K).infExp (M1.Mults.smul N gd.2))
    ds 0).2 gd hgd
  have hn : (C₀.baseChange K).n = C₀.n := rfl
  have he : (C₀.baseChange K).infExp = C₀.infExp := infExp_bc C₀
  calc precNK3 C₀.n C₀.infExp (M1.Mults.smul N gd.2)
      = precNK3 (C₀.baseChange K).n (C₀.baseChange K).infExp (M1.Mults.smul N gd.2) := by rw [hn, he]
    _ ≤ _ := this

end Risch.AlgC.M3
