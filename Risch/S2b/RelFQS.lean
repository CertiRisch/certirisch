import Risch.S2b.FreeLift
import Risch.TB.RelFQ

/-!
# S2b: `hrel` for `cfFQ` (known debt 27, the restart alternative)

ADR 0051, the restart alternative (2026-12-09): `relC` commutes with the re-basing on a ledger whose
log entries are prefix-independent and nonzero (`LogFr`), by `relC_map` with `logRel`'s soundness
and completeness (`logRelOK_FQ`) and `FQ`'s roots of unity.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.TB Risch.FF

variable {K : Type} [Field K] [CharZero K]

/-- `relP` as a product over `Fin`. -/
theorem relP_eq_prod : ∀ (lg : List (ℕ × K)) (m : List ℤ), m.length = lg.length →
    relP lg m = ∏ j : Fin (lg.map (·.2)).length, (lg.map (·.2)).get j ^ m.getD j 0
  | [], [], _ => by simp [relP]
  | p :: lg, z :: m, h => by
    rw [relP_cons, relP_eq_prod lg m (by simpa using h)]
    have hl : (lg.map (·.2)).length + 1 = ((p :: lg).map (·.2)).length := by simp
    rw [← Fin.prod_congr' (fun j => ((p :: lg).map (·.2)).get j ^ (z :: m).getD j 0) hl,
      Fin.prod_univ_succ]
    rfl

/-- The product over `bs ++ [κ]`: the last factor apart. -/
theorem prod_append_single (bs : List K) (κ : K) (m : Fin (bs ++ [κ]).length → ℤ) :
    ∏ i, (bs ++ [κ]).get i ^ m i =
      (∏ j : Fin bs.length, bs.get j ^ m ⟨j, by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt j.isLt⟩) * κ ^ m ⟨bs.length, by simp⟩ := by
  have hl : (bs ++ [κ]).length = bs.length + 1 := by simp
  rw [← Fin.prod_congr' (fun i => (bs ++ [κ]).get i ^ m i) hl.symm, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [List.getElem_append_left j.isLt]
    rfl
  · simp
    rfl


theorem relP_zipmap (lg : List (ℕ × K)) (m : List ℤ) :
    ((lg.map (·.2)).zip m).foldr (fun bm acc => zpowB bm.1 bm.2 * acc) 1 = relP lg m := by
  simp [relP, List.zip_map_left, List.foldr_map]

/-- **`hrel` for `cfFQ`** (the log entries prefix-independent and nonzero). -/
theorem hrel_FQ (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) (k J : ℕ)
    (fd : List (ℕ × ℕ)) (L : List (LedgerE (FQ (k + J))))
    (hlf : PrefInd (logBs L) ∧ ∀ x ∈ logBs L, x ≠ 0) (κ0 : FQ (k + J)) :
    relC (cfFQ rep k J) ((lgOf L).map fun p => (p.1, rebaseMap (cfFQ rep k J) fd p.2))
        (rebaseMap (cfFQ rep k J) fd κ0) = relC (cfFQ rep k J) (lgOf L) κ0 := by
  obtain ⟨f, hf⟩ := rebaseMap_hom (cf := cfFQ rep k J) (h := rebaseLawful_cfFQ rep k J) fd
  have hinj : Function.Injective f := by
    rw [hf]; exact rebaseMap_injective (cf := cfFQ rep k J) (h := rebaseLawful_cfFQ rep k J) fd
  have hok := logRelOK_FQ rep hrep k J
  have hbs : (lgOf L).map (·.2) = logBs L := logBs_zipIdx L 0
  rw [← hf]
  refine relC_map (cfFQ rep k J) f hinj (fun s n hn h => FQ.rootOfUnity hn h) ?_ ?_ (lgOf L) ?_ ?_ κ0
  · intro lg κ N m h
    obtain ⟨h1, h2, h3⟩ := hok.1 _ κ N m h
    exact ⟨h1, by simpa using h2, by rw [← npowB_eq, h3, relP_zipmap]⟩
  · intro lg κ hb hκ hnone N m hN hl heq
    set bs := lg.map (·.2)
    have hnz : ∀ x ∈ bs ++ [κ], x ≠ 0 := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact hb p hp
      · rw [List.mem_singleton.1 hx]; exact hκ
    have hlast := hok.2 bs κ hnone hnz
      (fun i => if i.1 < bs.length then -(m.getD i 0) else (N : ℤ)) (by
        rw [prod_append_single]
        simp only [Fin.is_lt, if_true, lt_irrefl, if_false, zpow_neg, Finset.prod_inv_distrib]
        rw [← relP_eq_prod lg m hl, zpow_natCast, mul_pow, inv_pow, ← pow_mul, mul_comm N 2, heq]
        exact inv_mul_cancel₀ (pow_ne_zero _ (relP_ne_zero lg m hb)))
    simp only [lt_irrefl, if_false, Nat.cast_eq_zero] at hlast
    omega
  · intro p hp
    have : p.2 ∈ logBs L := by rw [← hbs]; exact List.mem_map_of_mem hp
    exact hlf.2 _ this
  · intro m1 m2 hl1 hl2 heq
    have hind := hlf.1.indep
    rw [← hbs] at hind
    have hd := hind (fun j => m1.getD j 0 - m2.getD j 0) (by
      have hn : relP (lgOf L) m2 ≠ 0 := relP_ne_zero _ _ (fun p hp => hlf.2 _ (by
        rw [← hbs]; exact List.mem_map_of_mem hp))
      have hne : ∀ j : Fin ((lgOf L).map (·.2)).length, ((lgOf L).map (·.2)).get j ≠ 0 := fun j =>
        hlf.2 _ (by rw [← hbs]; exact List.get_mem _ _)
      have hprod : ∏ j : Fin ((lgOf L).map (·.2)).length,
          ((lgOf L).map (·.2)).get j ^ (m1.getD j 0 - m2.getD j 0) =
          (∏ j : Fin ((lgOf L).map (·.2)).length, ((lgOf L).map (·.2)).get j ^ m1.getD j 0) /
            ∏ j : Fin ((lgOf L).map (·.2)).length, ((lgOf L).map (·.2)).get j ^ m2.getD j 0 := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun j _ => zpow_sub₀ (hne j) _ _
      rw [hprod, ← relP_eq_prod _ _ hl1, ← relP_eq_prod _ _ hl2, div_pow, heq, div_self (pow_ne_zero _ hn)])
    apply List.ext_getElem (by rw [hl1, hl2])
    intro i h1 h2
    have := congrFun hd ⟨i, by simpa [← hl1] using h1⟩
    simp only [Pi.zero_apply, sub_eq_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some] at this
    exact this

end Risch.S2b
