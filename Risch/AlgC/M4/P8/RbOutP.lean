import Risch.AlgC.M4.P8.RbBranchP
import Risch.AlgC.M3.PathRBOut3

/-!
# ADR 0062 P8-S4 (part): what `rbFactorP`'s answers carry (M3's `PathRBOut3` on P)

* `ordRedP_pos`: an order found by `ordRedP` is `≥ 1`;
* `rbFactorP_ok`: an `ok m N gs us` answer has `m` from `resDivPK … 0`, `N ≥ 1`, `gs` the scales, and per coordinate
  `k` a `prinOfP` certificate on `supportPK` at one precision whose log argument is `us[k]`;
* `rbFactorP_notPrin`: a `notPrin` answer has a coordinate of nonzero degree, or the orders `Nₖ ∣ N`, a precision
  covering every coordinate, and a coordinate with no certificate at `N`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open CompPoly Risch.GC Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P7
  Risch.NumField

lemma ordRedP_pos {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (R : Risch.GC.K.DegOnePrime K) (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (fuel N : ℕ) (h : ordRedP R C s m fuel = some N) : 1 ≤ N := by
  unfold ordRedP at h
  split_ifs at h with hp
  haveI : Fact R.p.Prime := ⟨hp⟩
  exact (ordSearchP_some (p := R.p) _ _ _ _ _ fuel 1 N h).1

/-- **An `ok` answer.** -/
theorem rbFactorP_ok (inp : AlgInput) (hC : ClassP inp.C) (i : ℕ) [Fact (Irreducible (resFieldP inp i).poly)]
    {m N : ℕ} {gs : List ℕ} {us : List AElt} (hok : rbFactorP inp hC i = .ok m N gs us) :
    m = (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).1 ∧ 1 ≤ N ∧
    gs = (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.map scaleOf ∧
    us.length = (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.length ∧
    ∃ prec, ∀ k < (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.length, ∃ pc,
      prinOfP (inp.C.baseChange (NF (resFieldP inp i)))
        (supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp prec)
        (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))
          ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))) = some pc ∧
      us.getD k default = aeltOfK pc.u (piPow ((supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp
        prec).fins.map (·.π)) pc.aexp) := by
  unfold rbFactorP at hok
  dsimp only at hok
  set r := resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0 with hr
  set ds := r.2.2.map (fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)) with hds
  set Rp := primeRBP F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC with hRp
  set Nks := ds.map fun gd => ordRedP Rp (inp.C.baseChange (NF (resFieldP inp i))) r.2.1 gd.2
    (ordFuelP Rp.p (inp.C.baseChange (NF (resFieldP inp i))).n) with hNks
  set N' := (Nks.map (·.getD 1)).foldl Nat.lcm 1 with hN'
  set prec := (ds.map fun gd => precNPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp
    (Mults.smul (N' : ℤ) gd.2)).foldl max 0 with hprec
  set s' := supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp prec with hs'
  set us0 := ds.map fun gd => (prinOfP (inp.C.baseChange (NF (resFieldP inp i))) s' (Mults.smul (N' : ℤ) gd.2)).map
    fun pc => aeltOfK pc.u (piPow (s'.fins.map (·.π)) pc.aexp) with hus0
  split_ifs at hok with hdg hall hus
  simp only [RBOut.ok.injEq] at hok
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hok
  refine ⟨rfl, ?_, by simp only [ds, List.map_map]; rfl, by simp only [us0, ds, List.length_map], prec,
    fun k hk => ?_⟩
  · refine M2.foldl_lcm_pos _ 1 one_pos fun x hx => ?_
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
    rw [List.all_eq_true] at hall
    cases hN : o with
    | none => have := hall _ ho; simp [hN] at this
    | some n =>
      obtain ⟨d, -, hd⟩ := List.mem_map.1 ho
      rw [hN] at hd
      simpa using Nat.succ_le_iff.1 (ordRedP_pos _ _ _ _ _ n hd)
  · rw [List.all_eq_true] at hus
    have hkd : k < ds.length := by simpa [ds] using hk
    have hsome := hus _ (List.getElem_mem (l := us0) (by simpa [us0] using hkd))
    simp only [us0, List.getElem_map, ds] at hsome
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨pc, hpc, rfl⟩ := Option.map_eq_some_iff.1 hu
    refine ⟨pc, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ hk]; exact hpc
    · rw [List.getD_eq_getElem _ _ (by simpa [us0, ds] using hk)]
      simp only [us0, ds, List.getElem_map, hu, Option.getD_some]
      rfl

/-- **A `notPrin` answer**: a coordinate of nonzero degree; or every coordinate has an order `Nₖ ∣ N`, the precision
covers every coordinate, and some coordinate has no certificate at `N`. -/
theorem rbFactorP_notPrin (inp : AlgInput) (hC : ClassP inp.C) (i : ℕ) [Fact (Irreducible (resFieldP inp i).poly)]
    (hnp : rbFactorP inp hC i = .notPrin) :
    (∃ k < (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.length,
      degWK (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.1
        (divMults (scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))
          ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default)) ≠ 0) ∨
    ∃ N prec : ℕ, 1 ≤ N ∧
      (∀ k < (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.length, ∃ Nk,
        ordRedP (primeRBP F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC)
          (inp.C.baseChange (NF (resFieldP inp i))) (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.1
          (divMults (scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))
            ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))
          (ordFuelP (primeRBP F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC).p
            (inp.C.baseChange (NF (resFieldP inp i))).n) = some Nk ∧ Nk ∣ N ∧
        precNPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp
          (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))
            ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))) ≤ prec) ∧
      ∃ k < (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.length,
        prinOfP (inp.C.baseChange (NF (resFieldP inp i)))
          (supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp prec)
          (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))
            ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))) = none := by
  unfold rbFactorP at hnp
  dsimp only at hnp
  set r := resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0 with hr
  set ds := r.2.2.map (fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)) with hds
  set Rp := primeRBP F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC with hRp
  set Nks := ds.map fun gd => ordRedP Rp (inp.C.baseChange (NF (resFieldP inp i))) r.2.1 gd.2
    (ordFuelP Rp.p (inp.C.baseChange (NF (resFieldP inp i))).n) with hNks
  set N := (Nks.map (·.getD 1)).foldl Nat.lcm 1 with hN
  set prec := (ds.map fun gd => precNPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp
    (Mults.smul (N : ℤ) gd.2)).foldl max 0 with hprec
  set s' := supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp prec with hs'
  set us0 := ds.map fun gd => (prinOfP (inp.C.baseChange (NF (resFieldP inp i))) s' (Mults.smul (N : ℤ) gd.2)).map
    fun pc => aeltOfK pc.u (piPow (s'.fins.map (·.π)) pc.aexp) with hus0
  split_ifs at hnp with hdg hall hus
  · left
    obtain ⟨gd, hgd, hne⟩ := List.any_eq_true.1 hdg
    obtain ⟨Δ, hΔ, rfl⟩ := List.mem_map.1 hgd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hΔ
    refine ⟨k, hk, ?_⟩
    rw [List.getD_eq_getElem _ _ hk]
    simpa using hne
  right
  refine ⟨N, prec, ?_, fun k hk => ?_, ?_⟩
  · refine M2.foldl_lcm_pos _ 1 one_pos fun x hx => ?_
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
    rw [List.all_eq_true] at hall
    cases hN : o with
    | none => have := hall _ ho; simp [hN] at this
    | some n =>
      obtain ⟨d, -, hd⟩ := List.mem_map.1 ho
      rw [hN] at hd
      simpa using Nat.succ_le_iff.1 (ordRedP_pos _ _ _ _ _ n hd)
  · rw [List.all_eq_true] at hall
    have hkd : k < Nks.length := by simpa [Nks, ds] using hk
    have hsome := hall _ (List.getElem_mem hkd)
    obtain ⟨Nk, hNk⟩ := Option.isSome_iff_exists.1 hsome
    refine ⟨Nk, ?_, ?_, ?_⟩
    · simp only [Nks, ds, List.getElem_map] at hNk
      rw [List.getD_eq_getElem _ _ hk]; exact hNk
    · refine (M3.dvd_foldl_lcm _ 1).2 _ (List.mem_map.2 ⟨_, List.getElem_mem hkd, ?_⟩)
      rw [hNk]; rfl
    · have hmem : precNPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp (Mults.smul (N : ℤ) (ds[k]'(by simpa [ds] using hk)).2) ∈
          ds.map fun gd => precNPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp (Mults.smul (N : ℤ) gd.2) := List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩
      have := le_foldl_max_of_mem _ 0 _ hmem
      have e : (ds[k]'(by simpa [ds] using hk)).2 = divMults (scaleOf (r.2.2[k])) (r.2.2[k]) := by
        simp only [ds, List.getElem_map]
      rw [e] at this
      rw [List.getD_eq_getElem _ _ hk]
      exact this
  · rw [List.all_eq_true] at hus
    push Not at hus
    obtain ⟨o, ho, hno⟩ := hus
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
    have hk' : k < r.2.2.length := by simpa [us0, ds] using hk
    refine ⟨k, hk', ?_⟩
    simp only [us0, ds, List.getElem_map, Option.isSome_map, Bool.not_eq_true,
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hno
    rw [List.getD_eq_getElem _ _ hk']
    exact hno

end Risch.AlgC.M4.P8
