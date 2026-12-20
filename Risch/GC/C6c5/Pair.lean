import Risch.GC.C6c5.Torsion

/-!
# ADR 0065 C6c-5 (part 2): S10a `ratBranchC1_pair` and S10b `rbFactorC1_pair` (signed texts, draft v2)

Statements and docstrings verbatim from the signed draft v2 (`~/scratch/adr65/c6c/d5/v2/Draft.lean`). S10a reads the
body of `ratBranchC1`. S10b reads the body of `rbFactorC1`: each coordinate's `ordAtC` answer `N₀` comes with a prime
(S4), and the reported `N` is a multiple of `N₀` (the lcm), so `ordTestC` passes at `N` too (`ordTestC_of_dvd`:
C6c-3's `ordTestC_sound`, S11 `principal_dvd` on `C₀`, `ordTestC_complete`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.D5

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem degOnePrimeNF)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar genusC)
open Risch.GC.C6c.Ord Risch.GC.C6c.Srch
open scoped Differential Risch

/-- (build helper) Behind the gate, a passing order test at `N₀` passes at every multiple `N ≥ 1`. -/
theorem ordTestC_of_dvd {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true) {N₀ N : ℕ}
    (hT : ordTestC R C B mc Bi mci Bs mcs δ s m N₀ = true) (hdvd : N₀ ∣ N) (hN : 1 ≤ N) :
    ordTestC R C B mc Bi mci Bs mcs δ s m N = true := by
  obtain ⟨⟨C0, B0, mc0, Bi0, mci0, Bs0, mcs0⟩, hred⟩ :=
    Option.isSome_iff_exists.1 (redAll_isSome_of_gate R h)
  obtain ⟨hpn, hgood, -, hA, -, hcs, hcm, -⟩ := gate_parts R h hred
  obtain ⟨hC0, -⟩ := redAll_eq_some R hred
  obtain ⟨hirr, hsep, -, -⟩ := redInst R C B mc Bi mci δ C0 hC0 hgood hpn
  have : Fact (Irreducible C0.toPolyK) := ⟨hirr⟩
  have hs := Risch.GC.K.checkSupp_facts C0 hcs
  obtain ⟨D0, hD0⟩ := Risch.GC.K.wdiv_exists_of C0 B0 mc0 Bs0 mcs0 _ _ hs hcm
  exact ordTestC_complete R C B mc Bi mci Bs mcs δ s m h hred D0 hD0 N hN
    (principal_dvd C0 D0 hdvd (ordTestC_sound R C B mc Bi mci Bs mcs δ s m h hred D0 hD0 N₀ hT))

theorem dvd_foldl_lcm : ∀ (l : List ℕ) (init a : ℕ), (a ∈ l ∨ a = init) → a ∣ l.foldl Nat.lcm init
  | [], init, a, h => by simp only [List.not_mem_nil, false_or] at h; simp [h]
  | x :: l, init, a, h => by
    simp only [List.foldl_cons]
    rcases h with h | h
    · rcases List.mem_cons.1 h with h | h
      · subst h; exact (Nat.dvd_lcm_right init a).trans (dvd_foldl_lcm l _ _ (Or.inr rfl))
      · exact dvd_foldl_lcm l _ _ (Or.inl h)
    · subst h; exact (Nat.dvd_lcm_left a x).trans (dvd_foldl_lcm l _ _ (Or.inr rfl))

theorem foldl_lcm_pos : ∀ (l : List ℕ) (init : ℕ), 0 < init → (∀ a ∈ l, 0 < a) → 0 < l.foldl Nat.lcm init
  | [], _, h, _ => h
  | x :: l, init, h, hl =>
    foldl_lcm_pos l _ (Nat.lcm_pos h (hl x (by simp))) (fun a ha => hl a (by simp [ha]))

/-- (build helper) A coordinate of an all-`some` list: its value divides the lcm of the values, which is `≥ 1`. -/
theorem coord_of_all {α : Type} (F : α → Option ℕ) (ds : List α) (hall : (ds.map F).all Option.isSome = true)
    (hpos : ∀ a n, F a = some n → 1 ≤ n) (k : ℕ) (hk : k < ds.length) :
    ∃ N₀, F ds[k] = some N₀ ∧ N₀ ∣ ((ds.map F).map (·.getD 1)).foldl Nat.lcm 1 ∧
      1 ≤ ((ds.map F).map (·.getD 1)).foldl Nat.lcm 1 := by
  have hmem : F ds[k] ∈ ds.map F := List.mem_map_of_mem (List.getElem_mem hk)
  obtain ⟨N₀, hN₀⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hall _ hmem)
  refine ⟨N₀, hN₀, dvd_foldl_lcm _ 1 N₀ (Or.inl (List.mem_map.2 ⟨F ds[k], hmem, by rw [hN₀]; rfl⟩)),
    foldl_lcm_pos _ _ one_pos ?_⟩
  intro a ha
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 ho
  cases hx : F x with
  | none => exact one_pos
  | some n => exact hpos x n hx

/-- **C6c-5-S10a `ratBranchC1_pair`.** Whenever the rational branch reaches the order step, the pair at infinity it
passes to `ordAtC` (hence to `primeSearchC`, `redGateC`, `ordC`) is `R2.finite inp.C.atInf`'s, the pair of the
support `resDivC` built (C4's `resDivC_spec_hermC`). Stated as: if `R2.finite inp.C.atInf = none` the branch refuses
before any order step; otherwise `ratBranchC1` equals the same body with `(Bs, mcs)` substituted. -/
theorem ratBranchC1_pair (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (m : ℕ) (s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)) (Δ : Mults)
    (hr : C4.resDivC inp.C B mc (remC inp B mc) = some (m, s, Δ)) (hdeg : degWK s (divMults (scaleOf Δ) Δ) = 0)
    (Bs : OrderBasis) (mcs : MaxCert) (hf : R2.finite inp.C.atInf = some (Bs, mcs))
    (hcs : Risch.GC.K.checkSuppK C4.S inp.C B mc Bs mcs s = false) :
    ratBranchC1 inp B mc Bi mci δ hA hn hl = .refused .outOfScope := by
  unfold ratBranchC1
  simp only [hr, hdeg, hf, hcs, bne_self_eq_false, Bool.false_eq_true, ite_false, dite_false]

/-- **C6c-5-S10b `rbFactorC1_pair`.** In the `Kᵢ` branch, every `N` the factor reports comes from `ordAtC` on the
pair `(bc Bs, bc mcs)` with `R2.finite inp.C.atInf = some (Bs, mcs)`: an `ok` answer has `N` the lcm of answers of
`ordAtC … (Bs := OrderBasis.bc Bs) (mcs := MaxCert.bc mcs) …` on the coordinates. Statement form: for each
coordinate there is a prime (over the run's `K′`) at which the gate passes **on the pair `(bc Bs, bc mcs)`** and
`ordTestC` passes at `N`. -/
theorem rbFactorC1_pair (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)]
    (m N : ℕ) (gs : List ℕ) (us : List AElt)
    (h : rbFactorC1 inp B mc Bi mci δ hA hn hl hd i hi h2 = .ok m N gs us) :
    ∃ Bs mcs, R2.finite inp.C.atInf = some (Bs, mcs) ∧
      ∃ (s : Risch.GC.K.WSuppK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) Unit) (mDs : List Mults),
        C6a.resDivCK inp.C B mc (remC inp B mc) i = some (m, s, mDs) ∧
        ∀ k < mDs.length, ∃ (Kp : Type) (_ : Field Kp) (_ : DecidableEq Kp) (_ : CharZero Kp)
            (ι : NF (C6a.resFieldC inp.C B mc (remC inp B mc) i) →+* Kp) (R : DegOnePrime Kp) (_ : Fact R.p.Prime),
            redGateC (comapF ι R) (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))
              (OrderBasis.bc B) (MaxCert.bc mc) (OrderBasis.bc Bi) (MaxCert.bc mci) (OrderBasis.bc Bs)
              (MaxCert.bc mcs) δ s (divMults (scaleOf (mDs.getD k default)) (mDs.getD k default)) = true ∧
            ordTestC (comapF ι R) (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))
              (OrderBasis.bc B) (MaxCert.bc mc) (OrderBasis.bc Bi) (MaxCert.bc mci) (OrderBasis.bc Bs)
              (MaxCert.bc mcs) δ s (divMults (scaleOf (mDs.getD k default)) (mDs.getD k default))
              N = true := by
  unfold rbFactorC1 at h
  split at h
  · cases h
  rename_i m' s mDs hr
  simp only [] at h
  split at h
  · cases h
  rename_i hany
  split at h
  · cases h
  rename_i Bs mcs hf
  split at h
  swap
  · cases h
  rename_i hfl
  split at h
  swap
  · cases h
  rename_i hbase
  split at h
  swap
  · cases h
  rename_i hall
  split at h
  swap
  · cases h
  rename_i hus
  injection h with hm hN
  subst hm hN
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
  have : Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK) :=
    ⟨irreducible_bc_of_accept _ hA⟩
  have := (C6a.checkFlat_sound _ _ hfl).1
  have : Fact (Irreducible (CM.mapC (embOf _ _ hfl)
      (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))).toPolyK) :=
    ⟨irr_mapC_bc_of_accept _ _ hA⟩
  refine ⟨Bs, mcs, hf, s, mDs, hr, fun k hk => ?_⟩
  obtain ⟨N₀, hF, hdvd, hpos⟩ := coord_of_all _ _ hall (fun _ _ h' => (ordAtC_spec (h := h')).1) k
    (by simpa using hk)
  simp only [List.getElem_map] at hF
  obtain ⟨-, -, -, b, hpt, hT⟩ := ordAtC_spec (h := hF)
  have : Fact ((degOnePrimeNF (C6a.flatField (C6a.flattenNF (fibFacNF (P := C6a.resFieldC inp.C B mc (remC inp B mc) i)
      inp.C (xASearch (P := C6a.resFieldC inp.C B mc (remC inp B mc) i) inp.C hn hl hA))))).find b 1).p.Prime :=
    ⟨(degOnePrimeNF _).prime b 1⟩
  rw [List.getD_eq_getElem _ _ hk]
  have hg := gate_of_primeTestC (h := hpt)
  exact ⟨NF (C6a.flatField (C6a.flattenNF (fibFacNF (P := C6a.resFieldC inp.C B mc (remC inp B mc) i)
      inp.C (xASearch (P := C6a.resFieldC inp.C B mc (remC inp B mc) i) inp.C hn hl hA)))), inferInstance,
    inferInstance, inferInstance, embOf _ _ hfl, (degOnePrimeNF _).find b 1, inferInstance, hg,
    ordTestC_of_dvd (h := hg) (hT := hT) (hdvd := hdvd) (hN := hpos)⟩

end Risch.GC.C6c.D5
