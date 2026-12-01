import Risch.AlgC.M2.RB.SupportNKSpec
import Risch.AlgC.M2.RB.PrinKInfVal
import Risch.AlgC.M1.RunRes

/-!
# ADR 0058 part B, B3: M2-S11Ka `precPK_supportNK` (the precision at `precNK`)

Milestone 1's `precP_supportN` over `Kᵢ`. A rebuilt fibre's places are part A's base-changed
places of `fibreOfN … N′` (`rebuildK_eq`), with the ℚ place's `e` and as many `ys` (`N′`,
`fibreOfN_prec`); so `clearExpK ≤ max |d| + 1` and the finite clauses hold at `precN`. The fibre at
infinity is `resDivNF`'s, the base change of `fibreInfOf` (ADR 0054 amendment A's raised
precision), with the same `e`, `ys` count, `n` and `infExp` (`infExp_bc`).
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField

namespace Risch.AlgC.M2

/-- `clearExpK` is at most `max |d| + 1` (milestone 1's `clearExp_le_abs` over `K`). -/
lemma clearExpK_le_abs {K : Type} [Zero K] {W : Type} (fw : Risch.GC.K.FibreWK K W) (ds : List ℤ) (M : ℕ)
    (hM : ∀ d ∈ ds, d.natAbs ≤ M) : clearExpK fw ds ≤ M + 1 := by
  unfold clearExpK
  suffices h : ∀ (l : List ℕ) (a : ℕ), a ≤ M + 1 → (∀ x ∈ l, x ≤ M + 1) → l.foldl max a ≤ M + 1 by
    refine h _ 0 (Nat.zero_le _) fun x hx => ?_
    obtain ⟨wd, hwd, rfl⟩ := List.mem_map.1 hx
    have hd := hM wd.2 (List.of_mem_zip hwd).2
    rcases Nat.eq_zero_or_pos wd.1.e with he | he
    · simp [he]
    · have he' : (1 : ℤ) ≤ wd.1.e := by exact_mod_cast he
      have h1 : ((wd.1.e : ℤ) - 1 - wd.2) / (wd.1.e : ℤ) ≤ (M : ℤ) + 1 := by
        rw [Int.ediv_le_iff_le_mul (by omega)]
        have : -wd.2 ≤ (M : ℤ) := by have := Int.natAbs_neg wd.2; omega
        nlinarith
      omega
  intro l
  induction l with
  | nil => intro a ha _; exact ha
  | cons y l ih =>
    intro a ha hl
    rw [List.foldl_cons]
    exact ih _ (max_le ha (hl y (List.mem_cons_self))) fun x hx => hl x (List.mem_cons_of_mem _ hx)

section Run

variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]
  [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)]

/-- **The rebuilt places' precision**: `N′` coefficients `ys`, index at most `n`. -/
theorem rebuildK_places (hS : S2 inp) (N' : ℕ) (hN : 2 ≤ N')
    (fw : Risch.GC.K.FibreWK (NF (resField inp i)) Unit) (hfw : fw ∈ (resDivNFU F inp i).2.1.fins) :
    ∀ w ∈ (rebuildK (resField inp i) F (inp.C.baseChange (NF (resField inp i))) fw N').places,
      w.ys.length = N' ∧ w.e ≤ inp.C.n := by
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS.1)⟩
  have hs := Risch.GC.suppFacts_toK inp.C (checkSuppP_facts (checkSuppP_resDivOf F hS.1 hS.2))
  have hm : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK (resDivOf F inp).2.1) (resDivOf F inp).2.2 = true :=
    by rw [Risch.GC.K.checkMults_toK]; exact checkMults_resDivOf F inp
  obtain ⟨f, hf, -⟩ := M1.squarefree_of_superM1 hS.1
  have hn := two_le_n_of_superF hf
  obtain ⟨z, hz, πj, hπj, rfl⟩ := mem_resDivNFU_fins F inp i hfw
  have hzs : z.1 ∈ (Risch.GC.K.WSupp.toK (resDivOf F inp).2.1).fins := (List.of_mem_zip hz).1
  have hlen : z.2.length = z.1.places.length := by
    have hm' := hm
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm'
    exact hm'.1.2 z hz
  obtain ⟨hlc, hirr⟩ := b2_fibre_pi (hs.fibs _ hzs) (by omega)
  obtain ⟨fw₀, hfw₀, hz1⟩ := List.mem_map.1 hzs
  have hfib := resDivOf_fib F inp fw₀ hfw₀
  obtain ⟨z1, z2⟩ := z
  simp only at hz1 hlen hlc hirr hπj ⊢
  subst hz1
  have hπ : (Risch.GC.K.FibreW.toK fw₀).π = fw₀.π := rfl
  rw [hπ] at hlc hirr hπj
  generalize hp : fw₀.π = π₀ at hfib hlc hirr hπj
  subst hfib
  have hl : (M1.fibreOf F inp.C π₀).places.length ≤ z2.length := by
    rw [hlen]; simp [Risch.GC.K.FibreW.toK]
  rw [rebuildK_eq F (resField inp i) inp.C hS.1 π₀ hlc hirr z2 hl πj hπj _ N']
  intro w hw
  simp only [b2_H, List.map_flatMap, List.mem_flatMap, List.mem_map] at hw
  obtain ⟨p, hp, a, ⟨μk, -, rfl⟩, rfl⟩ := hw
  have hp1 := (List.of_mem_zip hp).1
  simp only [Risch.GC.K.FibreW.toK, List.mem_map] at hp1
  obtain ⟨w₀, hw₀, hpw⟩ := hp1
  obtain ⟨h1, h2⟩ := fibreOfN_prec F inp.C hS.1 π₀ N' hN w₀ hw₀
  simp only [PlaceWK.bcAt, List.length_map, ← hpw, Risch.GC.K.PlaceW.toK]
  exact ⟨h1, h2⟩

/-- **M2-S11Ka (new; review 2's H-2: `precP_supportN` over `Kᵢ`).** The rebuilt support meets
`precPK` at the multiplicities `m` it was rebuilt for (the call site: `m = N·m₀`, `N` from
`ordRedK`). On `resDivNF`'s support (whose fibre at infinity is the standard one, as
`precP_supportN`'s `hinf`). -/
theorem precPK_supportNK (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp)
    (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (resFactors inp).length)
    (h2 : 2 ≤ ((resFactors inp).getD i 0).natDegree)
    [Fact (Irreducible (resField inp i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)] (m : Mults) :
    precPK (inp.C.baseChange (NF (resField inp i)))
      (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1
        (precNK (inp.C.baseChange (NF (resField inp i))).n m)) m = true := by
  obtain ⟨T, -, -, hT, -, hn2, -⟩ := superM1_data hS.1
  rw [resDivNF_unit]
  have hn : (inp.C.baseChange (NF (resField inp i))).n = inp.C.n := rfl
  rw [hn]
  generalize hM : maxAbsFin m = M
  generalize hN' : precNK inp.C.n m = N'
  have hNe : N' = (inp.C.n + 1) * (M + 2) := by rw [← hN', ← hM]; rfl
  have hN2 : 2 ≤ N' := by rw [hNe]; nlinarith
  unfold precPK
  rw [Bool.and_eq_true]
  constructor
  · rw [List.all_eq_true]
    rintro ⟨fw', ds⟩ hfd
    have hds : ds ∈ m.fin := (List.of_mem_zip hfd).2
    have hfw' := (List.of_mem_zip hfd).1
    obtain ⟨fw, hfw, rfl⟩ := List.mem_map.1 hfw'
    have hdM : ∀ d ∈ ds, d.natAbs ≤ M := fun d hd => hM ▸ natAbs_le_maxAbsFin m ds hds d hd
    have hcl := clearExpK_le_abs (rebuildK (resField inp i) F (inp.C.baseChange (NF (resField inp i))) fw N')
      ds M hdM
    rw [List.all_eq_true]
    rintro ⟨w, d⟩ hwd
    have hw := (List.of_mem_zip hwd).1
    have hd := hdM d (List.of_mem_zip hwd).2
    obtain ⟨hlen, he⟩ := rebuildK_places F inp i hS N' hN2 fw hfw w hw
    simp only [decide_eq_true_eq]
    rw [hlen]
    generalize clearExpK (rebuildK (resField inp i) F (inp.C.baseChange (NF (resField inp i))) fw N') ds = c at hcl ⊢
    have h1 : c * w.e ≤ (M + 1) * inp.C.n := Nat.mul_le_mul hcl he
    have h2 : (M + 1) * inp.C.n + inp.C.n ≤ N' := by rw [hNe]; nlinarith
    refine ⟨?_, by nlinarith⟩
    have h3 : (d : ℤ) ≤ M := by have := Int.le_natAbs (a := d); omega
    have h4 : ((c * w.e : ℕ) : ℤ) ≤ ((M + 1) * inp.C.n : ℕ) := by exact_mod_cast h1
    have h6 : ((M : ℤ) + 1) * inp.C.n + M + 1 ≤ (N' : ℤ) := by
      rw [hNe]; push_cast; nlinarith
    push_cast at h4 ⊢
    nlinarith
  · have hinf : (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNFU F inp i).2.1
        N').inf.places = [PlaceWK.bcAt (F (resField inp i)).toIrrCert
          (Risch.GC.K.PlaceW.toK (infWOf (infData inp.C))) (mapP (infWOf (infData inp.C)).μ) pXK] := rfl
    rw [hinf, infExp_bc, hn]
    simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq, PlaceWK.bcAt,
      Risch.GC.K.PlaceW.toK, List.length_map]
    simp only [infData, hT, infN, List.length_range]
    have : inp.C.n * inp.C.infExp * (inp.C.n - 1) ≤ inp.C.n * inp.C.n * inp.C.infExp := by
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    omega

end Run

end Risch.AlgC.M2
