import Risch.Const.StageK
import Risch.Const.StageTK
import Risch.Run.RootSumIsSome
import Risch.Run.RemPolySpec

/-!
# ADR 0039 M1: the dynamic-evaluation chain over `K₀` (option (a))

`K₀` copies, beside today's `ℚ` files (stop trigger 4), of the specs `logStageK_dyn_ok` needs:
`ProducerSpec`, `UnitTestTotal`, `DynGcdSpec`, `DynGcdTotal`, `LeafSpec`, `RootOkSpec`,
`RootSumIsSome` (each section names its source). The changes are mechanical: `Poly ℚ ↦ Poly K₀`,
`toK K R ↦ mapRingHom ι R`, `Rat.castHom ↦ ι`, today's `unitTest`/`dynRem`/`dynGcd`/`rootSumOfS`/
`rootSumsB`/`factorsOf` ↦ their D6c `K` forms, `readMonic ↦ fp.read`, and the reader hypothesis
`hread` ↦ `ReadSound ι fp`. Copied names end in `K`. The lemmas that do not mention `ℚ` are used
from `Risch.Run` unchanged. Docstrings are the originals' ("signed off" there refers to the `ℚ`
statement); these copies are M1's proofs, not signed-off statements.
-/

namespace Risch.S2

open Risch Risch.Run Polynomial CompPoly
open Risch.S2b (rootSumOfSTK rootSumsBTK)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable (ι : K₀ →+* K) (fp : FactorProducer K₀ K)

/-- The producer's reader is sound along `ι`: a read monic part is the monic part (for `dyn`:
`readMonicK_spec` under `ToConstLawful`). -/
def ReadSound : Prop :=
  ∀ (G : Poly K) (Gm : Poly K₀), fp.read G = some Gm →
    CompPoly.CPolynomial.mapRingHom ι Gm = CompPoly.CPolynomial.C G.leadingCoeff⁻¹ * G

variable {ι fp}

/-! ### from Risch/Run/ProducerSpec.lean -/

section Generic

/-- **`unitTest` is checked** (Appendix I v2 §4, signed off). -/
theorem unitTest_specK (R : Poly K₀) (c : Poly K) :
    (∀ inv, unitTestK ι fp R c = .unit inv → eRed ((CompPoly.CPolynomial.mapRingHom ι R)) (c * inv) = 1) ∧
    (∀ G H, unitTestK ι fp R c = .split G H →
      G.leadingCoeff = 1 ∧ 0 < G.natDegree ∧ G.natDegree < R.natDegree ∧ G * H = R) := by
  constructor
  · intro inv
    unfold unitTestK
    simp only
    split_ifs <;> (try split) <;> (try split_ifs) <;> intro h <;> cases h <;> assumption
  · intro G H
    unfold unitTestK
    simp only
    split_ifs <;> (try split) <;> (try split_ifs) <;> intro h <;> cases h <;> assumption

/-- A split met by `dynRem` comes from `unitTest`. -/
theorem dynRem_splitK (R : Poly K₀) : ∀ (fuel : ℕ) (p q : List (Poly K)) (G H : Poly K₀),
    dynRemK ι fp R fuel p q = .split G H →
      G.leadingCoeff = 1 ∧ 0 < G.natDegree ∧ G.natDegree < R.natDegree ∧ G * H = R
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, p, q, G, H, h => by
    unfold dynRemK at h
    simp only at h
    split_ifs at h
    split at h
    · cases h
    · rename_i lq _
      cases hu : unitTestK ι fp R lq with
      | unit li => rw [hu] at h; exact dynRem_splitK R fuel _ _ G H h
      | split G' H' =>
        rw [hu] at h; cases h; exact (unitTest_specK R lq).2 G H hu
      | fail => rw [hu] at h; cases h

/-- A split met by `dynGcd` comes from `unitTest`. -/
theorem dynGcd_splitK (R : Poly K₀) : ∀ (fuel : ℕ) (p q : List (Poly K)) (G H : Poly K₀),
    dynGcdK ι fp R fuel p q = .split G H →
      G.leadingCoeff = 1 ∧ 0 < G.natDegree ∧ G.natDegree < R.natDegree ∧ G * H = R
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, p, q, G, H, h => by
    unfold dynGcdK at h
    simp only at h
    split_ifs at h
    · split at h
      · cases h
      · rename_i lp _
        cases hu : unitTestK ι fp R lp with
        | unit li => rw [hu] at h; cases h
        | split G' H' => rw [hu] at h; cases h; exact (unitTest_specK R lp).2 G H hu
        | fail => rw [hu] at h; cases h
    · cases hr : dynRemK ι fp R (p.length + 1) p (tTrim q) with
      | gcd r => rw [hr] at h; exact dynGcd_splitK R fuel _ _ G H h
      | split G' H' => rw [hr] at h; cases h; exact dynRem_splitK R _ _ _ G H hr
      | fail => rw [hr] at h; cases h

variable [Differential K]

theorem rootSumOfST_RK (tp : Poly K) (R : Poly K₀) (S : List (Poly K)) (r : RootSumC K₀ (Frac K))
    (h : rootSumOfSTK ι tp R S = some r) : r.R = R := by
  unfold rootSumOfSTK at h
  simp only at h
  split_ifs at h
  cases h
  rfl

theorem leadingCoeff_cofactorK {G H R : Poly K₀} (hR : R.leadingCoeff = 1) (hG : G.leadingCoeff = 1)
    (h : G * H = R) : H.leadingCoeff = 1 := by
  have e : G.toPoly * H.toPoly = R.toPoly := by rw [← CPolynomial.toPoly_mul, h]
  rw [CPolynomial.leadingCoeff_toPoly] at hR hG ⊢
  rw [← e, Polynomial.leadingCoeff_mul, hG, one_mul] at hR
  exact hR

theorem rootSumsBT_prod_auxK (tp : Poly K) (a B d : Poly K) : ∀ (fuel : ℕ) (R : Poly K₀),
    R.leadingCoeff = 1 → ∀ (rs : List (RootSumC K₀ (Frac K))), rootSumsBTK ι fp tp a B d fuel R = some rs →
      (rs.map (·.R)).prod = R ∧ ∀ r ∈ rs, r.R.leadingCoeff = 1
  | 0, _, _, _, h => by cases h
  | fuel + 1, R, hR, rs, h => by
    unfold rootSumsBTK at h
    split at h
    · rename_i S _
      cases hr : rootSumOfSTK ι tp R S with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        cases h
        have := rootSumOfST_RK tp R S r hr
        refine ⟨by simp [this], fun r' hr' => ?_⟩
        rw [List.mem_singleton.mp hr', this]; exact hR
    · rename_i G H hsplit
      obtain ⟨hG, -, -, hGH⟩ := dynGcd_splitK R _ _ _ G H hsplit
      have hH := leadingCoeff_cofactorK hR hG hGH
      split at h
      · rename_i l₁ l₂ h₁ h₂
        cases h
        obtain ⟨p₁, m₁⟩ := rootSumsBT_prod_auxK tp a B d fuel G hG l₁ h₁
        obtain ⟨p₂, m₂⟩ := rootSumsBT_prod_auxK tp a B d fuel H hH l₂ h₂
        refine ⟨by rw [List.map_append, List.prod_append, p₁, p₂, hGH], fun r hr => ?_⟩
        rcases List.mem_append.mp hr with hr | hr
        · exact m₁ r hr
        · exact m₂ r hr
      · cases h
    · cases h

theorem rootSumsBT_prodK (tp : Poly K) (a B d : Poly K) (fuel : ℕ) (R : Poly K₀)
    (hR : R.leadingCoeff = 1) (rs : List (RootSumC K₀ (Frac K)))
    (h : rootSumsBTK ι fp tp a B d fuel R = some rs) :
    (rs.map (·.R)).prod = R ∧ ∀ r ∈ rs, r.R.leadingCoeff = 1 :=
  rootSumsBT_prod_auxK tp a B d fuel R hR rs h

/-- The instance at `tp = C η₀` (ADR 0039's statement). -/
theorem rootSumOfS_RK (η₀ : K) (R : Poly K₀) (S : List (Poly K)) (r : RootSumC K₀ (Frac K))
    (h : rootSumOfSK ι η₀ R S = some r) : r.R = R :=
  rootSumOfST_RK (CompPoly.CPolynomial.C η₀) R S r h

/-- The instance at `tp = C η₀` (ADR 0039's statement). -/
theorem rootSumsB_prod_auxK (η₀ : K) (a B d : Poly K) : ∀ (fuel : ℕ) (R : Poly K₀),
    R.leadingCoeff = 1 → ∀ (rs : List (RootSumC K₀ (Frac K))), rootSumsBK ι fp η₀ a B d fuel R = some rs →
      (rs.map (·.R)).prod = R ∧ ∀ r ∈ rs, r.R.leadingCoeff = 1 :=
  fun fuel R hR rs h => rootSumsBT_prod_auxK (CompPoly.CPolynomial.C η₀) a B d fuel R hR rs (by rwa [Risch.S2b.rootSumsBK_eq_T] at h)

/-- The instance at `tp = C η₀` (ADR 0039's statement). -/
theorem rootSumsB_prodK (η₀ : K) (a B d : Poly K) (fuel : ℕ) (R : Poly K₀)
    (hR : R.leadingCoeff = 1) (rs : List (RootSumC K₀ (Frac K)))
    (h : rootSumsBK ι fp η₀ a B d fuel R = some rs) :
    (rs.map (·.R)).prod = R ∧ ∀ r ∈ rs, r.R.leadingCoeff = 1 :=
  rootSumsBT_prodK (CompPoly.CPolynomial.C η₀) a B d fuel R hR rs (by rwa [Risch.S2b.rootSumsBK_eq_T] at h)

end Generic

/-- `monicK` of a nonzero polynomial is monic, of the same degree. -/
theorem monicQ_specK (R : Poly K₀) (hR : R ≠ 0) :
    (monicK R).leadingCoeff = 1 ∧ (monicK R).natDegree = R.natDegree := by
  have hP : (monicK R).toPoly = Polynomial.C R.leadingCoeff⁻¹ * R.toPoly := by
    rw [monicK, CPolynomial.toPoly_mul, CPolynomial.C_toPoly]
  have hlc : R.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly]
    exact Polynomial.leadingCoeff_ne_zero.mpr ((CPolynomial.toPoly_eq_zero_iff R).not.mpr hR)
  refine ⟨?_, ?_⟩
  · rw [CPolynomial.leadingCoeff_toPoly, hP, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      ← CPolynomial.leadingCoeff_toPoly, inv_mul_cancel₀ hlc]
  · rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly R, hP,
      Polynomial.natDegree_C_mul (inv_ne_zero hlc)]

theorem factorsOf_specK (rest : Poly K₀) (hm : rest.leadingCoeff = 1) (h1 : 1 ≤ rest.natDegree)
    (Rs : List (Poly K₀)) :
    (∀ Ri ∈ factorsOfK rest Rs, Ri.leadingCoeff = 1 ∧ 1 ≤ Ri.natDegree) ∧
      (factorsOfK rest Rs).prod = rest := by
  unfold factorsOfK
  split_ifs with h
  · simp only [factorWitnessOkK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨-, hdeg⟩, hprod⟩ := h
    refine ⟨fun Ri hRi => ?_, hprod⟩
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hRi
    have hd := hdeg R hR
    have hR0 : R ≠ 0 := fun h0 => by
      rw [h0, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero] at hd
      omega
    obtain ⟨hl, hn⟩ := monicQ_specK R hR0
    exact ⟨hl, hn ▸ hd⟩
  · refine ⟨fun Ri hRi => ?_, List.prod_singleton⟩
    rw [List.mem_singleton.mp hRi]; exact ⟨hm, h1⟩


/-! ### from Risch/Run/UnitTestTotal.lean -/


/-- **`unitTest` never fails** over a field whose monic divisors of rational polynomials are
rational and read (generic form; `ℚ` itself, and `K` by core 2). -/
theorem unitTest_ne_fail_genK 
    (hrat : ∀ R : Poly K₀, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 → G ∣ (CompPoly.CPolynomial.mapRingHom ι R) →
      ∃ Gq : Poly K₀, G = (CompPoly.CPolynomial.mapRingHom ι Gq))
    (hreadQ : ∀ Gq : Poly K₀, (fp.read ((CompPoly.CPolynomial.mapRingHom ι Gq))).isSome)
    (hread : ReadSound ι fp)
    (R : Poly K₀) (hR : R.leadingCoeff = 1) (h1 : 1 ≤ R.natDegree)
    (c : Poly K) (hc : eRed ((CompPoly.CPolynomial.mapRingHom ι R)) c ≠ 0) : unitTestK ι fp R c ≠ .fail := by
  set RK := (CompPoly.CPolynomial.mapRingHom ι R) with hRKdef
  have hR0' : R.toPoly ≠ 0 := fun h => by
    rw [CompPoly.CPolynomial.leadingCoeff_toPoly, h, Polynomial.leadingCoeff_zero] at hR
    exact zero_ne_one hR
  have hRKP : RK.toPoly = R.toPoly.map (ι) := CompPoly.CPolynomial.toPoly_mapRingHom _ _
  have hRK0 : RK.toPoly ≠ 0 := by
    rw [hRKP]; exact (Polynomial.map_ne_zero_iff (ι).injective).mpr hR0'
  have hRK0' : RK ≠ 0 := fun h => hRK0 (by rw [h, CompPoly.CPolynomial.toPoly_zero])
  have hRKdeg : RK.toPoly.natDegree = R.natDegree := by
    rw [hRKP, Polynomial.natDegree_map_eq_of_injective (ι).injective,
      ← CompPoly.CPolynomial.natDegree_toPoly]
  have hcd : ¬ RK.toPoly ∣ c.toPoly := fun h => hc (CompPoly.CPolynomial.toPoly_injective (by
    rw [toPoly_eRed _ _ hRK0', CompPoly.CPolynomial.toPoly_zero]
    exact EuclideanDomain.mod_eq_zero.mpr h))
  obtain ⟨hbez, hass⟩ := xgcdUFuel_spec c RK _ c RK 1 0 0 1 (by ring) (by ring) (gcdWit_fuel c RK)
  set x := xgcdUFuel (c.val.size + RK.val.size + 1) c RK 1 0 0 1 with hxdef
  have hx0P : x.1.toPoly ≠ 0 := fun h => by
    rw [h] at hass
    exact hRK0 (EuclideanDomain.gcd_eq_zero_iff.mp
      ((associated_zero_iff_eq_zero _).mp hass.symm)).2
  have hx0 : x.1 ≠ 0 := fun h => hx0P (by rw [h, CompPoly.CPolynomial.toPoly_zero])
  have hgdvd : x.1.toPoly ∣ RK.toPoly := hass.dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
  have hgdvdc : x.1.toPoly ∣ c.toPoly := hass.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  unfold unitTestK
  simp only [← hRKdef, ← hxdef]
  rw [ite_eq_right hx0]
  split_ifs with hdeg hinv
  · exact fun h => by cases h
  · -- the checked inverse holds
    exfalso
    apply hinv
    have hdegP : x.1.toPoly.natDegree = 0 := by rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact hdeg
    have hx1 : x.1.toPoly = Polynomial.C (x.1.coeff 0) := by
      rw [CompPoly.CPolynomial.coeff_toPoly]; exact Polynomial.eq_C_of_natDegree_eq_zero hdegP
    have hx00 : x.1.coeff 0 ≠ 0 := fun h => hx0P (by rw [hx1, h, map_zero])
    apply CompPoly.CPolynomial.toPoly_injective
    rw [toPoly_eRed _ _ hRK0', CompPoly.CPolynomial.toPoly_mul, toPoly_eRed _ _ hRK0',
      CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.toPoly_one]
    set y := Polynomial.C (x.1.coeff 0)⁻¹ * x.2.1.toPoly
    have hy : y % RK.toPoly = y + RK.toPoly * (-(y / RK.toPoly)) := by
      have := EuclideanDomain.mod_add_div y RK.toPoly; linear_combination this
    have hbezP : x.2.1.toPoly * c.toPoly + x.2.2.toPoly * RK.toPoly = x.1.toPoly := by
      have := congrArg CompPoly.CPolynomial.toPoly hbez
      rwa [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul,
        CompPoly.CPolynomial.toPoly_mul] at this
    have hcy : c.toPoly * y = 1 + RK.toPoly * (-(Polynomial.C (x.1.coeff 0)⁻¹ * x.2.2.toPoly)) := by
      simp only [y]
      have hCC : Polynomial.C (x.1.coeff 0)⁻¹ * Polynomial.C (x.1.coeff 0) = 1 := by
        rw [← Polynomial.C_mul, inv_mul_cancel₀ hx00, Polynomial.C_1]
      linear_combination (Polynomial.C (x.1.coeff 0)⁻¹) * hbezP + hCC + Polynomial.C (x.1.coeff 0)⁻¹ * hx1
    rw [hy, mul_add, show c.toPoly * (RK.toPoly * -(y / RK.toPoly)) =
      RK.toPoly * (-(c.toPoly * (y / RK.toPoly))) by ring, add_mul_mod_left', hcy,
      add_mul_mod_left']
    rw [Polynomial.mod_eq_self_iff hRK0, Polynomial.degree_one, Polynomial.degree_eq_natDegree hRK0,
      hRKdeg]
    exact_mod_cast h1
  · -- a split: the monic gcd is rational (core 2) and read
    have hlc0 : x.1.leadingCoeff ≠ 0 := by
      rw [CompPoly.CPolynomial.leadingCoeff_toPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hx0P
    set gm := CompPoly.CPolynomial.C x.1.leadingCoeff⁻¹ * x.1 with hgm
    have hgmP : gm.toPoly = Polynomial.C x.1.leadingCoeff⁻¹ * x.1.toPoly := by
      rw [hgm, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly]
    have hgmlc : gm.leadingCoeff = 1 := by
      rw [CompPoly.CPolynomial.leadingCoeff_toPoly, hgmP, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_C, ← CompPoly.CPolynomial.leadingCoeff_toPoly, inv_mul_cancel₀ hlc0]
    have hgmu : Associated gm.toPoly x.1.toPoly := by
      rw [hgmP, mul_comm]
      exact associated_mul_unit_left _ _ (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr
        (inv_ne_zero hlc0)))
    have hgmRK : gm.toPoly ∣ RK.toPoly := hgmu.dvd.trans hgdvd
    have hgmc : gm.toPoly ∣ c.toPoly := hgmu.dvd.trans hgdvdc
    have hgmdeg : gm.natDegree = x.1.natDegree := by
      rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly x.1, hgmP,
        Polynomial.natDegree_C_mul (inv_ne_zero hlc0)]
    obtain ⟨Gq, hGq⟩ := hrat R (fun h => hR0' (by
      rw [h, CompPoly.CPolynomial.toPoly_zero])) gm hgmlc ⟨_, eq_mul_divR_of_dvd hgmRK⟩
    obtain ⟨G, hG⟩ := Option.isSome_iff_exists.mp (hGq ▸ hreadQ Gq)
    have hGK : (CompPoly.CPolynomial.mapRingHom ι G) = gm := by
      rw [hread gm G hG, hgmlc, inv_one]
      exact CompPoly.CPolynomial.toPoly_injective (by
        rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly, Polynomial.C_1, one_mul])
    have hGP : G.toPoly.map (ι) = gm.toPoly := by rw [← CompPoly.CPolynomial.toPoly_mapRingHom, hGK]
    have hGm : G.toPoly.Monic := by
      have hgl : gm.toPoly.leadingCoeff = 1 := by
        rw [← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hgmlc
      have := congrArg Polynomial.leadingCoeff hGP
      rw [Polynomial.leadingCoeff_map_of_injective (ι).injective, hgl] at this
      exact (ι).injective (this.trans (map_one _).symm)
    have hGdeg : G.natDegree = gm.natDegree := by
      rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly gm, ← hGP,
        Polynomial.natDegree_map_eq_of_injective (ι).injective]
    have hGR : G.toPoly ∣ R.toPoly := by
      exact (Polynomial.map_dvd_map (ι) (ι).injective hGm).mp
        (by rw [hGP, ← hRKP]; exact hgmRK)
    rw [hG]
    simp only
    rw [ite_eq_left]
    · exact fun h => by cases h
    refine ⟨by rw [CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hGm, ?_, ?_,
      (eq_mul_divR_of_dvd hGR).symm⟩
    · rw [hGdeg, hgmdeg]; exact Nat.pos_of_ne_zero hdeg
    · -- proper: equal degrees would make `RK ∣ c`
      have hle : gm.toPoly.natDegree ≤ RK.toPoly.natDegree := Polynomial.natDegree_le_of_dvd hgmRK hRK0
      rw [hGdeg, ← hRKdeg, CompPoly.CPolynomial.natDegree_toPoly]
      refine lt_of_le_of_ne hle fun heq => hcd ?_
      have hgmmon : gm.toPoly.Monic := by
        rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hgmlc
      obtain ⟨u, hu⟩ := hgmRK
      have hu0 : u ≠ 0 := fun h => hRK0 (by rw [hu, h, mul_zero])
      have hudeg : u.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hu
        rw [Polynomial.natDegree_mul hgmmon.ne_zero hu0] at this; omega
      have huu : IsUnit u := Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hu0, hudeg]; rfl)
      have hRKgm : RK.toPoly ∣ gm.toPoly := by
        rw [hu]; exact (associated_mul_unit_left _ _ huu).dvd
      exact hRKgm.trans hgmc


/-! ### from Risch/Run/DynGcdSpec.lean -/

variable {k : Type*} [Field k] [CharZero k] {φ : K →+* k} {α : k}

section Root

variable (R : Poly K₀) (hα : ((CompPoly.CPolynomial.toPoly R).map ((φ.comp ι))).IsRoot α)
include hα

theorem evZ_toKK : evZ φ α ((CompPoly.CPolynomial.mapRingHom ι R)) = 0 := by
  rw [evZ_apply, pm, CompPoly.CPolynomial.toPoly_mapRingHom, Polynomial.map_map]
  exact hα

theorem evZ_eRedK (x : Poly K) : evZ φ α (eRed ((CompPoly.CPolynomial.mapRingHom ι R)) x) = evZ φ α x := by
  by_cases hR : (CompPoly.CPolynomial.mapRingHom ι R) = 0
  · rw [hR]; unfold eRed; rw [CompPoly.CPolynomial.modU_zero]
  have h : x = eRed ((CompPoly.CPolynomial.mapRingHom ι R)) x + (CompPoly.CPolynomial.mapRingHom ι R) * CompPoly.CPolynomial.divR x ((CompPoly.CPolynomial.mapRingHom ι R)) := by
    apply CompPoly.CPolynomial.toPoly_injective
    rw [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul, toPoly_eRed _ _ hR,
      toPoly_divR]
    exact (EuclideanDomain.mod_add_div _ _).symm
  conv_rhs => rw [h]
  rw [map_add, map_mul, evZ_toKK R hα, zero_mul, add_zero]

end Root

section Ops

variable (R : Poly K₀) (hα : ((CompPoly.CPolynomial.toPoly R).map ((φ.comp ι))).IsRoot α)
include hα

theorem evalAt_shiftK (q : List (Poly K)) (c : Poly K) (m : ℕ) :
    evalAt φ (List.replicate m 0 ++ q.map fun x => eRed ((CompPoly.CPolynomial.mapRingHom ι R)) (c * x)) α =
      Polynomial.C (evZ φ α c) * X ^ m * evalAt φ q α := by
  rw [evalAt_def, List.length_append, List.length_replicate, List.length_map,
    Finset.sum_range_add, Finset.sum_eq_zero (fun j hj => by
      rw [List.getD_append _ _ _ _ (by rw [List.length_replicate]; exact Finset.mem_range.mp hj)]
      simp [List.getD_eq_getElem?_getD, Finset.mem_range.mp hj]), zero_add,
    evalAt_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; omega), List.length_replicate,
    Nat.add_sub_cancel_left]
  have : (q.map fun x => eRed ((CompPoly.CPolynomial.mapRingHom ι R)) (c * x)).getD i 0 = eRed ((CompPoly.CPolynomial.mapRingHom ι R)) (c * q.getD i 0) := by
    have hf0 : (fun x => eRed ((CompPoly.CPolynomial.mapRingHom ι R)) (c * x)) 0 = 0 := by
      simp only [mul_zero]; exact eRed_zero _
    conv_lhs => rw [← hf0]
    exact List.getD_map (l := q) 0 _
  rw [this, evZ_eRedK R hα _, map_mul, map_mul, pow_add]
  ring

theorem evalAt_tSubShiftK (p q : List (Poly K)) (c : Poly K) (m : ℕ) :
    evalAt φ (tSubShift ((CompPoly.CPolynomial.mapRingHom ι R)) p q c m) α =
      evalAt φ p α - Polynomial.C (evZ φ α c) * X ^ m * evalAt φ q α := by
  unfold tSubShift
  simp only
  set q' := List.replicate m 0 ++ q.map fun x => eRed ((CompPoly.CPolynomial.mapRingHom ι R)) (c * x)
  set n := max p.length q'.length
  rw [← evalAt_shiftK R hα q c m, evalAt_def, List.length_map, List.length_range,
    evalAt_eq_sum p n (le_max_left _ _), evalAt_eq_sum q' n (le_max_right _ _),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j < ((List.range n).map fun i => eRed ((CompPoly.CPolynomial.mapRingHom ι R)) (p.getD i 0 - q'.getD i 0)).length := by
    rw [List.length_map, List.length_range]; exact Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ _ hjn, List.getElem_map, List.getElem_range, evZ_eRedK R hα _,
    map_sub, map_sub, sub_mul]

theorem evZ_unitK (c inv : Poly K) (h : unitTestK ι fp R c = .unit inv) :
    evZ φ α c * evZ φ α inv = 1 := by
  have := congrArg (evZ φ α) ((unitTest_specK R c).1 inv h)
  rwa [evZ_eRedK R hα _, map_one, map_mul] at this

theorem dynRem_specK : ∀ (fuel : ℕ) (p q r : List (Poly K)), dynRemK ι fp R fuel p q = .gcd r →
    ∃ M : k[X], evalAt φ p α = M * evalAt φ q α + evalAt φ r α
  | 0, _, _, _, h => by cases h
  | fuel + 1, p, q, r, h => by
    unfold dynRemK at h
    simp only at h
    split_ifs at h with hlt
    · cases h; exact ⟨0, by rw [zero_mul, zero_add, evalAt_tTrim]⟩
    · cases hq : (tTrim q).getLast? with
      | none => rw [hq] at h; cases h
      | some lq =>
        rw [hq] at h
        simp only at h
        cases hu : unitTestK ι fp R lq with
        | split G H => rw [hu] at h; cases h
        | fail => rw [hu] at h; cases h
        | unit li =>
          rw [hu] at h
          simp only at h
          set p' := tTrim p
          set q' := tTrim q
          set c := eRed ((CompPoly.CPolynomial.mapRingHom ι R)) (p'.getLastD 0 * li)
          set m := p'.length - q'.length
          obtain ⟨M', hM'⟩ := dynRem_specK fuel _ _ r h
          refine ⟨Polynomial.C (evZ φ α c) * X ^ m + M', ?_⟩
          have hq0 : q' ≠ [] := fun h0 => by rw [h0] at hq; cases hq
          have hlq : lq = q'.getLast hq0 := by
            rw [List.getLast?_eq_some_getLast hq0] at hq; exact (Option.some.inj hq).symm
          have hp0 : p' ≠ [] := fun h0 => by
            rw [h0] at hlt; exact hlt (List.length_pos_of_ne_nil hq0)
          have hinv := evZ_unitK (φ := φ) R hα lq li hu
          -- the top entry of the subtraction vanishes at `α`
          have htop : ∀ hS, evZ φ α ((tSubShift ((CompPoly.CPolynomial.mapRingHom ι R)) p' q' c m).getLast hS) = 0 := by
            intro hS
            have hlen : m + q'.length = p'.length := by
              have := List.length_pos_of_ne_nil hq0; omega
            rw [tSubShift_getLast _ p' q' c m hlen hp0 hq0, evZ_eRedK R hα _, map_sub,
              evZ_eRedK R hα _, map_mul, ← hlq]
            have hc : evZ φ α c = evZ φ α (p'.getLast hp0) * evZ φ α li := by
              simp only [c]
              rw [evZ_eRedK R hα _, map_mul, List.getLastD_eq_getLast?,
                List.getLast?_eq_some_getLast hp0, Option.getD_some]
            rw [hc]
            linear_combination (-(evZ φ α (p'.getLast hp0))) * hinv
          rw [evalAt_dropLast _ htop, evalAt_tSubShiftK R hα] at hM'
          rw [← evalAt_tTrim (S := p), ← evalAt_tTrim (S := q)]
          change evalAt φ p' α = _ * evalAt φ q' α + _
          rw [add_mul, add_assoc, ← hM']
          ring

/-- The gcd property, by induction on `dynGcd`'s fuel. -/
theorem dynGcd_spec_auxK : ∀ (fuel : ℕ) (p q S : List (Poly K)), dynGcdK ι fp R fuel p q = .gcd S →
    (evalAt φ S α).Monic ∧ evalAt φ S α ∣ evalAt φ p α ∧ evalAt φ S α ∣ evalAt φ q α ∧
      ∀ w : k[X], w ∣ evalAt φ p α → w ∣ evalAt φ q α → w ∣ evalAt φ S α
  | 0, _, _, _, h => by cases h
  | fuel + 1, p, q, S, h => by
    unfold dynGcdK at h
    simp only at h
    split_ifs at h with hq
    · -- `q` is zero: `S` is `p` made monic
      cases hp : (tTrim p).getLast? with
      | none => rw [hp] at h; cases h
      | some lp =>
        rw [hp] at h
        simp only at h
        cases hu : unitTestK ι fp R lp with
        | split G H => rw [hu] at h; cases h
        | fail => rw [hu] at h; cases h
        | unit li =>
          rw [hu] at h
          cases h
          have hinv := evZ_unitK (φ := φ) R hα lp li hu
          have hp0 : tTrim p ≠ [] := fun h0 => by rw [h0] at hp; cases hp
          have hlp : lp = (tTrim p).getLast hp0 := by
            rw [List.getLast?_eq_some_getLast hp0] at hp; exact (Option.some.inj hp).symm
          have hlp0 : evZ φ α ((tTrim p).getLast hp0) ≠ 0 := fun h0 => by
            rw [hlp, h0, zero_mul] at hinv; exact zero_ne_one hinv
          have hS : evalAt φ ((tTrim p).map fun x => eRed ((CompPoly.CPolynomial.mapRingHom ι R)) (x * li)) α =
              Polynomial.C (evZ φ α li) * evalAt φ p α := by
            rw [evalAt_map _ _ (evZ φ α li) (by rw [MulZeroClass.zero_mul]; exact eRed_zero _)
              (fun x => by rw [evZ_eRedK R hα, map_mul, mul_comm]), evalAt_tTrim]
          have hq0 : evalAt φ q α = 0 := by
            rw [← evalAt_tTrim, hq]; rfl
          obtain ⟨-, hlc⟩ := evalAt_leading (tTrim p) hp0 hlp0
          rw [evalAt_tTrim] at hlc
          have hli0 : evZ φ α li ≠ 0 := fun h0 => by rw [h0, mul_zero] at hinv; exact zero_ne_one hinv
          have hu' : IsUnit (Polynomial.C (evZ φ α li)) := Polynomial.isUnit_C.mpr
            (isUnit_iff_ne_zero.mpr hli0)
          rw [hS, hq0]
          refine ⟨?_, (associated_unit_mul_left _ _ hu').dvd, dvd_zero _,
            fun w hw _ => hw.trans (associated_unit_mul_left _ _ hu').symm.dvd⟩
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc, ← hlp,
            mul_comm]
          exact hinv
    · cases hr : dynRemK ι fp R (p.length + 1) p (tTrim q) with
      | split G H => rw [hr] at h; cases h
      | fail => rw [hr] at h; cases h
      | gcd r =>
        rw [hr] at h
        obtain ⟨hm, hSq, hSr, hgcd⟩ := dynGcd_spec_auxK fuel _ _ S h
        obtain ⟨M, hM⟩ := dynRem_specK R hα _ _ _ r hr
        rw [evalAt_tTrim] at hSq hgcd hM
        refine ⟨hm, ?_, hSq, fun w hwp hwq => hgcd w hwq ?_⟩
        · rw [hM]; exact dvd_add (dvd_mul_of_dvd_right hSq _) hSr
        · have : evalAt φ r α = evalAt φ p α - M * evalAt φ q α := by rw [hM]; ring
          rw [this]; exact dvd_sub hwp (dvd_mul_of_dvd_right hwq _)

end Ops

theorem dynGcd_specK (R : Poly K₀)
    (fuel : ℕ) (p q S : List (Poly K))
    (h : dynGcdK ι fp R fuel p q = .gcd S) {k : Type*} [Field k] [CharZero k] (φ : K →+* k) (α : k)
    (hα : ((CompPoly.CPolynomial.toPoly R).map ((φ.comp ι))).IsRoot α) :
    (evalAt φ S α).Monic ∧ evalAt φ S α ∣ evalAt φ p α ∧ evalAt φ S α ∣ evalAt φ q α ∧
      ∀ w : k[X], w ∣ evalAt φ p α → w ∣ evalAt φ q α → w ∣ evalAt φ S α :=
  dynGcd_spec_auxK R hα fuel p q S h

/-! ### from Risch/Run/DynGcdTotal.lean -/

section Trim

end Trim

section Reduced

end Reduced

section Total

theorem toK_ne_zero_genK (R : Poly K₀) (hR : R.leadingCoeff = 1) : (CompPoly.CPolynomial.mapRingHom ι R) ≠ 0 := fun h => by
  have := congrArg CompPoly.CPolynomial.toPoly h
  rw [CompPoly.CPolynomial.toPoly_mapRingHom, CompPoly.CPolynomial.toPoly_zero, Polynomial.map_eq_zero_iff
    (ι).injective] at this
  rw [CompPoly.CPolynomial.leadingCoeff_toPoly, this, Polynomial.leadingCoeff_zero] at hR
  exact zero_ne_one hR

variable (hrat : ∀ R : Poly K₀, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 → G ∣ (CompPoly.CPolynomial.mapRingHom ι R) →
    ∃ Gq : Poly K₀, G = (CompPoly.CPolynomial.mapRingHom ι Gq))
  (hreadQ : ∀ Gq : Poly K₀, (fp.read ((CompPoly.CPolynomial.mapRingHom ι Gq))).isSome)
  (hread : ReadSound ι fp)
  (R : Poly K₀) (hR : R.leadingCoeff = 1) (h1 : 1 ≤ R.natDegree)
include hrat hreadQ hread hR h1

/-- **`dynRem` never fails** on reduced lists, and its remainder is reduced and shorter. -/
theorem dynRem_total_genK : ∀ (fuel : ℕ) (p q : List (Poly (K))),
    (∀ x ∈ p, IsRed ((CompPoly.CPolynomial.mapRingHom ι R)) x) → (∀ x ∈ q, IsRed ((CompPoly.CPolynomial.mapRingHom ι R)) x) → tTrim q ≠ [] →
      (tTrim p).length < fuel →
      dynRemK ι fp R fuel p q ≠ .fail ∧ ∀ r, dynRemK ι fp R fuel p q = .gcd r →
        (∀ x ∈ r, IsRed ((CompPoly.CPolynomial.mapRingHom ι R)) x) ∧ (tTrim r).length < (tTrim q).length
  | 0, _, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, p, q, hp, hq, hq0, hf => by
    have hRK := toK_ne_zero_genK (ι := ι) R hR
    suffices key : ∀ res, dynRemK ι fp R (fuel + 1) p q = res → res ≠ .fail ∧ ∀ r, res = .gcd r →
        (∀ x ∈ r, IsRed ((CompPoly.CPolynomial.mapRingHom ι R)) x) ∧ (tTrim r).length < (tTrim q).length by
      obtain ⟨k1, k2⟩ := key _ rfl
      exact ⟨k1, fun r hr => k2 r hr⟩
    intro res hres
    unfold dynRemK at hres
    simp only at hres
    split_ifs at hres with hlt
    · subst hres
      refine ⟨fun h => (by cases h), fun r hr => ?_⟩
      cases hr
      exact ⟨fun x hx => hp x (mem_of_mem_tTrim hx), by rw [tTrim_tTrim]; exact hlt⟩
    · rw [List.getLast?_eq_some_getLast hq0] at hres
      simp only at hres
      set lq := (tTrim q).getLast hq0
      have hlq0 : lq ≠ 0 := tTrim_getLast_ne q hq0
      have hlqR : IsRed ((CompPoly.CPolynomial.mapRingHom ι R)) lq := hq lq (mem_of_mem_tTrim (List.getLast_mem hq0))
      have hu := unitTest_ne_fail_genK hrat hreadQ hread R hR h1 lq (eRed_ne_zero_of_isRed hlqR hlq0)
      cases hut : unitTestK ι fp R lq with
      | fail => exact absurd hut hu
      | split G H =>
        rw [hut] at hres; subst hres
        exact ⟨fun h => (by cases h), fun r hr => (by cases hr)⟩
      | unit li =>
        rw [hut] at hres
        simp only at hres
        set p' := tTrim p
        set q' := tTrim q
        set L := (tSubShift ((CompPoly.CPolynomial.mapRingHom ι R)) p' q' (eRed ((CompPoly.CPolynomial.mapRingHom ι R)) (p'.getLastD 0 * li))
          (p'.length - q'.length)).dropLast
        have hq'len := List.length_pos_of_ne_nil hq0
        have hLlen : L.length = p'.length - 1 := by
          simp only [L, List.length_dropLast, length_tSubShift]
          omega
        have hLred : ∀ x ∈ L, IsRed ((CompPoly.CPolynomial.mapRingHom ι R)) x := fun x hx =>
          isRed_tSubShift _ hRK _ _ _ _ x (List.dropLast_subset _ hx)
        have hq'red : ∀ x ∈ q', IsRed ((CompPoly.CPolynomial.mapRingHom ι R)) x := fun x hx => hq x (mem_of_mem_tTrim hx)
        have hq'0 : tTrim q' ≠ [] := by rw [tTrim_tTrim]; exact hq0
        obtain ⟨ih1, ih2⟩ := dynRem_total_genK fuel L q' hLred hq'red hq'0
          (lt_of_le_of_lt (length_tTrim_le L) (by omega))
        subst hres
        refine ⟨ih1, fun r hr => ?_⟩
        obtain ⟨hr1, hr2⟩ := ih2 r hr
        exact ⟨hr1, by rw [tTrim_tTrim] at hr2; exact hr2⟩

/-- `dynGcd` never fails on reduced lists with enough fuel. -/
theorem dynGcd_total_genK : ∀ (fuel : ℕ) (p q : List (Poly (K))),
    (∀ x ∈ p, IsRed ((CompPoly.CPolynomial.mapRingHom ι R)) x) → (∀ x ∈ q, IsRed ((CompPoly.CPolynomial.mapRingHom ι R)) x) → tTrim p ≠ [] →
      (tTrim q).length + 1 ≤ fuel → dynGcdK ι fp R fuel p q ≠ .fail
  | 0, _, _, _, _, _, hf => by omega
  | fuel + 1, p, q, hp, hq, hp0, hf => by
    intro hfail
    unfold dynGcdK at hfail
    simp only at hfail
    split_ifs at hfail with hq0
    · rw [List.getLast?_eq_some_getLast hp0] at hfail
      simp only at hfail
      have hlp0 := tTrim_getLast_ne p hp0
      have hlpR := hp _ (mem_of_mem_tTrim (List.getLast_mem hp0))
      have hu := unitTest_ne_fail_genK hrat hreadQ hread R hR h1 _ (eRed_ne_zero_of_isRed hlpR hlp0)
      cases hut : unitTestK ι fp R ((tTrim p).getLast hp0) with
      | fail => exact hu hut
      | split G H => rw [hut] at hfail; cases hfail
      | unit li => rw [hut] at hfail; cases hfail
    · have hq'red : ∀ x ∈ tTrim q, IsRed ((CompPoly.CPolynomial.mapRingHom ι R)) x := fun x hx => hq x (mem_of_mem_tTrim hx)
      have hq'0 : tTrim (tTrim q) ≠ [] := by rw [tTrim_tTrim]; exact hq0
      obtain ⟨hr1, hr2⟩ := dynRem_total_genK hrat hreadQ hread R hR h1 (p.length + 1) p (tTrim q) hp hq'red hq'0
        (Nat.lt_succ_of_le (length_tTrim_le p))
      cases hr : dynRemK ι fp R (p.length + 1) p (tTrim q) with
      | fail => exact hr1 hr
      | split G H => rw [hr] at hfail; cases hfail
      | gcd r =>
        rw [hr] at hfail
        obtain ⟨hrr, hrl⟩ := hr2 r hr
        rw [tTrim_tTrim] at hrl
        exact dynGcd_total_genK fuel (tTrim q) r hq'red hrr hq'0 (by omega) hfail

end Total

/-- **`dynGcd` never fails at the call's shape** (generic form, `deg B ≤ deg d`: the exp stage's
shape; `dynGcd_ne_fail_le` over `K₀`). -/
theorem dynGcd_ne_fail_leK 
    (hrat : ∀ R : Poly K₀, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 → G ∣ (CompPoly.CPolynomial.mapRingHom ι R) →
      ∃ Gq : Poly K₀, G = (CompPoly.CPolynomial.mapRingHom ι Gq))
    (hreadQ : ∀ Gq : Poly K₀, (fp.read ((CompPoly.CPolynomial.mapRingHom ι Gq))).isSome)
    (hread : ReadSound ι fp)
    (R : Poly K₀) (hR : R.leadingCoeff = 1) (h1 : 1 ≤ R.natDegree)
    (a B d : Poly K) (hd : d.leadingCoeff = 1) (_hd1 : 1 ≤ d.natDegree)
    (ha : a.natDegree < d.natDegree) (hB : B.natDegree ≤ d.natDegree) (fuel : ℕ)
    (hfuel : d.natDegree + 2 ≤ fuel) :
    dynGcdK ι fp R fuel (tConst d) (tRT ((CompPoly.CPolynomial.mapRingHom ι R)) a B) ≠ .fail := by
  have hRK := toK_ne_zero_genK (ι := ι) R hR
  have hRKdeg : 1 ≤ ((CompPoly.CPolynomial.mapRingHom ι R)).natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_mapRingHom,
      Polynomial.natDegree_map_eq_of_injective (ι).injective,
      ← CompPoly.CPolynomial.natDegree_toPoly]; exact h1
  have hpR : ∀ x ∈ tConst d, IsRed ((CompPoly.CPolynomial.mapRingHom ι R)) x := by
    intro x hx
    unfold tConst at hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact isRed_C _ hRKdeg _
  have hqR : ∀ x ∈ tRT ((CompPoly.CPolynomial.mapRingHom ι R)) a B, IsRed ((CompPoly.CPolynomial.mapRingHom ι R)) x := by
    intro x hx
    unfold tRT at hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact isRed_eRed _ _ hRK
  have hp0 : tTrim (tConst d) ≠ [] := by
    rw [tTrim_of_getLast_ne]
    · unfold tConst; simp
    · intro hS
      rw [List.getLast_eq_getElem]
      simp only [tConst, List.getElem_map, List.getElem_range, List.length_map, List.length_range,
        Nat.add_sub_cancel]
      intro h0
      have hlc : d.coeff d.natDegree = 1 := by
        rw [CompPoly.CPolynomial.coeff_toPoly, CompPoly.CPolynomial.natDegree_toPoly,
          ← Polynomial.leadingCoeff, ← CompPoly.CPolynomial.leadingCoeff_toPoly, hd]
      have := congrArg (fun p : Poly (K) => p.coeff 0) h0
      simp only [Poly.coeff_C_zero', hlc] at this
      rw [CompPoly.CPolynomial.coeff_toPoly, CompPoly.CPolynomial.toPoly_zero,
        Polynomial.coeff_zero] at this
      exact one_ne_zero this
  have hqlen : (tTrim (tRT ((CompPoly.CPolynomial.mapRingHom ι R)) a B)).length ≤ d.natDegree + 1 := by
    refine (length_tTrim_le _).trans ?_
    unfold tRT
    simp only [List.length_map, List.length_range]
    omega
  exact dynGcd_total_genK hrat hreadQ hread R hR h1 fuel _ _ hpR hqR hp0 (by omega)

/-- **`dynGcd` never fails at the call's shape** (generic form). -/
theorem dynGcd_ne_fail_genK 
    (hrat : ∀ R : Poly K₀, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 → G ∣ (CompPoly.CPolynomial.mapRingHom ι R) →
      ∃ Gq : Poly K₀, G = (CompPoly.CPolynomial.mapRingHom ι Gq))
    (hreadQ : ∀ Gq : Poly K₀, (fp.read ((CompPoly.CPolynomial.mapRingHom ι Gq))).isSome)
    (hread : ReadSound ι fp)
    (R : Poly K₀) (hR : R.leadingCoeff = 1) (h1 : 1 ≤ R.natDegree)
    (a B d : Poly K) (hd : d.leadingCoeff = 1) (_hd1 : 1 ≤ d.natDegree)
    (ha : a.natDegree < d.natDegree) (hB : B.natDegree < d.natDegree) (fuel : ℕ)
    (hfuel : d.natDegree + 2 ≤ fuel) :
    dynGcdK ι fp R fuel (tConst d) (tRT ((CompPoly.CPolynomial.mapRingHom ι R)) a B) ≠ .fail :=
  dynGcd_ne_fail_leK hrat hreadQ hread R hR h1 a B d hd _hd1 ha hB.le fuel hfuel


/-! ### from Risch/Run/LeafSpec.lean -/

variable {k : Type*} [Field k] [CharZero k] (φ : K →+* k) (α : k)

theorem evalAt_tRTK (R : Poly K₀) (hα : ((CompPoly.CPolynomial.toPoly R).map ((φ.comp ι))).IsRoot α)
    (a B : Poly K) :
    evalAt φ (tRT ((CompPoly.CPolynomial.mapRingHom ι R)) a B) α = pm φ a - Polynomial.C α * pm φ B := by
  rw [evalAt_def]
  unfold tRT
  rw [List.length_map, List.length_range]
  set N := max a.natDegree B.natDegree + 1
  have hA := Polynomial.as_sum_range' (pm φ a) N (by rw [natDegree_pm]; omega)
  have hB := Polynomial.as_sum_range' (pm φ B) N (by rw [natDegree_pm]; omega)
  rw [hA, hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
    evZ_eRedK R hα, map_sub, map_mul, evZ_apply, evZ_apply, evZ_apply, pm_C, pm_C, pm_X,
    Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X, coeff_pm, coeff_pm,
    ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_sub, map_mul]
  ring

variable {φ α}

/-- A gcd from `dynGcd` has reduced entries. -/
theorem dynGcd_gcd_redK (R : Poly K₀) (hR : (CompPoly.CPolynomial.mapRingHom ι R) ≠ 0) :
    ∀ (fuel : ℕ) (p q S : List (Poly K)), dynGcdK ι fp R fuel p q = .gcd S →
      ∀ x ∈ S, IsRed ((CompPoly.CPolynomial.mapRingHom ι R)) x
  | 0, _, _, _, h => by cases h
  | fuel + 1, p, q, S, h => by
    unfold dynGcdK at h
    simp only at h
    split_ifs at h
    · split at h
      · cases h
      · split at h
        · cases h
          intro x hx
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
          exact isRed_eRed _ _ hR
        · cases h
        · cases h
    · split at h
      · exact dynGcd_gcd_redK R hR fuel _ _ S h
      · cases h
      · cases h

variable [Differential K]

theorem rootSumOfST_specK (tp : Poly K) (R : Poly K₀) (S : List (Poly K)) (r : RootSumC K₀ (Frac K))
    (h : rootSumOfSTK ι tp R S = some r) : r.R = R ∧ r.S = tToZ S R.natDegree := by
  unfold rootSumOfSTK at h
  simp only at h
  split_ifs at h
  cases h
  exact ⟨rfl, rfl⟩

theorem rootSumOfST_R_ne_zeroK (tp : Poly K) (S : List (Poly K)) (r : RootSumC K₀ (Frac K))
    (h : rootSumOfSTK ι tp 0 S = some r) : False := by
  unfold rootSumOfSTK at h
  simp only at h
  split_ifs at h with hx
  apply hx
  left
  have h0 : tToZ S (0 : Poly K₀).natDegree = 0 := by
    rw [show (0 : Poly K₀).natDegree = 0 by
      rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_zero,
        Polynomial.natDegree_zero]]
    apply CompPoly.CPolynomial.toPoly_injective
    ext m
    rw [← CompPoly.CPolynomial.coeff_toPoly, tToZ, CompPoly.CPolynomial.coeff_ofArray,
      CompPoly.CPolynomial.toPoly_zero, Polynomial.coeff_zero]
    simp
  have h0' : CompPoly.CPolynomial.mapRingHom ((Frac.C : K →+* Frac K).comp ι) (0 : Poly K₀) = 0 := by
    apply CompPoly.CPolynomial.toPoly_injective
    rw [CompPoly.CPolynomial.toPoly_mapRingHom, CompPoly.CPolynomial.toPoly_zero, Polynomial.map_zero,
      CompPoly.CPolynomial.toPoly_zero]
  rw [h0, h0']
  rw [xgcdUFuel]
  simp

/-- **The leaves** of a successful `rootSumsB`. -/
theorem rootSumsBT_leafK (tp : Poly K) (a B d : Poly K) : ∀ (fuel : ℕ) (R : Poly K₀)
    (rs : List (RootSumC K₀ (Frac K))), rootSumsBTK ι fp tp a B d fuel R = some rs → ∀ r ∈ rs,
      ∃ S, dynGcdK ι fp r.R (d.natDegree + 2) (tConst d) (tRT ((CompPoly.CPolynomial.mapRingHom ι r.R)) a B) = .gcd S ∧
        rootSumOfSTK ι tp r.R S = some r
  | 0, _, _, h => by cases h
  | fuel + 1, R, rs, h => by
    unfold rootSumsBTK at h
    split at h
    · rename_i S hS
      cases hr : rootSumOfSTK ι tp R S with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        cases h
        intro r' hr'
        rw [List.mem_singleton.mp hr']
        have hR := (rootSumOfST_specK tp R S r hr).1
        exact ⟨S, by rw [hR]; exact hS, by rw [hR]; exact hr⟩
    · split at h
      · rename_i l₁ l₂ h₁ h₂
        cases h
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact rootSumsBT_leafK tp a B d fuel _ l₁ h₁ r hr
        · exact rootSumsBT_leafK tp a B d fuel _ l₂ h₂ r hr
      · cases h
    · cases h

theorem one_le_natDegree_of_rootK (R : Poly K₀) (hR : R ≠ 0) {α : k}
    (hα : ((CompPoly.CPolynomial.toPoly R).map ((φ.comp ι))).IsRoot α) : 1 ≤ R.natDegree := by
  by_contra h0
  have h0' : (CompPoly.CPolynomial.toPoly R).natDegree = 0 := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly]; omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0', Polynomial.map_C, Polynomial.IsRoot,
    Polynomial.eval_C, map_eq_zero_iff _ ((φ.comp ι)).injective] at hα
  apply hR
  apply CompPoly.CPolynomial.toPoly_injective
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0', hα, map_zero, CompPoly.CPolynomial.toPoly_zero]

theorem rootSumsBT_root_gcdK {k : Type*} [Field k] [CharZero k] (φ : K →+* k) (tp : Poly K)
    (a B d : Poly K) (fuel : ℕ) (R : Poly K₀) (rs : List (RootSumC K₀ (Frac K)))
    (h : rootSumsBTK ι fp tp a B d fuel R = some rs) (r : RootSumC K₀ (Frac K)) (hr : r ∈ rs) (α : k)
    (hα : ((CompPoly.CPolynomial.toPoly r.R).map ((φ.comp ι))).IsRoot α) :
    ∃ G : k[X], G.Monic ∧ G ∣ pm φ d ∧ G ∣ pm φ a - Polynomial.C α * pm φ B ∧
      (∀ w : k[X], w ∣ pm φ d → w ∣ pm φ a - Polynomial.C α * pm φ B → w ∣ G) ∧
      ((CompPoly.CPolynomial.toPoly r.S).map (psiF φ)).eval (algebraMap k (RatFunc k) α) =
        algebraMap k[X] (RatFunc k) G := by
  obtain ⟨S, hS, hrs⟩ := rootSumsBT_leafK tp a B d fuel R rs h r hr
  have hSr := (rootSumOfST_specK tp r.R S r hrs).2
  have hR0 : r.R ≠ 0 := fun h0 => rootSumOfST_R_ne_zeroK tp S r (h0 ▸ hrs)
  have h1 := one_le_natDegree_of_rootK r.R hR0 hα
  have hKdeg : ((CompPoly.CPolynomial.mapRingHom ι r.R)).natDegree = r.R.natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_mapRingHom,
      Polynomial.natDegree_map_eq_of_injective (ι).injective,
      ← CompPoly.CPolynomial.natDegree_toPoly]
  have hRK : (CompPoly.CPolynomial.mapRingHom ι r.R) ≠ 0 := fun h0 => by
    rw [h0, CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.natDegree_zero] at hKdeg; omega
  have hSdeg : ∀ x ∈ S, x.natDegree < r.R.natDegree := fun x hx => by
    rw [← hKdeg]
    exact natDegree_lt_of_isRed (dynGcd_gcd_redK r.R hRK _ _ _ S hS x hx) (by omega)
  obtain ⟨hm, hp, hq, hg⟩ := dynGcd_specK r.R _ _ _ S hS φ α hα
  simp only [evalAt_tConst, evalAt_tRTK φ α r.R hα] at hp hq hg
  exact ⟨evalAt φ S α, hm, hp, hq, hg, by rw [hSr]; exact tToZ_eval φ S _ hSdeg α⟩

/-! ### from Risch/Run/RootOkSpec.lean -/

theorem xgcd_deriv_fuelK (R : Poly K₀) :
    (CompPoly.CPolynomial.derivative R).toPoly.degree < (R.val.size + R.val.size + 1 : ℕ) := by
  have hR : R.toPoly.degree < R.val.size := by
    rw [← CompPoly.CPolynomial.degree_toPoly]
    exact CompPoly.CPolynomial.mem_degreeLT.mp
      (CompPoly.CPolynomial.mem_degreeLT_iff_size_le.mpr le_rfl)
  rw [CompPoly.CPolynomial.derivative_toPoly]
  refine lt_of_le_of_lt (Polynomial.degree_derivative_le) (lt_of_lt_of_le hR ?_)
  exact WithBot.coe_le_coe.2 (show R.val.size ≤ R.val.size + R.val.size + 1 by omega)

/-- **One root sum passes `rootOkC ((Frac.C : K →+* Frac K).comp ι)`** (core 4): the two Bézout identities and the division. -/
theorem rootSumOfST_rootOkK (tp : Poly K) (R : Poly K₀) (S : List (Poly K)) (r : RootSumC K₀ (Frac K))
    (h : rootSumOfSTK ι tp R S = some r) (hR : R ≠ 0) (h1 : 1 ≤ R.natDegree) (h0 : R.eval 0 ≠ 0) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    rootOkC ((Frac.C : K →+* Frac K).comp ι) r = true := by
  let _ : Differential (Frac K) := ⟨Frac.derivation tp⟩
  unfold rootSumOfSTK at h
  simp only at h
  split_ifs at h with hx
  cases h
  simp only [not_or, not_not] at hx
  obtain ⟨hx0, hxd, hy0, hyd⟩ := hx
  set SF := tToZ S R.natDegree
  set RF := (CompPoly.CPolynomial.mapRingHom ((Frac.C : K →+* Frac K).comp ι) R)
  set x := xgcdUFuel (SF.val.size + RF.val.size + 1) SF RF 1 0 0 1 with hxdef
  set y := xgcdUFuel (R.val.size + R.val.size + 1) R (CompPoly.CPolynomial.derivative R) 1 0 0 1
    with hydef
  obtain ⟨hxb, -⟩ := xgcdUFuel_spec SF RF _ SF RF 1 0 0 1 (by ring) (by ring) (gcdWit_fuel SF RF)
  obtain ⟨hyb, -⟩ := xgcdUFuel_spec R (CompPoly.CPolynomial.derivative R) _ R
    (CompPoly.CPolynomial.derivative R) 1 0 0 1 (by ring) (by ring) (xgcd_deriv_fuelK R)
  rw [← hxdef] at hxb
  rw [← hydef] at hyb
  have hxC := eq_C_of_natDegree_zero' x.1 hxd
  have hyC := eq_C_of_natDegree_zero' y.1 hyd
  have hC0 : ∀ {F : Type} [Field F] [DecidableEq F], (CompPoly.CPolynomial.C (0 : F) : Poly F) = 0 :=
    fun {F} _ _ => CompPoly.CPolynomial.toPoly_injective (by
      rw [CompPoly.CPolynomial.C_toPoly, map_zero, CompPoly.CPolynomial.toPoly_zero])
  have hx00 : x.1.coeff 0 ≠ 0 := by
    intro h'; apply hx0; rw [hxC, h']; exact hC0
  have hy00 : y.1.coeff 0 ≠ 0 := by
    intro h'; apply hy0; rw [hyC, h']; exact hC0
  have hRF0 : RF ≠ 0 := fun h' => hR (by
    apply CompPoly.CPolynomial.toPoly_injective
    have := congrArg CompPoly.CPolynomial.toPoly h'
    rw [CompPoly.CPolynomial.toPoly_mapRingHom, CompPoly.CPolynomial.toPoly_zero, Polynomial.map_eq_zero_iff
      ((Frac.C : K →+* Frac K).comp ι).injective] at this
    rw [this, CompPoly.CPolynomial.toPoly_zero])
  have hRFdeg : RF.natDegree = R.natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_mapRingHom,
      Polynomial.natDegree_map_eq_of_injective ((Frac.C : K →+* Frac K).comp ι).injective,
      ← CompPoly.CPolynomial.natDegree_toPoly]
  unfold rootOkC
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hR, h1⟩, h0⟩, ?_⟩, hx00⟩, one_ne_zero⟩, ?_⟩, ?_⟩, ?_⟩
  · -- the squarefree Bézout witness
    apply CompPoly.CPolynomial.toPoly_injective
    have hyP := congrArg CompPoly.CPolynomial.toPoly hyb
    have hyCP := congrArg CompPoly.CPolynomial.toPoly hyC
    simp only [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.C_toPoly] at hyP hyCP ⊢
    rw [CompPoly.CPolynomial.toPoly_one]
    have hCC : Polynomial.C (y.1.coeff 0)⁻¹ * Polynomial.C (y.1.coeff 0) = (1 : K₀[X]) := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hy00, Polynomial.C_1]
    linear_combination (Polynomial.C (y.1.coeff 0)⁻¹) * hyP + (Polynomial.C (y.1.coeff 0)⁻¹) * hyCP
      + hCC
  · -- the remainder `g` has degree below `R`
    by_cases hg : CompPoly.CPolynomial.modU (CompPoly.CPolynomial.X * dz SF * x.2.1) RF = 0
    · exact Or.inl hg
    · right
      have hgP : (CompPoly.CPolynomial.modU (CompPoly.CPolynomial.X * dz SF * x.2.1) RF).toPoly ≠ 0 :=
        (CompPoly.CPolynomial.toPoly_eq_zero_iff _).not.mpr hg
      rw [← hRFdeg, CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly RF]
      rw [CompPoly.CPolynomial.modU_toPoly _ _ hRF0] at hgP ⊢
      exact Polynomial.natDegree_mod_lt _ (by
        rw [← CompPoly.CPolynomial.natDegree_toPoly, hRFdeg]; omega)
  · -- `S·A − C B = R·Q`
    linear_combination hxb + hxC
  · -- `e·X·DS·A = g + R·H`
    set P := CompPoly.CPolynomial.X * dz SF * x.2.1
    have hdiv : P = CompPoly.CPolynomial.modU P RF + RF * CompPoly.CPolynomial.divR P RF := by
      apply CompPoly.CPolynomial.toPoly_injective
      rw [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul RF,
        CompPoly.CPolynomial.modU_toPoly _ _ hRF0, toPoly_divR]
      exact (EuclideanDomain.mod_add_div _ _).symm
    have hL : CompPoly.CPolynomial.C (((Frac.C : K →+* Frac K).comp ι) (1 : K₀)) * CompPoly.CPolynomial.X * dz SF *
        x.2.1 = P := by
      apply CompPoly.CPolynomial.toPoly_injective
      simp only [P, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
        map_one, one_mul]
    exact hL.trans hdiv

theorem rootSumsBT_leaf_dvdK (tp : Poly K) (a B d : Poly K) : ∀ (fuel : ℕ) (R : Poly K₀),
    R.leadingCoeff = 1 → 1 ≤ R.natDegree → ∀ (rs : List (RootSumC K₀ (Frac K))),
      rootSumsBTK ι fp tp a B d fuel R = some rs → ∀ r ∈ rs, 1 ≤ r.R.natDegree ∧ r.R ∣ R
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, R, hR, h1, rs, h => by
    unfold rootSumsBTK at h
    split at h
    · rename_i S _
      cases hr : rootSumOfSTK ι tp R S with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        cases h
        intro r' hr'
        rw [List.mem_singleton.mp hr', (rootSumOfST_specK tp R S r hr).1]
        exact ⟨h1, dvd_rfl⟩
    · rename_i G H hsplit
      obtain ⟨hG, hG0, hGR, hGH⟩ := dynGcd_splitK R _ _ _ G H hsplit
      have hH := leadingCoeff_cofactorK hR hG hGH
      have hHdeg : 1 ≤ H.natDegree := by
        have hRP : R.toPoly = G.toPoly * H.toPoly := by rw [← CompPoly.CPolynomial.toPoly_mul, hGH]
        have hGm : G.toPoly.Monic := by
          rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hG
        have hHm : H.toPoly.Monic := by
          rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hH
        have := congrArg Polynomial.natDegree hRP
        rw [Polynomial.natDegree_mul hGm.ne_zero hHm.ne_zero, ← CompPoly.CPolynomial.natDegree_toPoly,
          ← CompPoly.CPolynomial.natDegree_toPoly, ← CompPoly.CPolynomial.natDegree_toPoly] at this
        omega
      split at h
      · rename_i l₁ l₂ h₁ h₂
        cases h
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨a1, a2⟩ := rootSumsBT_leaf_dvdK tp a B d fuel G hG hG0 l₁ h₁ r hr
          exact ⟨a1, a2.trans ⟨H, hGH.symm⟩⟩
        · obtain ⟨a1, a2⟩ := rootSumsBT_leaf_dvdK tp a B d fuel H hH hHdeg l₂ h₂ r hr
          exact ⟨a1, a2.trans ⟨G, by rw [← hGH, mul_comm]⟩⟩
      · cases h
    · cases h

/-- **The output passes `rootOkC ((Frac.C : K →+* Frac K).comp ι)`** (core 4; Appendix I v2 §4, signed off). -/
theorem rootSumsBT_rootOkK (tp : Poly K) (a B d : Poly K) (_hd : d.leadingCoeff = 1)
    (_hd1 : 1 ≤ d.natDegree) (fuel : ℕ) (R : Poly K₀) (hR : R.leadingCoeff = 1)
    (h1 : 1 ≤ R.natDegree) (h0 : R.eval 0 ≠ 0) (_hsq : Squarefree (CompPoly.CPolynomial.toPoly R))
    (rs : List (RootSumC K₀ (Frac K))) (h : rootSumsBTK ι fp tp a B d fuel R = some rs) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    ∀ r ∈ rs, rootOkC ((Frac.C : K →+* Frac K).comp ι) r = true := by
  intro r hr
  obtain ⟨S, -, hrs⟩ := rootSumsBT_leafK tp a B d fuel R rs h r hr
  obtain ⟨hr1, ⟨c, hc⟩⟩ := rootSumsBT_leaf_dvdK tp a B d fuel R hR h1 rs h r hr
  have hR0 : r.R ≠ 0 := fun h' => by
    rw [h', CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.natDegree_zero] at hr1; omega
  have hr0 : r.R.eval 0 ≠ 0 := fun h' => h0 (by
    rw [CompPoly.CPolynomial.eval_toPoly] at h' ⊢
    rw [hc, CompPoly.CPolynomial.toPoly_mul, Polynomial.eval_mul, h', zero_mul])
  exact rootSumOfST_rootOkK tp r.R S r hrs hR0 hr1 hr0

/-! ### from Risch/Run/RootSumIsSome.lean -/

/-- **One root sum succeeds** after a successful `dynGcd` on a monic squarefree `R`. -/
theorem rootSumOfST_isSomeK (tp : Poly K) (a B d : Poly K) (_hd : d ≠ 0) (R : Poly K₀)
    (_hR : R.leadingCoeff = 1) (h1 : 1 ≤ R.natDegree)
    (hsq : Squarefree (CompPoly.CPolynomial.toPoly R)) (S : List (Poly K))
    (hS : dynGcdK ι fp R (d.natDegree + 2) (tConst d) (tRT ((CompPoly.CPolynomial.mapRingHom ι R)) a B) = .gcd S) :
    (rootSumOfSTK ι tp R S).isSome := by
  have hR0' : R.toPoly ≠ 0 := hsq.ne_zero
  have hKdeg : ((CompPoly.CPolynomial.mapRingHom ι R)).natDegree = R.natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_mapRingHom,
      Polynomial.natDegree_map_eq_of_injective (ι).injective,
      ← CompPoly.CPolynomial.natDegree_toPoly]
  have hRK : (CompPoly.CPolynomial.mapRingHom ι R) ≠ 0 := fun h0 => by
    rw [h0, CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.natDegree_zero] at hKdeg; omega
  have hSdeg : ∀ x ∈ S, x.natDegree < R.natDegree := fun x hx => by
    rw [← hKdeg]
    exact natDegree_lt_of_isRed (dynGcd_gcd_redK R hRK _ _ _ S hS x hx) (by omega)
  unfold rootSumOfSTK
  simp only
  rw [ite_eq_right]
  · rfl
  simp only [not_or, not_not]
  set SF := tToZ S R.natDegree
  set RF := (CompPoly.CPolynomial.mapRingHom ((Frac.C : K →+* Frac K).comp ι) R)
  obtain ⟨-, hxa⟩ := xgcdUFuel_spec SF RF _ SF RF 1 0 0 1 (by ring) (by ring) (gcdWit_fuel SF RF)
  obtain ⟨-, hya⟩ := xgcdUFuel_spec R (CompPoly.CPolynomial.derivative R) _ R
    (CompPoly.CPolynomial.derivative R) 1 0 0 1 (by ring) (by ring) (xgcd_deriv_fuelK R)
  -- `R` is coprime to `R′`
  have hy := ne_zero_natDegree_zero_of_assoc_unit _ hya (by
    have hsep := PerfectField.separable_iff_squarefree.mpr hsq
    rw [CompPoly.CPolynomial.derivative_toPoly]
    exact hsep.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _)
      (EuclideanDomain.gcd_dvd_right _ _))
  -- `S` is coprime to `R` over `K(t)`, through `RatFunc k̄`
  have hcop : IsCoprime SF.toPoly RF.toPoly := by
    let kb := AlgebraicClosure K
    let φ : K →+* kb := algebraMap K kb
    rw [← Polynomial.isCoprime_map (psiF φ)]
    have hP : RF.toPoly.map (psiF φ) =
        (R.toPoly.map ((φ.comp ι))).map (algebraMap kb (RatFunc kb)) := by
      rw [CompPoly.CPolynomial.toPoly_mapRingHom, Polynomial.map_map, Polynomial.map_map]
      congr 1
      exact RingHom.ext fun c => psiF_C φ (ι c)
    have hR0k : R.toPoly.map ((φ.comp ι)) ≠ 0 :=
      (Polynomial.map_ne_zero_iff ((φ.comp ι)).injective).mpr hR0'
    refine isCoprime_of_splits _ _ (by rw [hP]; exact IsAlgClosed.splits_domain _)
      (by rw [hP]; exact (Polynomial.map_ne_zero_iff
        (algebraMap kb (RatFunc kb)).injective).mpr hR0k) fun β hβ => ?_
    rw [hP] at hβ
    obtain ⟨α, rfl⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot hR0k hβ
    have hα : (R.toPoly.map ((φ.comp ι))).IsRoot α :=
      Polynomial.IsRoot.of_map hβ (algebraMap kb (RatFunc kb)).injective
    rw [tToZ_eval φ S _ hSdeg α]
    obtain ⟨hm, -⟩ := dynGcd_specK R _ _ _ S hS φ α hα
    exact RatFunc.algebraMap_ne_zero hm.ne_zero
  have hx := ne_zero_natDegree_zero_of_assoc_unit _ hxa
    (hcop.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

theorem rootSumsBT_isSome_genK
    (hrat : ∀ R : Poly K₀, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 → G ∣ (CompPoly.CPolynomial.mapRingHom ι R) →
      ∃ Gq : Poly K₀, G = (CompPoly.CPolynomial.mapRingHom ι Gq))
    (hreadQ : ∀ Gq : Poly K₀, (fp.read ((CompPoly.CPolynomial.mapRingHom ι Gq))).isSome)
    (hread : ReadSound ι fp)
    (tp : Poly K) (a B d : Poly K)
    (hd : d.leadingCoeff = 1) (hd1 : 1 ≤ d.natDegree) (ha : a.natDegree < d.natDegree)
    (hB : B.natDegree ≤ d.natDegree) (R : Poly K₀) (hR : R.leadingCoeff = 1)
    (h1 : 1 ≤ R.natDegree) (hsq : Squarefree (CompPoly.CPolynomial.toPoly R)) (fuel : ℕ)
    (hfuel : R.natDegree ≤ fuel) :
    (rootSumsBTK ι fp tp a B d fuel R).isSome := by
  have hd0 : d ≠ 0 := fun h => by
    rw [h, CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.natDegree_zero] at hd1; omega
  induction fuel generalizing R with
  | zero => omega
  | succ fuel ih =>
    unfold rootSumsBTK
    have hne := dynGcd_ne_fail_leK hrat hreadQ hread R hR h1 a B d hd hd1 ha hB (d.natDegree + 2) le_rfl
    cases hg : dynGcdK ι fp R (d.natDegree + 2) (tConst d) (tRT ((CompPoly.CPolynomial.mapRingHom ι R)) a B) with
    | fail => exact absurd hg hne
    | gcd S =>
      simp only
      have := rootSumOfST_isSomeK tp a B d hd0 R hR h1 hsq S hg
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp this
      rw [hr]; rfl
    | split G H =>
      simp only
      obtain ⟨hG, hG0, hGR, hGH⟩ := dynGcd_splitK R _ _ _ G H hg
      have hH := leadingCoeff_cofactorK hR hG hGH
      have hRP : R.toPoly = G.toPoly * H.toPoly := by rw [← CompPoly.CPolynomial.toPoly_mul, hGH]
      have hGm : G.toPoly.Monic := by
        rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hG
      have hHm : H.toPoly.Monic := by
        rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hH
      have hdeg : R.natDegree = G.natDegree + H.natDegree := by
        have := congrArg Polynomial.natDegree hRP
        rw [Polynomial.natDegree_mul hGm.ne_zero hHm.ne_zero] at this
        simpa only [← CompPoly.CPolynomial.natDegree_toPoly] using this
      have hGsq : Squarefree G.toPoly := hsq.squarefree_of_dvd ⟨H.toPoly, hRP⟩
      have hHsq : Squarefree H.toPoly := hsq.squarefree_of_dvd ⟨G.toPoly, by rw [hRP, mul_comm]⟩
      obtain ⟨l₁, h₁⟩ := Option.isSome_iff_exists.mp (ih G hG hG0 hGsq (by omega))
      obtain ⟨l₂, h₂⟩ := Option.isSome_iff_exists.mp (ih H hH (by omega) hHsq (by omega))
      rw [h₁, h₂]; rfl


/-! ### ADR 0039's `η₀` statements: the instances at `tp = C η₀` -/

/-- The instance at `tp = C η₀` (ADR 0039's statement). -/
theorem rootSumOfS_specK (η₀ : K) (R : Poly K₀) (S : List (Poly K)) (r : RootSumC K₀ (Frac K))
    (h : rootSumOfSK ι η₀ R S = some r) : r.R = R ∧ r.S = tToZ S R.natDegree :=
  rootSumOfST_specK (CompPoly.CPolynomial.C η₀) R S r h

/-- The instance at `tp = C η₀` (ADR 0039's statement). -/
theorem rootSumOfS_R_ne_zeroK (η₀ : K) (S : List (Poly K)) (r : RootSumC K₀ (Frac K))
    (h : rootSumOfSK ι η₀ 0 S = some r) : False :=
  rootSumOfST_R_ne_zeroK (CompPoly.CPolynomial.C η₀) S r h

/-- The instance at `tp = C η₀` (ADR 0039's statement). -/
theorem rootSumsB_leafK (η₀ : K) (a B d : Poly K) : ∀ (fuel : ℕ) (R : Poly K₀)
    (rs : List (RootSumC K₀ (Frac K))), rootSumsBK ι fp η₀ a B d fuel R = some rs → ∀ r ∈ rs,
      ∃ S, dynGcdK ι fp r.R (d.natDegree + 2) (tConst d) (tRT ((CompPoly.CPolynomial.mapRingHom ι r.R)) a B) = .gcd S ∧
        rootSumOfSK ι η₀ r.R S = some r :=
  fun fuel R rs h => rootSumsBT_leafK (CompPoly.CPolynomial.C η₀) a B d fuel R rs (by rwa [Risch.S2b.rootSumsBK_eq_T] at h)

/-- The instance at `tp = C η₀` (ADR 0039's statement). -/
theorem rootSumsB_root_gcdK {k : Type*} [Field k] [CharZero k] (φ : K →+* k) (η₀ : K)
    (a B d : Poly K) (fuel : ℕ) (R : Poly K₀) (rs : List (RootSumC K₀ (Frac K)))
    (h : rootSumsBK ι fp η₀ a B d fuel R = some rs) (r : RootSumC K₀ (Frac K)) (hr : r ∈ rs) (α : k)
    (hα : ((CompPoly.CPolynomial.toPoly r.R).map ((φ.comp ι))).IsRoot α) :
    ∃ G : k[X], G.Monic ∧ G ∣ pm φ d ∧ G ∣ pm φ a - Polynomial.C α * pm φ B ∧
      (∀ w : k[X], w ∣ pm φ d → w ∣ pm φ a - Polynomial.C α * pm φ B → w ∣ G) ∧
      ((CompPoly.CPolynomial.toPoly r.S).map (psiF φ)).eval (algebraMap k (RatFunc k) α) =
        algebraMap k[X] (RatFunc k) G :=
  rootSumsBT_root_gcdK φ (CompPoly.CPolynomial.C η₀) a B d fuel R rs (by rwa [Risch.S2b.rootSumsBK_eq_T] at h) r hr α hα

/-- The instance at `tp = C η₀` (ADR 0039's statement). -/
theorem rootSumOfS_rootOkK (η₀ : K) (R : Poly K₀) (S : List (Poly K)) (r : RootSumC K₀ (Frac K))
    (h : rootSumOfSK ι η₀ R S = some r) (hR : R ≠ 0) (h1 : 1 ≤ R.natDegree) (h0 : R.eval 0 ≠ 0) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    rootOkC ((Frac.C : K →+* Frac K).comp ι) r = true :=
  rootSumOfST_rootOkK (CompPoly.CPolynomial.C η₀) R S r h hR h1 h0

/-- The instance at `tp = C η₀` (ADR 0039's statement). -/
theorem rootSumsB_leaf_dvdK (η₀ : K) (a B d : Poly K) : ∀ (fuel : ℕ) (R : Poly K₀),
    R.leadingCoeff = 1 → 1 ≤ R.natDegree → ∀ (rs : List (RootSumC K₀ (Frac K))),
      rootSumsBK ι fp η₀ a B d fuel R = some rs → ∀ r ∈ rs, 1 ≤ r.R.natDegree ∧ r.R ∣ R :=
  fun fuel R hR h1 rs h => rootSumsBT_leaf_dvdK (CompPoly.CPolynomial.C η₀) a B d fuel R hR h1 rs (by rwa [Risch.S2b.rootSumsBK_eq_T] at h)

/-- The instance at `tp = C η₀` (ADR 0039's statement). -/
theorem rootSumsB_rootOkK (η₀ : K) (a B d : Poly K) (_hd : d.leadingCoeff = 1)
    (_hd1 : 1 ≤ d.natDegree) (fuel : ℕ) (R : Poly K₀) (hR : R.leadingCoeff = 1)
    (h1 : 1 ≤ R.natDegree) (h0 : R.eval 0 ≠ 0) (_hsq : Squarefree (CompPoly.CPolynomial.toPoly R))
    (rs : List (RootSumC K₀ (Frac K))) (h : rootSumsBK ι fp η₀ a B d fuel R = some rs) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    ∀ r ∈ rs, rootOkC ((Frac.C : K →+* Frac K).comp ι) r = true :=
  rootSumsBT_rootOkK (CompPoly.CPolynomial.C η₀) a B d _hd _hd1 fuel R hR h1 h0 _hsq rs (by rwa [Risch.S2b.rootSumsBK_eq_T] at h)

/-- The instance at `tp = C η₀` (ADR 0039's statement). -/
theorem rootSumOfS_isSomeK (η₀ : K) (a B d : Poly K) (_hd : d ≠ 0) (R : Poly K₀)
    (_hR : R.leadingCoeff = 1) (h1 : 1 ≤ R.natDegree)
    (hsq : Squarefree (CompPoly.CPolynomial.toPoly R)) (S : List (Poly K))
    (hS : dynGcdK ι fp R (d.natDegree + 2) (tConst d) (tRT ((CompPoly.CPolynomial.mapRingHom ι R)) a B) = .gcd S) :
    (rootSumOfSK ι η₀ R S).isSome :=
  rootSumOfST_isSomeK (CompPoly.CPolynomial.C η₀) a B d _hd R _hR h1 hsq S hS

/-- The instance at `tp = C η₀` (ADR 0039's statement). -/
theorem rootSumsB_isSome_genK
    (hrat : ∀ R : Poly K₀, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 → G ∣ (CompPoly.CPolynomial.mapRingHom ι R) →
      ∃ Gq : Poly K₀, G = (CompPoly.CPolynomial.mapRingHom ι Gq))
    (hreadQ : ∀ Gq : Poly K₀, (fp.read ((CompPoly.CPolynomial.mapRingHom ι Gq))).isSome)
    (hread : ReadSound ι fp)
    (η₀ : K) (a B d : Poly K)
    (hd : d.leadingCoeff = 1) (hd1 : 1 ≤ d.natDegree) (ha : a.natDegree < d.natDegree)
    (hB : B.natDegree < d.natDegree) (R : Poly K₀) (hR : R.leadingCoeff = 1)
    (h1 : 1 ≤ R.natDegree) (hsq : Squarefree (CompPoly.CPolynomial.toPoly R)) (fuel : ℕ)
    (hfuel : R.natDegree ≤ fuel) :
    (rootSumsBK ι fp η₀ a B d fuel R).isSome := by
  rw [Risch.S2b.rootSumsBK_eq_T]
  exact rootSumsBT_isSome_genK hrat hreadQ hread (CompPoly.CPolynomial.C η₀) a B d hd hd1 ha hB.le R hR h1 hsq fuel hfuel

end Risch.S2
