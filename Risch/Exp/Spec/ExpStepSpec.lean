import Risch.Exp.Spec.BaseChange
import Risch.Exp.Spec.SpecialDenomSpec
import Risch.Run.LogStageTotal
import Risch.Run.RischSound
import Risch.Run.IntCheck
import Risch.Run.RemPolySpec
import Risch.Run.LogPartSpec

/-!
# P11a item (3): the exp step's stage (`expLogStage`, draft v5 §7)

* `expLogStage_ok_eq`, `expLogStage_ok_zero`: the decomposition `f = v₀′ + Σ logs + Σ roots +
  Σ_{i ∈ s ∪ {0}} aᵢθⁱ` (`0 ∉ s`);
* `expLogStage_no`: the residue exit's "no" (Thm 5.6.1 with `η = η₀·t`), in the model;
* `expLogStage_ne_err`: never an internal error on regular P11a towers (the P10c totality chain
  ported to a general derivation `tp`, with `deg B ≤ deg d` for exp; the remainder is Laurent).
-/

/-!
# P11a (3), group G3: the exp step's stage (`expLogStage_ok_eq`, `expLogStage_ok_zero`,
`expLogStage_no`, `expLogStage_ne_err`)

Statements copied verbatim from `W1.lean` section G3. Helpers: ports of the P10c log-step
lemmas to the derivation `tp` (suffix `T`, or `xI_…` for the stage inputs).
-/
open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

namespace Risch.Exp

universe u

set_option linter.unusedSectionVars false

theorem dynGcd_ne_fail_le {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]
    (hrat : ∀ R : Poly ℚ, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 → G ∣ toK K R →
      ∃ Gq : Poly ℚ, G = toK K Gq)
    (hreadQ : ∀ Gq : Poly ℚ, (readMonic (toK K Gq)).isSome)
    (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (R : Poly ℚ) (hR : R.leadingCoeff = 1) (h1 : 1 ≤ R.natDegree)
    (a B d : Poly K) (hd : d.leadingCoeff = 1) (_hd1 : 1 ≤ d.natDegree)
    (ha : a.natDegree < d.natDegree) (hB : B.natDegree ≤ d.natDegree) (fuel : ℕ)
    (hfuel : d.natDegree + 2 ≤ fuel) :
    dynGcd R fuel (tConst d) (tRT (toK (K) R) a B) ≠ .fail := by
  have hRK := toK_ne_zero_gen (K := K) R hR
  have hRKdeg : 1 ≤ (toK (K) R).natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, toPoly_toK,
      Polynomial.natDegree_map_eq_of_injective (Rat.castHom (K)).injective,
      ← CompPoly.CPolynomial.natDegree_toPoly]; exact h1
  have hpR : ∀ x ∈ tConst d, IsRed (toK (K) R) x := by
    intro x hx
    unfold tConst at hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact isRed_C _ hRKdeg _
  have hqR : ∀ x ∈ tRT (toK (K) R) a B, IsRed (toK (K) R) x := by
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
  have hqlen' : (tTrim (tRT (toK (K) R) a B)).length ≤ d.natDegree + 1 := by
    refine (length_tTrim_le _).trans ?_
    unfold tRT
    simp only [List.length_map, List.length_range]
    omega
  exact dynGcd_total_gen hrat hreadQ hread R hR h1 fuel _ _ hpR hqR hp0 (by omega)

section PortA
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] [Differential K]

theorem rootSumOfST_R (tp : Poly K) (R : Poly ℚ) (S : List (Poly K)) (r : RootSumG (Frac K))
    (h : rootSumOfST tp R S = some r) : r.R = R := by
  unfold rootSumOfST at h
  simp only at h
  split_ifs at h
  cases h
  rfl

theorem rootSumsBT_prod_aux (tp : Poly K) (a B d : Poly K) : ∀ (fuel : ℕ) (R : Poly ℚ),
    R.leadingCoeff = 1 → ∀ (rs : List (RootSumG (Frac K))), rootSumsBT tp a B d fuel R = some rs →
      (rs.map (·.R)).prod = R ∧ ∀ r ∈ rs, r.R.leadingCoeff = 1
  | 0, _, _, _, h => by cases h
  | fuel + 1, R, hR, rs, h => by
    unfold rootSumsBT at h
    split at h
    · rename_i S _
      cases hr : rootSumOfST tp R S with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        cases h
        have := rootSumOfST_R tp R S r hr
        refine ⟨by simp [this], fun r' hr' => ?_⟩
        rw [List.mem_singleton.mp hr', this]; exact hR
    · rename_i G H hsplit
      obtain ⟨hG, -, -, hGH⟩ := dynGcd_split R _ _ _ G H hsplit
      have hH := leadingCoeff_cofactor hR hG hGH
      split at h
      · rename_i l₁ l₂ h₁ h₂
        cases h
        obtain ⟨p₁, m₁⟩ := rootSumsBT_prod_aux tp a B d fuel G hG l₁ h₁
        obtain ⟨p₂, m₂⟩ := rootSumsBT_prod_aux tp a B d fuel H hH l₂ h₂
        refine ⟨by rw [List.map_append, List.prod_append, p₁, p₂, hGH], fun r hr => ?_⟩
        rcases List.mem_append.mp hr with hr | hr
        · exact m₁ r hr
        · exact m₂ r hr
      · cases h
    · cases h

theorem rootSumOfST_spec (tp : Poly K) (R : Poly ℚ) (S : List (Poly K)) (r : RootSumG (Frac K))
    (h : rootSumOfST tp R S = some r) : r.R = R ∧ r.S = tToZ S R.natDegree := by
  unfold rootSumOfST at h
  simp only at h
  split_ifs at h
  cases h
  exact ⟨rfl, rfl⟩

theorem rootSumOfST_R_ne_zero (tp : Poly K) (S : List (Poly K)) (r : RootSumG (Frac K))
    (h : rootSumOfST tp 0 S = some r) : False := by
  unfold rootSumOfST at h
  simp only at h
  split_ifs at h with hx
  apply hx
  left
  have h0 : tToZ S (0 : Poly ℚ).natDegree = 0 := by
    rw [show (0 : Poly ℚ).natDegree = 0 by
      rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_zero,
        Polynomial.natDegree_zero]]
    apply CompPoly.CPolynomial.toPoly_injective
    ext m
    rw [← CompPoly.CPolynomial.coeff_toPoly, tToZ, CompPoly.CPolynomial.coeff_ofArray,
      CompPoly.CPolynomial.toPoly_zero, Polynomial.coeff_zero]
    simp
  have h0' : toK (Frac K) (0 : Poly ℚ) = 0 := by
    apply CompPoly.CPolynomial.toPoly_injective
    rw [toPoly_toK, CompPoly.CPolynomial.toPoly_zero, Polynomial.map_zero,
      CompPoly.CPolynomial.toPoly_zero]
  rw [h0, h0']
  rw [xgcdUFuel]
  simp

theorem rootSumsBT_leaf (tp : Poly K) (a B d : Poly K) : ∀ (fuel : ℕ) (R : Poly ℚ)
    (rs : List (RootSumG (Frac K))), rootSumsBT tp a B d fuel R = some rs → ∀ r ∈ rs,
      ∃ S, dynGcd r.R (d.natDegree + 2) (tConst d) (tRT (toK K r.R) a B) = .gcd S ∧
        rootSumOfST tp r.R S = some r
  | 0, _, _, h => by cases h
  | fuel + 1, R, rs, h => by
    unfold rootSumsBT at h
    split at h
    · rename_i S hS
      cases hr : rootSumOfST tp R S with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        cases h
        intro r' hr'
        rw [List.mem_singleton.mp hr']
        have hR := (rootSumOfST_spec tp R S r hr).1
        exact ⟨S, by rw [hR]; exact hS, by rw [hR]; exact hr⟩
    · split at h
      · rename_i l₁ l₂ h₁ h₂
        cases h
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact rootSumsBT_leaf tp a B d fuel _ l₁ h₁ r hr
        · exact rootSumsBT_leaf tp a B d fuel _ l₂ h₂ r hr
      · cases h
    · cases h

theorem rootSumsBT_root_gcd {k : Type*} [Field k] [CharZero k] (φ : K →+* k) (tp : Poly K)
    (a B d : Poly K) (fuel : ℕ) (R : Poly ℚ) (rs : List (RootSumG (Frac K)))
    (h : rootSumsBT tp a B d fuel R = some rs) (r : RootSumG (Frac K)) (hr : r ∈ rs) (α : k)
    (hα : ((CompPoly.CPolynomial.toPoly r.R).map (Rat.castHom k)).IsRoot α) :
    ∃ G : k[X], G.Monic ∧ G ∣ pm φ d ∧ G ∣ pm φ a - Polynomial.C α * pm φ B ∧
      (∀ w : k[X], w ∣ pm φ d → w ∣ pm φ a - Polynomial.C α * pm φ B → w ∣ G) ∧
      ((CompPoly.CPolynomial.toPoly r.S).map (psiF φ)).eval (algebraMap k (RatFunc k) α) =
        algebraMap k[X] (RatFunc k) G := by
  obtain ⟨S, hS, hrs⟩ := rootSumsBT_leaf tp a B d fuel R rs h r hr
  have hSr := (rootSumOfST_spec tp r.R S r hrs).2
  have hR0 : r.R ≠ 0 := fun h0 => rootSumOfST_R_ne_zero tp S r (h0 ▸ hrs)
  have h1 := one_le_natDegree_of_root r.R hR0 hα
  have hKdeg : (toK K r.R).natDegree = r.R.natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, toPoly_toK,
      Polynomial.natDegree_map_eq_of_injective (Rat.castHom K).injective,
      ← CompPoly.CPolynomial.natDegree_toPoly]
  have hRK : toK K r.R ≠ 0 := fun h0 => by
    rw [h0, CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.natDegree_zero] at hKdeg; omega
  have hSdeg : ∀ x ∈ S, x.natDegree < r.R.natDegree := fun x hx => by
    rw [← hKdeg]
    exact natDegree_lt_of_isRed (dynGcd_gcd_red r.R hRK _ _ _ S hS x hx) (by omega)
  obtain ⟨hm, hp, hq, hg⟩ := dynGcd_spec r.R _ _ _ S hS φ α hα
  simp only [evalAt_tConst, evalAt_tRT φ α r.R hα] at hp hq hg
  exact ⟨evalAt φ S α, hm, hp, hq, hg, by rw [hSr]; exact tToZ_eval φ S _ hSdeg α⟩

theorem rootSumOfST_rootOk (tp : Poly K) (R : Poly ℚ) (S : List (Poly K)) (r : RootSumG (Frac K))
    (h : rootSumOfST tp R S = some r) (hR : R ≠ 0) (h1 : 1 ≤ R.natDegree) (h0 : R.eval 0 ≠ 0) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    rootOkG r = true := by
  letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
  unfold rootSumOfST at h
  simp only at h
  split_ifs at h with hx
  cases h
  simp only [not_or, not_not] at hx
  obtain ⟨hx0, hxd, hy0, hyd⟩ := hx
  set SF := tToZ S R.natDegree
  set RF := toK (Frac K) R
  set x := xgcdUFuel (SF.val.size + RF.val.size + 1) SF RF 1 0 0 1 with hxdef
  set y := xgcdUFuel (R.val.size + R.val.size + 1) R (CompPoly.CPolynomial.derivative R) 1 0 0 1
    with hydef
  obtain ⟨hxb, -⟩ := xgcdUFuel_spec SF RF _ SF RF 1 0 0 1 (by ring) (by ring) (gcdWit_fuel SF RF)
  obtain ⟨hyb, -⟩ := xgcdUFuel_spec R (CompPoly.CPolynomial.derivative R) _ R
    (CompPoly.CPolynomial.derivative R) 1 0 0 1 (by ring) (by ring) (xgcd_deriv_fuel R)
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
    rw [toPoly_toK, CompPoly.CPolynomial.toPoly_zero, Polynomial.map_eq_zero_iff
      (Rat.castHom (Frac K)).injective] at this
    rw [this, CompPoly.CPolynomial.toPoly_zero])
  have hRFdeg : RF.natDegree = R.natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, toPoly_toK,
      Polynomial.natDegree_map_eq_of_injective (Rat.castHom (Frac K)).injective,
      ← CompPoly.CPolynomial.natDegree_toPoly]
  unfold rootOkG
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hR, h1⟩, h0⟩, ?_⟩, hx00⟩, one_ne_zero⟩, ?_⟩, ?_⟩, ?_⟩
  · -- the squarefree Bézout witness
    apply CompPoly.CPolynomial.toPoly_injective
    have hyP := congrArg CompPoly.CPolynomial.toPoly hyb
    have hyCP := congrArg CompPoly.CPolynomial.toPoly hyC
    simp only [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.C_toPoly] at hyP hyCP ⊢
    rw [CompPoly.CPolynomial.toPoly_one]
    have hCC : Polynomial.C (y.1.coeff 0)⁻¹ * Polynomial.C (y.1.coeff 0) = (1 : ℚ[X]) := by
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
    have hL : CompPoly.CPolynomial.C (((1 : ℚ) : ℚ) : Frac K) * CompPoly.CPolynomial.X * dz SF *
        x.2.1 = P := by
      apply CompPoly.CPolynomial.toPoly_injective
      simp only [P, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly, Rat.cast_one,
        map_one, one_mul]
    exact hL.trans hdiv

theorem rootSumsBT_leaf_dvd (tp : Poly K) (a B d : Poly K) : ∀ (fuel : ℕ) (R : Poly ℚ),
    R.leadingCoeff = 1 → 1 ≤ R.natDegree → ∀ (rs : List (RootSumG (Frac K))),
      rootSumsBT tp a B d fuel R = some rs → ∀ r ∈ rs, 1 ≤ r.R.natDegree ∧ r.R ∣ R
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, R, hR, h1, rs, h => by
    unfold rootSumsBT at h
    split at h
    · rename_i S _
      cases hr : rootSumOfST tp R S with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        cases h
        intro r' hr'
        rw [List.mem_singleton.mp hr', (rootSumOfST_spec tp R S r hr).1]
        exact ⟨h1, dvd_rfl⟩
    · rename_i G H hsplit
      obtain ⟨hG, hG0, hGR, hGH⟩ := dynGcd_split R _ _ _ G H hsplit
      have hH := leadingCoeff_cofactor hR hG hGH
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
        · obtain ⟨a1, a2⟩ := rootSumsBT_leaf_dvd tp a B d fuel G hG hG0 l₁ h₁ r hr
          exact ⟨a1, a2.trans ⟨H, hGH.symm⟩⟩
        · obtain ⟨a1, a2⟩ := rootSumsBT_leaf_dvd tp a B d fuel H hH hHdeg l₂ h₂ r hr
          exact ⟨a1, a2.trans ⟨G, by rw [← hGH, mul_comm]⟩⟩
      · cases h
    · cases h

theorem rootSumsBT_rootOk (tp : Poly K) (a B d : Poly K) (hd : d.leadingCoeff = 1)
    (hd1 : 1 ≤ d.natDegree) (fuel : ℕ) (R : Poly ℚ) (hR : R.leadingCoeff = 1)
    (h1 : 1 ≤ R.natDegree) (h0 : R.eval 0 ≠ 0) (hsq : Squarefree (CompPoly.CPolynomial.toPoly R))
    (rs : List (RootSumG (Frac K))) (h : rootSumsBT tp a B d fuel R = some rs) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    ∀ r ∈ rs, rootOkG r = true := by
  intro r hr
  obtain ⟨S, -, hrs⟩ := rootSumsBT_leaf tp a B d fuel R rs h r hr
  obtain ⟨hr1, ⟨c, hc⟩⟩ := rootSumsBT_leaf_dvd tp a B d fuel R hR h1 rs h r hr
  have hR0 : r.R ≠ 0 := fun h' => by
    rw [h', CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.natDegree_zero] at hr1; omega
  have hr0 : r.R.eval 0 ≠ 0 := fun h' => h0 (by
    rw [CompPoly.CPolynomial.eval_toPoly] at h' ⊢
    rw [hc, CompPoly.CPolynomial.toPoly_mul, Polynomial.eval_mul, h', zero_mul])
  exact rootSumOfST_rootOk tp r.R S r hrs hR0 hr1 hr0

theorem rootSumOfST_isSome (tp : Poly K) (a B d : Poly K) (hd : d ≠ 0) (R : Poly ℚ)
    (hR : R.leadingCoeff = 1) (h1 : 1 ≤ R.natDegree)
    (hsq : Squarefree (CompPoly.CPolynomial.toPoly R)) (S : List (Poly K))
    (hS : dynGcd R (d.natDegree + 2) (tConst d) (tRT (toK K R) a B) = .gcd S) :
    (rootSumOfST tp R S).isSome := by
  have hR0' : R.toPoly ≠ 0 := hsq.ne_zero
  have hKdeg : (toK K R).natDegree = R.natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, toPoly_toK,
      Polynomial.natDegree_map_eq_of_injective (Rat.castHom K).injective,
      ← CompPoly.CPolynomial.natDegree_toPoly]
  have hRK : toK K R ≠ 0 := fun h0 => by
    rw [h0, CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.natDegree_zero] at hKdeg; omega
  have hSdeg : ∀ x ∈ S, x.natDegree < R.natDegree := fun x hx => by
    rw [← hKdeg]
    exact natDegree_lt_of_isRed (dynGcd_gcd_red R hRK _ _ _ S hS x hx) (by omega)
  unfold rootSumOfST
  simp only
  rw [if_neg]
  · rfl
  simp only [not_or, not_not]
  set SF := tToZ S R.natDegree
  set RF := toK (Frac K) R
  obtain ⟨-, hxa⟩ := xgcdUFuel_spec SF RF _ SF RF 1 0 0 1 (by ring) (by ring) (gcdWit_fuel SF RF)
  obtain ⟨-, hya⟩ := xgcdUFuel_spec R (CompPoly.CPolynomial.derivative R) _ R
    (CompPoly.CPolynomial.derivative R) 1 0 0 1 (by ring) (by ring) (xgcd_deriv_fuel R)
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
        (R.toPoly.map (Rat.castHom kb)).map (algebraMap kb (RatFunc kb)) := by
      rw [toPoly_toK, Polynomial.map_map, Polynomial.map_map]
      congr 1
      exact RingHom.ext_rat _ _
    have hR0k : R.toPoly.map (Rat.castHom kb) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (Rat.castHom kb).injective).mpr hR0'
    refine isCoprime_of_splits _ _ (by rw [hP]; exact IsAlgClosed.splits_domain _)
      (by rw [hP]; exact (Polynomial.map_ne_zero_iff
        (algebraMap kb (RatFunc kb)).injective).mpr hR0k) fun β hβ => ?_
    rw [hP] at hβ
    obtain ⟨α, rfl⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot hR0k hβ
    have hα : (R.toPoly.map (Rat.castHom kb)).IsRoot α :=
      Polynomial.IsRoot.of_map hβ (algebraMap kb (RatFunc kb)).injective
    rw [tToZ_eval φ S _ hSdeg α]
    obtain ⟨hm, -⟩ := dynGcd_spec R _ _ _ S hS φ α hα
    exact RatFunc.algebraMap_ne_zero hm.ne_zero
  have hx := ne_zero_natDegree_zero_of_assoc_unit _ hxa
    (hcop.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

theorem rootSumsBT_isSome_gen
    (hrat : ∀ R : Poly ℚ, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 → G ∣ toK K R →
      ∃ Gq : Poly ℚ, G = toK K Gq)
    (hreadQ : ∀ Gq : Poly ℚ, (readMonic (toK K Gq)).isSome)
    (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (tp : Poly K) (a B d : Poly K)
    (hd : d.leadingCoeff = 1) (hd1 : 1 ≤ d.natDegree) (ha : a.natDegree < d.natDegree)
    (hB : B.natDegree ≤ d.natDegree) (R : Poly ℚ) (hR : R.leadingCoeff = 1)
    (h1 : 1 ≤ R.natDegree) (hsq : Squarefree (CompPoly.CPolynomial.toPoly R)) (fuel : ℕ)
    (hfuel : R.natDegree ≤ fuel) :
    (rootSumsBT tp a B d fuel R).isSome := by
  have hd0 : d ≠ 0 := fun h => by
    rw [h, CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.natDegree_zero] at hd1; omega
  induction fuel generalizing R with
  | zero => omega
  | succ fuel ih =>
    unfold rootSumsBT
    have hne := dynGcd_ne_fail_le hrat hreadQ hread R hR h1 a B d hd hd1 ha hB (d.natDegree + 2) le_rfl
    cases hg : dynGcd R (d.natDegree + 2) (tConst d) (tRT (toK (K) R) a B) with
    | fail => exact absurd hg hne
    | gcd S =>
      simp only
      have := rootSumOfST_isSome tp a B d hd0 R hR h1 hsq S hg
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp this
      rw [hr]; rfl
    | split G H =>
      simp only
      obtain ⟨hG, hG0, hGR, hGH⟩ := dynGcd_split R _ _ _ G H hg
      have hH := leadingCoeff_cofactor hR hG hGH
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

theorem mapM_rootSumsBT_spec (tp : Poly K) (a B d : Poly K) (Fs : List (Poly ℚ))
    (rss : List (List (RootSumG (Frac K)))) (hm : ∀ Ri ∈ Fs, Ri.leadingCoeff = 1)
    (h : Fs.mapM (fun Ri => rootSumsBT tp a B d Ri.natDegree Ri) = some rss) :
    (rss.flatten.map (·.R)).prod = Fs.prod ∧
      ∀ r ∈ rss.flatten, ∃ fuel R rs, rootSumsBT tp a B d fuel R = some rs ∧ r ∈ rs := by
  have h2 := List.forall₂_of_mapM_eq_some _ Fs rss h
  clear h
  induction h2 with
  | nil => simp
  | @cons Ri rs Fs rss hRi _ ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun R hR => hm R (List.mem_cons_of_mem _ hR))
    obtain ⟨p, -⟩ := rootSumsBT_prod_aux tp a B d _ Ri (hm Ri List.mem_cons_self) rs hRi
    refine ⟨by rw [List.flatten_cons, List.map_append, List.prod_append, ih1, p, List.prod_cons],
      fun r hr => ?_⟩
    rw [List.flatten_cons] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨_, _, _, hRi, hr⟩
    · exact ih2 r hr

theorem logPartT_roots (tp : Poly K) (Rs : Poly ℚ → List (Poly ℚ)) (a B d R : Poly K)
    (logs : List (ℚ × Frac K)) (roots : List (RootSumG (Frac K)))
    (h : logPartT false tp Rs a B d R = some (logs, roots)) (Rm : Poly ℚ) (hRm : readMonic R = some Rm) :
    ((restQ (sqfreeQ Rm)).natDegree = 0 ∧ roots = []) ∨
      (restQ (sqfreeQ Rm)).natDegree ≠ 0 ∧ ∃ rss, (factorsOf (restQ (sqfreeQ Rm)) (Rs (restQ (sqfreeQ Rm)))).mapM
        (fun Ri => rootSumsBT tp a B d Ri.natDegree Ri) = some rss ∧ roots = rss.flatten := by
  unfold logPartT at h
  rw [hRm] at h
  simp only at h
  split_ifs at h with h0 hf
  · cases h; exact Or.inl ⟨h0, rfl⟩
  · exact absurd hf (by decide)
  · obtain ⟨rss, hrss, hr⟩ := Option.map_eq_some_iff.mp h
    cases hr
    exact Or.inr ⟨h0, rss, hrss, rfl⟩

theorem logPartT_logs (tp : Poly K) (Rs : Poly ℚ → List (Poly ℚ)) (a B d R : Poly K)
    (logs : List (ℚ × Frac K)) (roots : List (RootSumG (Frac K)))
    (h : logPartT false tp Rs a B d R = some (logs, roots)) :
    ∃ Rm, readMonic R = some Rm ∧ logs = (Poly.fastRationalRoots (sqfreeQ Rm)).map fun (c : ℚ) =>
      (c, Frac.mk (RatFn.ofPoly (CompPoly.CPolynomial.gcdU d (a - CompPoly.CPolynomial.C (c : K) * B)))) := by
  unfold logPartT at h
  cases hRm : readMonic R with
  | none => rw [hRm] at h; cases h
  | some Rm =>
    rw [hRm] at h
    simp only at h
    refine ⟨Rm, rfl, ?_⟩
    split_ifs at h with h0 hf
    · cases h; rfl
    · exact absurd hf (by decide)
    · obtain ⟨rss, -, hr⟩ := Option.map_eq_some_iff.mp h
      cases hr; rfl

end PortA

section PortB
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] [FastResultant K] [Differential K]

/-- The exp stage's inputs `(a, B, d, R)` for the derivation `tp`. -/
def xI (tp : Poly K) (f : Frac K) : Poly K × Poly K × Poly K × Poly K :=
  let qad := residueInputsX (RatFn.hermiteReduceM tp f.1).2.1
  let B := Poly.polyDM tp qad.2.2
  (qad.2.1, B, qad.2.2, rtResultantF qad.2.1 B qad.2.2)

theorem xI_a_lt (tp : Poly K) (f : Frac K) (h1 : 1 ≤ (xI tp f).2.2.1.natDegree) :
    (xI tp f).1.natDegree < (xI tp f).2.2.1.natDegree := by
  set h := (RatFn.hermiteReduceM tp f.1).2.1
  show (CompPoly.CPolynomial.modU h.num h.den).natDegree < h.den.natDegree
  have hd0 : h.den ≠ 0 := h.den_ne_zero
  rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly h.den,
    CompPoly.CPolynomial.modU_toPoly _ _ hd0]
  exact Polynomial.natDegree_mod_lt _ (by
    rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact Nat.one_le_iff_ne_zero.mp h1)

theorem xI_res (tp : Poly K) (f : Frac K) :
    CompPoly.CPolynomial.toPoly (xI tp f).2.2.2 =
      monoRTResultant (CompPoly.CPolynomial.toPoly tp) (CompPoly.CPolynomial.toPoly (xI tp f).1)
        (CompPoly.CPolynomial.toPoly (xI tp f).2.2.1) ∧
    IsCoprime (CompPoly.CPolynomial.toPoly (xI tp f).1)
      (CompPoly.CPolynomial.toPoly (xI tp f).2.2.1) := by
  have hD : ∀ x : K, (RingHom.id K) x′ = ((RingHom.id K) x)′ := fun _ => rfl
  obtain ⟨-, -, hcop, -⟩ := residueInputsX_spec (RingHom.id K) hD (tp) f.1
  simp only [pm, Polynomial.map_id] at hcop
  refine ⟨?_, hcop⟩
  have hB := Poly.toPoly_polyDM (tp)
    (residueInputsX (RatFn.hermiteReduceM (tp) f.1).2.1).2.2
  refine (congrArg CompPoly.CPolynomial.toPoly (rtResultantF_eq _ _ _)).trans ?_
  exact toPoly_rtResultantM' (CompPoly.CPolynomial.toPoly tp) _ _ _ hB

theorem xI_eval_zero (tp : Poly K) (f : Frac K) (h1 : 1 ≤ (xI tp f).2.2.1.natDegree) :
    (xI tp f).2.2.2.eval 0 ≠ 0 := by
  obtain ⟨hR, hcop⟩ := xI_res tp f
  have hd0 : CompPoly.CPolynomial.toPoly (xI tp f).2.2.1 ≠ 0 := fun h => by
    rw [CompPoly.CPolynomial.natDegree_toPoly, h, Polynomial.natDegree_zero] at h1; omega
  rw [CompPoly.CPolynomial.eval_toPoly, hR]
  exact eval_zero_monoRTResultant_ne_zero _ hcop hd0

theorem xI_den_monic {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]
    [FastResultant K]
    [Differential K] (tp : Poly K) (f : Frac K) : (xI tp f).2.2.1.leadingCoeff = 1 := by
  have hred : (RatFn.hermiteReduceM (tp) f.1).2.1.IsReduced :=
    (RatFn.hermiteReduceM_isReduced _ _).2.1
  have := hred.1
  simp only [CompPoly.CPolynomial.monic, beq_iff_eq] at this
  exact this

theorem xI_deg_zero (tp : Poly K) (f : Frac K) (h0 : (xI tp f).2.2.1.natDegree = 0) :
    (xI tp f).2.2.2 ≠ 0 ∧ (xI tp f).2.2.2.natDegree = 0 := by
  obtain ⟨hR, hcop⟩ := xI_res tp f
  have hdm := xI_den_monic tp f
  set d := (xI tp f).2.2.1
  set a := (xI tp f).1
  have hd1 : CompPoly.CPolynomial.toPoly d = 1 := by
    have hm : (CompPoly.CPolynomial.toPoly d).Monic := by
      rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hdm
    exact Polynomial.eq_one_of_monic_natDegree_zero hm (by
      rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact h0)
  refine ⟨fun h => monoRTResultant_ne_zero _ hcop (by
    rw [← hR, h, CompPoly.CPolynomial.toPoly_zero]), ?_⟩
  -- `a` is a remainder modulo `1`, so `0`
  have ha0 : CompPoly.CPolynomial.toPoly a = 0 := by
    have hcop' := hcop
    rw [hd1] at hcop'
    show CompPoly.CPolynomial.toPoly (CompPoly.CPolynomial.modU _ _) = 0
    have hden : (RatFn.hermiteReduceM (tp) f.1).2.1.den ≠ 0 :=
      (RatFn.hermiteReduceM (tp) f.1).2.1.den_ne_zero
    rw [CompPoly.CPolynomial.modU_toPoly _ _ hden]
    have : CompPoly.CPolynomial.toPoly (RatFn.hermiteReduceM (tp) f.1).2.1.den = 1 :=
      hd1
    rw [this, EuclideanDomain.mod_one]
  have hle := natDegree_monoRTResultant_le (CompPoly.CPolynomial.toPoly tp) (CompPoly.CPolynomial.toPoly a)
    (CompPoly.CPolynomial.toPoly d)
  rw [← hR, hd1, ha0] at hle
  have hrt : (rtPoly (CompPoly.CPolynomial.toPoly tp) 0 1).natDegree = 0 := by
    simp [rtPoly, Derivation.map_one_eq_zero]
  rw [hrt, Polynomial.natDegree_one] at hle
  rw [CompPoly.CPolynomial.natDegree_toPoly]; omega

theorem xI_R_ne (tp : Poly K) (f : Frac K) :
    (xI tp f).2.2.2 ≠ 0 ∧ (xI tp f).2.2.2.eval 0 ≠ 0 := by
  by_cases h1 : 1 ≤ (xI tp f).2.2.1.natDegree
  · have h0 := xI_eval_zero tp f h1
    exact ⟨fun h => h0 (by rw [h, CompPoly.CPolynomial.eval_toPoly,
      CompPoly.CPolynomial.toPoly_zero, Polynomial.eval_zero]), h0⟩
  · obtain ⟨hR, hdeg⟩ := xI_deg_zero tp f (by omega)
    refine ⟨hR, fun h => hR ?_⟩
    apply CompPoly.CPolynomial.toPoly_injective
    rw [CompPoly.CPolynomial.eval_toPoly] at h
    have hd : (CompPoly.CPolynomial.toPoly (xI tp f).2.2.2).natDegree = 0 := by
      rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval_C] at h
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h, map_zero, CompPoly.CPolynomial.toPoly_zero]

theorem xI_data (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (tp : Poly K) (f : Frac K) (Rm : Poly ℚ) (hRm : readMonic (xI tp f).2.2.2 = some Rm) :
    (restQ (sqfreeQ Rm)).leadingCoeff = 1 ∧
      Squarefree (CompPoly.CPolynomial.toPoly (restQ (sqfreeQ Rm))) ∧
      (restQ (sqfreeQ Rm)).eval 0 ≠ 0 ∧ (sqfreeQ Rm).eval 0 ≠ 0 ∧
      (1 ≤ (restQ (sqfreeQ Rm)).natDegree → 1 ≤ (xI tp f).2.2.1.natDegree) := by
  set R := (xI tp f).2.2.2
  obtain ⟨hR0, hR00⟩ := xI_R_ne tp f
  have hspec := readMonic_spec hread R Rm hRm
  have hRP : (CompPoly.CPolynomial.toPoly Rm).map (Rat.castHom K) =
      Polynomial.C R.leadingCoeff⁻¹ * CompPoly.CPolynomial.toPoly R := by
    rw [← toPoly_toK, hspec, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly]
  have hRP0 : CompPoly.CPolynomial.toPoly R ≠ 0 := (CompPoly.CPolynomial.toPoly_eq_zero_iff R).not.mpr hR0
  have hlc : R.leadingCoeff ≠ 0 := by
    rw [CompPoly.CPolynomial.leadingCoeff_toPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hRP0
  -- `Rm` is monic, of the same degree, nonzero at `0`
  have hRmlc : Rm.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hRP
    rw [Polynomial.leadingCoeff_map_of_injective (Rat.castHom K).injective,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      ← CompPoly.CPolynomial.leadingCoeff_toPoly R, inv_mul_cancel₀ hlc,
      ← CompPoly.CPolynomial.leadingCoeff_toPoly Rm] at this
    exact (Rat.castHom K).injective (this.trans (map_one _).symm)
  have hRmdeg : Rm.natDegree = R.natDegree := by
    have := congrArg Polynomial.natDegree hRP
    rw [Polynomial.natDegree_map_eq_of_injective (Rat.castHom K).injective,
      Polynomial.natDegree_C_mul (inv_ne_zero hlc), ← CompPoly.CPolynomial.natDegree_toPoly,
      ← CompPoly.CPolynomial.natDegree_toPoly] at this
    exact this
  have hRm0 : Rm.eval 0 ≠ 0 := by
    intro h
    apply hR00
    have hc := congrArg (fun p => p.coeff 0) hRP
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hc
    rw [CompPoly.CPolynomial.eval_toPoly, ← Polynomial.coeff_zero_eq_eval_zero] at h ⊢
    rw [h, map_zero] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (inv_ne_zero hlc)
  have hRm0' : Rm ≠ 0 := fun h => by
    rw [h, CompPoly.CPolynomial.leadingCoeff_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.leadingCoeff_zero] at hRmlc
    exact zero_ne_one hRmlc
  obtain ⟨hsq, hsqm, hsq0, ⟨c, hc⟩, -⟩ := sqfreeQ_spec Rm hRm0'
  have hRqm := hsqm hRmlc
  have hRq0 := hsq0 hRm0
  obtain ⟨hrm, hrsq, hr0, hlin⟩ := restQ_spec (sqfreeQ Rm) hRqm hsq
  refine ⟨hrm, hrsq, hr0 hRq0, hRq0, fun h1 => ?_⟩
  by_contra hd
  have hRdeg := (xI_deg_zero tp f (by omega)).2
  have hRmP0 : (CompPoly.CPolynomial.toPoly Rm) ≠ 0 :=
    (CompPoly.CPolynomial.toPoly_eq_zero_iff Rm).not.mpr hRm0'
  have hle1 : (sqfreeQ Rm).natDegree ≤ Rm.natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly Rm]
    exact Polynomial.natDegree_le_of_dvd ⟨CompPoly.CPolynomial.toPoly c, by
      rw [← CompPoly.CPolynomial.toPoly_mul, ← hc]⟩ hRmP0
  have hsqP0 : (CompPoly.CPolynomial.toPoly (sqfreeQ Rm)) ≠ 0 := hsq.ne_zero
  have hle2 : (restQ (sqfreeQ Rm)).natDegree ≤ (sqfreeQ Rm).natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly (sqfreeQ Rm)]
    exact Polynomial.natDegree_le_of_dvd ⟨CompPoly.CPolynomial.toPoly (linQ (Poly.fastRationalRoots
      (sqfreeQ Rm))), by rw [← CompPoly.CPolynomial.toPoly_mul, mul_comm, hlin]⟩ hsqP0
  have hR0deg : R.natDegree = 0 := hRdeg
  rw [hRmdeg, hR0deg] at hle1
  omega

theorem xI_roots_ok (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (tp : Poly K) (f : Frac K) (Rs : Poly ℚ → List (Poly ℚ)) (logs : List (ℚ × Frac K))
    (roots : List (RootSumG (Frac K)))
    (h : logPartT false tp Rs (xI tp f).1 (xI tp f).2.1 (xI tp f).2.2.1
      (xI tp f).2.2.2 = some (logs, roots)) :
    letI : Differential (Frac K) := ⟨Frac.derivation (tp)⟩
    ∀ r ∈ roots, rootOkG r = true := by
  intro r hr
  unfold logPartT at h
  cases hRm : readMonic (xI tp f).2.2.2 with
  | none => rw [hRm] at h; cases h
  | some Rm =>
    rw [hRm] at h
    simp only at h
    obtain ⟨hrm, hrsq, hr0, -, hdeg⟩ := xI_data hread tp f Rm hRm
    split_ifs at h with hrest hf
    · cases h; cases hr
    · exact absurd hf (by decide)
    · obtain ⟨rss, hmap, hpair⟩ := Option.map_eq_some_iff.mp h
      cases hpair
      obtain ⟨l, hl, hrl⟩ := List.mem_flatten.mp hr
      obtain ⟨Ri, hRi, hRil⟩ := List.mem_of_mapM_eq_some _ _ rss hmap l hl
      have h1 : 1 ≤ (restQ (sqfreeQ Rm)).natDegree := by omega
      obtain ⟨hall, -⟩ := factorsOf_spec _ hrm h1 (Rs (restQ (sqfreeQ Rm)))
      obtain ⟨hRim, hRi1⟩ := hall Ri hRi
      have hdvd := factorsOf_dvd _ hrm h1 _ Ri hRi
      have hRi0 : Ri.eval 0 ≠ 0 := fun h0 => hr0 (by
        obtain ⟨c, hc⟩ := hdvd
        rw [CompPoly.CPolynomial.eval_toPoly] at h0 ⊢
        rw [hc, Polynomial.eval_mul, h0, zero_mul])
      have hd1 := hdeg h1
      exact rootSumsBT_rootOk tp _ _ _ (xI_den_monic tp f) hd1 _ Ri hRim hRi1 hRi0
        (hrsq.squarefree_of_dvd hdvd) l hRil r hrl

theorem xI_isSome_gen {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] [FastResultant K]
    [Differential K]
    (hrat : ∀ R : Poly ℚ, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 → G ∣ toK K R →
      ∃ Gq : Poly ℚ, G = toK K Gq)
    (hreadQ : ∀ Gq : Poly ℚ, (readMonic (toK K Gq)).isSome)
    (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (hreadM : ∀ R : Poly K, R ≠ 0 → monicConstB R = true → (readMonic R).isSome)
    (tp : Poly K) (f : Frac K) (Rs : Poly ℚ → List (Poly ℚ))
    (hBd : 1 ≤ (xI tp f).2.2.1.natDegree → (xI tp f).2.1.natDegree ≤ (xI tp f).2.2.1.natDegree) :
    (0 < (xI tp f).2.2.1.natDegree → monicConstB (xI tp f).2.2.2 = true) →
      (logPartT false tp Rs (xI tp f).1 (xI tp f).2.1 (xI tp f).2.2.1
        (xI tp f).2.2.2).isSome := by
  intro hres
  obtain ⟨hR0, -⟩ := xI_R_ne tp f
  have hmc : monicConstB (xI tp f).2.2.2 = true := by
    by_cases hd : 0 < (xI tp f).2.2.1.natDegree
    · exact hres hd
    · obtain ⟨h0, hdeg⟩ := xI_deg_zero tp f (by omega)
      exact monicConstB_of_natDegree_eq_zero _ h0 hdeg
  obtain ⟨Rm, hRm⟩ := Option.isSome_iff_exists.mp (hreadM _ hR0 hmc)
  obtain ⟨hrm, hrsq, -, -, hdeg⟩ := xI_data hread tp f Rm hRm
  unfold logPartT
  rw [hRm]
  simp only
  split_ifs with hrest hf
  · rfl
  · exact absurd hf (by decide)
  rw [Option.isSome_map]
  have h1 : 1 ≤ (restQ (sqfreeQ Rm)).natDegree := by omega
  have ha := xI_a_lt tp f (hdeg h1)
  have hB := hBd (hdeg h1)
  refine List.mapM_isSome_of_forall _ _ fun Ri hRi => ?_
  obtain ⟨hall, -⟩ := factorsOf_spec _ hrm h1 (Rs (restQ (sqfreeQ Rm)))
  obtain ⟨hRim, hRi1⟩ := hall Ri hRi
  exact rootSumsBT_isSome_gen hrat hreadQ hread tp _ _ _ (xI_den_monic tp f) (hdeg h1) ha hB Ri hRim hRi1
    (hrsq.squarefree_of_dvd (factorsOf_dvd _ hrm h1 _ Ri hRi)) _ le_rfl

end PortB

section PortC
variable {K : Type} [Field K] [DecidableEq K] [Differential K]
local notation "𝒟" η => Differential.implicitDeriv η
theorem polyDM_CX_natDegree_le (η₀ : K) (d : Poly K) :
    (Poly.polyDM (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) d).natDegree ≤ d.natDegree := by
  rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly d,
    Poly.toPoly_polyDM, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
    CompPoly.CPolynomial.X_toPoly]
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_implicitDeriv_C_mul_X, coeff_eq_zero_of_natDegree_lt hN]
  simp

variable {k : Type*} [Field k] [Differential k]
theorem psiF_derivT (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (tp : Poly K) (a : Frac K) :
    psiF φ (Frac.derivation tp a) =
      monomialDerivation (algebraMap k[X] (RatFunc k) (pm φ tp)) (psiF φ a) := by
  change ratFuncMap φ (Frac.toRF (Frac.derivation _ a)) = _
  erw [Frac.toRF_derivation]
  rw [ratFuncMap_monomialDeriv _ hD, Frac.tpRF, ratFuncMap_algebraMap]
  rfl

end PortC

section PortD
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] [Differential K]
  {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k]
local notation "𝒟" η => Differential.implicitDeriv η

theorem psiF_logTermT (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (tp : Poly K) (a B d : Poly K)
    (hB : pm φ B = (𝒟 (pm φ tp)) (pm φ d)) (c : ℚ) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    psiF φ ((c : Frac K) *
      ((Frac.mk (RatFn.ofPoly (CompPoly.CPolynomial.gcdU d (a - CompPoly.CPolynomial.C (c : K) * B))))′ /
        Frac.mk (RatFn.ofPoly (CompPoly.CPolynomial.gcdU d (a - CompPoly.CPolynomial.C (c : K) * B))))) =
      rtTerm (pm φ tp) (pm φ a) (pm φ d) (c : k) := by
  let _ : Differential (Frac K) := ⟨Frac.derivation tp⟩
  generalize hu : Frac.mk (RatFn.ofPoly (CompPoly.CPolynomial.gcdU d
    (a - CompPoly.CPolynomial.C (c : K) * B))) = u
  have e : psiF φ (u′) = monomialDerivation (algebraMap k[X] (RatFunc k) (pm φ tp)) (psiF φ u) :=
    psiF_derivT φ hD tp u
  rw [map_mul, map_ratCast, map_div₀, e, ← hu]
  simp only [psiF_mk, rm_ofPoly]
  rw [pm_gcdU, pm_sub, pm_mul, pm_C, map_ratCast φ c, hB, rtTerm,
    map_ratCast (RatFunc.C (K := k)) c]

theorem psiF_contribG_leafT (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (hC : ConstantsAlgClosed k)
    (tp : Poly K) (a B d : Poly K) (hB : pm φ B = (𝒟 (pm φ tp)) (pm φ d))
    (fuel : ℕ) (R : Poly ℚ) (rs : List (RootSumG (Frac K)))
    (h : rootSumsBT tp a B d fuel R = some rs) (r : RootSumG (Frac K)) (hr : r ∈ rs)
    (hok : letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
      rootOkG r = true) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    psiF φ (contribG r) = ∑ γ ∈ ((CompPoly.CPolynomial.toPoly r.R).map
      (algebraMap ℚ (Constants k))).roots.toFinset,
        rtTerm (pm φ tp) (pm φ a) (pm φ d) (γ : k) := by
  let _ : Differential (RatFunc k) := ⟨monomialDerivation (algebraMap k[X] (RatFunc k) (pm φ tp))⟩
  let _ : Differential (Frac K) := ⟨Frac.derivation tp⟩
  have : IsAlgClosed (Constants k) := hC
  have hψ : ∀ x : Frac K, psiF φ (x′) = (psiF φ x)′ := fun x => psiF_derivT φ hD tp x
  have hconst : ∀ c : Constants k, (algebraMap (Constants k) (RatFunc k) c)′ = 0 := fun c => by
    change monomialDerivation _ (algebraMap k (RatFunc k) (c : k)) = 0
    rw [monomialDerivation_algebraMap, mem_constants_iff.mp c.2, map_zero]
  rw [contribG_sound (psiF φ) hψ hconst r hok]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hα : ((CompPoly.CPolynomial.toPoly r.R).map (Rat.castHom k)).IsRoot (γ : k) := by
    have h1 := (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hγ)).2
    have h2 := h1.map (f := (Constants k).subtype)
    rwa [Polynomial.map_map, show (Constants k).subtype.comp (algebraMap ℚ (Constants k)) =
      Rat.castHom k from RingHom.ext_rat _ _] at h2
  obtain ⟨G, hGm, hGd, hGa, hGu, hev⟩ := rootSumsBT_root_gcd φ tp a B d fuel R rs h r hr (γ : k) hα
  rw [hB] at hGa hGu
  have hGN := eq_normalize_gcd hGm hGd hGa hGu
  change RatFunc.C (γ : k) * Differential.logDeriv
    (((CompPoly.CPolynomial.toPoly r.S).map (psiF φ)).eval (algebraMap k (RatFunc k) (γ : k))) = _
  rw [hev, Differential.logDeriv, hGN, rtTerm]
  rfl

theorem xI_rem_laurent [FastResultant K] (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (hC : ConstantsAlgClosed k) (tp : Poly K)
    (hX : ∀ x : RatFunc k, IsReducedElt (pm φ tp) x →
      ∃ j : ℕ, x * algebraMap k[X] (RatFunc k) (X ^ j) ∈ (algebraMap k[X] (RatFunc k)).range)
    (f : Frac K)
    (Rs : Poly ℚ → List (Poly ℚ)) (logs : List (ℚ × Frac K)) (roots : List (RootSumG (Frac K)))
    (hmon : 0 < (xI tp f).2.2.1.natDegree → monicConstB (xI tp f).2.2.2 = true)
    (h : logPartT false tp Rs (xI tp f).1 (xI tp f).2.1 (xI tp f).2.2.1
      (xI tp f).2.2.2 = some (logs, roots)) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    ∃ j : ℕ, psiF φ (f - (Frac.mk (RatFn.hermiteReduceM tp f.1).1)′ -
          (logs.map fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum -
          (roots.map contribG).sum) * algebraMap k[X] (RatFunc k) (X ^ j) ∈
        (algebraMap k[X] (RatFunc k)).range := by
  let _ : Differential (Frac K) := ⟨Frac.derivation tp⟩
  have : IsAlgClosed (Constants k) := hC
  have hroots := xI_roots_ok hread tp f Rs logs roots h
  obtain ⟨Rm, hRm, hlogs⟩ := logPartT_logs tp Rs _ _ _ _ logs roots h
  obtain ⟨hrm, -, -, hRq0, -⟩ := xI_data hread tp f Rm hRm
  obtain ⟨hR0, -⟩ := xI_R_ne tp f
  obtain ⟨hf, -, hred⟩ := hermiteReduceM_map φ hD tp f.1
  obtain ⟨hh, hdn, -, -⟩ := residueInputsX_spec φ hD tp f.1
  replace hdn : IsNormalPoly (pm φ tp) (pm φ (xI tp f).2.2.1) := hdn
  replace hh : rm φ (RatFn.hermiteReduceM tp f.1).2.1 =
      algebraMap k[X] (RatFunc k) (pm φ (residueInputsX (RatFn.hermiteReduceM tp f.1).2.1).1) +
        algebraMap k[X] (RatFunc k) (pm φ (xI tp f).1) /
          algebraMap k[X] (RatFunc k) (pm φ (xI tp f).2.2.1) := hh
  have hB : pm φ (xI tp f).2.1 = (𝒟 (pm φ tp)) (pm φ (xI tp f).2.2.1) :=
    pm_polyDM φ hD tp _
  -- `Rm` is monic and nonzero; `Rq` is squarefree with the roots of `Rm`
  have hspec := readMonic_spec hread _ Rm hRm
  have hRP0 : CompPoly.CPolynomial.toPoly (xI tp f).2.2.2 ≠ 0 := Poly.toPoly_ne_zero hR0
  have hRP : (CompPoly.CPolynomial.toPoly Rm).map (Rat.castHom K) =
      Polynomial.C (xI tp f).2.2.2.leadingCoeff⁻¹ *
        CompPoly.CPolynomial.toPoly (xI tp f).2.2.2 := by
    rw [← toPoly_toK, hspec, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly]
  have hlc : (xI tp f).2.2.2.leadingCoeff ≠ 0 := by
    rw [CompPoly.CPolynomial.leadingCoeff_toPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hRP0
  have hRmlc : Rm.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hRP
    rw [Polynomial.leadingCoeff_map_of_injective (Rat.castHom K).injective,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      ← CompPoly.CPolynomial.leadingCoeff_toPoly (xI tp f).2.2.2, inv_mul_cancel₀ hlc,
      ← CompPoly.CPolynomial.leadingCoeff_toPoly Rm] at this
    exact (Rat.castHom K).injective (this.trans (map_one _).symm)
  have hRm0 : Rm ≠ 0 := fun h0 => by
    rw [h0, CompPoly.CPolynomial.leadingCoeff_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.leadingCoeff_zero] at hRmlc
    exact zero_ne_one hRmlc
  obtain ⟨hRqsq, hRqm, -, -, hRmdvd⟩ := sqfreeQ_spec Rm hRm0
  obtain ⟨-, -, -, hlin⟩ := restQ_spec (sqfreeQ Rm) (hRqm hRmlc) hRqsq
  have hRqP0 : CompPoly.CPolynomial.toPoly (sqfreeQ Rm) ≠ 0 := hRqsq.ne_zero
  -- the model's sums
  set F : k → RatFunc k := rtTerm (pm φ tp) (pm φ (xI tp f).1)
    (pm φ (xI tp f).2.2.1) with hF
  set rootsC : ℚ[X] → Finset (Constants k) := fun P =>
    (P.map (algebraMap ℚ (Constants k))).roots.toFinset with hrootsC
  have elogs : (logs.map fun cu => psiF φ ((cu.1 : Frac K) * (cu.2′ / cu.2))).sum =
      ((Poly.fastRationalRoots (sqfreeQ Rm)).map fun c : ℚ => F (c : k)).sum := by
    rw [hlogs, List.map_map]
    congr 1
    exact List.map_congr_left fun c _ => psiF_logTermT φ hD tp _ _ _ hB c
  have eroots : (roots.map fun r => psiF φ (contribG r)).sum =
        (roots.map fun r => ∑ γ ∈ rootsC (CompPoly.CPolynomial.toPoly r.R), F (γ : k)).sum ∧
      (roots.map fun r => CompPoly.CPolynomial.toPoly r.R).prod =
        CompPoly.CPolynomial.toPoly (restQ (sqfreeQ Rm)) := by
    rcases logPartT_roots tp Rs _ _ _ _ logs roots h Rm hRm with ⟨h0, rfl⟩ | ⟨h0, rss, hrss, rfl⟩
    · refine ⟨rfl, ?_⟩
      have hm : (CompPoly.CPolynomial.toPoly (restQ (sqfreeQ Rm))).Monic := by
        rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hrm
      exact (Polynomial.eq_one_of_monic_natDegree_zero hm
        (by rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact h0)).symm
    · obtain ⟨hFm, hFprod⟩ := factorsOf_spec (restQ (sqfreeQ Rm)) hrm (Nat.one_le_iff_ne_zero.mpr h0) (Rs (restQ (sqfreeQ Rm)))
      obtain ⟨hp, hl⟩ := mapM_rootSumsBT_spec tp _ _ _ _ rss (fun Ri hRi => (hFm Ri hRi).1) hrss
      refine ⟨?_, ?_⟩
      · congr 1
        refine List.map_congr_left fun r hr => ?_
        obtain ⟨fuel, R', rs, hrs, hrr⟩ := hl r hr
        exact psiF_contribG_leafT φ hD hC tp _ _ _ hB fuel R' rs hrs r hrr (hroots r hr)
      · have := congrArg CompPoly.CPolynomial.toPoly (hp.trans hFprod)
        rw [toPoly_list_prod, List.map_map] at this
        exact this
  -- the covering set
  set S : Finset k := (rootsC (CompPoly.CPolynomial.toPoly (sqfreeQ Rm))).image Subtype.val with hS
  have hsplit : ∑ c ∈ S, F c = ((Poly.fastRationalRoots (sqfreeQ Rm)).map fun c : ℚ => F (c : k)).sum +
      (roots.map fun r => ∑ γ ∈ rootsC (CompPoly.CPolynomial.toPoly r.R), F (γ : k)).sum := by
    rw [hS, Finset.sum_image (fun x _ y _ hxy => Subtype.val_injective hxy)]
    have hPs : ((Poly.fastRationalRoots (sqfreeQ Rm)).map (fun c => Polynomial.X - Polynomial.C c) ++
        roots.map (fun r : RootSumG (Frac K) => CompPoly.CPolynomial.toPoly r.R)).prod =
          CompPoly.CPolynomial.toPoly (sqfreeQ Rm) := by
      rw [List.prod_append, ← toPoly_linQ, eroots.2, ← CompPoly.CPolynomial.toPoly_mul, hlin]
    have := sum_roots_prod (E := Constants k) (fun γ => F (γ : k)) _ (hPs ▸ hRqsq)
    rw [hPs] at this
    simp only [hrootsC]
    rw [this, List.map_append, List.sum_append, List.map_map, List.map_map]
    refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun c _ => ?_)) rfl
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.roots_X_sub_C, Multiset.toFinset_singleton, Finset.sum_singleton,
      eq_ratCast, SubfieldClass.coe_ratCast]
  -- every pole's residue is in `S`
  have hcov : ∀ q : k[X], Irreducible q → q ∣ pm φ (xI tp f).2.2.1 →
      ∃ c ∈ S, q ∣ pm φ (xI tp f).1 -
        Polynomial.C c * (𝒟 (pm φ tp)) (pm φ (xI tp f).2.2.1) := by
    intro q hq hqd
    have hdpos : 0 < (xI tp f).2.2.1.natDegree := by
      by_contra h0
      have hm : (pm φ (xI tp f).2.2.1).Monic := by
        rw [Polynomial.Monic, leadingCoeff_pm, xI_den_monic, map_one]
      have h1 := Polynomial.eq_one_of_monic_natDegree_zero hm (by rw [natDegree_pm]; omega)
      rw [h1] at hqd
      exact hq.not_isUnit (isUnit_of_dvd_one hqd)
    have hmc := (monicConstB_iff _).mp (hmon hdpos)
    set M := monoRTResultant (pm φ tp) (pm φ (xI tp f).1)
      (pm φ (xI tp f).2.2.1) with hMdef
    have hM : pm φ (xI tp f).2.2.2 = M := by
      rw [pm, (xI_res tp f).1, monoRTResultant_map φ φ.injective hD]
      rfl
    have hMc : MonicConstCoeffs M := by
      rw [← hM]; exact (monicConstCoeffs_map_iff φ φ.injective hD _).mpr hmc
    have hM0 : M ≠ 0 := by
      rw [← hM, Ne, pm_eq_zero_iff]; exact hR0
    obtain ⟨QC, -, hQC⟩ := exists_monic_lift hMc hM0
    obtain ⟨c, hc, hcq⟩ := exists_root_dvd (η := pm φ tp)
      (a := pm φ (xI tp f).1) (d := pm φ (xI tp f).2.2.1) hC hdn hM0 hQC hq hqd
    refine ⟨(c : k), Finset.mem_image.mpr ⟨c, ?_, rfl⟩, hcq⟩
    have hQ : QC = (CompPoly.CPolynomial.toPoly Rm).map (algebraMap ℚ (Constants k)) := by
      apply Polynomial.map_injective (Constants k).subtype Subtype.val_injective
      rw [← hQC, Polynomial.map_map, show (Constants k).subtype.comp (algebraMap ℚ (Constants k)) =
        φ.comp (Rat.castHom K) from RingHom.ext_rat _ _, ← Polynomial.map_map, hRP,
        Polynomial.map_mul, Polynomial.map_C, ← hM, pm,
        Polynomial.leadingCoeff_map_of_injective φ.injective,
        ← CompPoly.CPolynomial.leadingCoeff_toPoly, map_inv₀ φ]
    have hcR : ((CompPoly.CPolynomial.toPoly Rm).map (algebraMap ℚ (Constants k))).IsRoot c :=
      (Polynomial.mem_roots'.mp (hQ ▸ hc)).2
    have hRqc : ((CompPoly.CPolynomial.toPoly (sqfreeQ Rm)).map
        (algebraMap ℚ (Constants k))).IsRoot c := by
      obtain ⟨w, hw⟩ := hRmdvd
      have h1 : (((CompPoly.CPolynomial.toPoly (sqfreeQ Rm)).map
          (algebraMap ℚ (Constants k))) ^ Rm.natDegree).IsRoot c := by
        rw [← Polynomial.map_pow, hw, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul,
          hcR.eq_zero, zero_mul]
      by_contra hne
      exact pow_ne_zero _ hne (by rw [Polynomial.IsRoot, Polynomial.eval_pow] at h1; exact h1)
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (Polynomial.map_ne_zero hRqP0)).mpr hRqc)
  -- assemble
  have hRT := rothsteinTrager_sum_normalize (pm φ tp) hdn S hcov
  obtain ⟨j, hj⟩ := hX _ hred
  have e0 : psiF φ (f - (Frac.mk (RatFn.hermiteReduceM tp f.1).1)′ -
          (logs.map fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum -
          (roots.map contribG).sum) = psiF φ f -
      monomialDerivation (algebraMap k[X] (RatFunc k) (pm φ tp)) (rm φ (RatFn.hermiteReduceM tp f.1).1) -
      (logs.map fun cu => psiF φ ((cu.1 : Frac K) * (cu.2′ / cu.2))).sum -
      (roots.map fun r => psiF φ (contribG r)).sum := by
    simp only [map_sub, map_list_sum, List.map_map]
    rw [show (Frac.mk (RatFn.hermiteReduceM tp f.1).1)′ =
      Frac.derivation tp (Frac.mk (RatFn.hermiteReduceM tp f.1).1) from rfl, psiF_derivT φ hD tp, psiF_mk]
    rfl
  rw [e0, elogs, eroots.1, psiF_apply, hf, hh]
  have key : monomialDerivation (algebraMap k[X] (RatFunc k) (pm φ tp)) (rm φ (RatFn.hermiteReduceM tp f.1).1) +
      (algebraMap k[X] (RatFunc k) (pm φ (residueInputsX (RatFn.hermiteReduceM tp f.1).2.1).1) +
        algebraMap k[X] (RatFunc k) (pm φ (xI tp f).1) /
          algebraMap k[X] (RatFunc k) (pm φ (xI tp f).2.2.1)) +
      rm φ (RatFn.hermiteReduceM tp f.1).2.2 -
      monomialDerivation (algebraMap k[X] (RatFunc k) (pm φ tp)) (rm φ (RatFn.hermiteReduceM tp f.1).1) -
      ((Poly.fastRationalRoots (sqfreeQ Rm)).map fun c : ℚ => F (c : k)).sum -
      (roots.map fun r => ∑ γ ∈ rootsC (CompPoly.CPolynomial.toPoly r.R), F (γ : k)).sum =
      algebraMap k[X] (RatFunc k) (pm φ (residueInputsX (RatFn.hermiteReduceM tp f.1).2.1).1) +
        rm φ (RatFn.hermiteReduceM tp f.1).2.2 +
        (algebraMap k[X] (RatFunc k) (pm φ (xI tp f).1) /
          algebraMap k[X] (RatFunc k) (pm φ (xI tp f).2.2.1) - ∑ c ∈ S, F c) := by
    rw [hsplit]; ring
  refine ⟨j, ?_⟩
  rw [key, add_mul, add_mul]
  exact add_mem (add_mem (mul_mem ⟨_, rfl⟩ ⟨_, rfl⟩) hj) (mul_mem hRT ⟨_, rfl⟩)

end PortD

section Final
variable {K : Type} [Field K] [DecidableEq K]

theorem expLogTail_some [CharZero K] [Differential K] (tp : Poly K) (f v₀ : Frac K)
    (lr : Option (List (ℚ × Frac K) × List (RootSumG (Frac K)))) (r : LogResE K)
    (h : expLogTail tp f v₀ lr = some r) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    ∃ logs roots s a, r = .ok v₀ logs roots s a ∧ lr = some (logs, roots) ∧
      (∀ rs ∈ roots, rootOkG rs = true) ∧
      laurentEntryX (f - v₀′ - (logs.map fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum -
        (roots.map contribG).sum) = some (s, a) := by
  unfold expLogTail at h
  split at h
  · cases h
  · rename_i logs roots
    split_ifs at h with hr
    obtain ⟨sa, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨logs, roots, sa.1, sa.2, rfl, rfl, ?_, hl⟩
    simpa using hr

/-- The converse: a fraction whose `RatFunc` denominator is a power of `t` is Laurent. -/
theorem laurentEntryX_isSome_of_denom (g : Frac K) (m : ℕ)
    (hg : (Frac.toRF g).denom = X ^ m) : (laurentEntryX g).isSome := by
  let _ : Differential K := ⟨0⟩
  have hden : g.1.den = CompPoly.CPolynomial.X ^ m := by
    apply CompPoly.CPolynomial.toPoly_injective
    rw [← (Risch.Exp.toRF_num_denom g).2, hg]
    simp
  have hk : ordX g.1.den = m := by
    rw [ordX_eq, hden]; simp
  unfold laurentEntryX
  dsimp only
  rw [if_neg (by rw [hk, hden]; exact not_not.mpr rfl)]
  rfl

theorem expLogStage_ne_err_of [CharZero K] [Differential K] [ToRat K] [FastResultant K] (η₀ : K)
    (Rs : Poly ℚ → List (Poly ℚ)) (f : Frac K)
    (H : let tp : Poly K := CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X
      let qad := residueInputsX (RatFn.hermiteReduceM tp f.1).2.1
      let B := Poly.polyDM tp qad.2.2
      let R := rtResultantF qad.2.1 B qad.2.2
      (0 < qad.2.2.natDegree → monicConstB R = true) →
      letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
      ∃ logs roots, logPartT false tp Rs qad.2.1 B qad.2.2 R = some (logs, roots) ∧
        (∀ rs ∈ roots, rootOkG rs = true) ∧
        (laurentEntryX (f - (Frac.mk (RatFn.hermiteReduceM tp f.1).1)′ -
          (logs.map fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum -
          (roots.map contribG).sum)).isSome) :
    expLogStage η₀ Rs f ≠ .err := by
  unfold expLogStage
  dsimp only at H ⊢
  split_ifs with hc
  · exact fun h => by cases h
  · have hmon : 0 < (residueInputsX (RatFn.hermiteReduceM (CompPoly.CPolynomial.C η₀ *
        CompPoly.CPolynomial.X) f.1).2.1).2.2.natDegree → monicConstB (rtResultantF _ _ _) = true :=
      fun hd => by
        by_contra hm
        exact hc ⟨hd, by simpa using hm⟩
    obtain ⟨logs, roots, hp, hok, hL⟩ := H hmon
    split
    · rename_i r hr
      obtain ⟨_, _, _, _, rfl, -⟩ := expLogTail_some _ _ _ _ _ hr
      exact fun h => by cases h
    · let _ : Differential (Frac K) :=
        ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
      rw [hp]
      unfold expLogTail
      simp only
      rw [show roots.all rootOkG = true by simpa [List.all_eq_true] using hok]
      simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨sa, hsa⟩ := Option.isSome_iff_exists.mp hL
      rw [hsa]
      exact fun h => by cases h

theorem laurentEntryX_isSome_of_den (g : Frac K) (m : ℕ)
    (hden : g.1.den = CompPoly.CPolynomial.X ^ m) : (laurentEntryX g).isSome := by
  let _ : Differential K := ⟨0⟩
  have hk : ordX g.1.den = m := by
    rw [ordX_eq, hden]; simp
  unfold laurentEntryX
  dsimp only
  rw [if_neg (by rw [hk, hden]; exact not_not.mpr rfl)]
  rfl

end Final

section L
variable {K : Type} [Field K] [DecidableEq K]
variable {K : Type} [Field K] [DecidableEq K]

theorem laurent_sum_eq (p : Poly K) (k : ℕ) (s : Finset ℤ) (a : ℤ → K)
    (ha : a = fun j : ℤ => if 0 ≤ j + (k : ℤ) then p.coeff (j + (k : ℤ)).toNat else 0)
    (hs : s = ((List.range (p.natDegree + 1)).filterMap fun i =>
      if p.coeff i ≠ 0 ∧ (i : ℤ) - k ≠ 0 then some ((i : ℤ) - k) else none).toFinset) :
    ∑ i ∈ Finset.range (p.natDegree + 1), Frac.C (p.coeff i) * (Frac.X : Frac K) ^ ((i : ℤ) - k) =
      ∑ j ∈ insert 0 s, Frac.C (a j) * Frac.X ^ j := by
  subst ha hs
  refine Finset.sum_bij_ne_zero (fun i _ _ => (i : ℤ) - k) ?_ ?_ ?_ ?_
  · intro i hi hne
    have hc : p.coeff i ≠ 0 := fun h0 => hne (by rw [h0, map_zero, zero_mul])
    rw [Finset.mem_insert, List.mem_toFinset, List.mem_filterMap]
    by_cases h0 : (i : ℤ) - k = 0
    · exact Or.inl h0
    · exact Or.inr ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi), by rw [if_pos ⟨hc, h0⟩]⟩
  · intro i₁ _ _ i₂ _ _ h
    omega
  · intro j _ hne
    have hj : 0 ≤ j + k := by
      by_contra hj
      exact hne (by simp [hj])
    have hc : p.coeff (j + k).toNat ≠ 0 := fun h0 => hne (by simp [hj, h0])
    refine ⟨(j + k).toNat, ?_, ?_, ?_⟩
    · rw [Finset.mem_range]
      have := le_natDegree_of_ne_zero (p := CompPoly.CPolynomial.toPoly p) (n := (j + k).toNat)
        (by rwa [← CompPoly.CPolynomial.coeff_toPoly])
      rw [← CompPoly.CPolynomial.natDegree_toPoly] at this
      omega
    · intro h0
      rw [mul_eq_zero] at h0
      rcases h0 with h0 | h0
      · exact hc ((map_eq_zero_iff _ (Frac.C (K := K)).injective).mp h0)
      · exact zpow_ne_zero _ Frac.X_ne_zero h0
    · omega
  · intro i _ _
    have h1 : 0 ≤ ((i : ℤ) - k) + k := by omega
    have h2 : (((i : ℤ) - k) + k).toNat = i := by omega
    simp only [h1, h2, ite_true]

theorem ofP_eq_sum (p : Poly K) :
    ofP p = ∑ i ∈ Finset.range (p.natDegree + 1), Frac.C (p.coeff i) * Frac.X ^ i := by
  apply Frac.toRF_injective
  rw [toRF_ofP, ← Frac.toRFHom_apply, map_sum]
  simp only [map_mul, map_pow, Frac.toRFHom_apply, Frac.toRF_C, Frac.toRF_X]
  conv_lhs => rw [(CompPoly.CPolynomial.toPoly p).as_sum_range' (p.natDegree + 1)
    (by rw [CompPoly.CPolynomial.natDegree_toPoly]; omega)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CompPoly.CPolynomial.coeff_toPoly, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_mul, C_mul_X_pow_eq_monomial]

theorem frac_eq_div (f : Frac K) : f = ofP f.1.num / ofP f.1.den := by
  let _ : Differential K := ⟨0⟩
  apply Frac.toRF_injective
  conv_rhs => rw [← Frac.toRFHom_apply, map_div₀, Frac.toRFHom_apply, Frac.toRFHom_apply,
    toRF_ofP, toRF_ofP, ← (Risch.Exp.toRF_num_denom f).1, ← (Risch.Exp.toRF_num_denom f).2,
    RatFunc.num_div_denom]

theorem ofP_X_pow (k : ℕ) : ofP (CompPoly.CPolynomial.X ^ k : Poly K) = Frac.X ^ k := by
  apply Frac.toRF_injective
  rw [toRF_ofP, ← Frac.toRFHom_apply, map_pow]
  simp

theorem laurentEntryX_spec (f : Frac K) {s : Finset ℤ} {a : ℤ → K}
    (h : laurentEntryX f = some (s, a)) :
    f = ∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i ∧ (0 : ℤ) ∉ s := by
  unfold laurentEntryX at h
  dsimp only at h
  split_ifs at h with hd
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hs, ha⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← laurent_sum_eq _ _ s a ha.symm hs.symm]
    conv_lhs => rw [frac_eq_div f, not_not.mp hd, ofP_X_pow, ofP_eq_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_div_assoc, zpow_sub₀ Frac.X_ne_zero, zpow_natCast, zpow_natCast]
  · rw [← hs, List.mem_toFinset, List.mem_filterMap]
    rintro ⟨i, -, hi⟩
    split_ifs at hi with hc
    · simp only [Option.some.injEq] at hi; exact hc.2 hi

end L
section S
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

theorem expLogStage_ok_tail [ToRat K] [FastResultant K] (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ))
    (f : Frac K) {r : LogResE K} (h : expLogStage η₀ Rs f = r) (hr : r ≠ .no) (hr' : r ≠ .err) :
    ∃ lr, expLogTail (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f
      (Frac.mk (RatFn.hermiteReduceM (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f.1).1)
      lr = some r := by
  unfold expLogStage at h
  dsimp only at h
  split_ifs at h with hc
  · exact absurd h.symm hr
  · split at h
    · rename_i r' hr''
      exact ⟨_, h ▸ hr''⟩
    · split at h
      · rename_i r' hr''
        exact ⟨_, h ▸ hr''⟩
      · exact absurd h.symm hr'

theorem expLogStage_ok_eq {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]
    [Differential K] [FastResultant K] (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (f : Frac K)
    {v₀ : Frac K} {logs : List (ℚ × Frac K)}
    {roots : List (RootSumG (Frac K))} {s : Finset ℤ} {a : ℤ → K}
    (h : expLogStage η₀ Rs f = .ok v₀ logs roots s a) :
    letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
    f = v₀′ + (logs.map fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum +
      (roots.map contribG).sum + ∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i := by
  let _ : Differential (Frac K) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
  obtain ⟨lr, hl⟩ := expLogStage_ok_tail η₀ Rs f h (by simp) (by simp)
  obtain ⟨logs', roots', s', a', he, -, -, hL⟩ := expLogTail_some _ _ _ _ _ hl
  simp only [LogResE.ok.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
  rw [← (laurentEntryX_spec _ hL).1]
  ring

/-- `0 ∉ s` (the Laurent exponents other than `0`). -/
theorem expLogStage_ok_zero {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]
    [Differential K] [FastResultant K] (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (f : Frac K)
    {v₀ : Frac K} {logs : List (ℚ × Frac K)}
    {roots : List (RootSumG (Frac K))} {s : Finset ℤ} {a : ℤ → K}
    (h : expLogStage η₀ Rs f = .ok v₀ logs roots s a) : (0 : ℤ) ∉ s := by
  obtain ⟨lr, hl⟩ := expLogStage_ok_tail η₀ Rs f h (by simp) (by simp)
  obtain ⟨logs', roots', s', a', he, -, -, hL⟩ := expLogTail_some _ _ _ _ _ hl
  simp only [LogResE.ok.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
  exact (laurentEntryX_spec _ hL).2

local notation "𝒟" η => Differential.implicitDeriv η

theorem expLogStage_no_cond [ToRat K] [FastResultant K] (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ))
    (f : Frac K) (h : expLogStage η₀ Rs f = .no) :
    let tp : Poly K := CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X
    let qad := residueInputsX (RatFn.hermiteReduceM tp f.1).2.1
    0 < qad.2.2.natDegree ∧
      monicConstB (rtResultantM qad.2.1 (Poly.polyDM tp qad.2.2) qad.2.2) = false := by
  intro tp qad
  have h' := h
  unfold expLogStage at h'
  dsimp only at h'
  rw [rtResultantF_eq] at h'
  split_ifs at h' with hc
  · exact hc
  · exfalso
    split at h'
    · rename_i r hr
      obtain ⟨_, _, _, _, rfl, -⟩ := expLogTail_some _ _ _ _ _ hr
      cases h'
    · split at h'
      · rename_i r hr
        obtain ⟨_, _, _, _, rfl, -⟩ := expLogTail_some _ _ _ _ _ hr
        cases h'
      · cases h'

/-- **The exp stage's residue exit is sound, from the condition alone** (split out of
`expLogStage_no_gen`, E2-a; no `ToRat`/`FastResultant`, so it serves the stage over `K₀`). -/
theorem expLogStage_no_of_cond {k : Type*} [Field k] [CharZero k]
    [Differential k] (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (hnc : ModelNoNewConstants (C (φ η₀) * X)) (hC : ConstantsAlgClosed k) (f : Frac K)
    (hd0 : 0 < (residueInputsX (RatFn.hermiteReduceM
      (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f.1).2.1).2.2.natDegree)
    (hm : monicConstB (rtResultantM
      (residueInputsX (RatFn.hermiteReduceM
        (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f.1).2.1).2.1
      (Poly.polyDM (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)
        (residueInputsX (RatFn.hermiteReduceM
          (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f.1).2.1).2.2)
      (residueInputsX (RatFn.hermiteReduceM
        (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f.1).2.1).2.2) = false) :
    ¬ HasElementaryIntegralAnyConstants (MonomialExt k (C (φ η₀) * X))
      (psiF φ f : RatFunc k) := by
  set η : Poly K := CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X with hη
  obtain ⟨hf, -, hred⟩ := hermiteReduceM_map φ hD η f.1
  obtain ⟨hh, hdn, hcop, hdeg⟩ := residueInputsX_spec φ hD η f.1
  set ghr := RatFn.hermiteReduceM η f.1 with hghr
  set qad := residueInputsX ghr.2.1 with hqad
  have hpmη : pm φ η = Polynomial.C (φ η₀) * X := by rw [hη, pm_mul, pm_C, pm_X]
  rw [hpmη] at hf hdn hred
  intro hint
  have e1 : psiF φ f - monomialDerivation (algebraMap k[X] (RatFunc k) (C (φ η₀) * X))
      (rm φ ghr.1) = rm φ ghr.2.1 + rm φ ghr.2.2 := by
    rw [psiF_apply, hf]
    ring
  have h1 : HasElementaryIntegralAnyConstants (MonomialExt k (C (φ η₀) * X))
      (show MonomialExt k (C (φ η₀) * X) from rm φ ghr.2.1 + rm φ ghr.2.2) := by
    have := (hasElemAny_sub_deriv (F := MonomialExt k (C (φ η₀) * X)) (psiF φ f)
      (rm φ ghr.1)).mpr hint
    rw [← e1]
    exact this
  rw [hh] at h1
  have h3 := residue_criterion (C (φ η₀) * X) hnc hC hdn hcop hdeg hred h1
  have hB : CompPoly.CPolynomial.toPoly (Poly.polyDM η qad.2.2) =
      (𝒟 (CompPoly.CPolynomial.toPoly η)) (CompPoly.CPolynomial.toPoly qad.2.2) :=
    Poly.toPoly_polyDM _ _
  have hdegK : (CompPoly.CPolynomial.toPoly qad.2.1).natDegree <
      (CompPoly.CPolynomial.toPoly qad.2.2).natDegree := by
    have hdeg' : (CompPoly.CPolynomial.toPoly qad.2.1).degree <
        (CompPoly.CPolynomial.toPoly qad.2.2).degree := by
      have := hdeg
      rwa [pm, pm, degree_map_eq_of_injective φ.injective,
        degree_map_eq_of_injective φ.injective] at this
    by_cases ha : CompPoly.CPolynomial.toPoly qad.2.1 = 0
    · rw [ha, natDegree_zero, ← CompPoly.CPolynomial.natDegree_toPoly]; exact hd0
    · exact natDegree_lt_natDegree ha hdeg'
  have h4 := toPoly_rtResultantM (CompPoly.CPolynomial.toPoly η) qad.2.1
    (Poly.polyDM η qad.2.2) qad.2.2 hB hdegK
  have h5 : (CompPoly.CPolynomial.toPoly
      (rtResultantM qad.2.1 (Poly.polyDM η qad.2.2) qad.2.2)).map φ =
      monoRTResultant (C (φ η₀) * X) (pm φ qad.2.1) (pm φ qad.2.2) := by
    rw [h4, monoRTResultant_map φ φ.injective hD]
    rw [← hpmη]; rfl
  rw [← h5] at h3
  have h6 := (monicConstCoeffs_map_iff φ φ.injective hD _).mp h3
  rw [← monicConstB_iff] at h6
  rw [h6] at hm
  exact absurd hm (by decide)

theorem expLogStage_no_gen [ToRat K] [FastResultant K] {k : Type*} [Field k] [CharZero k]
    [Differential k] (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (hnc : ModelNoNewConstants (C (φ η₀) * X)) (hC : ConstantsAlgClosed k)
    (Rs : Poly ℚ → List (Poly ℚ)) (f : Frac K) (h : expLogStage η₀ Rs f = .no) :
    ¬ HasElementaryIntegralAnyConstants (MonomialExt k (C (φ η₀) * X))
      (psiF φ f : RatFunc k) := by
  obtain ⟨hd0, hm⟩ := expLogStage_no_cond η₀ Rs f h
  exact expLogStage_no_of_cond φ hD η₀ hnc hC f hd0 hm

end S

theorem expLogStage_no {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (b : Lvl n)
    (hreg' : IsRegularTower (T.snoc (.exp b))) (f : Lvl (n + 1)) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] :
    letI : Differential (Lvl n) := ⟨T.D⟩
    expLogStage (T.D b) (fun R => [R]) (ofL f) = .no →
      letI : Differential (MO C (n + 1)) := ⟨MD C (T.snoc (.exp b))⟩
      ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  let _ : Differential (MO C n) := ⟨MD C T⟩
  let _ : Differential (MO C (n + 1)) := ⟨MD C (T.snoc (.exp b))⟩
  intro h
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have : CharZero (MO C (n + 1)) :=
    charZero_of_injective_algebraMap (algebraMap C (MO C (n + 1))).injective
  set η : (MO C n)[X] := Polynomial.C (emb C n (T.D b)) * X with hη
  have hDeq : ∀ x : MO C (n + 1), MD C (T.snoc (.exp b)) x =
      monomialDerivation (algebraMap (MO C n)[X] (RatFunc (MO C n)) η) x := fun x => by
    change monomialDerivation (RatFunc.C (emb C n (T.D b)) * RatFunc.X) x = _
    rw [hη, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hnc : ModelNoNewConstants η := fun y hy => by
    obtain ⟨γ, hγ⟩ := MO_constants C (T.snoc (.exp b)) hreg' y ((hDeq y).trans hy)
    exact ⟨algC C n γ, by rw [← hγ, algebraMap_MO]; rfl⟩
  let e : MO C (n + 1) ≃+* MonomialExt (MO C n) η := RingEquiv.refl (RatFunc (MO C n))
  have he : ∀ x, e (x′) = (e x)′ := hDeq
  intro hint
  have h2 := (hasElementaryIntegralAnyConstants_congr e he (constantsAlgClosed_MO hreg' C) _).mp hint
  exact expLogStage_no_gen (emb C n) (fun x => emb_D C T x) (T.D b) hnc
    (constantsAlgClosed_MO hreg C) _ (ofL f) h h2


/-- **`expLogStage` never fails on any regular tower** (no `IsLogBelowExp`; P11b statements v3
review I-2). -/
theorem expLogStage_ne_err_any {n : ℕ} (T : Tower n) (hreg : IsRegularTower T)
    (b : Lvl n) (hreg' : IsRegularTower (T.snoc (.exp b))) (f : Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    expLogStage (T.D b) (fun R => [R]) (ofL f) ≠ .err := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  apply expLogStage_ne_err_of
  intro tp qad B R hmon
  let _ : Differential (Frac (Lvl n)) := ⟨Frac.derivation tp⟩
  have hBd : 1 ≤ (xI tp (ofL f)).2.2.1.natDegree →
      (xI tp (ofL f)).2.1.natDegree ≤ (xI tp (ofL f)).2.2.1.natDegree :=
    fun _ => polyDM_CX_natDegree_le _ _
  obtain ⟨⟨logs, roots⟩, hp⟩ := Option.isSome_iff_exists.mp
    (xI_isSome_gen (monic_dvd_toK_rat n) (readMonic_toK_isSome n)
      (fun a q h => lvlToRat_sound n a q h) (fun R hR0 hmc => readMonic_isSome T hreg R hR0 hmc)
      tp (ofL f) (fun R => [R]) hBd hmon)
  refine ⟨logs, roots, hp, xI_roots_ok (fun x q hx => lvlToRat_sound n x q hx) tp (ofL f) _ logs
    roots hp, ?_⟩
  -- the remainder is Laurent, in the model over `AlgebraicClosure ℚ`
  let Cb := AlgebraicClosure ℚ
  let _ : Differential (MO Cb n) := ⟨MD Cb T⟩
  have : CharZero (MO Cb n) := charZero_of_injective_algebraMap (algebraMap Cb (MO Cb n)).injective
  classical
  have hη := not_isLogDerivRadical_emb T b hreg' Cb
  have hpm : pm (emb Cb n) tp = Polynomial.C (emb Cb n (T.D b)) * X := by
    show pm (emb Cb n) (CompPoly.CPolynomial.C (T.D b) * CompPoly.CPolynomial.X) = _
    rw [pm_mul, pm_C, pm_X]
  have hX : ∀ x : RatFunc (MO Cb n), IsReducedElt (pm (emb Cb n) tp) x →
      ∃ j : ℕ, x * algebraMap (MO Cb n)[X] (RatFunc (MO Cb n)) (X ^ j) ∈
        (algebraMap (MO Cb n)[X] (RatFunc (MO Cb n))).range := by
    intro x hx
    rw [hpm] at hx
    have hd := sd_denom_eq_X_pow hη hx
    refine ⟨x.denom.natDegree, x.num, ?_⟩
    rw [← hd]
    have h0 := RatFunc.num_div_denom x
    rw [eq_comm, eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x))] at h0
    exact h0.symm
  obtain ⟨j, p, hj⟩ := xI_rem_laurent (fun x q hx => lvlToRat_sound n x q hx) (emb Cb n)
    (fun a => emb_D Cb T a) (constantsAlgClosed_MO hreg Cb) tp hX (ofL f) _ logs roots hmon hp
  set rem : Frac (Lvl n) := ofL f - (Frac.mk (RatFn.hermiteReduceM tp (ofL f).1).1)′ -
    (logs.map fun cu => (cu.1 : Frac (Lvl n)) * (cu.2′ / cu.2)).sum - (roots.map contribG).sum
    with hrem
  have hXj : algebraMap (MO Cb n)[X] (RatFunc (MO Cb n)) (X ^ j) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ (Polynomial.X_ne_zero (R := MO Cb n)))
  have hdiv : psiF (emb Cb n) rem = algebraMap (MO Cb n)[X] (RatFunc (MO Cb n)) p /
      algebraMap (MO Cb n)[X] (RatFunc (MO Cb n)) (X ^ j) := by
    rw [hj, mul_div_cancel_right₀ _ hXj]
  have hdvd : pm (emb Cb n) rem.1.den ∣ X ^ j := by
    rw [← rm_denom_of_reduced, ← psiF_apply, hdiv]
    exact RatFunc.denom_div_dvd _ _
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X j).mp hdvd
  have hmon' : (pm (emb Cb n) rem.1.den).Monic := by
    rw [Polynomial.Monic, leadingCoeff_pm]
    have := rem.2.1
    simp only [CompPoly.CPolynomial.monic, beq_iff_eq] at this
    rw [this, map_one]
  have heq := Polynomial.eq_of_monic_of_associated hmon' (monic_X_pow i) hi
  have hden : rem.1.den = CompPoly.CPolynomial.X ^ i := by
    apply pm_injective (emb Cb n)
    rw [heq, pm_pow, pm_X]
  exact laurentEntryX_isSome_of_den rem i hden


set_option linter.unusedVariables false in
/-- P11a's form; `hT` is unused (it is `expLogStage_ne_err_any`). -/
theorem expLogStage_ne_err {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (b : Lvl n) (hreg' : IsRegularTower (T.snoc (.exp b))) (f : Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    expLogStage (T.D b) (fun R => [R]) (ofL f) ≠ .err :=
  expLogStage_ne_err_any T hreg b hreg' f

end Risch.Exp


