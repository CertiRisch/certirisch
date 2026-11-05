import Risch.Exp.Spec.BaseLevelSpec
import Risch.Exp.Spec.ExpStepSpec
import Risch.Exp.Spec.CancelExpSpec
import Risch.Exp.Spec.IntExpSpec
import Risch.Exp.Spec.SpecialDenomSpec
import Risch.Exp.Spec.BoundSpec
import Risch.Exp.Spec.DerivExpSpec
import Risch.Exp.Spec.QuestionsGen

/-!
# W2, `rdeExp_spec` modulo weak-normalization totality

`rdeExp_spec_of_wn`: `RdeSpec (T'.snoc (.exp b0)) (rdeExp T' b0 elem rde deriv)` from `rdeExp_spec`'s
hypotheses (binders verbatim from `W2.lean`) and `hWN`, the weak-normality check `rdeExp` performs
(`wnCheck`) passing for every `f`. `RdeSpec`/`DerivSpec` are the repo's (`DriverDefs.lean`).

Pieces (all proved):
* producers: `splitWitExp_check` (Thm 5.1.2 via `hN_exp_model`; `isNormalPoly_of_squarefree_exp`),
  `ndWitG_check_of`, `ndWitExp_facts` (check passes; `t ∤ d_n, e_n, h`);
* model stages: `wn_model` (Thm 6.1.1 both ways), `nd_model` (Cor. 6.1.1: the `no` exit, special
  denominators of `b, c`, `t ∤ a`, the next problem, recovery), `sd_exec` (`specialDenomExpX`:
  polynomial outputs, `a' ≠ 0`, backward under `AnsOk`, recovery), `bound_exec`;
* `ansOk_of_pend`: an `undecided` answer whose cited question fails acts as a correct "no";
* `termE_spec` (terminal stage, each exit), `spdeLoop_undec` (SPDE's `undecided` exit);
* `rdeExp_core`: `≠ err`, `no`, `undecided` conjuncts given `wnCheck`; `rdeExp_sol` (sol).
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial UniqueFactorizationMonoid
open scoped Differential

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.deprecated false
namespace Risch.Exp

section SplitExp
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "𝒟" η => Differential.implicitDeriv η

theorem implicitDeriv_X_pow_exp (η₀ : K) (k : ℕ) :
    (𝒟 (C η₀ * X)) (X ^ k : K[X]) = X ^ k * C ((k : K) * η₀) := by
  ext i
  rw [coeff_implicitDeriv_exp, coeff_mul_C, coeff_X_pow]
  split_ifs with h
  · subst h; simp
  · simp

/-- **Squarefree and prime to `t` is normal** at a regular exp level (Thm 5.1.2). -/
theorem isNormalPoly_of_squarefree_exp (η₀ : K) (hη : ¬ IsLogDerivRadical η₀) {s : K[X]}
    (hs : Squarefree s) (hX : ¬ X ∣ s) : IsNormalPoly (C η₀ * X) s := by
  have hs0 : s ≠ 0 := hs.ne_zero
  refine isCoprime_of_irreducible_dvd (fun h => hs0 h.1) fun π hπ hπs hπD => ?_
  obtain ⟨r, rfl⟩ := hπs
  have hπr : ¬ π ∣ r := fun ⟨r', hr'⟩ => hπ.not_isUnit (hs π (⟨r', by rw [hr']; ring⟩))
  have hD : (𝒟 (C η₀ * X)) (π * r) = (𝒟 (C η₀ * X)) π * r + π * (𝒟 (C η₀ * X)) r := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  rw [hD] at hπD
  have h1 : π ∣ (𝒟 (C η₀ * X)) π * r := (dvd_add_left (dvd_mul_right π _)).mp hπD
  have hsp : π ∣ (𝒟 (C η₀ * X)) π := (hπ.prime.dvd_or_dvd h1).resolve_right hπr
  have hass := OracleSpec.hN_exp_model η₀ hη π hπ hsp
  exact hX (hass.symm.dvd.trans (dvd_mul_right π r))

/-- **The exp-level splitting passes its check** (`η₀` not a radical's log-derivative), and its
normal part is prime to `t`. -/
theorem splitWitExp_check (η₀ : K) (hη : ¬ IsLogDerivRadical η₀) (d : Poly K) (hd : d ≠ 0) :
    (splitWitExp η₀ d).check (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) d = true ∧
      ¬ X ∣ τ (splitWitExp η₀ d).dn ∧
      (splitWitExp η₀ d).ds = CompPoly.CPolynomial.X ^ ordX d := by
  set η : Poly K := CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X with hηdef
  set k := ordX d with hkdef
  set ds : Poly K := CompPoly.CPolynomial.X ^ k with hdsdef
  set dn := CompPoly.CPolynomial.divR d ds with hdndef
  have hd' : τ d ≠ 0 := (CompPoly.CPolynomial.toPoly_eq_zero_iff d).not.mpr hd
  have hτds : τ ds = X ^ k := by
    rw [hdsdef, CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly]
  have hk : k = (τ d).natTrailingDegree := ordX_eq d
  have hdsd : τ ds ∣ τ d := by
    rw [hτds, Polynomial.X_pow_dvd_iff]
    intro i hi; exact coeff_eq_zero_of_lt_natTrailingDegree (hk ▸ hi)
  have hddn : d = ds * dn := eq_mul_divR_of_dvd hdsd
  have hdn0 : dn ≠ 0 := by
    intro h; rw [h, mul_zero] at hddn; exact hd hddn
  have hdn' : τ dn ≠ 0 := (CompPoly.CPolynomial.toPoly_eq_zero_iff dn).not.mpr hdn0
  have hXdn : ¬ X ∣ τ dn := by
    intro hX
    have h2 : X ^ (k + 1) ∣ τ d := by
      rw [hddn, CompPoly.CPolynomial.toPoly_mul, hτds, pow_succ]; exact mul_dvd_mul_left _ hX
    have h3 := (Polynomial.X_pow_dvd_iff.mp h2) k (by omega)
    rw [hk] at h3
    exact hd' (trailingCoeff_eq_zero.mp h3)
  set g := CompPoly.CPolynomial.gcdU dn (CompPoly.CPolynomial.derivative dn)
  set s := CompPoly.CPolynomial.divR dn g
  have hga : Associated (τ g) (EuclideanDomain.gcd (τ dn) (derivative (τ dn))) := by
    simp only [g]
    rw [CompPoly.CPolynomial.gcdU_eq, CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd,
      CompPoly.CPolynomial.derivative_toPoly]
    exact normalize_associated _
  have hsP : τ s = τ dn / τ g := toPoly_divR _ _
  have hsq : Squarefree (τ s) := hsP ▸ squarefree_div_gcd_derivative _ hdn' hga
  have hs0' : τ s ≠ 0 := hsq.ne_zero
  have hs0 : s ≠ 0 := fun h => hs0' (by rw [h, CompPoly.CPolynomial.toPoly_zero])
  have hg0 : τ g ≠ 0 := fun h => hdn0 (by
    have := (EuclideanDomain.gcd_eq_zero_iff.mp ((associated_zero_iff_eq_zero _).mp (h ▸ hga).symm)).1
    exact (CompPoly.CPolynomial.toPoly_eq_zero_iff dn).mp this)
  have hsd : τ s ∣ τ dn := by
    rw [hsP]
    exact ⟨τ g, by
      rw [mul_comm, EuclideanDomain.mul_div_cancel' hg0
        (hga.dvd.trans (EuclideanDomain.gcd_dvd_left _ _))]⟩
  have hdN : τ dn ∣ τ s ^ dn.natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly]
    exact dvd_pow_natDegree_of_forall_dvd hdn' hs0' fun π hπ hπd =>
      hsP ▸ dvd_div_gcd_derivative _ hdn' hga hπ hπd
  have hco : IsCoprime (τ s) (τ (Poly.polyDM η s)) := by
    rw [Poly.toPoly_polyDM, hηdef, toPoly_tpX]
    exact isNormalPoly_of_squarefree_exp η₀ hη hsq (fun h => hXdn (h.trans hsd))
  set G := gcdWit s (Poly.polyDM η s)
  obtain ⟨hGc, hGa⟩ := gcdWit_check s (Poly.polyDM η s)
  have hG1 : G.g = 1 := by
    have hu : IsUnit (τ G.g) := hGa.isUnit_iff.mpr
      (hco.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
    have hm : (τ G.g).Monic := by
      rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]
      exact gcdWit_monic s _ (Or.inl hs0)
    exact CompPoly.CPolynomial.toPoly_injective (by
      rw [hm.isUnit_iff.mp hu, CompPoly.CPolynomial.toPoly_one])
  simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at hGc
  have hpow : τ s ^ dn.natDegree = τ (s ^ dn.natDegree) :=
    (CompPoly.CPolynomial.toPoly_pow _ _).symm
  have hw : Poly.polyDM η ds = ds * CompPoly.CPolynomial.C ((k : K) * η₀) := by
    apply CompPoly.CPolynomial.toPoly_injective
    rw [Poly.toPoly_polyDM, hηdef, toPoly_tpX, hτds, CompPoly.CPolynomial.toPoly_mul, hτds,
      CompPoly.CPolynomial.C_toPoly, implicitDeriv_X_pow_exp]
  have hds0 : ds ≠ 0 := by
    intro h; rw [h, zero_mul] at hddn; exact hd hddn
  refine ⟨?_, hXdn, rfl⟩
  simp only [splitWitExp, SplitEvX.check, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨decide_eq_true hddn, decide_eq_true (eq_mul_divR_of_dvd hsd)⟩,
    decide_eq_true (eq_mul_divR_of_dvd (hpow ▸ hdN))⟩, decide_eq_true ?_⟩,
    decide_eq_true hw⟩, decide_eq_true hds0⟩
  rw [← hG1]; exact hGc.2

/-- The normal-denominator witness passes its check whenever both splittings do (generic). -/
theorem ndWitG_check_of (tp : Poly K) (split : Poly K → SplitEvX K) (f g : Frac K)
    (hsd : (split f.1.den).check tp f.1.den = true)
    (hse : (split g.1.den).check tp g.1.den = true) :
    (ndWitG tp split f g).check tp f g = true := by
  set dn := (split f.1.den).dn
  set en := (split g.1.den).dn
  set c₀ := gcdWit dn en
  set c₁ := gcdWit en (Poly.polyDM tp en)
  set c₂ := gcdWit c₀.g (Poly.polyDM tp c₀.g)
  have h0 := (gcdWit_check dn en).1
  have h1 := (gcdWit_check en (Poly.polyDM tp en)).1
  have h2 := (gcdWit_check c₀.g (Poly.polyDM tp c₀.g)).1
  have hdvd : τ c₂.g ∣ τ c₁.g := by
    obtain ⟨-, e0b, -⟩ := GcdEvX.check_toPoly h0
    obtain ⟨-, -, e1st⟩ := GcdEvX.check_toPoly h1
    obtain ⟨e2a, e2b, -⟩ := GcdEvX.check_toPoly h2
    simp only at e0b e1st e2a e2b
    rw [Poly.toPoly_polyDM] at e1st e2b
    rw [← e1st]
    refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_right ?_ _)
    · rw [e0b, e2a, mul_assoc]; exact dvd_mul_right _ _
    · rw [e0b, implicitDeriv_mul, e2b, e2a]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hh := eq_mul_divR_of_dvd hdvd
  have e : ndWitG tp split f g =
      ⟨split f.1.den, split g.1.den, c₀, c₁, c₂, CompPoly.CPolynomial.divR c₁.g c₂.g⟩ := rfl
  rw [e]
  unfold NormalDenomEvX.check
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hsd, hse⟩, h0⟩, h1⟩, h2⟩, by rw [mul_comm]; exact hh⟩

/-- **The exp-level normal-denominator witness passes its check**, and `t ∤ d_n, e_n, h`. -/
theorem ndWitExp_facts (η₀ : K) (hη : ¬ IsLogDerivRadical η₀) (f g : Frac K) :
    (ndWitExp η₀ f g).check (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f g = true ∧
      ¬ X ∣ τ (ndWitExp η₀ f g).sd.dn ∧ ¬ X ∣ τ (ndWitExp η₀ f g).se.dn ∧
      ¬ X ∣ τ (ndWitExp η₀ f g).h ∧
      (ndWitExp η₀ f g).sd.ds = CompPoly.CPolynomial.X ^ ordX f.1.den ∧
      (ndWitExp η₀ f g).se.ds = CompPoly.CPolynomial.X ^ ordX g.1.den := by
  obtain ⟨hf1, hf2, hf3⟩ := splitWitExp_check η₀ hη f.1.den f.1.den_ne_zero
  obtain ⟨hg1, hg2, hg3⟩ := splitWitExp_check η₀ hη g.1.den g.1.den_ne_zero
  have hc := ndWitG_check_of _ (splitWitExp η₀) f g hf1 hg1
  refine ⟨hc, hf2, hg2, ?_, hf3, hg3⟩
  have hc' := hc
  unfold NormalDenomEvX.check at hc'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hc1⟩, -⟩, hh⟩ := hc'
  obtain ⟨e1a, -, -⟩ := GcdEvX.check_toPoly hc1
  simp only at e1a
  have e2 : τ (ndWitExp η₀ f g).c₁.g = τ (ndWitExp η₀ f g).h * τ (ndWitExp η₀ f g).c₂.g := by
    show τ (ndWitG _ (splitWitExp η₀) f g).c₁.g = τ (ndWitG _ (splitWitExp η₀) f g).h *
      τ (ndWitG _ (splitWitExp η₀) f g).c₂.g
    rw [hh, CompPoly.CPolynomial.toPoly_mul]
  intro hX
  apply hg2
  exact (hX.trans (Dvd.intro _ e2.symm)).trans (Dvd.intro _ e1a.symm)

end SplitExp

section Pieces
variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

local notation "τ" => CompPoly.CPolynomial.toPoly

/-- The element-form oracle's answers pass `yesOkX`. -/
theorem oracle_yesOk (hT' : T'.IsLogBelowExp) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (helem : OracleCorrectAt T' elem)
    (α : Lvl n) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    yesOkX (T'.D b0) α (elem (T'.D b0) α) = true := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have h := helem (T'.D b0) α (Risch.Exp.OracleSpec.not_radical_of_regular_exp T' b0 hreg)
  revert h
  rcases elem (T'.D b0) α with ⟨m, z⟩ | _ | _ <;> intro h <;> simp [yesOkX] at h ⊢
  exact ⟨h.1, h.2⟩

theorem oracle_yes (hT' : T'.IsLogBelowExp) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (helem : OracleCorrectAt T' elem)
    (α : Lvl n) (m : ℤ) (z : Lvl n) (h : elem (T'.D b0) α = .yes m z) :
    z ≠ 0 ∧ α = (m : Lvl n) * T'.D b0 + T'.D z / z := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have := helem (T'.D b0) α (Risch.Exp.OracleSpec.not_radical_of_regular_exp T' b0 hreg)
  rw [h] at this
  exact this

theorem rdeAns_spec (rde : Lvl n → Lvl n → RdeOutX T') (h1 : RdeSpec T' rde) (β γ : Lvl n) :
    (rdeAns (.exp b0) (rde β γ)).Spec PLDQ.Good (fun s => T'.D s + β * s = γ)
      (∃ s : Lvl n, T'.D s + β * s = γ) := by
  obtain ⟨he, hs, hn, hu⟩ := h1 β γ
  revert he hs hn hu
  rcases rde β γ with y | _ | qs | _ <;> intro he hs hn hu
  · exact hs y rfl
  · exact hn rfl
  · obtain ⟨hne, hq⟩ := hu qs rfl
    refine ⟨by simpa using hne, fun hall => hq fun q hq' => ?_⟩
    have := hall (q.lift (.exp b0)) (List.mem_map.mpr ⟨q, hq', rfl⟩)
    rwa [good_lift] at this
  · exact absurd rfl he

theorem derivAns_spec (deriv : Lvl n → Ans3 (Lvl n) (PLDQ T')) (h2 : DerivSpec T' deriv)
    (γ : Lvl n) :
    (derivAns (.exp b0) (deriv γ)).Spec PLDQ.Good (fun v => T'.D v = γ)
      (∃ v : Lvl n, T'.D v = γ) := by
  have h := h2 γ
  revert h
  rcases deriv γ with v | _ | qs <;> intro h
  · exact h
  · exact h
  · obtain ⟨hne, hq⟩ := h
    refine ⟨by simpa using hne, fun hall => hq fun q hq' => ?_⟩
    have := hall (q.lift (.exp b0)) (List.mem_map.mpr ⟨q, hq', rfl⟩)
    rwa [good_lift] at this

end Pieces

section Term
variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

local notation "τ" => CompPoly.CPolynomial.toPoly

/-- `rdeExp`'s terminal stage (copied from its body). -/
def termE (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (rdeBelow : Lvl n → Lvl n → RdeOutX T') (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T'))
    (b c : Poly (Lvl n)) (m : ℤ) : SolOutU (Poly (Lvl n)) (PLDQ (T'.snoc (.exp b0))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  let rde' (β γ : Lvl n) := rdeAns (.exp b0) (rdeBelow β γ)
  let deriv' (γ : Lvl n) := derivAns (.exp b0) (derivBelow γ)
  if b = 0 then cancelExpZeroX η₀ rde' deriv' c m
  else if b.natDegree = 0 then
    let β := b.coeff 0
    let ansb := elem η₀ β
    let intAns := match ansb with
      | .yes m' z => intExpX η₀ β m' z rde' deriv' c m
      | _ => .none
    cancelExpStageX (fun β => askAt T' b0 β .cancel m) η₀ β ansb intAns rde' c m
  else match noCancel1X η₀ b c m with | some q => .sol q | none => .no

theorem termE_ne_reject (hT' : T'.IsLogBelowExp) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (helem : OracleCorrectAt T' elem)
    (rde : Lvl n → Lvl n → RdeOutX T') (deriv : Lvl n → Ans3 (Lvl n) (PLDQ T'))
    (h1 : RdeSpec T' rde) (h2 : DerivSpec T' deriv) (b c : Poly (Lvl n)) (m : ℤ) :
    termE T' b0 elem rde deriv b c m ≠ .reject := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hrde := rdeAns_spec T' b0 rde h1
  have hder := derivAns_spec T' b0 deriv h2
  unfold termE
  simp only
  split_ifs with hb hd
  · intro h
    have := congrArg (SolOutU.map τ) h
    rw [cancelExpZeroX_agree] at this
    exact cancelExpZero_ne_reject PLDQ.Good (T'.D b0) _ _ (τ c) m hrde hder this
  · intro h
    have := congrArg (SolOutU.map τ) h
    rw [cancelExpStageX_agree] at this
    refine cancelExpStage_ne_reject PLDQ.Good _ (T'.D b0) (b.coeff 0) _
      (fun m z hy => oracle_yes T' b0 hT' hreg elem helem _ m z hy) _ _ (τ c) m hrde ?_ this
    intro m' z hy
    rw [hy]
    simp only
    rw [intExpX_agree]
    obtain ⟨hz, hbz⟩ := oracle_yes T' b0 hT' hreg elem helem _ m' z hy
    exact intExp_spec PLDQ.Good (T'.D b0) (Risch.Exp.OracleSpec.not_radical_of_regular_exp T' b0 hreg)
      _ m' z hz (by rw [hbz, add_comm]; rfl) _ _ hrde hder (τ c) m
  · split <;> simp

local notation "𝒟" η => Differential.implicitDeriv η

theorem natDegree_tp_le (η₀ : Lvl n) : max 0 (delta (C η₀ * X : (Lvl n)[X]) - 1) = 0 := by
  have : (C η₀ * X : (Lvl n)[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  simp only [delta]; omega

/-- **The terminal stage is sound** (each exit, in the model `K[t]`). -/
theorem termE_spec (hT' : T'.IsLogBelowExp) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (helem : OracleCorrectAt T' elem)
    (rde : Lvl n → Lvl n → RdeOutX T') (deriv : Lvl n → Ans3 (Lvl n) (PLDQ T'))
    (h1 : RdeSpec T' rde) (h2 : DerivSpec T' deriv) (b c : Poly (Lvl n)) (m : ℤ) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    match termE T' b0 elem rde deriv b c m with
    | .sol q => (𝒟 (C (T'.D b0) * X)) (τ q) + τ b * τ q = τ c
    | .no => ¬ PolyRdeSolvable (C (T'.D b0) * X) 1 (τ b) (τ c) m
    | .undecided qs => qs ≠ [] ∧
        ((∀ q ∈ qs, ¬ q.Good) → ¬ PolyRdeSolvable (C (T'.D b0) * X) 1 (τ b) (τ c) m)
    | .reject => True := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hη := Risch.Exp.OracleSpec.not_radical_of_regular_exp T' b0 hreg
  have hrde := rdeAns_spec T' b0 rde h1
  have hder := derivAns_spec T' b0 deriv h2
  unfold termE
  simp only
  split_ifs with hb hd
  · subst hb
    have h := cancelExpZero_spec PLDQ.Good (T'.D b0) hη _ _ (τ c) m hrde hder
    rw [← cancelExpZeroX_agree] at h
    generalize cancelExpZeroX _ _ _ c m = o at h ⊢
    rw [CompPoly.CPolynomial.toPoly_zero]
    cases o with
    | sol q => simpa [SolOutU.map] using h.2
    | no => simpa [SolOutU.map] using h
    | undecided qs => simpa [SolOutU.map] using h
    | reject => trivial
  · have hτb : τ b = C (b.coeff 0) := by
      have h0 : (τ b).natDegree = 0 := by rwa [← CompPoly.CPolynomial.natDegree_toPoly]
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, CompPoly.CPolynomial.coeff_toPoly]
    have hb0 : b.coeff 0 ≠ 0 := by
      intro h0; apply hb
      apply CompPoly.CPolynomial.toPoly_injective
      rw [hτb, h0, map_zero, CompPoly.CPolynomial.toPoly_zero]
    have hcor := helem (T'.D b0) (b.coeff 0) hη
    have h := cancelExpStage_spec PLDQ.Good (fun β => askAt T' b0 β .cancel m) (T'.D b0)
      (fun β => good_askAt_none T' b0 β .cancel m) hη (b.coeff 0) hb0 (elem (T'.D b0) (b.coeff 0))
      (fun hno => by
        rw [hno] at hcor; exact hcor)
      (Ans3.map τ (match elem (T'.D b0) (b.coeff 0) with
        | .yes m' z => intExpX (T'.D b0) (b.coeff 0) m' z (fun β γ => rdeAns (.exp b0) (rde β γ))
            (fun γ => derivAns (.exp b0) (deriv γ)) c m
        | _ => .none)) _ (τ c) m hrde
      (fun m' z hy => by
        rw [hy]
        simp only
        rw [intExpX_agree]
        obtain ⟨hz, hbz⟩ := oracle_yes T' b0 hT' hreg elem helem _ m' z hy
        exact intExp_spec PLDQ.Good (T'.D b0) hη _ m' z hz (by rw [hbz, add_comm]; rfl) _ _
          hrde hder (τ c) m)
    rw [← cancelExpStageX_agree] at h
    generalize cancelExpStageX _ _ _ _ _ _ c m = o at h ⊢
    rw [hτb]
    cases o with
    | sol q => simpa [SolOutU.map] using h.2
    | no => simpa [SolOutU.map] using h
    | undecided qs => simpa [SolOutU.map] using h
    | reject => trivial
  · have hb' : τ b ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
    have hs := noCancel1_spec (C (T'.D b0) * X) (τ b) (τ c) m hb'
      (Or.inr (by rw [natDegree_tp_le, ← CompPoly.CPolynomial.natDegree_toPoly]; omega))
    have hag := noCancel1X_agree (T'.D b0) b c m
    generalize noCancel1X (T'.D b0) b c m = o at hag ⊢
    cases o with
    | some q =>
      rw [Option.map_some] at hag
      exact (hs.1 _ hag.symm).2
    | none =>
      rw [Option.map_none] at hag
      exact hs.2 hag.symm

end Term
section SpdeUndec
variable {K : Type} [Field K] [DecidableEq K] [Differential K] {Q : Type}

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "𝒟" η => Differential.implicitDeriv η

/-- **SPDE's `undecided` exit is sound** (generic), given a terminal stage whose `undecided` is. -/
theorem spdeLoop_undec (tp : Poly K) (term : Poly K → Poly K → ℤ → SolOutU (Poly K) Q)
    (Holds : Q → Prop)
    (hund : ∀ b c n qs, term b c n = .undecided qs → qs ≠ [] ∧
      ((∀ q ∈ qs, ¬ Holds q) → ¬ PolyRdeSolvable (τ tp) 1 (τ b) (τ c) n)) :
    ∀ fuel a b c n, a ≠ 0 → ∀ qs, spdeLoop tp term fuel a b c n = .undecided qs →
      qs ≠ [] ∧ ((∀ q ∈ qs, ¬ Holds q) → ¬ PolyRdeSolvable (τ tp) (τ a) (τ b) (τ c) n) := by
  intro fuel
  induction fuel with
  | zero => intro a b c n _ qs h; simp [spdeLoop] at h
  | succ fuel ih =>
  intro a b c n ha0 qs hqs
  have ha0' : τ a ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
  rw [spdeLoop] at hqs
  by_cases hn : n < 0
  · rw [if_pos hn] at hqs; split_ifs at hqs
  rw [if_neg hn] at hqs
  set e := spdeWit a b c with he
  clear_value e
  by_cases hg : (!e.g.check a b) = true
  · rw [if_pos hg] at hqs; cases hqs
  rw [if_neg hg] at hqs
  by_cases hcq : c ≠ e.g.g * e.qc
  · rw [if_pos hcq] at hqs; cases hqs
  rw [if_neg hcq] at hqs
  by_cases hck : (!e.check a b c) = true
  · rw [if_pos hck] at hqs; cases hqs
  rw [if_neg hck] at hqs
  have hck' : e.check a b c = true := by simpa using hck
  have hM := SpdeEvX.check_toPoly hck'
  have hqa0 : e.g.qa ≠ 0 := by
    have := hM.1.1
    intro h0; apply ha0'; rw [this]; show _ * τ e.g.qa = 0
    rw [h0, CompPoly.CPolynomial.toPoly_zero, mul_zero]
  have hqa0' : τ e.g.qa ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
  have hred := SpdeEv.reduce (η := τ tp) ha0' hM
  by_cases hd : e.g.qa.natDegree = 0
  · rw [if_pos hd] at hqs
    set u := (e.g.qa.coeff 0)⁻¹
    have hqaC : τ e.g.qa = Polynomial.C (e.g.qa.coeff 0) := by
      have h0 : (τ e.g.qa).natDegree = 0 := by rwa [← CompPoly.CPolynomial.natDegree_toPoly]
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, CompPoly.CPolynomial.coeff_toPoly]
    have hc0 : e.g.qa.coeff 0 ≠ 0 := by
      intro h0; apply hqa0'; rw [hqaC, h0, map_zero]
    have hu : Polynomial.C u * τ e.g.qa = 1 := by
      rw [hqaC, ← map_mul, inv_mul_cancel₀ hc0, map_one]
    have hτC : ∀ p : Poly K, τ (CompPoly.CPolynomial.C u * p) = Polynomial.C u * τ p := fun p => by
      rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly]
    obtain ⟨hne, h1⟩ := hund _ _ _ _ hqs
    refine ⟨hne, fun hall => ?_⟩
    have h1 := h1 hall
    rintro ⟨q, hqn, hq⟩
    apply h1
    refine ⟨q, hqn, ?_⟩
    have h2 := (hred q).mp hq
    change τ e.g.qa * _ + τ e.g.qb * _ = τ e.qc at h2
    rw [hτC, hτC, one_mul]
    linear_combination Polynomial.C u * h2 - (𝒟 (τ tp)) q * hu
  rw [if_neg hd] at hqs
  have hdpos : 0 < (τ e.g.qa).natDegree := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly]; omega
  have hτD : ∀ p : Poly K, τ (Poly.polyDM tp p) = (𝒟 (τ tp)) (τ p) := Poly.toPoly_polyDM tp
  have ihq := ih e.g.qa (e.g.qb + Poly.polyDM tp e.g.qa) (e.z - Poly.polyDM tp e.r)
    (n - e.g.qa.natDegree) hqa0
  revert hqs ihq
  generalize spdeLoop tp term fuel e.g.qa (e.g.qb + Poly.polyDM tp e.g.qa)
    (e.z - Poly.polyDM tp e.r) (n - e.g.qa.natDegree) = o
  intro hqs ihq
  cases o with
  | sol h => cases hqs
  | no => cases hqs
  | reject => cases hqs
  | undecided qs' =>
    cases hqs
    obtain ⟨hne, ihn⟩ := ihq qs rfl
    refine ⟨hne, fun hall hs => ?_⟩
    have := spde_next_bounded (τ tp) _ _ _ n ha0' _ hM hdpos hs
    apply ihn hall
    simp only [spdeToPoly] at this
    rw [CompPoly.CPolynomial.toPoly_add, hτD, CompPoly.CPolynomial.toPoly_sub, hτD,
      CompPoly.CPolynomial.natDegree_toPoly]
    exact this

end SpdeUndec

section WNModel
variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "ι" => algebraMap (Lvl n)[X] (RatFunc (Lvl n))

/-- **Weak normalization in the model** (Thm 6.1.1, both directions). -/
theorem wn_model (q₀ : Poly (Lvl n)) (hq₀ : q₀ ≠ 0) (f g : Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    ((∃ y : Lvl (n + 1), (T'.snoc (.exp b0)).D y + f * y = g) →
      RdeSolvable (C (T'.D b0) * X)
        (Frac.toRF (ofL f - ofP (Poly.polyDM (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) q₀) / ofP q₀))
        (Frac.toRF (ofP q₀ * ofL g))) ∧
    (∀ z : Frac (Lvl n), monomialDerivation (ι (C (T'.D b0) * X)) (Frac.toRF z) +
        Frac.toRF (ofL f - ofP (Poly.polyDM (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) q₀) / ofP q₀) *
          Frac.toRF z = Frac.toRF (ofP q₀ * ofL g) →
      (T'.snoc (.exp b0)).D (toL (z / ofP q₀)) + f * toL (z / ofP q₀) = g) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  set tp : Poly (Lvl n) := CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X with htp
  set Δ := monomialDerivation (ι (C (T'.D b0) * X)) with hΔ
  have hq₀' : τ q₀ ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
  have hιq : ι (τ q₀) ≠ 0 := RatFunc.algebraMap_ne_zero hq₀'
  have hDM : Frac.toRF (ofP (Poly.polyDM tp q₀)) = Δ (ι (τ q₀)) := by
    rw [toRF_ofP, Poly.toPoly_polyDM, htp, toPoly_tpX, monomialDerivation_algebraMap_eq_implicitDeriv]
  have hDs : ∀ y : Lvl (n + 1), Frac.toRF (ofL ((T'.snoc (.exp b0)).D y)) = Δ (Frac.toRF (ofL y)) :=
    fun y => toRF_derivX (T'.D b0) (ofL y)
  have hρfb : Frac.toRF (ofL f - ofP (Poly.polyDM tp q₀) / ofP q₀) =
      Frac.toRF (ofL f) - Δ (ι (τ q₀)) / ι (τ q₀) := by
    rw [Frac.toRF_sub, Frac.toRF_div, hDM, toRF_ofP]
  have hρgb : Frac.toRF (ofP q₀ * ofL g) = ι (τ q₀) * Frac.toRF (ofL g) := by
    rw [Frac.toRF_mul, toRF_ofP]
  refine ⟨?_, fun z hz => ?_⟩
  · rintro ⟨y, hy⟩
    rw [hρfb, hρgb]
    refine (weakNorm_iff (C (T'.D b0) * X) _ _ _ hq₀').mp ⟨Frac.toRF (ofL y), ?_⟩
    have h1 : ofL ((T'.snoc (.exp b0)).D y) + ofL f * ofL y = ofL g := hy
    have h2 := congrArg Frac.toRF h1
    rw [Frac.toRF_add, Frac.toRF_mul, hDs] at h2
    exact h2
  · rw [hρfb, hρgb] at hz
    set Q := ι (τ q₀)
    suffices H : Frac.toRF (ofL ((T'.snoc (.exp b0)).D (toL (z / ofP q₀))) +
        ofL f * ofL (toL (z / ofP q₀))) = Frac.toRF (ofL g) from Frac.toRF_injective H
    have e2 : Frac.toRF (ofL (toL (z / ofP q₀))) = Frac.toRF z / Q := by
      show Frac.toRF (z / ofP q₀) = _
      rw [Frac.toRF_div, toRF_ofP]
    rw [Frac.toRF_add, Frac.toRF_mul, hDs, e2]
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    have hΔz : Δ (Frac.toRF z) = Q * Frac.toRF (ofL g) -
        (Frac.toRF (ofL f) - Δ Q / Q) * Frac.toRF z := by linear_combination hz
    rw [hΔz]
    field_simp
    ring

end WNModel

section NDModel
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [FastResultant K]
  [ToRat K]

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "ι" => algebraMap K[X] (RatFunc K)
local notation "𝒟" η => Differential.implicitDeriv η

lemma pm_idK (p : Poly K) : pm (RingHom.id K) p = τ p := by simp [pm]

lemma rm_idK (x : Frac K) : rm (RingHom.id K) x.1 = Frac.toRF x := by
  rw [rm_eq, pm_idK, pm_idK]; rfl

/-- A fraction with denominator dividing `tᵏ` has a special denominator (`Dt = η₀t`). -/
theorem hasSpecialDenom_div_X_pow (η₀ : K) (P : K[X]) (k : ℕ) :
    HasSpecialDenom (C η₀ * X) (ι P / ι (X ^ k)) := by
  have hd := RatFunc.denom_div_dvd P (X ^ k)
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X k).mp hd
  have he : (ι P / ι (X ^ k)).denom = X ^ i :=
    eq_of_monic_of_associated (RatFunc.monic_denom _) (monic_X_pow i) hi
  unfold HasSpecialDenom IsSpecialPoly
  rw [he, implicitDeriv_X_pow_exp]
  exact dvd_mul_right _ _

/-- **The normal denominator at an exp level, in the model** (Cor. 6.1.1). -/
theorem nd_model (η₀ : K) (hη : ¬ IsLogDerivRadical η₀) (fb gb : Frac K)
    (hwn : IsWeaklyNormalized (C η₀ * X) (Frac.toRF fb)) :
    let tp : Poly K := CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X
    let nd := ndWitExp η₀ fb gb
    (CompPoly.CPolynomial.modU (nd.sd.dn * nd.h ^ 2) nd.se.dn ≠ 0 →
      ¬ RdeSolvable (C η₀ * X) (Frac.toRF fb) (Frac.toRF gb)) ∧
    (CompPoly.CPolynomial.modU (nd.sd.dn * nd.h ^ 2) nd.se.dn = 0 →
      HasSpecialDenom (C η₀ * X) (Frac.toRF (ofP (nd.sd.dn * nd.h) * fb - ofP (nd.sd.dn * Poly.polyDM tp nd.h))) ∧
      HasSpecialDenom (C η₀ * X) (Frac.toRF (ofP (nd.sd.dn * nd.h ^ 2) * gb)) ∧
      nd.sd.dn * nd.h ≠ 0 ∧ (τ (nd.sd.dn * nd.h)).eval 0 ≠ 0 ∧
      (RdeSolvable (C η₀ * X) (Frac.toRF fb) (Frac.toRF gb) →
        RdeSolvableSpecial (C η₀ * X) (τ (nd.sd.dn * nd.h))
          (Frac.toRF (ofP (nd.sd.dn * nd.h) * fb - ofP (nd.sd.dn * Poly.polyDM tp nd.h)))
          (Frac.toRF (ofP (nd.sd.dn * nd.h ^ 2) * gb))) ∧
      (∀ z : Frac K, ι (τ (nd.sd.dn * nd.h)) * monomialDerivation (ι (C η₀ * X)) (Frac.toRF z) +
          Frac.toRF (ofP (nd.sd.dn * nd.h) * fb - ofP (nd.sd.dn * Poly.polyDM tp nd.h)) * Frac.toRF z =
          Frac.toRF (ofP (nd.sd.dn * nd.h ^ 2) * gb) →
        monomialDerivation (ι (C η₀ * X)) (Frac.toRF (z / ofP nd.h)) +
          Frac.toRF fb * Frac.toRF (z / ofP nd.h) = Frac.toRF gb)) := by
  intro tp nd
  obtain ⟨hNc, hXd, hXe, hXh, hds, hes⟩ := ndWitExp_facts η₀ hη fb gb
  have hMd := NormalDenomEvX.check_map (RingHom.id K) (fun _ => rfl) _ fb gb nd hNc
  rw [pm_idK, rm_idK, rm_idK, toPoly_tpX] at hMd
  have hh0 : τ nd.h ≠ 0 := by
    have := (NormalDenomEv.h_ne_zero hMd).1
    change pm (RingHom.id K) nd.h ≠ 0 at this
    rwa [pm_idK] at this
  have hen0 : nd.se.dn ≠ 0 := by
    intro h0; apply hXe; rw [h0, CompPoly.CPolynomial.toPoly_zero]; exact dvd_zero _
  have hdn0 : nd.sd.dn ≠ 0 := by
    intro h0; apply hXd; rw [h0, CompPoly.CPolynomial.toPoly_zero]; exact dvd_zero _
  have hdn0' : τ nd.sd.dn ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
  have hen0' : τ nd.se.dn ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
  have hιd : ι (τ nd.sd.dn) ≠ 0 := RatFunc.algebraMap_ne_zero hdn0'
  have hιe : ι (τ nd.se.dn) ≠ 0 := RatFunc.algebraMap_ne_zero hen0'
  have hιh : ι (τ nd.h) ≠ 0 := RatFunc.algebraMap_ne_zero hh0
  constructor
  · intro hmod hs
    apply normalDenom_no (C η₀ * X) _ _ hwn _ hMd _ hs
    show ¬ pm (RingHom.id K) nd.se.dn ∣ pm (RingHom.id K) nd.sd.dn * pm (RingHom.id K) nd.h ^ 2
    rw [pm_idK, pm_idK, pm_idK, ← CompPoly.CPolynomial.toPoly_pow, ← CompPoly.CPolynomial.toPoly_mul]
    intro hd
    apply hmod
    apply CompPoly.CPolynomial.toPoly_injective
    rw [CompPoly.CPolynomial.modU_toPoly _ _ hen0, CompPoly.CPolynomial.toPoly_zero]
    exact EuclideanDomain.mod_eq_zero.mpr hd
  intro hmod
  have hdvd : τ nd.se.dn ∣ τ (nd.sd.dn * nd.h ^ 2) := by
    apply EuclideanDomain.mod_eq_zero.mp
    rw [← CompPoly.CPolynomial.modU_toPoly _ _ hen0, hmod, CompPoly.CPolynomial.toPoly_zero]
  obtain ⟨kk, hk⟩ := hdvd
  have hsf : fb.1.den = nd.sd.ds * nd.sd.dn := by
    have := (splitWitExp_check η₀ hη fb.1.den fb.1.den_ne_zero).1
    simp only [SplitEvX.check, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1.1.1
  have hsg : gb.1.den = nd.se.ds * nd.se.dn := by
    have := (splitWitExp_check η₀ hη gb.1.den gb.1.den_ne_zero).1
    simp only [SplitEvX.check, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1.1.1
  have hτX : ∀ j : ℕ, τ (CompPoly.CPolynomial.X ^ j : Poly K) = X ^ j := fun j => by
    rw [CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly]
  have hιX : ∀ j : ℕ, ι (X ^ j) ≠ 0 := fun j =>
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  set kf := ordX fb.1.den with hkf
  set kg := ordX gb.1.den with hkg
  have hfbe : Frac.toRF fb = ι (τ fb.1.num) / (ι (X ^ kf) * ι (τ nd.sd.dn)) := by
    rw [OracleSpec.toRF_eq_div fb, hsf, CompPoly.CPolynomial.toPoly_mul, hds, hτX, map_mul]
  have hgbe : Frac.toRF gb = ι (τ gb.1.num) / (ι (X ^ kg) * ι (τ nd.se.dn)) := by
    rw [OracleSpec.toRF_eq_div gb, hsg, CompPoly.CPolynomial.toPoly_mul, hes, hτX, map_mul]
  have hρb : Frac.toRF (ofP (nd.sd.dn * nd.h) * fb - ofP (nd.sd.dn * Poly.polyDM tp nd.h)) =
      ι (τ nd.sd.dn * τ nd.h) * Frac.toRF fb - ι (τ nd.sd.dn * (𝒟 (C η₀ * X)) (τ nd.h)) := by
    rw [Frac.toRF_sub, Frac.toRF_mul, toRF_ofP, toRF_ofP, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.toPoly_mul, Poly.toPoly_polyDM, toPoly_tpX]
  have hρc : Frac.toRF (ofP (nd.sd.dn * nd.h ^ 2) * gb) = ι (τ nd.sd.dn * τ nd.h ^ 2) * Frac.toRF gb := by
    rw [Frac.toRF_mul, toRF_ofP, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.toPoly_pow]
  have hBp : Frac.toRF (ofP (nd.sd.dn * nd.h) * fb - ofP (nd.sd.dn * Poly.polyDM tp nd.h)) =
      ι (τ nd.h * τ fb.1.num - X ^ kf * (τ nd.sd.dn * (𝒟 (C η₀ * X)) (τ nd.h))) /
        ι (X ^ kf) := by
    rw [hρb, hfbe]
    have := hιX (kf)
    simp only [map_sub, map_mul]
    field_simp
  have hCp : Frac.toRF (ofP (nd.sd.dn * nd.h ^ 2) * gb) =
      ι (kk * τ gb.1.num) / ι (X ^ kg) := by
    rw [hρc, hgbe, ← CompPoly.CPolynomial.toPoly_pow, ← CompPoly.CPolynomial.toPoly_mul, hk]
    have := hιX (kg)
    simp only [map_mul]
    field_simp
  have hh0p : nd.h ≠ 0 := fun h0 => hh0 (by rw [h0, CompPoly.CPolynomial.toPoly_zero])
  refine ⟨by rw [hBp]; exact hasSpecialDenom_div_X_pow η₀ _ _,
    by rw [hCp]; exact hasSpecialDenom_div_X_pow η₀ _ _, poly_mul_ne_zero hdn0 hh0p, ?_, ?_, ?_⟩
  · rw [CompPoly.CPolynomial.toPoly_mul, ← coeff_zero_eq_eval_zero]
    intro h0
    rcases Polynomial.prime_X.dvd_or_dvd (X_dvd_iff.mpr h0) with h | h
    · exact hXd h
    · exact hXh h
  · intro hs
    obtain ⟨Q, hQs, hQ⟩ := (normalDenom_next (C η₀ * X) _ _ hwn _ hMd).mp hs
    refine ⟨Q, hQs, ?_⟩
    change ι (pm (RingHom.id K) nd.sd.dn * pm (RingHom.id K) nd.h) * _ +
      (ι (pm (RingHom.id K) nd.sd.dn * pm (RingHom.id K) nd.h) * Frac.toRF fb -
        ι (pm (RingHom.id K) nd.sd.dn * (𝒟 (C η₀ * X)) (pm (RingHom.id K) nd.h))) * Q =
      ι (pm (RingHom.id K) nd.sd.dn * pm (RingHom.id K) nd.h ^ 2) * Frac.toRF gb at hQ
    simp only [pm_idK] at hQ
    rw [hρb, hρc, CompPoly.CPolynomial.toPoly_mul]
    exact hQ
  · intro z hz
    have e : Frac.toRF (z / ofP nd.h) = Frac.toRF z / ι (τ nd.h) := by
      rw [Frac.toRF_div, toRF_ofP]
    rw [e]
    refine (normalDenom_eq_iff (C η₀ * X) _ _ _ hdn0' hh0).mpr ?_
    rw [div_mul_cancel₀ _ hιh]
    rw [hρb, hρc, CompPoly.CPolynomial.toPoly_mul] at hz
    exact hz

/-- **The special denominator, executable** (`specialDenomExpX`): its outputs are polynomials with
`a' ≠ 0`, the backward direction under `AnsOk`, and the recovery for any answer. -/
theorem sd_exec (η₀ : K) (hη : ¬ IsLogDerivRadical η₀) (a : Poly K) (ha : a ≠ 0)
    (hat : (τ a).eval 0 ≠ 0) (b c : Frac K) (hb : HasSpecialDenom (C η₀ * X) (Frac.toRF b))
    (hc : HasSpecialDenom (C η₀ * X) (Frac.toRF c)) (ans : ExpLogDerivAns K) (a' : Poly K)
    (b' c' : Frac K) (nsd : ℤ) (hsd : specialDenomExpX η₀ a b c ans = some (a', b', c', nsd)) :
    a' ≠ 0 ∧ (asPoly b').isSome ∧ (asPoly c').isSome ∧
    (∀ bP cP, asPoly b' = some bP → asPoly c' = some cP →
      ((Frac.toRF b ≠ 0 → ordT (Frac.toRF b) = 0 → AnsOk η₀ (alphaSD (τ a) (Frac.toRF b)) ans) →
        RdeSolvableSpecial (C η₀ * X) (τ a) (Frac.toRF b) (Frac.toRF c) →
        ∃ r : K[X], τ a' * (𝒟 (C η₀ * X)) r + τ bP * r = τ cP) ∧
      (∀ q : Poly K, τ a' * (𝒟 (C η₀ * X)) (τ q) + τ bP * τ q = τ cP →
        ι (τ a) * monomialDerivation (ι (C η₀ * X))
            (Frac.toRF (ofP q / ofP (CompPoly.CPolynomial.X ^ (-nsd).toNat))) +
          Frac.toRF b * Frac.toRF (ofP q / ofP (CompPoly.CPolynomial.X ^ (-nsd).toNat)) =
          Frac.toRF c)) := by
  have hm := specialDenomExpX_agree η₀ a b c ans
  rw [hsd, Option.map_some] at hm
  have ho := hm.symm
  set o : K[X] × RatFunc K × RatFunc K × ℤ := (τ a', Frac.toRF b', Frac.toRF c', nsd) with hodef
  have ha' : τ a ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
  obtain ⟨N, n', hoe, -⟩ := sd_shape ho
  have h1 : τ a' = τ a * X ^ N := congrArg Prod.fst hoe
  have ha'0 : a' ≠ 0 := by
    intro h0
    rw [h0, CompPoly.CPolynomial.toPoly_zero] at h1
    exact mul_ne_zero ha' (pow_ne_zero _ X_ne_zero) h1.symm
  obtain ⟨hdb, hdc⟩ := specialDenomExp_poly η₀ hη _ _ _ hb hc ans o ho
  have hpoly : ∀ x : Frac K, (Frac.toRF x).denom = 1 → (asPoly x).isSome := fun x hx =>
    OracleSpec.asPoly_isSome (P := (Frac.toRF x).num) (by
      conv_lhs => rw [← RatFunc.num_div_denom (Frac.toRF x), hx, map_one, div_one])
  refine ⟨ha'0, hpoly _ hdb, hpoly _ hdc, fun bP cP hbP hcP => ?_⟩
  have hb' : Frac.toRF b' = ι (τ bP) := by rw [OracleSpec.asPoly_spec hbP, toRF_ofP]
  have hc' : Frac.toRF c' = ι (τ cP) := by rw [OracleSpec.asPoly_spec hcP, toRF_ofP]
  have hsnd := specialDenomExp_sound η₀ hη (τ a) ha' hat _ _ hb hc ans o ho
  refine ⟨fun hans hs => ?_, fun q hq => ?_⟩
  · obtain ⟨r, hr⟩ := hsnd.1 hans hs
    refine ⟨r, RatFunc.algebraMap_injective K ?_⟩
    change ι (τ a') * _ + Frac.toRF b' * _ = Frac.toRF c' at hr
    rw [hb', hc', monomialDerivation_algebraMap_eq_implicitDeriv] at hr
    rw [map_add, map_mul, map_mul]
    exact hr
  · have e : Frac.toRF (ofP q / ofP (CompPoly.CPolynomial.X ^ (-nsd).toNat)) =
        ι (τ q) / ι (X ^ (-nsd).toNat) := by
      rw [Frac.toRF_div, toRF_ofP, toRF_ofP, CompPoly.CPolynomial.toPoly_pow,
        CompPoly.CPolynomial.X_toPoly]
    rw [e]
    apply hsnd.2 (τ q)
    change ι (τ a') * _ + Frac.toRF b' * _ = Frac.toRF c'
    rw [hb', hc', monomialDerivation_algebraMap_eq_implicitDeriv, ← map_mul, ← map_mul, ← map_add, hq]

/-- **The degree bound, executable** (Lemma 6.3.4 under `AnsOk`). -/
theorem bound_exec (η₀ : K) (hη : ¬ IsLogDerivRadical η₀) (a b c : Poly K) (ha : a ≠ 0)
    (ans : ExpLogDerivAns K) (B : ℤ) (hB : boundExpX η₀ a b c ans = some B)
    (hans : b ≠ 0 → a.natDegree = b.natDegree → AnsOk η₀ (-b.leadingCoeff / a.leadingCoeff) ans)
    (hr : ∃ r : K[X], τ a * (𝒟 (C η₀ * X)) r + τ b * r = τ c) :
    PolyRdeSolvable (C η₀ * X) (τ a) (τ b) (τ c) B := by
  obtain ⟨r, hr⟩ := hr
  have ha' : τ a ≠ 0 := by rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
  rw [boundExpX_agree] at hB
  refine ⟨r, boundExp_sound η₀ hη _ _ _ ha' ans (fun hb hd => ?_) B hB r hr, hr⟩
  rw [← CompPoly.CPolynomial.leadingCoeff_toPoly, ← CompPoly.CPolynomial.leadingCoeff_toPoly]
  exact hans (fun h0 => hb (by rw [h0, CompPoly.CPolynomial.toPoly_zero]))
    (by rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly]; exact hd)

end NDModel

section AnsPend
variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

/-- **A pending question that fails makes its answer `AnsOk`** (asked and decided: the oracle is
correct; asked and undecided: the cited question is unsolvable). -/
theorem ansOk_of_pend (hT' : T'.IsLogBelowExp) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (helem : OracleCorrectAt T' elem)
    (ask : Bool) (α : Lvl n) (site : Site) (B : ℤ)
    (hall : ∀ q ∈ (if (ask && (if ask = true then elem (T'.D b0) α else .no).isUndec) = true
      then [askAt T' b0 α site B] else []), ¬ q.Good) (hask : ask = true) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    AnsOk (T'.D b0) α (if ask = true then elem (T'.D b0) α else .no) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  subst hask
  simp only [if_true, Bool.true_and] at hall ⊢
  have hcor := helem (T'.D b0) α
    (OracleSpec.not_radical_of_regular_exp T' b0 hreg)
  revert hall hcor
  rcases elem (T'.D b0) α with ⟨m, z⟩ | _ | _ <;> intro hall hcor
  · exact hcor
  · exact hcor
  · have := hall _ (List.mem_singleton.mpr rfl)
    rwa [good_askAt_none] at this

local notation "τ" => CompPoly.CPolynomial.toPoly

/-- **The degree bound with its cited RDE** (P11-iff (a)): if the bound's pending question (which
carries `(a, b, c)`) is not `Good`, the bound `B` the run used is a correct bound for every
solution. Decided answers: the oracle is correct. Undecided: either `α` is not of the element
form (the "no" bound is correct), or it is, with `m`, and then the true bound is `max B m`
(`boundExpX` with `yes m z`), where the cited RDE has no solution by `¬ Good`. -/
theorem bound_of_pend (hT' : T'.IsLogBelowExp) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (helem : OracleCorrectAt T' elem)
    (a b c : Poly (Lvl n)) (ha : a ≠ 0) (B : ℤ)
    (hB : letI : Differential (Lvl n) := ⟨T'.D⟩
      boundExpX (T'.D b0) a b c
      (if decide (b ≠ 0 ∧ a.natDegree = b.natDegree) = true then
        elem (T'.D b0) (-b.leadingCoeff / a.leadingCoeff) else .no) = some B)
    (hall : ∀ q ∈ (if (decide (b ≠ 0 ∧ a.natDegree = b.natDegree) &&
        (if decide (b ≠ 0 ∧ a.natDegree = b.natDegree) = true then
          elem (T'.D b0) (-b.leadingCoeff / a.leadingCoeff) else .no).isUndec) = true then
        [askAt T' b0 (-b.leadingCoeff / a.leadingCoeff) .degreeBound B (some (a, b, c))] else []),
        ¬ q.Good)
    (hr : letI : Differential (Lvl n) := ⟨T'.D⟩
      ∃ r : (Lvl n)[X], τ a * (Differential.implicitDeriv (C (T'.D b0) * X)) r + τ b * r = τ c) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    PolyRdeSolvable (C (T'.D b0) * X) (τ a) (τ b) (τ c) B := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  by_cases hask : b ≠ 0 ∧ a.natDegree = b.natDegree
  · have hd : decide (b ≠ 0 ∧ a.natDegree = b.natDegree) = true := decide_eq_true hask
    rw [hd] at hB hall
    simp only [if_true, Bool.true_and] at hB hall
    have hcor := helem (T'.D b0) (-b.leadingCoeff / a.leadingCoeff) hη
    revert hB hall hcor
    rcases hel : elem (T'.D b0) (-b.leadingCoeff / a.leadingCoeff) with ⟨m, z⟩ | _ | _ <;>
      intro hB hall hcor
    · exact bound_exec (T'.D b0) hη a b c ha _ B hB (fun _ _ => hcor) hr
    · exact bound_exec (T'.D b0) hη a b c ha _ B hB (fun _ _ => hcor) hr
    · have hng := hall _ (List.mem_singleton.mpr rfl)
      rw [good_askAt] at hng
      by_cases hel' : IsExpLogDerivElt (T'.D b0) (-b.leadingCoeff / a.leadingCoeff)
      · obtain ⟨m, z, hz, hmz⟩ := hel'
        exfalso
        refine hng ⟨m, z, hz, hmz, fun a₁ b₁ c₁ he => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        have hB' : boundExpX (T'.D b0) a b c (.yes m z) = some (max B m) := by
          unfold boundExpX at hB ⊢
          simp only [hask, ne_eq, not_false_eq_true, and_self, if_true] at hB ⊢
          have hok : yesOkX (T'.D b0) (-b.leadingCoeff / a.leadingCoeff) (.yes m z) = true := by
            simp [yesOkX, hz, hmz]
          simp only [yesOkX, if_false] at hB
          rw [hok]
          simp only [Bool.true_eq_false, if_false]
          cases hB
          rfl
        exact bound_exec (T'.D b0) hη a b c ha _ _ hB' (fun _ _ => ⟨hz, hmz⟩) hr
      · exact bound_exec (T'.D b0) hη a b c ha _ B hB (fun _ _ => hel') hr
  · have hd : decide (b ≠ 0 ∧ a.natDegree = b.natDegree) = false := decide_eq_false hask
    rw [hd] at hB
    simp only [Bool.false_eq_true, if_false] at hB
    exact bound_exec (T'.D b0) hη a b c ha _ B hB (fun hb hdeg => absurd ⟨hb, hdeg⟩ hask) hr

end AnsPend

section Finish
variable {K : Type} [Field K] [DecidableEq K] {Q : Type}

theorem finishWith_sol {p : List Q} {o : SolOutU (Poly K) Q} {q : Poly K}
    (h : finishWith p o = .sol q) : o = .sol q := by
  cases o <;> simp [finishWith] at h ⊢
  · exact h
  · split_ifs at h

theorem finishWith_reject {p : List Q} {o : SolOutU (Poly K) Q}
    (h : finishWith p o = .reject) : o = .reject := by
  cases o <;> simp [finishWith] at h ⊢
  split_ifs at h

theorem finishWith_no {p : List Q} {o : SolOutU (Poly K) Q}
    (h : finishWith p o = .no) : o = .no ∧ p = [] := by
  cases o <;> simp [finishWith] at h ⊢
  · exact h

theorem finishWith_undec {p : List Q} {o : SolOutU (Poly K) Q} {qs : List Q}
    (h : finishWith p o = .undecided qs) :
    (o = .no ∧ p ≠ [] ∧ qs = p) ∨ (∃ qs', o = .undecided qs' ∧ qs = p ++ qs') := by
  cases o <;> simp [finishWith] at h ⊢
  · split_ifs at h with hp
    cases h; exact ⟨hp, rfl⟩
  · exact h.symm

end Finish

section Reduce
variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

local notation "τ" => CompPoly.CPolynomial.toPoly

theorem specialDenomExpX_isSome' {K : Type} [Field K] [DecidableEq K] [Differential K]
    (η₀ : K) (a : Poly K) (b c : Frac K) (ans : ExpLogDerivAns K)
    (h : decide (b ≠ 0 ∧ ordTX b = 0) = true → yesOkX η₀ (alphaSDX a b) ans = true) :
    (specialDenomExpX η₀ a b c ans).isSome := by
  unfold specialDenomExpX
  simp only
  by_cases hk : decide (b ≠ 0 ∧ ordTX b = 0) = true
  · rw [if_neg (by simp [h hk])]; rfl
  · rw [if_neg (by simp at hk ⊢; intro h1 h2; exact absurd (hk h1) (by simp [h2]))]; rfl

theorem boundExpX_isSome' {K : Type} [Field K] [DecidableEq K] [Differential K]
    (η₀ : K) (a b c : Poly K) (ans : ExpLogDerivAns K)
    (h : b ≠ 0 ∧ a.natDegree = b.natDegree → yesOkX η₀ (-b.leadingCoeff / a.leadingCoeff) ans = true) :
    (boundExpX η₀ a b c ans).isSome := by
  unfold boundExpX
  by_cases h1 : b ≠ 0 ∧ a.natDegree = b.natDegree
  · rw [if_pos h1, if_neg (by simp [h h1])]
    cases ans <;> rfl
  · rw [if_neg h1]; rfl

/-- The weak-normality check `rdeExp` performs first (copied from its body). -/
def wnCheck (f : Lvl (n + 1)) : Bool :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  let tp : Poly (Lvl n) := CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X
  let w := weakNormWit η₀ (ofL f)
  let q₀ := w.1
  let fb : Frac (Lvl n) := ofL f - ofP (Poly.polyDM tp q₀) / ofP q₀
  w.2.check tp fb

/-- **The `sol` conjunct**: a returned solution passed the substitution check. -/
theorem rdeExp_sol (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (rde : Lvl n → Lvl n → RdeOutX T') (deriv : Lvl n → Ans3 (Lvl n) (PLDQ T'))
    (f g y : Lvl (n + 1)) (h : rdeExp T' b0 elem rde deriv f g = .sol y) :
    (T'.snoc (.exp b0)).D y + f * y = g := by
  unfold rdeExp at h
  simp only at h
  repeat' (first | (cases h; done) | split at h)
  all_goals (cases h; assumption)

theorem rdeExp_core (hT' : T'.IsLogBelowExp) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (helem : OracleCorrectAt T' elem)
    (rde : Lvl n → Lvl n → RdeOutX T') (deriv : Lvl n → Ans3 (Lvl n) (PLDQ T'))
    (h1 : RdeSpec T' rde) (h2 : DerivSpec T' deriv) (f g : Lvl (n + 1))
    (hwn : wnCheck T' b0 f = true) :
    rdeExp T' b0 elem rde deriv f g ≠ .err ∧
    (rdeExp T' b0 elem rde deriv f g = .no →
      ¬ ∃ y : Lvl (n + 1), (T'.snoc (.exp b0)).D y + f * y = g) ∧
    (∀ qs, rdeExp T' b0 elem rde deriv f g = .undecided qs → qs ≠ [] ∧
      ((∀ q ∈ qs, ¬ q.Good) → ¬ ∃ y : Lvl (n + 1), (T'.snoc (.exp b0)).D y + f * y = g)) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  have hok := oracle_yesOk T' b0 hT' hreg elem helem
  have hq0 : (weakNormWit (T'.D b0) (ofL f)).1 ≠ 0 :=
    weakNormWitG_fst_ne_zero _ _ (fun d hd h0 => by
      have := (splitWitExp_check (T'.D b0) hη d hd).2.1
      rw [h0, CompPoly.CPolynomial.toPoly_zero] at this
      exact this (dvd_zero _)) _
  have hWM := wn_model T' b0 _ hq0 f g
  unfold wnCheck at hwn
  simp only at hwn
  have hwnM := weakNormCheck_sound _ _ _
    (WeakNormEvX.check_map (RingHom.id (Lvl n)) (fun _ => rfl) _ _ _ hwn)
  rw [pm_idK, rm_idK, toPoly_tpX] at hwnM
  have hND := nd_model (T'.D b0) hη _ (ofP (weakNormWit (T'.D b0) (ofL f)).1 * ofL g) hwnM
  unfold rdeExp
  simp only at hND ⊢
  rw [hwn]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  rw [(ndWitExp_facts (T'.D b0) hη _ _).1]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  generalize ndWitExp (T'.D b0) _ _ = nd at *
  obtain ⟨hNo, hNy⟩ := hND
  by_cases hmod : CompPoly.CPolynomial.modU (nd.sd.dn * nd.h ^ 2) nd.se.dn ≠ 0
  · rw [if_pos hmod]
    exact ⟨by simp, fun _ hs => hNo hmod (hWM.1 hs), fun qs h => by cases h⟩
  rw [if_neg hmod]
  obtain ⟨hSb, hSc, ha0, hat, hSol, hFwd⟩ := hNy (not_not.mp hmod)
  split
  · rename_i hsd
    refine absurd hsd (Option.ne_none_iff_isSome.mpr (specialDenomExpX_isSome' _ _ _ _ _ ?_))
    intro hk
    rw [if_pos hk]
    exact hok _
  rename_i a' b' c' nsd hsd
  obtain ⟨ha'0, hbS, hcS, hSD⟩ := sd_exec (T'.D b0) hη _ ha0 hat _ _ hSb hSc _ a' b' c' nsd hsd
  obtain ⟨bP, hbP⟩ := Option.isSome_iff_exists.mp hbS
  obtain ⟨cP, hcP⟩ := Option.isSome_iff_exists.mp hcS
  obtain ⟨hBack, hRec⟩ := hSD bP cP hbP hcP
  rw [hbP, hcP]
  simp only
  split
  · rename_i hB
    refine absurd hB (Option.ne_none_iff_isSome.mpr (boundExpX_isSome' _ _ _ _ _ ?_))
    intro hk
    rw [if_pos (decide_eq_true hk)]
    exact hok _
  rename_i B hB
  set tp : Poly (Lvl n) := CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X with htp
  set bF : Frac (Lvl n) := ofP (nd.sd.dn * nd.h) * (ofL f - ofP (Poly.polyDM tp
    (weakNormWit (T'.D b0) (ofL f)).1) / ofP (weakNormWit (T'.D b0) (ofL f)).1) -
    ofP (nd.sd.dn * Poly.polyDM tp nd.h) with hbF
  have hTs := termE_spec T' b0 hT' hreg elem helem rde deriv h1 h2
  have hsolT : ∀ b c m q, termE T' b0 elem rde deriv b c m = .sol q →
      (Differential.implicitDeriv (τ tp)) (τ q) + τ b * τ q = τ c := by
    intro b c m q h; have := hTs b c m; rw [h] at this; rw [htp, toPoly_tpX]; exact this
  have hnoT : ∀ b c m, termE T' b0 elem rde deriv b c m = .no →
      ¬ PolyRdeSolvable (τ tp) 1 (τ b) (τ c) m := by
    intro b c m h; have := hTs b c m; rw [h] at this; rw [htp, toPoly_tpX]; exact this
  have hundT : ∀ b c m qs, termE T' b0 elem rde deriv b c m = .undecided qs → qs ≠ [] ∧
      ((∀ q ∈ qs, ¬ q.Good) → ¬ PolyRdeSolvable (τ tp) 1 (τ b) (τ c) m) := by
    intro b c m qs h; have := hTs b c m; rw [h] at this; rw [htp, toPoly_tpX]; exact this
  have hsp := spdeLoop_sound tp (termE T' b0 elem rde deriv) hsolT hnoT (B.toNat + 2) a' bP cP B ha'0
  have hun := spdeLoop_undec tp (termE T' b0 elem rde deriv) PLDQ.Good hundT (B.toNat + 2) a' bP cP B ha'0
  have hnr := spdeLoop_ne_reject tp (termE T' b0 elem rde deriv)
    (termE_ne_reject T' b0 hT' hreg elem helem rde deriv h1 h2) (B.toNat + 2) a' bP cP B ha'0 le_rfl
  rw [htp, toPoly_tpX] at hsp hun
  have hchain : ∀ pend, pend =
      (if (decide (bF ≠ 0 ∧ ordTX bF = 0) && (if decide (bF ≠ 0 ∧ ordTX bF = 0) = true then
          elem (T'.D b0) (alphaSDX (nd.sd.dn * nd.h) bF) else .no).isUndec) = true then
        [askAt T' b0 (alphaSDX (nd.sd.dn * nd.h) bF) .specialDenom nsd] else []) ++
      (if (decide (bP ≠ 0 ∧ a'.natDegree = bP.natDegree) &&
          (if decide (bP ≠ 0 ∧ a'.natDegree = bP.natDegree) = true then
            elem (T'.D b0) (-bP.leadingCoeff / a'.leadingCoeff) else .no).isUndec) = true then
        [askAt T' b0 (-bP.leadingCoeff / a'.leadingCoeff) .degreeBound B (some (a', bP, cP))]
        else []) →
      (∀ q ∈ pend, ¬ q.Good) → (∃ y : Lvl (n + 1), (T'.snoc (.exp b0)).D y + f * y = g) →
      PolyRdeSolvable (C (T'.D b0) * X) (τ a') (τ bP) (τ cP) B := by
    rintro pend rfl hall hs
    have hA₁ := ansOk_of_pend T' b0 hT' hreg elem helem _ _ _ _ (fun q hq => hall q (List.mem_append_left _ hq))
    refine bound_of_pend T' b0 hT' hreg elem helem a' bP cP ha'0 B hB
      (fun q hq => hall q (List.mem_append_right _ hq)) (hBack (fun hb0 hot => ?_) (hSol (hWM.1 hs)))
    rw [← alphaSDX_eq]
    exact hA₁ (decide_eq_true ⟨fun h0 => hb0 (by rw [h0, Frac.toRF_zero]), by rw [ordTX_eq]; exact hot⟩)
  split
  · rename_i q heq
    have ho := finishWith_sol heq
    have hz := hRec q (hsp.1 q ho)
    have hy := hFwd _ hz
    have hfin := hWM.2 _ hy
    split_ifs with hc
    · refine ⟨?_, ?_, ?_⟩
      · simp
      · intro h; cases h
      · intro qs h; cases h
    · exact absurd hfin hc
  · rename_i heq
    obtain ⟨ho, hp⟩ := finishWith_no heq
    refine ⟨by simp, fun _ hs => hsp.2 ho (hchain _ rfl (fun q hq => ?_) hs), fun qs h => by cases h⟩
    rw [hp] at hq
    cases hq
  · rename_i qs heq
    refine ⟨?_, ?_, fun qs' h => ?_⟩
    · simp
    · intro h; cases h
    cases h
    rcases finishWith_undec heq with ⟨ho, hp, rfl⟩ | ⟨qs'', ho, rfl⟩
    · exact ⟨hp, fun hall hs => hsp.2 ho (hchain _ rfl hall hs)⟩
    · obtain ⟨hne, hun'⟩ := hun qs'' ho
      refine ⟨fun h => hne (List.append_eq_nil_iff.mp h).2, fun hall hs => hun'
        (fun q hq => hall q (List.mem_append_right _ hq))
        (hchain _ rfl (fun q hq => hall q (List.mem_append_left _ hq)) hs)⟩
  · rename_i heq
    exact absurd (finishWith_reject heq) hnr

/-- Not a degree-bound question at the top step. -/
def NotTopDB (q : PLDQ (T'.snoc (.exp b0))) : Prop := q.site ≠ .degreeBound ∨ q.j < n

/-- **The cited RDE recovers** (P11-iff (a)): a top-step degree-bound question's polynomial
problem, if solvable, gives a solution of the RDE `Dy + f·y = g` it was reduced from. -/
def RecP (f g : Lvl (n + 1)) (q : PLDQ (T'.snoc (.exp b0))) : Prop :=
  q.j = n → q.site = .degreeBound → ∃ a b c, q.inst = some (a, b, c) ∧
    ((letI : Differential (Lvl q.j) :=
        ⟨((T'.snoc (.exp b0)).prefix q.j (by have := q.hj; omega)).D⟩
      ∃ r : (Lvl q.j)[X], τ a * (Differential.implicitDeriv
        (C (((T'.snoc (.exp b0)).prefix q.j (by have := q.hj; omega)).D q.b) * X)) r +
          τ b * r = τ c) →
    ∃ y : Lvl (n + 1), (T'.snoc (.exp b0)).D y + f * y = g)

theorem recP_of_notTop (f g : Lvl (n + 1)) (q : PLDQ (T'.snoc (.exp b0))) (h : NotTopDB T' b0 q) :
    RecP T' b0 f g q := by
  intro hj hs
  rcases h with h | h
  · exact absurd hs h
  · omega

theorem recP_askAt (f g : Lvl (n + 1)) (α : Lvl n) (B : ℤ) (a b c : Poly (Lvl n))
    (h : letI : Differential (Lvl n) := ⟨T'.D⟩
      (∃ r : (Lvl n)[X], τ a * (Differential.implicitDeriv (C (T'.D b0) * X)) r + τ b * r = τ c) →
      ∃ y : Lvl (n + 1), (T'.snoc (.exp b0)).D y + f * y = g) :
    RecP T' b0 f g (askAt T' b0 α .degreeBound B (some (a, b, c))) := by
  unfold RecP askAt
  simp only
  rintro - -
  refine ⟨a, b, c, rfl, ?_⟩
  rw [Tower.prefix_snoc_of_le T' (.exp b0) n le_rfl, Tower.prefix_self]
  exact h

theorem rdeAns_notTop (o : RdeOutX T') : AllQ (NotTopDB T' b0) (rdeAns (.exp b0) o) := by
  intro qs h
  cases o <;> simp [rdeAns] at h
  subst h
  intro q hq
  obtain ⟨q₀, -, rfl⟩ := List.mem_map.mp hq
  exact Or.inr (by have := q₀.hj; show q₀.j < n; omega)

theorem derivAns_notTop (o : Ans3 (Lvl n) (PLDQ T')) :
    AllQ (NotTopDB T' b0) (derivAns (.exp b0) o) := by
  intro qs h
  cases o <;> simp [derivAns] at h
  subst h
  intro q hq
  obtain ⟨q₀, -, rfl⟩ := List.mem_map.mp hq
  exact Or.inr (by have := q₀.hj; show q₀.j < n; omega)

/-- The terminal stage cites no top-step degree-bound question (its own questions are at the
cancellation site, the others are lifted from the level below). -/
theorem termE_notTop (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n))
    (rde : Lvl n → Lvl n → RdeOutX T') (deriv : Lvl n → Ans3 (Lvl n) (PLDQ T'))
    (b c : Poly (Lvl n)) (m : ℤ) : AllS (NotTopDB T' b0) (termE T' b0 elem rde deriv b c m) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hr' := fun x y => rdeAns_notTop T' b0 (rde x y)
  have hd' := fun x => derivAns_notTop T' b0 (deriv x)
  unfold termE
  simp only
  split_ifs with hb hd
  · exact cancelExpZeroX_Q (NotTopDB T' b0) _ _ _ _ _ hr' hd'
  · refine cancelExpStageX_Q (NotTopDB T' b0) _ _ _ _ (fun _ => Or.inl (by intro h; cases h)) _ _ _ _ ?_ hr'
    split
    · exact intExpX_Q (NotTopDB T' b0) _ _ _ _ _ _ _ _ hr' hd'
    · intro qs h; cases h
  · intro qs h; split at h <;> cases h

/-- **Every cited question of `rdeExp` satisfies `RecP`** (P11-iff (a)): the degree-bound
question at the top step carries `(a', b, c)`, and a polynomial solution of it is carried back
by the special denominator, the normal denominator and weak normalization (`sd_exec`,
`nd_model`, `wn_model`, as for `sol`); every other cited question is not a top-step degree-bound
question (`termE_notTop`, the lifts). -/
theorem rdeExp_recP (hT' : T'.IsLogBelowExp) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (helem : OracleCorrectAt T' elem)
    (rde : Lvl n → Lvl n → RdeOutX T') (deriv : Lvl n → Ans3 (Lvl n) (PLDQ T'))
    (f g : Lvl (n + 1)) (hwn : wnCheck T' b0 f = true) :
    ∀ qs, rdeExp T' b0 elem rde deriv f g = .undecided qs → ∀ q ∈ qs, RecP T' b0 f g q := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  have hok := oracle_yesOk T' b0 hT' hreg elem helem
  have hq0 : (weakNormWit (T'.D b0) (ofL f)).1 ≠ 0 :=
    weakNormWitG_fst_ne_zero _ _ (fun d hd h0 => by
      have := (splitWitExp_check (T'.D b0) hη d hd).2.1
      rw [h0, CompPoly.CPolynomial.toPoly_zero] at this
      exact this (dvd_zero _)) _
  have hWM := wn_model T' b0 _ hq0 f g
  unfold wnCheck at hwn
  simp only at hwn
  have hwnM := weakNormCheck_sound _ _ _
    (WeakNormEvX.check_map (RingHom.id (Lvl n)) (fun _ => rfl) _ _ _ hwn)
  rw [pm_idK, rm_idK, toPoly_tpX] at hwnM
  have hND := nd_model (T'.D b0) hη _ (ofP (weakNormWit (T'.D b0) (ofL f)).1 * ofL g) hwnM
  unfold rdeExp
  simp only at hND ⊢
  rw [hwn]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  rw [(ndWitExp_facts (T'.D b0) hη _ _).1]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  generalize ndWitExp (T'.D b0) _ _ = nd at *
  obtain ⟨hNo, hNy⟩ := hND
  by_cases hmod : CompPoly.CPolynomial.modU (nd.sd.dn * nd.h ^ 2) nd.se.dn ≠ 0
  · rw [if_pos hmod]
    intro qs h; cases h
  rw [if_neg hmod]
  obtain ⟨hSb, hSc, ha0, hat, hSol, hFwd⟩ := hNy (not_not.mp hmod)
  split
  · rename_i hsd
    refine absurd hsd (Option.ne_none_iff_isSome.mpr (specialDenomExpX_isSome' _ _ _ _ _ ?_))
    intro hk
    rw [if_pos hk]
    exact hok _
  rename_i a' b' c' nsd hsd
  obtain ⟨ha'0, hbS, hcS, hSD⟩ := sd_exec (T'.D b0) hη _ ha0 hat _ _ hSb hSc _ a' b' c' nsd hsd
  obtain ⟨bP, hbP⟩ := Option.isSome_iff_exists.mp hbS
  obtain ⟨cP, hcP⟩ := Option.isSome_iff_exists.mp hcS
  obtain ⟨hBack, hRec⟩ := hSD bP cP hbP hcP
  rw [hbP, hcP]
  simp only
  split
  · rename_i hB
    refine absurd hB (Option.ne_none_iff_isSome.mpr (boundExpX_isSome' _ _ _ _ _ ?_))
    intro hk
    rw [if_pos (decide_eq_true hk)]
    exact hok _
  rename_i B hB
  have hrec : ∀ q : Poly (Lvl n),
      τ a' * (Differential.implicitDeriv (C (T'.D b0) * X)) (τ q) + τ bP * τ q = τ cP →
      ∃ y : Lvl (n + 1), (T'.snoc (.exp b0)).D y + f * y = g :=
    fun q h => ⟨_, hWM.2 _ (hFwd _ (hRec q h))⟩
  have hrecP : ∀ α B, RecP T' b0 f g (askAt T' b0 α .degreeBound B (some (a', bP, cP))) := by
    intro α B
    refine recP_askAt T' b0 f g α B a' bP cP ?_
    rintro ⟨r, hr⟩
    have e : τ (CompPoly.CPolynomial.ringEquiv.symm r) = r := by
      rw [← CompPoly.CPolynomial.ringEquiv_apply]; exact RingEquiv.apply_symm_apply _ _
    refine hrec (CompPoly.CPolynomial.ringEquiv.symm r) ?_
    rw [e]
    exact hr
  have hT := spdeLoop_Q (NotTopDB T' b0)
    (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) (termE T' b0 elem rde deriv)
    (termE_notTop T' b0 elem rde deriv)
  split
  · intro qs h; split_ifs at h <;> cases h
  · intro qs h; cases h
  · rename_i qs heq
    intro qs' h
    cases h
    intro q hq
    have hpend : ∀ (l₁ l₂ : List (PLDQ (T'.snoc (.exp b0)))),
        (∀ q ∈ l₁, RecP T' b0 f g q) → (∀ q ∈ l₂, RecP T' b0 f g q) →
        ∀ q ∈ l₁ ++ l₂, RecP T' b0 f g q := by
      intro l₁ l₂ h₁ h₂ q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact h₁ q hq
      · exact h₂ q hq
    have hsing : ∀ (c : Prop) [Decidable c] (q₀ : PLDQ (T'.snoc (.exp b0))), RecP T' b0 f g q₀ →
        ∀ q ∈ (if c then [q₀] else []), RecP T' b0 f g q := by
      intro c _ q₀ h q hq
      split_ifs at hq
      · rw [List.mem_singleton] at hq; subst hq; exact h
      · cases hq
    rcases finishWith_undec heq with ⟨-, -, rfl⟩ | ⟨qs'', ho, rfl⟩
    · refine hpend _ _ ?_ ?_ q hq
      · refine hsing _ _ ?_; exact recP_of_notTop T' b0 f g _ (Or.inl (by intro h; cases h))
      · exact hsing _ _ (hrecP _ _)
    · rcases List.mem_append.mp hq with hq | hq
      · refine hpend _ _ ?_ ?_ q hq
        · refine hsing _ _ ?_; exact recP_of_notTop T' b0 f g _ (Or.inl (by intro h; cases h))
        · exact hsing _ _ (hrecP _ _)
      · exact recP_of_notTop T' b0 f g q (hT _ _ _ _ _ _ ho q hq)
  · intro qs h; cases h

end Reduce

/-- **`rdeExp_spec` from weak-normalization totality** (`hWN`: the weak-normality witness that
`rdeExp` produces for `f` passes the check `rdeExp` performs; Thm 6.1.1 totality, proved
separately). The binders before `hWN` are `rdeExp_spec`'s (W2.lean), verbatim. -/
theorem rdeExp_spec_of_wn {n : ℕ} (T' : Tower n) (b0 : Lvl n) (hT' : T'.IsLogBelowExp)
    (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (helem : OracleCorrectAt T' elem) (rde : Lvl n → Lvl n → RdeOutX T')
    (deriv : Lvl n → Ans3 (Lvl n) (PLDQ T')) (h1 : RdeSpec T' rde) (h2 : DerivSpec T' deriv)
    (hWN : ∀ f : Lvl (n + 1),
      letI : Differential (Lvl n) := ⟨T'.D⟩
      (weakNormWit (T'.D b0) (ofL f)).2.check
        (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
        (ofL f - ofP (Poly.polyDM (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
            (weakNormWit (T'.D b0) (ofL f)).1) / ofP (weakNormWit (T'.D b0) (ofL f)).1) = true) :
    RdeSpec (T'.snoc (.exp b0)) (rdeExp T' b0 elem rde deriv) := by
  intro f g
  obtain ⟨hne, hno, hund⟩ := rdeExp_core T' b0 hT' hreg elem helem rde deriv h1 h2 f g (hWN f)
  exact ⟨hne, fun y hy => rdeExp_sol T' b0 elem rde deriv f g y hy, hno, hund⟩

end Risch.Exp


