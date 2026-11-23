import Risch.AlgC.M1.PrinLin
import Risch.G5.RedDeg

/-!
# ADR 0054 stage M1e: exact readings at infinity on any checked support (for M1-S11)

`inf_e_eq_n_of`: a place witnessed at infinity on a support passing `checkSuppP` has `e = n` (G5's
`inf_e_eq_n`, through `val_bridge_inf_of`, i.e. (c0)–(c1)'s basis facts instead of `checkMax`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

/-- **A place witnessed at infinity has `e = n`** (on a support passing `checkSuppP`). -/
theorem inf_e_eq_n_of (C : Curve) [Fact (Irreducible C.toPolyK)] (hS : superM1 C = true) (s : WSupp)
    (hs : checkSuppP C s = true) (i : ℕ) (hi : i < s.inf.places.length) : (s.inf.places[i]).e = C.n := by
  obtain ⟨f, st, tt, hf, hgw, -, -⟩ := superM1_data hS
  obtain ⟨T0, hT0, -, -, hgcd, -, -⟩ := infData_facts hS
  have hTf : T0 = f := Option.some.inj (hT0.symm.trans hf)
  subst hTf
  have hF := checkSuppP_facts hs
  set wi := s.inf.places.get ⟨i, hi⟩ with hwi
  have pc : PlaceCheck C.atInf (biInf C) s.inf.π wi := placeCheck_of ((checkFibre_spec hF.fibInf).1 _ (List.get_mem _ _))
  haveI : Fact (Irreducible (CPolynomial.toPoly wi.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  obtain ⟨w, ε, hε, -, -, hbr⟩ := val_bridge_inf_of C (biInf C) (mcInf C) hF.inf s.inf hF.piInf hF.fibInf ⟨i, hi⟩
  have hX : CPolynomial.toPoly s.inf.π = X := by rw [hF.piInf, pX, CPolynomial.X_toPoly]
  have hdvd := X_pow_dvd_rho_pi pc
  rw [hX] at hdvd
  have hord : (rhoW wi X).order = (wi.e : ℕ∞) := by
    rw [PowerSeries.order_eq_nat]
    refine ⟨fun h0 => ?_, fun j hj => PowerSeries.X_pow_dvd_iff.1 ((hdvd wi.e).2 le_rfl) j hj⟩
    have : PowerSeries.X ^ (wi.e + 1) ∣ rhoW wi X := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro j hj
      rcases Nat.lt_or_ge j wi.e with h | h
      · exact PowerSeries.X_pow_dvd_iff.1 ((hdvd wi.e).2 le_rfl) j h
      · rw [show j = wi.e by omega]; exact h0
    have := (hdvd (wi.e + 1)).1 this; omega
  have hεt : (ε (algebraMap ℚ[X] (FF C.atInf) X)).orderTop = ((wi.e : ℕ) : ℤ) := by
    rw [eps_algebraMap hε, orderTop_ofPS hord]
  have hne : ε (algebraMap ℚ[X] (FF C.atInf) X) ≠ 0 := by
    intro h0; rw [h0, HahnSeries.orderTop_zero] at hεt; exact WithTop.top_ne_coe hεt
  have hxt : xF C.atInf = algebraMap ℚ[X] (FF C.atInf) X := by
    rw [xF_atInf_eq, ← IsScalarTower.algebraMap_apply]
  have hinv : (ε (phiInf C (xF C))).orderTop = ((-((wi.e : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    rw [phiInf_xF, map_inv₀, hxt]
    exact orderTop_inv_laurent _ hne _ hεt
  have hval : ∀ k : ℤ, Place.val C (.inr w) (xF C) ≤ WithZero.exp k ↔ (wi.e : ℤ) ≤ k := by
    intro k
    rw [hbr, hinv, WithTop.coe_le_coe]; omega
  have hV0 : Place.val C (.inr w) (xF C) ≠ 0 := by
    rw [← vInf_apply]; exact vInf_xF_ne_zero C w
  set L := WithZero.log (Place.val C (.inr w) (xF C))
  have hVL : Place.val C (.inr w) (xF C) = WithZero.exp L := (WithZero.exp_log hV0).symm
  have h1 := (hval L).1 (le_of_eq hVL)
  have h2 : ¬ (wi.e : ℤ) ≤ L - 1 := fun h => by
    have := (hval (L - 1)).2 h
    rw [hVL, WithZero.exp_le_exp] at this; omega
  have hLe : L = wi.e := by omega
  have hLn : L = C.n := by
    rw [show L = WithZero.log (vInf C w (xF C)) from rfl, log_vInf_xF C _ hT0 hgcd ⟨st, tt⟩ hgw w]
  have : (wi.e : ℤ) = C.n := by rw [← hLe, hLn]
  exact_mod_cast this

end Risch.AlgC.M1
