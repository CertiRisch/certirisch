import Risch.AlgC.M1.ResDivSurj

/-!
# ADR 0054 stage M1e: the read residue's value at every root (for `degW = 0`)

At a witness `w` of `fibreOf F C π` (`π` a factor of `D`) and any root `θ` of `μ_w`:
`q_w = e_w·gAt(α, β)·t(α)` at `(α, β) = (α_w(θ), β_w(θ))`, on `S₁` (`resAt_eval`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Polynomial

local notation "tp" => CPolynomial.toPoly

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "mC" => Polynomial.map (algebraMap ℚ Ck)

/-- `resAt_eval` from its inputs (generalized in place, ADR 0060 S3). -/
theorem resAt_eval_of (F : FactorDeliverable) {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)]
    {T s t : PQ} (hT : superF inp.C = some T) (hsq : Squarefree (tp T)) (hd1 : 1 ≤ T.natDegree)
    (hbT : s * T + t * CPolynomial.derivative T = 1) (hd : inp.den ≠ 0) (hlen : inp.num.length ≤ inp.C.n)
    (R : AlgReal inp Ck L) (hirr : Irreducible R.fK) (hres : ∀ p : DPlace Ck L, p.res R.gVal ∈ Set.range (algebraMap ℚ Ck))
    (pe : PQ × ℕ) (hpe : pe ∈ factorQ (hermOf inp.C (gOf inp)).r.d)
    (i : Fin (fibreOf F inp.C pe.1).places.length) (θ : Ck)
    (hθ : θ ∈ rootsμ Ck (fibreOf F inp.C pe.1) i) :
    algebraMap ℚ Ck (resAt inp.C.n (hermOf inp.C (gOf inp)) ((fibreOf F inp.C pe.1).places.get i)) =
      (((fibreOf F inp.C pe.1).places.get i).e : Ck) *
        gAt (algebraMap ℚ Ck) inp.C.n (fun k => tp (lget (hermOf inp.C (gOf inp)).r.c k))
          (evθ θ ((fibreOf F inp.C pe.1).places.get i).α)
          (evθ θ (lget ((fibreOf F inp.C pe.1).places.get i).ys 0)) *
        (mC (tp (hermOf inp.C (gOf inp)).t)).eval (evθ θ ((fibreOf F inp.C pe.1).places.get i).α) := by
  classical
  have hn2 : 2 ≤ inp.C.n := two_le_n_of_superF hT
  have hdeg := R.deg_of hirr
  set HW := hermOf inp.C (gOf inp) with hHW
  have hh := checkHerm_hermOf_of hT hsq hd1 (gOf inp) hd
  obtain ⟨hR0, hbez⟩ := herm_facts hh
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hDsep : (mC (tp HW.r.d)).Separable :=
    Polynomial.Separable.map (show (tp HW.r.d).Separable from hcop)
  obtain ⟨-, -, hfac⟩ := factorQ_spec _ hR0
  obtain ⟨hπm, hπirr, -⟩ := hfac pe hpe
  have hfw := checkFibre_fibreOf_of F hT hbT pe.1 hπm hπirr
  have pc := placeCheck_get hfw i
  have : Fact (Irreducible (tp ((fibreOf F inp.C pe.1).places.get i).μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have hθr := mem_rootsμ hfw hθ
  have hys : 0 < ((fibreOf F inp.C pe.1).places.get i).ys.length := by
    have := (fibreOfN_prec_of F inp.C hn2 pe.1 2 le_rfl ((fibreOf F inp.C pe.1).places.get i)
      (by rw [← fibreOf_eq]; exact List.get_mem _ _)).1
    omega
  obtain ⟨hπα, hβn⟩ := witness_point_of hT _ hfw i hys θ hθr
  rw [fibreOf_π] at hπα
  set α := evθ θ ((fibreOf F inp.C pe.1).places.get i).α with hα
  set β := evθ θ (lget ((fibreOf F inp.C pe.1).places.get i).ys 0) with hβ
  have hπα' : (mC (tp pe.1)).eval α = 0 := by rw [eval_map]; exact hπα
  have hDα : (mC (tp HW.r.d)).eval α = 0 := by
    obtain ⟨c, hc⟩ := pi_dvd_factorQ hR0 hpe
    rw [hc, Polynomial.map_mul, eval_mul, hπα', zero_mul]
  have htα : (mC (tp HW.t)).eval α * (derivative (mC (tp HW.r.d))).eval α = 1 := by
    have := congrArg (fun q => (mC q).eval α) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, eval_add, eval_mul,
      eval_one] at this
    rw [← hHW, hDα, mul_zero, zero_add, ← Polynomial.derivative_map] at this
    exact this
  set V := pC (((fibreOf F inp.C pe.1).places.get i).e : ℚ) *
    gAtK ((fibreOf F inp.C pe.1).places.get i).μ ((fibreOf F inp.C pe.1).places.get i).α
      (((fibreOf F inp.C pe.1).places.get i).ys.headD 0) inp.C.n HW.r.c *
    evK ((fibreOf F inp.C pe.1).places.get i).μ ((fibreOf F inp.C pe.1).places.get i).α HW.t with hV
  have hVθ : evθ θ V = (((fibreOf F inp.C pe.1).places.get i).e : Ck) *
      gAt (algebraMap ℚ Ck) inp.C.n (fun k => tp (lget HW.r.c k)) α β * (mC (tp HW.t)).eval α := by
    rw [hV, evθ_mul, evθ_mul, evθ_pC, eval_gAtK hμm hθr, eval_evK hμm hθr, headD_eq_lget, map_natCast]
  obtain ⟨-, hU⟩ := roots_of_res_rat_of hT hsq hd1 hd hlen hT R hirr hdeg hres
  have hrat : gAt (algebraMap ℚ Ck) inp.C.n (fun k => tp (lget HW.r.c k)) α β /
      (mC (tp HW.r.d)).derivative.eval α ∈ Set.range (algebraMap ℚ Ck) := by
    refine hU α ((mem_roots (hDsep.ne_zero)).2 hDα) β ?_
    rw [mem_roots (X_pow_sub_C_ne_zero (by omega) _), IsRoot.def, eval_sub, eval_pow, eval_X, eval_C,
      tCk, eval_map, ← hβn, sub_self]
  have hVrat : evθ θ V ∈ Set.range (algebraMap ℚ Ck) := by
    obtain ⟨q, hq⟩ := hrat
    refine ⟨(((fibreOf F inp.C pe.1).places.get i).e : ℚ) * q, ?_⟩
    rw [hVθ, map_mul, hq, map_natCast, div_eq_mul_inv, mul_assoc,
      eq_inv_of_mul_eq_one_left htα]
  have hisRat : isRat ((fibreOf F inp.C pe.1).places.get i).μ V = true := by
    by_contra hno
    exact eval_not_rat (Fact.out : Irreducible (tp ((fibreOf F inp.C pe.1).places.get i).μ)) hμm
      (by simpa using hno) θ hθr hVrat
  have hread := rat_val hμm hisRat θ hθr
  change evθ θ V = _ at hread
  rw [show resAt inp.C.n HW ((fibreOf F inp.C pe.1).places.get i) =
    (nred ((fibreOf F inp.C pe.1).places.get i).μ V).coeff 0 from rfl, ← hread, hVθ]

theorem resAt_eval (F : FactorDeliverable) {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)]
    (hS : superM1 inp.C = true) (hd : inp.den ≠ 0) (hlen : inp.num.length ≤ inp.C.n)
    (R : AlgReal inp Ck L) (hres : ∀ p : DPlace Ck L, p.res R.gVal ∈ Set.range (algebraMap ℚ Ck))
    (pe : PQ × ℕ) (hpe : pe ∈ factorQ (hermOf inp.C (gOf inp)).r.d)
    (i : Fin (fibreOf F inp.C pe.1).places.length) (θ : Ck)
    (hθ : θ ∈ rootsμ Ck (fibreOf F inp.C pe.1) i) :
    algebraMap ℚ Ck (resAt inp.C.n (hermOf inp.C (gOf inp)) ((fibreOf F inp.C pe.1).places.get i)) =
      (((fibreOf F inp.C pe.1).places.get i).e : Ck) *
        gAt (algebraMap ℚ Ck) inp.C.n (fun k => tp (lget (hermOf inp.C (gOf inp)).r.c k))
          (evθ θ ((fibreOf F inp.C pe.1).places.get i).α)
          (evθ θ (lget ((fibreOf F inp.C pe.1).places.get i).ys 0)) *
        (mC (tp (hermOf inp.C (gOf inp)).t)).eval (evθ θ ((fibreOf F inp.C pe.1).places.get i).α) := by
  obtain ⟨T, s, t, hT, hsq, hd1, hbez⟩ := superM1_in hS
  exact resAt_eval_of F hT hsq hd1 hbez hd hlen R (R.fK_irreducible hS) hres pe hpe i θ hθ

end Risch.AlgC.M1
