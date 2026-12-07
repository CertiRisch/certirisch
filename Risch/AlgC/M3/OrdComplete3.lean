import Risch.AlgC.M3.OrdInfC3
import Risch.AlgC.M3.OrdBound3
import Risch.AlgC.M3.OrdSound3
import Risch.AlgC.M2.RB.OrdKComplete

/-!
# ADR 0060 stage S5b1: `ordRedK_complete3` (M3-K1-ordRedK_complete v2)

Milestone 2's `ordRedK_complete` on K1: the order bound `ordFuel3_bound` (the pigeonhole on `PtK3`, §11u (A)) with
`redDivσ3`'s Frobenius stability and algebraicity (`redDiv_frob_ofK3`, `redDiv_alg_ofK3`), and the rows' necessity
`solvable_of_linEqK3`: finite rows as milestone 2's (`OrdGeoC3`), the weight bound from the orders at the points at
infinity (`weight_le_inf3`), and the rows at infinity from the orders at the reduced points `θ̄_w(t)`
(`rows_of_ordInf`, `inf_red_at`, `musep_inf3`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
open Risch.AlgC.M1 (oRedP oEv oEv_apply rowsAll rowsUnram denExp ceilPos)

lemma mem_ordUnknowns3_of (n d : ℕ) (s : WSupp) (m : Mults) (N k l : ℕ) (hk : k < n)
    (h : (n : ℤ) * l + k * d ≤ topW3 n (Nat.gcd n d) s m N) : (k, l) ∈ ordUnknowns3 n d s m N := by
  unfold ordUnknowns3
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨k, hk, ?_⟩
  have hn : (0 : ℤ) < n := by exact_mod_cast (show 0 < n by omega)
  have h0 : 0 ≤ topW3 n (Nat.gcd n d) s m N - k * d := by nlinarith [(Nat.cast_nonneg l : (0 : ℤ) ≤ l)]
  rw [if_neg (by push Not; exact h0)]
  refine List.mem_map.2 ⟨l, List.mem_range.2 ?_, rfl⟩
  have hl : (l : ℤ) ≤ (topW3 n (Nat.gcd n d) s m N - k * d) / n := by
    rw [Int.le_ediv_iff_mul_le hn]; linarith
  have hq := Int.toNat_of_nonneg (Int.ediv_nonneg h0 hn.le)
  omega

lemma rowsInf3_mem_inv {p : ℕ} [Fact p.Prime] (n : ℕ) (F : Risch.AlgC.M1.PF p) (s : WSupp) (m : Mults)
    (N dq : ℕ) (U : List (ℕ × ℕ)) (ρ' : List (ZMod p)) (h : ρ' ∈ rowsInf3 p n F s m N dq U) :
    ∃ w mw, (w, mw) ∈ s.inf.places.zip m.inf ∧ ∃ r < (infArith n F.natDegree).2.1, ∃ ρ ∈ rowsUnram p
      (infArith n F.natDegree).1 (revPF p F)
      ({ (default : PlaceW) with μ := w.μ, α := 0, e := 1, ys := [liftPF p (thetaW (infArith n F.natDegree).2.1
        (infArith n F.natDegree).2.2.2 (oRedP p w.μ) (oRedP p w.cinv) (w.ys.map (oRedP p)))] } : PlaceW)
      (costK (infArith n F.natDegree).2.1 (infArith n F.natDegree).2.2.1
        (((infArith n F.natDegree).2.1 * dq : ℕ) - N * minInf m.inf).toNat
        ((N : ℤ) * (mw - minInf m.inf)).toNat r)
      (auxU (infArith n F.natDegree).2.1 (infArith n F.natDegree).2.2.1
        (((infArith n F.natDegree).2.1 * dq : ℕ) - N * minInf m.inf).toNat r U),
      ρ' = (ρ.zip U).map fun xk => if xk.2.1 % (infArith n F.natDegree).2.1 = r then xk.1 else 0 := by
  rcases hI : infArith n F.natDegree with ⟨g, e, β, r'⟩
  unfold rowsInf3 at h
  rw [hI] at h
  simp only at h ⊢
  obtain ⟨⟨w, mw⟩, hw, h1⟩ := List.mem_flatMap.1 h
  obtain ⟨r, hr, h2⟩ := List.mem_flatMap.1 h1
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 h2
  exact ⟨w, mw, hw, r, List.mem_range.1 hr, ρ, hρ, rfl⟩

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

section

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgOC3 : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

include hR

/-- **Completeness for one `N`** on K1 (milestone 2's `solvable_of_linEqK` with the rows at infinity). -/
theorem solvable_of_linEqK3 (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (hdeg1 : 1 ≤ f.natDegree) (gw : GoodWK K)
    (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hint : HintK R s) (hinf : HintInfK R C s) (hsep : SepRedK R σ₀ s f)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (N : ℕ)
    (hlin : LinEqK3 C.n (redPolyσ σ₀ (CPolynomial.toPoly f)) (N • redDivσ3 σ₀ C f D) 0) :
    solvableN3 R.p ⟨C.n, []⟩ (liftP R f) (liftS3 R s) m N = true := by
  classical
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨hmod, hfi, -, -, hlc, -⟩ := goodRed5_unpackK R hp5
  have hn2 := two_le_n_of_superFK hf
  have hn : 0 < C.n := by omega
  have hnK : ((C.n : ℕ) : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hπm : ∀ k : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k : ℕ)]).π).Monic :=
    fun k => (pi_monic_irrK C (by omega) s hsF _ (List.getElem_mem k.2)).1
  have hlc' : pUnitK R ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hdF : (liftP R f).natDegree = f.natDegree := natDegree_liftP_f R hR f hlc
  set Fb := redPolyσ σ₀ (CPolynomial.toPoly f) with hFb
  have hFdeg : Fb.natDegree = f.natDegree := by
    rw [hFb, natDegree_redPoly_eqσ R hR _ hlc', CPolynomial.natDegree_toPoly]
  have hF0 : Fb ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hFdeg; omega
  have hFsep : Fb.Separable := redF_separableK R hR f gw C.n hp5
  have hFsq : Squarefree Fb := hFsep.squarefree
  have hFK : (CPolynomial.toPoly (oRedP R.p (liftP R f))).map (algebraMap (ZMod R.p) 𝓀[𝕂]) = Fb :=
    redP_specK R hR f hfi
  -- a simple root of `F̄`
  obtain ⟨a₀, ha₀⟩ := IsAlgClosed.exists_root Fb (by rw [degree_eq_natDegree hF0]; exact_mod_cast (by omega))
  have hda : X - Polynomial.C a₀ ∣ Fb := dvd_iff_isRoot.2 ha₀
  have hda2 : ¬ (X - Polynomial.C a₀) ^ 2 ∣ Fb := by
    intro h2; rw [sq] at h2; exact not_isUnit_X_sub_C a₀ (hFsq _ h2)
  set q := qBarK R (σ₀ := σ₀) s m N with hqdef
  have hq0 : q ≠ 0 := (qBarK_monic R hR s f hsep hπm m N).ne_zero
  set E := N • redDivσ3 σ₀ C f D with hE
  obtain ⟨b', q', hpr⟩ := hlin
  rw [sub_zero] at hpr
  have hb'0 := prinK3_b_ne_zero C.n hn Fb E b' q' hpr
  obtain ⟨hq'0, -, hord⟩ := hpr
  have hfinc : ∀ r : 𝓀[𝕂][X], r ≠ 0 → ∀ P, onCurveK3 C.n Fb P → ordK3 C.n Fb (cstK C.n r) P ≠ ⊤ :=
    fun r hr P hP => ordK3_ne_top C.n hn2 hnK Fb hF0 _ (by rw [cstK_eq_polyB, nrmK_polyB]; exact pow_ne_zero _ hr) P hP
  have hbq_ord : ∀ P, onCurveK3 C.n Fb P → ordK3 C.n Fb (smulK q b') P =
      ordK3 C.n Fb (cstK C.n q) P + ordK3 C.n Fb (cstK C.n q') P + ((E P : ℤ) : WithTop ℤ) := by
    intro P hP
    rw [ordK3_mul C.n hnK Fb hF0 _ _ _ (isProdRep_cstK_smul C.n hn Fb q b') P hP, hord P hP, add_assoc]
  have hEaff : ∀ x y, E (.inl (x, y)) = (N • redDivσ σ₀ C f D) (some (x, y)) := fun x y => by
    simp only [hE, Finsupp.smul_apply, redDivσ3_inl]
  have hdvd : ∀ k, q' ∣ smulK q b' k := by
    refine dvd_of_ordK_ge C.n hnK hn2 Fb hF0 hFsq (smulK q b') q' hq'0 fun ξ η hon => ?_
    have h1 := hbq_ord (.inl (ξ, η)) hon
    change ordK C.n Fb (smulK q b') (some (ξ, η)) = ordK C.n Fb (cstK C.n q) (some (ξ, η)) +
      ordK C.n Fb (cstK C.n q') (some (ξ, η)) + _ at h1
    rw [h1, hEaff]
    have hdom := dom_affK3 R hR C f hf gw hp5 B mc Bi mci s hsF hsep m hm D hD N ξ η hon
    calc ordK C.n Fb (cstK C.n q') (some (ξ, η))
        = 0 + ordK C.n Fb (cstK C.n q') (some (ξ, η)) := (zero_add _).symm
      _ ≤ (ordK C.n Fb (cstK C.n q) (some (ξ, η)) + (((N • redDivσ σ₀ C f D) (some (ξ, η)) : ℤ) : WithTop ℤ)) +
          ordK C.n Fb (cstK C.n q') (some (ξ, η)) := add_le_add hdom le_rfl
      _ = _ := add_right_comm _ _ _
  choose b hb using hdvd
  have hbq' : smulK q b' = smulK q' b := funext fun k => hb k
  have hb_ord : ∀ P, onCurveK3 C.n Fb P →
      ordK3 C.n Fb b P = ordK3 C.n Fb (cstK C.n q) P + ((E P : ℤ) : WithTop ℤ) := by
    intro P hP
    have h1 := ordK3_mul C.n hnK Fb hF0 _ _ _ (isProdRep_cstK_smul C.n hn Fb q' b) P hP
    rw [← hbq', hbq_ord P hP] at h1
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (hfinc q hq0 P hP)
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 (hfinc q' hq'0 P hP)
    rw [← ha, ← hz] at h1
    rw [← ha, Risch.AlgC.M1.wt_cancel a z (E P) _ h1, WithTop.coe_add]
  have hb0 : b ≠ 0 := by
    intro h0
    apply hb'0
    funext k
    have := hb k
    rw [h0, Pi.zero_apply, mul_zero] at this
    simp only [smulK] at this
    exact (mul_eq_zero.1 this).resolve_left hq0
  -- the top weight
  set g := Nat.gcd C.n f.natDegree with hgdef
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ hn
  set e := C.n / g with hedef
  set β := f.natDegree / g with hβdef
  have heg : e * g = C.n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hβg : β * g = f.natDegree := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  set dq := ((List.range (liftS3 R s).fins.length).map fun i =>
    ((denExp (liftS3 R s) m N).getD i 0 * (((liftS3 R s).fins.getD i default).π.natDegree) : ℕ)).sum with hdq
  have hqdeg : q.natDegree = dq := natDegree_qBarK R hR s f hsep hπm m N
  set mn := minInf m.inf with hmn
  have htw : topW3 C.n (Nat.gcd C.n (liftP R f).natDegree) (liftS3 R s) m N = (g : ℤ) * ((e * dq : ℤ) - N * mn) := by
    simp only [topW3]
    rw [← hdq, hdF, ← hgdef, ← hmn]
    have : (C.n : ℤ) = e * g := by exact_mod_cast heg.symm
    rw [this]; ring
  have hlenm : m.inf.length = s.inf.places.length := (Risch.GC.K.checkMults_spec hm).2.2
  have hū : ∀ u, onCurveK3 C.n Fb (.inr u) → u ^ g = Fb.leadingCoeff := by
    intro u h
    simp only [onCurveK3] at h
    change (X ^ Nat.gcd C.n Fb.natDegree - Polynomial.C Fb.leadingCoeff).IsRoot u at h
    rw [hFdeg, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h
    exact h
  have hinfE : ∀ u, onCurveK3 C.n Fb (.inr u) → mn ≤ redDivσ3 σ₀ C f D (.inr u) := by
    intro u hu
    obtain ⟨i, hi, τ, -, -, hDiv, -⟩ := inf_red_match R hR C f hf gw hp5 B mc Bi mci s hsF m hm hsep D hD hinf u (hū u hu)
    rw [hDiv]
    have hlenm' : i < m.inf.length := by rw [hlenm]; exact hi
    exact minInf_le _ _ (by rw [List.getD_eq_getElem _ _ hlenm']; exact List.getElem_mem _)
  set x : ℤ := (e * dq : ℤ) - N * mn with hx
  have hordinf' : ∀ u, (infDatumK1 C.n Fb).R.IsRoot u → ((-x : ℤ) : WithTop ℤ) ≤ ordK3 C.n Fb b (.inr u) := by
    intro u hu
    rw [hb_ord (.inr u) hu, ordK3_cstK_inr hn Fb q hq0 u, hqdeg, hFdeg, ← hgdef, hE, Finsupp.smul_apply,
      nsmul_eq_mul, ← WithTop.coe_add, WithTop.coe_le_coe]
    have h1 := hinfE u hu
    have h2 : (N : ℤ) * mn ≤ N * redDivσ3 σ₀ C f D (.inr u) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hc : (((C.n / g) * dq : ℕ) : ℤ) = (e : ℤ) * dq := by rw [Nat.cast_mul]
    rw [hc, hx]
    linarith
  have hN0 : nrmK C.n Fb b ≠ 0 := nrmK_ne_zero C.n hn Fb a₀ hda hda2 b hb0
  have htop : 0 ≤ x := by
    by_contra hneg
    push Not at hneg
    have hs := sum_ordInfDatum C.n hn2 hnK Fb hF0 b hN0
    set RT := (infDatumK1 C.n Fb).R.roots.toFinset with hRT
    have hRT0 : 0 < RT.card := by
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq Fb.leadingCoeff (Nat.gcd_pos_of_pos_left Fb.natDegree hn)
      refine Finset.card_pos.2 ⟨u, Multiset.mem_toFinset.2 ((mem_roots (infR_ne_zero C.n hn Fb)).2 ?_)⟩
      show (X ^ _ - Polynomial.C _ : 𝓀[𝕂][X]).IsRoot u
      rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, hu, sub_self]
    have hge : ∀ u ∈ RT, ((1 : ℤ) : WithTop ℤ) ≤ ordInfDatum (infDatumK1 C.n Fb) b u := by
      intro u hu
      have := hordinf' u ((mem_roots (infR_ne_zero C.n hn Fb)).1 (Multiset.mem_toFinset.1 hu))
      exact le_trans (WithTop.coe_le_coe.2 (by omega)) this
    have h1 := Finset.card_nsmul_le_sum RT _ _ hge
    rw [hs] at h1
    rw [← WithTop.coe_nsmul] at h1
    have h3 := WithTop.coe_le_coe.1 h1
    rw [nsmul_eq_mul, mul_one] at h3
    omega
  have hordinf : ∀ u, (infDatumK1 C.n Fb).R.IsRoot u → ((-(x.toNat : ℤ) : ℤ) : WithTop ℤ) ≤ ordK3 C.n Fb b (.inr u) :=
    fun u hu => by rw [Int.toNat_of_nonneg htop]; exact hordinf' u hu
  have hw := weight_le_inf3 C.n hnK Fb hF0 b x.toNat hordinf
  have hsupp : ∀ (k : Fin C.n) (l : ℕ), (b k).coeff l ≠ 0 →
      ((k : ℕ), l) ∈ ordUnknowns3 C.n (liftP R f).natDegree (liftS3 R s) m N := by
    intro k l hkl
    have hbk : b k ≠ 0 := fun h0 => hkl (by rw [h0, coeff_zero])
    have hwk := hw k hbk
    rw [hFdeg, ← hgdef] at hwk
    have hl : l ≤ (b k).natDegree := le_natDegree_of_ne_zero hkl
    refine mem_ordUnknowns3_of _ _ _ m N _ _ k.2 ?_
    rw [htw, hdF]
    have h1 : ((C.n : ℤ) * l + ((k : ℕ) : ℤ) * f.natDegree) = g * ((e : ℤ) * l + β * (k : ℕ)) := by
      have hn' : (C.n : ℤ) = e * g := by exact_mod_cast heg.symm
      have hd' : (f.natDegree : ℤ) = β * g := by exact_mod_cast hβg.symm
      rw [hn', hd']; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : ((e * (b k).natDegree + β * (k : ℕ) : ℕ) : ℤ) ≤ x.toNat := by exact_mod_cast hwk
    rw [Int.toNat_of_nonneg htop] at h2
    push_cast at h2
    have : (e : ℤ) * l ≤ e * (b k).natDegree := mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity)
    linarith
  have hK3 : ∀ (c : Fin C.n → 𝓀[𝕂][X]) (ξ η : 𝓀[𝕂]), ordK3 C.n Fb c (.inl (ξ, η)) = ordK C.n Fb c (some (ξ, η)) :=
    fun _ _ _ => rfl
  -- the unknowns and the coefficient vector
  set U := ordUnknowns3 C.n (liftP R f).natDegree (liftS3 R s) m N with hUdef
  have hnd : U.Nodup := ordUnknowns3_nodup _ _ _ _ _
  have hUn : ∀ j : Fin U.length, (U.get j).1 < C.n := fun j =>
    (mem_ordUnknowns3 C.n _ _ m N _ _ (show ((U.get j).1, (U.get j).2) ∈ U from List.get_mem _ _)).1
  set v := Risch.AlgC.M1.vOf C.n U b with hvdef
  have hbv : Risch.AlgC.M1.bVecL C.n U v = b := Risch.AlgC.M1.bVecL_vOf C.n _ hnd b hsupp
  have hv0 : v ≠ 0 := Risch.AlgC.M1.vOf_ne_zero C.n _ hnd b hsupp hb0
  -- the finite rows (milestone 2's argument, on `liftS R s`: `rowsAll` reads only the finite fibres)
  have hrowsF : ∀ ρ ∈ rowsAll R.p C.n (oRedP R.p (liftP R f)) (liftS3 R s) m N U,
      ∑ j : Fin U.length, algebraMap (ZMod R.p) 𝓀[𝕂] (ρ.getD j.1 0) * v j = 0 := by
    intro ρ hρ0
    have hρ' : ρ ∈ rowsAll R.p C.n (oRedP R.p (liftP R f)) (liftS R s) m N U := hρ0
    obtain ⟨k, hk, j, hj, hρ⟩ := Risch.AlgC.M1.rowsAll_mem hρ'
    have hk' : k < s.fins.length := by simpa using hk
    set kk : Fin s.fins.length := ⟨k, hk'⟩ with hkk
    have hj' : j < (s.fins[(kk : ℕ)]).places.length := by
      rw [liftS_fins_getElem, liftF_places_length] at hj; exact hj
    set jj : Fin (s.fins[(kk : ℕ)]).places.length := ⟨j, hj'⟩ with hjj
    have hfw : s.fins[(kk : ℕ)] ∈ s.fins := List.getElem_mem kk.2
    obtain ⟨hπmk, hπik⟩ := pi_monic_irrK C (by omega) s hsF _ hfw
    set w := (s.fins[(kk : ℕ)]).places.get jj with hwdef
    have hww : ((liftS R s).fins[k]).places[j] = liftW R w := liftS_place R s kk jj
    have hππ : ((liftS R s).fins[k]).π = liftP R (s.fins[(kk : ℕ)]).π := by
      rw [liftS_fins_getElem, liftF_π]
    set a := (denExp (liftS R s) m N).getD k 0 with ha
    set mw := (m.fin.getD k []).getD j 0 with hmw
    have hdom : ceilPos (-(N : ℤ) * mw) w.e ≤ a := denExp_geK R s m N kk jj
    rw [hww, hππ, liftW_e] at hρ
    split_ifs at hρ with he
    · -- an unramified place
      have hnd' : ¬ CPolynomial.toPoly (s.fins[(kk : ℕ)]).π ∣ CPolynomial.toPoly f := by
        intro hd
        have := ((single_ram3 (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn hd).2 jj).1
        rw [← hwdef, he] at this
        omega
      have hcop : IsCoprime (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(kk : ℕ)]).π)) Fb :=
        (hsep.2.2 _ hfw).resolve_left hnd'
      have hpc := Risch.GC.K.placeCheck_of ((checkFibre_spec (hsF.fibs _ hfw)).1 w (List.get_mem _ _))
      have hμm : (CPolynomial.toPoly (oRedP R.p (liftW R w).μ)).Monic :=
        (oRedP_liftP_monic R hR _ (Risch.GC.K.monic_of_lc hpc.μlc)).1
      have hc0 : 0 ≤ (a : ℤ) + N * mw := by
        have := (Risch.AlgC.M1.ceilPos_mul_ge (-(N : ℤ) * mw) w.e (by omega)).1
        rw [he] at this hdom
        have h3 : ((ceilPos (-(N : ℤ) * mw) 1 : ℕ) : ℤ) ≤ a := by exact_mod_cast hdom
        push_cast at this
        linarith
      have hys : lget (liftW R w).ys 0 = liftP R (lget w.ys 0) :=
        lget_liftW_ys R w 0 (res_zero_of_realizes R hR)
      refine Risch.AlgC.M1.unram_rows_of_coeff C.n hnK (oRedP R.p (liftP R f)) (liftW R w) _ _ hUn v hμm
        (musep_redK3 R hR C f hf gw hp5 B mc Bi mci s hsF hint hsep kk jj) (fun θ hθ => ?_) ρ hρ
      rw [hys]
      obtain ⟨hx, hon, hDv⟩ := unram_ptK3 R hR C f hf gw hp5 B mc Bi mci s hsF hint hsep m hm D hD kk jj θ hθ
      have hη := hroots_unramK R hR C f hf gw hp5 B mc Bi mci s hsF hint hsep _ hfw hcop jj θ hθ
      have hrt : ∀ t : 𝓀[𝕂], oEv t (oRedP R.p (liftW R w).μ) = 0 →
          oEv t (oRedP R.p (lget (liftW R w).ys 0)) ≠ 0 := fun t ht => by
        rw [hys]
        exact hroots_unramK R hR C f hf gw hp5 B mc Bi mci s hsF hint hsep _ hfw hcop jj t ht
      have hinv := Risch.AlgC.M1.oInv_spec C.n hnK _ _ hμm hrt θ hθ
      rw [hys] at hinv
      refine ⟨hη, by rw [hFK]; exact hon, hinv, ?_⟩
      rw [hbv, hFK]
      intro i hi
      have hge := hb_ord (.inl (_, _)) hon
      rw [hK3, hK3] at hge
      rw [hEaff, ordK_cstK_aff _ hn _ _ hq0, oqZ, if_neg hη, hqdef, rootMult_qBarK R hR s f hsep hπm m N kk _ hx,
        Finsupp.smul_apply, hDv, nsmul_eq_mul, ← WithTop.coe_add] at hge
      simp only [ordK, ne_eq, hη, not_false_eq_true, ite_true] at hge
      have hle : ((((a : ℤ) + N * mw).toNat : ℕ) : ℕ∞) ≤ _ := le_of_ofENat_ge _ _ (by
        rw [hge, Int.toNat_of_nonneg hc0])
      exact PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast hi) hle)
    · -- a ramified place
      have hd : CPolynomial.toPoly (s.fins[(kk : ℕ)]).π ∣ CPolynomial.toPoly f := by
        by_contra hd
        exact he (e_eq_one_unram3 (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw hπik hn
          ((hπik.coprime_iff_not_dvd).2 hd) jj)
      refine Risch.AlgC.M1.ram_rows_of_dvd C.n (oRedP R.p (liftP R (s.fins[(kk : ℕ)]).π))
        (oRedP_liftP_monic R hR _ hπmk).1 _ _ v (fun k' => ?_) ρ hρ
      rw [hbv]
      by_cases hc : (C.n : ℤ) * a + N * mw - (k' : ℕ) ≤ 0
      · rw [ceilPos, if_pos hc, pow_zero, Polynomial.map_one]
        exact one_dvd _
      · push Not at hc
        have hc0 : 0 ≤ (C.n : ℤ) * a + N * mw := by omega
        set m' := ((C.n : ℤ) * a + N * mw).toNat with hm'
        have hm'z : (m' : ℤ) = (C.n : ℤ) * a + N * mw := Int.toNat_of_nonneg hc0
        rw [← hm'z, Risch.AlgC.M1.ceilPos_eq m' C.n k' hn k'.2, Polynomial.map_pow,
          redP_specK R hR _ (hsep.1 _ hfw)]
        refine Risch.AlgC.M1.pow_dvd_of_roots _ (redPoly_pi_monicK R hR s f hsep hπm kk).1
          (sep_fibreK R hR s f hsep kk).1 _ _ fun x hx => ?_
        have hx0 : (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(kk : ℕ)]).π)).eval x = 0 :=
          (mem_roots (redPoly_pi_monicK R hR s f hsep hπm kk).1.ne_zero).1 hx
        obtain ⟨hFx, hDx⟩ := ram_ptK3 R hR C f hf gw hp5 B mc Bi mci s hsF hsep m hm D hD kk hd x hx0 jj
        have hon : (0 : 𝓀[𝕂]) ^ C.n = Fb.eval x := by rw [hFx, zero_pow (by omega)]
        have hge : ((m' : ℤ) : WithTop ℤ) ≤ ordK C.n Fb b (some (x, 0)) := by
          have h1 := hb_ord (.inl (x, 0)) hon
          rw [hK3, hK3] at h1
          rw [h1, hEaff, ordK_cstK_aff _ hn _ _ hq0, oqZ, if_pos rfl, hqdef,
            rootMult_qBarK R hR s f hsep hπm m N kk _ hx0, Finsupp.smul_apply, hDx, nsmul_eq_mul,
            ← WithTop.coe_add, hm'z]
          push_cast
          exact le_rfl
        have hsq : ¬ (X - Polynomial.C x) ^ 2 ∣ Fb := by
          intro h2
          rw [sq] at h2
          exact not_isUnit_X_sub_C x (hFsq _ h2)
        exact dvd_of_ordK_branch C.n hnK hn2 Fb hF0 x (dvd_iff_isRoot.2 hFx) hsq m' b hge k'
  -- the rows at infinity
  set F := oRedP R.p (liftP R f) with hFdef
  have hFdeg' : F.natDegree = f.natDegree := by
    have := congrArg Polynomial.natDegree hFK
    rw [natDegree_map_eq_of_injective (algebraMap (ZMod R.p) 𝓀[𝕂]).injective, hFdeg,
      ← CPolynomial.natDegree_toPoly] at this
    exact this
  have hFn0 : F ≠ 0 := by
    intro h0; apply hF0; rw [← hFK, h0, CPolynomial.toPoly_zero, Polynomial.map_zero]
  have hrowsI : ∀ ρ' ∈ rowsInf3 R.p C.n F (liftS3 R s) m N dq U,
      ∑ j : Fin U.length, algebraMap (ZMod R.p) 𝓀[𝕂] (ρ'.getD j.1 0) * v j = 0 := by
    intro ρ' hρ'
    obtain ⟨w, mw, hwz, r, hr, ρ, hρ, rfl⟩ := rowsInf3_mem_inv C.n F (liftS3 R s) m N dq U ρ' hρ'
    -- the place
    have hpl : (liftS3 R s).inf.places.zip m.inf = (s.inf.places.map (liftWI R)).zip m.inf := rfl
    rw [hpl, List.mem_iff_getElem] at hwz
    obtain ⟨i, hiz, hwi⟩ := hwz
    have hi : i < s.inf.places.length := by simp at hiz; omega
    have hlenm' : i < m.inf.length := by rw [hlenm]; exact hi
    simp only [List.getElem_zip, List.getElem_map, Prod.mk.injEq] at hwi
    obtain ⟨rfl, rfl⟩ := hwi
    set pw := s.inf.places[i] with hpw
    have hmem : pw ∈ s.inf.places := List.getElem_mem hi
    have pc := Risch.GC.K.placeCheck_of ((checkFibre_spec hsF.fibInf).1 _ hmem)
    have hμm := Risch.GC.K.monic_of_lc pc.μlc
    have hμb := (oRedP_liftP_monic R hR _ hμm).1
    have hia : infArith C.n F.natDegree = infArith C.n f.natDegree := by rw [hFdeg']
    set θb := thetaW (infArith C.n f.natDegree).2.1 (infArith C.n f.natDegree).2.2.2 (oRedP R.p (liftP R pw.μ))
      (oRedP R.p (liftP R pw.cinv)) ((pw.ys.map (liftP R)).map (oRedP R.p)) with hθb
    set wa : PlaceW := { (default : PlaceW) with μ := liftP R pw.μ, α := 0, e := 1, ys := [liftPF R.p θb] }
      with hwa
    have hwaθ : ∀ t : 𝓀[𝕂], oEv t (oRedP R.p (lget wa.ys 0)) = oEv t θb := by
      intro t
      show oEv t (oRedP R.p (liftPF R.p θb)) = _
      rw [oEv_apply, oEv_apply, toPoly_oRedP_liftPF]
    -- `M` and `c`
    have hU : ∀ kl ∈ U, kl.1 < C.n ∧ (C.n / Nat.gcd C.n F.natDegree) * kl.2 +
        (F.natDegree / Nat.gcd C.n F.natDegree) * kl.1 ≤ ((e * dq : ℕ) - N * mn).toNat := by
      intro kl hkl
      obtain ⟨hk, hw'⟩ := mem_ordUnknowns3 C.n _ _ m N kl.1 kl.2 hkl
      refine ⟨hk, ?_⟩
      rw [htw, hdF] at hw'
      rw [hFdeg', ← hgdef]
      have h1 : ((C.n : ℤ) * kl.2 + kl.1 * f.natDegree) = g * ((e : ℤ) * kl.2 + β * kl.1) := by
        have hn' : (C.n : ℤ) = e * g := by exact_mod_cast heg.symm
        have hd' : (f.natDegree : ℤ) = β * g := by exact_mod_cast hβg.symm
        rw [hn', hd']; ring
      rw [h1] at hw'
      have hgZ : (0 : ℤ) < g := by exact_mod_cast hg1
      have h2 : (e : ℤ) * kl.2 + β * kl.1 ≤ (e * dq : ℤ) - N * mn := le_of_mul_le_mul_left hw' hgZ
      have h3 : ((e * kl.2 + β * kl.1 : ℕ) : ℤ) ≤ (((e * dq : ℕ) : ℤ) - N * mn) := by push_cast; linarith
      have h4 := Int.toNat_le_toNat h3
      rw [Int.toNat_natCast] at h4
      exact h4
    have hmi : mn ≤ m.inf.getD i 0 := minInf_le _ _ (by rw [List.getD_eq_getElem _ _ hlenm']; exact List.getElem_mem _)
    have hrows := rows_of_ordInf C.n (((e * dq : ℕ) : ℤ) - N * mn).toNat ((N : ℤ) * (m.inf[i] - mn)).toNat hn2 hnK F U hU
      v wa (oRedP_zero R.p) hμb (musep_inf3 R hR C f hf gw hp5 B mc Bi mci s hsF hinf i hi) hFn0
      (fun t ht => by
        rw [hwaθ, hFdeg', hFK]
        exact (inf_red_at R hR C f hf gw hp5 B mc Bi mci s hsF m hm hsep D hD hinf i hi t ht).1)
      (fun t ht => by
        obtain ⟨h1, h2⟩ := inf_red_at R hR C f hf gw hp5 B mc Bi mci s hsF m hm hsep D hD hinf i hi t ht
        rw [hwaθ, hFK, hbv]
        have hon : onCurveK3 C.n Fb (.inr (oEv t θb)) := by
          show (X ^ Nat.gcd C.n Fb.natDegree - Polynomial.C Fb.leadingCoeff).IsRoot _
          rw [hFdeg, IsRoot, eval_sub, eval_pow, eval_X, eval_C, h1, sub_self]
        rw [hb_ord _ hon, ordK3_cstK_inr hn Fb q hq0 _, hqdeg, hFdeg, ← hgdef, hE, Finsupp.smul_apply, h2,
          nsmul_eq_mul, ← WithTop.coe_add, List.getD_eq_getElem _ _ hlenm']
        refine le_of_eq (congrArg (fun z : ℤ => (z : WithTop ℤ)) ?_)
        have hc0 : (0 : ℤ) ≤ (N : ℤ) * (m.inf[i] - mn) := by
          rw [List.getD_eq_getElem _ _ hlenm'] at hmi
          exact mul_nonneg (by positivity) (by linarith)
        have hc : (((C.n / g) * dq : ℕ) : ℤ) = (e : ℤ) * dq := by rw [Nat.cast_mul]
        rw [Int.toNat_of_nonneg hc0, show (((e * dq : ℕ) : ℤ) - N * mn) = x by rw [hx]; push_cast; rfl,
          Int.toNat_of_nonneg htop, hc, hx]
        ring)
    rw [hia] at hr hρ
    have hr' : r < C.n / Nat.gcd C.n F.natDegree := by rw [hFdeg']; exact hr
    have h := hrows r hr' ρ (by rw [hFdeg']; exact hρ)
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlen : ρ.length = U.length := by
      rw [rowsUnram_row_length _ _ _ _ _ ρ hρ, auxU_length]
    have hj : j.1 < ρ.length := by rw [hlen]; exact j.2
    rw [show (infArith C.n F.natDegree).2.1 = C.n / Nat.gcd C.n F.natDegree from rfl]
    have hjz : j.1 < ((ρ.zip U).map fun xk => if xk.2.1 % (C.n / Nat.gcd C.n F.natDegree) = r then xk.1 else 0).length := by
      simp [List.length_zip, hj, j.2]
    rw [List.getD_eq_getElem _ _ hjz, List.getElem_map, List.getElem_zip, List.getD_eq_getElem _ _ hj]
    simp only [maskVL, List.get_eq_getElem]
    split_ifs <;> simp
  -- down to `ZMod p`
  unfold solvableN3
  dsimp only
  have hA := Risch.AlgC.M1.mulVec_map_eq_zero (algebraMap (ZMod R.p) 𝓀[𝕂]) _ _ _ (fun i j => rfl) v
    (fun ρ hρ => by
      rcases List.mem_append.1 hρ with h | h
      · exact hrowsF ρ h
      · exact hrowsI ρ h)
  obtain ⟨u, hu, hAu⟩ := Risch.AlgC.M1.exists_ne_zero_of_map _ _ v hv0 hA
  exact Risch.AlgC.M1.kernel_any_of _ u hu hAu


/-- **The core of `ordRedK_complete3`.** -/
theorem ordRedK_complete3_core (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (hdeg1 : 1 ≤ f.natDegree) (gw : GoodWK K)
    (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hdeg : Risch.AlgC.M2.degWK s m = 0) (hint : HintK R s) (hinf : HintInfK R C s) (hsep : SepRedK R σ₀ s f)
    (fuel : ℕ) (hfuel : ordFuel3 R.p C.n f.natDegree ≤ fuel) :
    ∃ N, ordRedK3 R C s m fuel = some N := by
  classical
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨hmod, hfp, -, -, hlc, -⟩ := goodRed5_unpackK R hp5
  have hn2 := two_le_n_of_superFK hf
  have hnK : ((C.n : ℕ) : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hfi := qInt_toPolyσ R hR f hfp
  obtain ⟨D, hD⟩ := Risch.GC.K.wdiv_exists_of C B mc Bi mci s m hs hm
  set F' : (ZMod R.p)[X] := (zLiftσ σ₀ (CPolynomial.toPoly f) hfi).map (PadicInt.toZMod : ℤ_[R.p] →+* ZMod R.p)
  have hF' : F'.map (algebraMap (ZMod R.p) 𝓀[𝕂]) = redPolyσ σ₀ (CPolynomial.toPoly f) :=
    redPoly_eq_mapσ σ₀ _ hfi
  have hlc' : pUnitK R ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hdF : F'.natDegree = f.natDegree := by
    have h1 : (F'.map (algebraMap (ZMod R.p) 𝓀[𝕂])).natDegree = F'.natDegree := natDegree_map _
    rw [hF', natDegree_redPoly_eqσ R hR _ hlc', ← CPolynomial.natDegree_toPoly] at h1
    exact h1.symm
  have hDc : ∀ Q, redDivσ3 σ₀ C f D Q ≠ 0 → onCurveK3 C.n (F'.map (algebraMap (ZMod R.p) 𝓀[𝕂])) Q := by
    intro Q hQ
    rw [hF']
    obtain ⟨v, -, hne⟩ := exists_ptsRed_neσ3 σ₀ C f D Q hQ
    exact ptsRed_onCurveσ3 σ₀ C f hf gw hgw hfi (norm_lc_toKKσ R hR C f gw hp5) v Q hne
  have hdeg0 : degK3 (redDivσ3 σ₀ C f D) = 0 := by
    rw [redDiv_deg_of3 σ₀ C f hf gw hgw _ _ _ _ s m hs hm D (fun u => congrFun hD u)]
    simpa only [Risch.AlgC.M2.degWK] using hdeg
  have hfrob := redDiv_frob_ofK3 R hR C f hf gw hp5 B mc Bi mci s m hs hint D (fun u => congrFun hD u)
  have halg := redDiv_alg_ofK3 R hR C f hf gw hgw B mc Bi mci s m hs hint D (fun u => congrFun hD u)
  obtain ⟨N, hN1, hNle, hlin⟩ := ordFuel3_bound (K := 𝓀[𝕂]) R.p C.n hn2 hnK F'
    (by rw [hF']; exact redF_separableK R hR f gw C.n hp5) (by rw [hdF]; exact hdeg1)
    (redDivσ3 σ₀ C f D) hDc hdeg0 hfrob halg
  rw [hF'] at hlin
  rw [hdF] at hNle
  have hsolv := solvable_of_linEqK3 R hR C f hf hdeg1 gw hp5 B mc Bi mci s hs m hm hint hinf hsep D hD N hlin
  have hpr : R.p.Prime := Fact.out
  simp only [ordRedK3, dif_pos hpr, hf]
  exact ordSearch3_isSome R.p _ (liftP R f) (liftS3 R s) m fuel 1 N hN1 (by omega) hsolv

end

end Risch.AlgC.M3

section
namespace Risch.AlgC.M2
open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain
open Risch.AlgC.M3
/-- **M3-K1-ordRedK_complete v2 (S5).** On `ordRedK3`, with `HintInfK`. -/
theorem ordRedK_complete3 {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)]
    (C₀ : Curve) (hS : kumSqf C₀ = true) (hC : C = C₀.baseChange K)
    (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (gw : Risch.GC.K.GoodWK K) (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true)
    (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K)
    (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0)
    (hint : HintK R s) (hinf : Risch.AlgC.M3.HintInfK R C s) (hsep : SepRedK R σ s f)
    (fuel : ℕ) (hfuel : Risch.AlgC.M3.ordFuel3 R.p C.n f.natDegree ≤ fuel) :
    ∃ N, Risch.AlgC.M3.ordRedK3 R C s m fuel = some N :=
  ordRedK_complete3_core R hR C f hf (one_le_deg_of_kumSqf C₀ hS C hC f hf) gw hp5 B mc Bi mci s hs m hm hdeg hint
    hinf hsep fuel hfuel
end Risch.AlgC.M2
end
