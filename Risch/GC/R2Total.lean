import Risch.GC.R2Stop

/-!
# C1: Round-2 totality, assembled (ADR 0065 §11.4 T1–T7, §11.7 `round2_total`)

* `enlarge_spec'`, `enlarge_loc'`: the enlarge lemma with the bridge discharged (global and local invariants);
* `hI_of`, `hH_of`, `stop_sound'`: the stop case with its two hypotheses discharged (the trace radical is the
  ideal spanned by the `G`, and T5 puts long products of the `G` in `p·Λ`);
* `round2_total` (the finite run passes `checkMax`) and `round2_total_at` (the run at infinity passes
  `checkMaxAt` on `C.atInf`).
-/

namespace Risch.GC.R2

open CompPoly Risch.Diag
open Risch.GC.K (toMatR toMat toMatR_mmul toMat_mmul toMatR_eq_of_meq)

variable {K : Type} [Field K] [DecidableEq K]

section EnlargeLoc

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial K

variable {C : Curve K} {B : OrderBasis K} {p : Poly K}

/-- The enlarge lemma for the local invariant (a copy of `enlarge_spec`'s proof without `discDvd`). -/
theorem enlarge_loc {B' : OrderBasis K} (h : R2InvLoc C B p)
    (hbr : ∀ (B'' : OrderBasis K), R2Core C B'' →
      @KR.BasisFacts K _ _ C (KR.nontrivial_FF C h.low (by have := h.n2; omega)) B'' (c0Of C B''))
    (he : round C B p = .enlarge B') : R2InvLoc C B' p ∧ discDeg C B' + 2 ≤ discDeg C B := by
  have := KR.nontrivial_FF C h.low (by have := h.n2; omega)
  obtain ⟨hnone, rfl⟩ := round_enlarge he
  have hp : tp p ≠ 0 := h.sqf.ne_zero
  have hS : Shape C B := ⟨h.denLen, h.den⟩
  have hcore : R2Core C B := ⟨h.n2, h.low, h.numLen, h.denLen, h.den, h.det, h.one, h.mul⟩
  have hF : KR.BasisFacts C B (c1Of C B p) := basisFacts_c1 (hbr B hcore)
  -- Λ ⊆ Λ''
  have ord_lam2 : ∀ x ∈ B.spanR C, InLam2 C B p x := by
    intro x hx
    rw [← KR.ord_toSubmodule hF] at hx
    obtain ⟨y, rfl⟩ := (KR.mem_ord_iff hF x).1 hx
    exact lam2_of_ord y rfl
  have hcore' : R2Core C (newBOf C B p) :=
    ⟨h.n2, h.low, newB_numLen, newB_denLen, fun j hj => ⟨newB_den_ne hp hS ⟨j, hj⟩, newB_num_len hS ⟨j, hj⟩⟩,
      det_new hF hp hS, lam2_sub_new hp hS (ord_lam2 _ h.one),
      fun x hx y hy => lam2_sub_new hp hS (lam2_mul hF hp h.sqf (new_sub_lam2 hp hS hx) (new_sub_lam2 hp hS hy))⟩
  have hF' : KR.BasisFacts C (newBOf C B p) (c1Of C (newBOf C B p) p) := basisFacts_c1 (hbr _ hcore')
  -- the change of basis: bv_r = Σ_j P_rj · e_j
  have hP : ∀ r : Fin C.n, ∃ P : Fin C.n → A, ∑ j, P j • (newBOf C B p).elemR C j = KR.bv B C r := fun r =>
    (Submodule.mem_span_range_iff_exists_fun A).1 (bv_mem_new hF hp hS r)
  choose P hPr using hP
  set Pm : Matrix (Fin C.n) (Fin C.n) A := Matrix.of P
  have hdisc : tp (discOf C B) = Pm.det ^ 2 * tp (discOf C (newBOf C B p)) := by
    have hold : (KR.bK hF : Fin C.n → FF C) =
        ((Pm.map (algebraMap A (RatFunc K))).map (algebraMap (RatFunc K) (FF C))).mulVec (KR.bK hF') := by
      funext r
      rw [KR.bK_apply, ← hPr r, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [KR.bK_apply, KR.bv_eq_elem hF', Matrix.map_apply, Matrix.map_apply, ← IsScalarTower.algebraMap_apply,
        Algebra.smul_def]
      rfl
    have := discr_old_eq (KR.bK hF') (Pm.map (algebraMap A (RatFunc K))) (KR.bK hF) hold
    rw [KR.discr_bK hF, KR.discr_bK hF',
      show (Pm.map (algebraMap A (RatFunc K))).det = algebraMap A (RatFunc K) Pm.det from
        (RingHom.map_det (algebraMap A (RatFunc K)) Pm).symm, ← map_pow, ← map_mul] at this
    have hinj := IsFractionRing.injective A (RatFunc K)
    rw [discOf, discOf, TOf_eq' , TOf_eq']
    exact hinj this
  have hD0 : tp (discOf C B) ≠ 0 := fun h0 => h.disc0 (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  have hdet0 : Pm.det ≠ 0 := fun h0 => hD0 (by rw [hdisc, h0]; simp)
  -- det P is not a unit: otherwise the new order is inside Λ, against νᵢ ∉ Λ
  have hnu : ¬ IsUnit Pm.det := by
    intro hu
    obtain ⟨i0, hi0⟩ := g2_nonconst hnone
    have hinvP : Pm⁻¹ * Pm = 1 := Matrix.nonsing_inv_mul Pm hu
    have he_mem : ∀ j : Fin C.n, (newBOf C B p).elemR C j ∈ Submodule.span A (Set.range (KR.bv B C)) := by
      intro j
      have : (newBOf C B p).elemR C j = ∑ r, Pm⁻¹ j r • KR.bv B C r := by
        simp only [← hPr, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have hδ : ∀ k, ∑ r, Pm⁻¹ j r * P r k = if j = k then 1 else 0 := by
          intro k
          have := congrFun (congrFun hinvP j) k
          rw [Matrix.mul_apply, Matrix.one_apply] at this
          simpa [Pm] using this
        simp only [← Finset.sum_smul, hδ, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [this]
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hν : nu C B p i0 ∈ Submodule.span A (Set.range (KR.bv B C)) := by
      have h1 := lam2_sub_new hp hS (lam2_nu (C := C) (B := B) (p := p) i0)
      rw [OrderBasis.spanR] at h1
      exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact he_mem j) h1
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hν
    exact nu_not_mem hF hp i0 hi0 y hy.symm
  have hdeg : 1 ≤ Pm.det.natDegree := by
    by_contra hlt
    push_neg at hlt
    exact hnu (Polynomial.isUnit_iff_degree_eq_zero.2 (by
      rw [Polynomial.degree_eq_natDegree hdet0, Nat.lt_one_iff.1 hlt]; rfl))
  refine ⟨⟨h.n2, h.low, newB_numLen, newB_denLen, hcore'.den, hcore'.det, h.sqf, hcore'.one, hcore'.mul,
    lam2_sub_new hp hS (ord_lam2 _ h.y), fun j => lam2_int hF hp (elemR_new_lam2 hp hS j), ?_⟩, ?_⟩
  · intro h0; apply hD0; rw [hdisc, h0, CPolynomial.toPoly_zero, mul_zero]
  · rw [discDeg, discDeg, CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly]
    exact natDegree_drop hdisc hD0 hdeg


/-- **The enlarge lemma, bridge discharged** (global invariant). -/
theorem enlarge_spec' {B' : OrderBasis K} (h : R2Inv C B p) (he : round C B p = .enlarge B') :
    R2Inv C B' p ∧ discDeg C B' + 2 ≤ discDeg C B :=
  enlarge_spec h (fun _ hc => bridgeCore hc) he

/-- **The enlarge lemma, bridge discharged** (local invariant). -/
theorem enlarge_loc' {B' : OrderBasis K} (h : R2InvLoc C B p) (he : round C B p = .enlarge B') :
    R2InvLoc C B' p ∧ discDeg C B' + 2 ≤ discDeg C B :=
  enlarge_loc h (fun _ hc => bridgeCore hc) he

end EnlargeLoc


section StopTotal

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial K

open Risch.GC.Bridge

variable {C : Curve K} {B : OrderBasis K} {p : Poly K} [Nontrivial (FF C)]
  (hF : KR.BasisFacts C B (c1Of C B p)) (hp : tp p ≠ 0)
include hF hp

/-- `stop_sound`'s `hI`: each `b_mm · G_j` has coordinates `V·(h ⊙ c′)` (it lies in the trace radical, the ideal
spanned by the `G`). -/
theorem hI_of (j mm : Fin C.n) : ∃ c' : List (Poly K), ∀ r < C.n,
    lget (cmul (c1Of C B p) C.n ((List.range C.n).map fun t => if t = mm.1 then 1 else 0) (GOf C B p j)) r =
      ∑ t ∈ Finset.range C.n, mget (dgOf C B).2.1 r t * (lget (hOf C B p) t * lget c' t) := by
  have hmem : KR.bv B C mm * Gel C B p j ∈ Maximal.traceRad (KR.ord hF) (tp p) :=
    traceRad_ideal hF (Submodule.subset_span ⟨mm, rfl⟩) (Gel_mem_I hF hp j)
  obtain ⟨c', hc'⟩ := (memI_span hF hp _).1 hmem
  set v := cmul (c1Of C B p) C.n ((List.range C.n).map fun t => if t = mm.1 then (1 : Poly K) else 0) (GOf C B p j)
    with hv_def
  have hvL : KR.vecL B C v = KR.elt B C (Matrix.mulVec (Vm C B) (fun i => hv C B p i * c' i)) := by
    rw [hv_def, KR.vecL_cmul hF, vecL_unit, vecL_GOf, hc', elt_V_h]
  rw [KR.vecL_eq_elt] at hvL
  have hcoord := KR.elt_injective hF hvL
  let c'' : List (Poly K) := List.ofFn fun l : Fin C.n => (CPolynomial.ringEquiv (R := K)).symm (c' l)
  have hc'' : ∀ l : Fin C.n, tp (lget c'' l) = c' l := by
    intro l
    simp only [c'', lget, List.getD_eq_getElem?_getD, List.getElem?_ofFn, l.2]
    simp only [List.ofFnNthVal, dif_pos l.2, Option.getD_some, Fin.eta]
    rw [← CPolynomial.ringEquiv_apply]; exact RingEquiv.apply_symm_apply _ _
  refine ⟨c'', fun r hr => ?_⟩
  apply CPolynomial.toPoly_injective
  have := congrFun hcoord ⟨r, hr⟩
  simp only at this
  rw [this, Matrix.mulVec, dotProduct, show tp (∑ t ∈ Finset.range C.n,
    mget (dgOf C B).2.1 r t * (lget (hOf C B p) t * lget c'' t)) = ∑ t ∈ Finset.range C.n,
    tp (mget (dgOf C B).2.1 r t * (lget (hOf C B p) t * lget c'' t)) from map_sum tpH _ _,
    ← Fin.sum_univ_eq_sum_range (fun t => tp (mget (dgOf C B).2.1 r t * (lget (hOf C B p) t * lget c'' t)))]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [CPolynomial.toPoly_mul, hc'' t, Vm, toMatR, Matrix.of_apply, hv]

/-- The coordinates of a chain product are those of the product of the `G` in `FF C`. -/
lemma prodF_vecL (Psi R : Mat K) : ∀ (j : ℕ) (f : Fin (j + 1) → Fin C.n),
    KR.vecL B C (prodF (preCert C B p Psi R) C.n (chainGens (preCert C B p Psi R) C.n) j f) =
      ∏ i, Gel C B p (f i) := by
  have hG : ∀ a : Fin C.n, (chainGens (preCert C B p Psi R) C.n).getD a [] = GOf C B p a := by
    intro a; simp [chainGens, GOf, preCert, a.2]
  intro j
  induction j with
  | zero => intro f; rw [prodF, hG, vecL_GOf, Fin.prod_univ_one]
  | succ j ih =>
    intro f
    rw [prodF, show cmul (preCert C B p Psi R) = cmul (c1Of C B p) from cmul_eq_of rfl, KR.vecL_cmul hF, hG, vecL_GOf, ih, Fin.prod_univ_succ (fun i => Gel C B p (f i))]
    rfl

/-- `stop_sound`'s `hH`: by T5, a product of `n(n − 1) + 1` generators lies in `p·Λ`, coordinatewise. -/
theorem hH_of [CharZero K] (hsq : Squarefree (tp p)) (Psi R : Mat K) (f : Fin (C.n * (C.n - 1) + 1) → Fin C.n)
    (s : Fin C.n) :
    (preCert C B p Psi R).p ∣
      lget (prodF (preCert C B p Psi R) C.n (chainGens (preCert C B p Psi R) C.n) (C.n * (C.n - 1)) f) s := by
  set u := prodF (preCert C B p Psi R) C.n (chainGens (preCert C B p Psi R) C.n) (C.n * (C.n - 1)) f
  have hmemO : ∀ a, Gel C B p a ∈ KR.ord hF := fun a => (Gel_mem_I hF hp a).1
  let G' : Fin C.n → KR.ord hF := fun a => ⟨Gel C B p a, hmemO a⟩
  have hGr : ∀ a, G' a ∈ TraceNil.traceRadP (L := KR.ord hF) (tp p) := by
    intro a w
    obtain ⟨hz, hw⟩ := Gel_mem_I hF hp a
    exact Ideal.mem_span_singleton.1 (hw w)
  obtain ⟨o, ho⟩ := TraceNil.prod_mem_of_traceRadP (KR.bO hF) hsq G' hGr f (by omega)
  have hprod : (∏ i, Gel C B p (f i)) = algebraMap A (FF C) (tp p) * (o : FF C) := by
    have := congrArg Subtype.val ho
    simpa [G'] using this
  obtain ⟨y, hy⟩ := (KR.mem_ord_iff hF (o : FF C)).1 o.2
  have h1 : KR.elt B C (fun i => tp (lget u i)) = KR.elt B C (fun i => tp p * y i) := by
    rw [← KR.vecL_eq_elt, prodF_vecL hF hp, hprod, ← hy, KR.elt, KR.elt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Algebra.smul_def, map_mul]; ring
  have h2 := congrFun (KR.elt_injective hF h1) s
  refine ⟨(CPolynomial.ringEquiv (R := K)).symm (y s), CPolynomial.toPoly_injective ?_⟩
  rw [h2, CPolynomial.toPoly_mul, show (preCert C B p Psi R).p = p from rfl]
  congr 1
  rw [← CPolynomial.ringEquiv_apply]; exact (RingEquiv.apply_symm_apply _ _).symm

end StopTotal

section Stop'

variable {C : Curve K} {B : OrderBasis K} {p : Poly K}

/-- **The stop case passes the checker** (no extra hypotheses). -/
theorem stop_sound' [CharZero K] (h : R2InvLoc C B p) {c : MaxCert K} (hr : round C B p = .stop c) :
    checkMaxAt C B c = true := by
  have := KR.nontrivial_FF C h.low (by have := h.n2; omega)
  have hF : KR.BasisFacts C B (c1Of C B p) := basisFacts_c1 (bridge' h.toCore)
  have hp : CPolynomial.toPoly p ≠ 0 := h.sqf.ne_zero
  exact stop_sound h hr (fun j hj mm hmm => hI_of hF hp ⟨j, hj⟩ ⟨mm, hmm⟩)
    (fun Psi R f s => hH_of hF hp h.sqf Psi R f s)

end Stop'


section Loop

variable {C : Curve K} {p : Poly K}

lemma round_ne_stuck {B : OrderBasis K} : round C B p ≠ .stuck := by
  unfold round; simp only; split <;> simp

/-- **The loop (local).** With enough fuel the run stops at a basis whose certificate passes `checkMaxAt`. -/
theorem round2_loc [CharZero K] : ∀ (fuel : ℕ) (B : OrderBasis K), R2InvLoc C B p → discDeg C B / 2 + 1 ≤ fuel →
    ∃ B' c, round2 C p fuel B = some (B', c) ∧ R2InvLoc C B' p ∧ round C B' p = .stop c ∧ checkMaxAt C B' c = true
  | 0, _, _, hf => absurd hf (by omega)
  | f + 1, B, h, hf => by
    cases hr : round C B p with
    | stop c => exact ⟨B, c, by simp only [round2, hr], h, hr, stop_sound' h hr⟩
    | enlarge B' =>
      obtain ⟨h', hd⟩ := enlarge_loc' h hr
      obtain ⟨B'', c, h1, h2⟩ := round2_loc f B' h' (by omega)
      exact ⟨B'', c, by simp only [round2, hr]; exact h1, h2⟩
    | stuck => exact absurd hr round_ne_stuck

/-- **The loop (global).** The same, keeping the global invariant (the discriminant divides a power of `p`). -/
theorem round2_glob [CharZero K] : ∀ (fuel : ℕ) (B : OrderBasis K), R2Inv C B p → discDeg C B / 2 + 1 ≤ fuel →
    ∃ B' c, round2 C p fuel B = some (B', c) ∧ R2Inv C B' p ∧ round C B' p = .stop c
  | 0, _, _, hf => absurd hf (by omega)
  | f + 1, B, h, hf => by
    cases hr : round C B p with
    | stop c => exact ⟨B, c, by simp only [round2, hr], h, hr⟩
    | enlarge B' =>
      obtain ⟨h', hd⟩ := enlarge_spec' h hr
      obtain ⟨B'', c, h1, h2⟩ := round2_glob f B' h' (by omega)
      exact ⟨B'', c, by simp only [round2, hr]; exact h1, h2⟩
    | stuck => exact absurd hr round_ne_stuck

/-- At a stop under the global invariant, `checkMax`'s cofactor `w` is a nonzero constant: it is coprime to `p`
and divides the discriminant, which divides a power of `p`. -/
theorem stop_w_const {B : OrderBasis K} {c : MaxCert K} (h : R2Inv C B p) (hr : round C B p = .stop c) :
    c.w.natDegree = 0 ∧ c.w ≠ 0 := by
  obtain ⟨Psi, R, -, rfl⟩ := round_stop C B p hr
  obtain ⟨k, ch, chW, hc⟩ := withChain_fields (preCert C B p Psi R) C.n
  rw [hc]
  have hp : p ≠ 0 := fun h0 => h.sqf.ne_zero (by rw [h0, CPolynomial.toPoly_zero])
  have hd : discOf C B ≠ 0 := h.disc0
  have haw : (preCert C B p Psi R).w = (splitAW p ((discOf C B).natDegree + 1) 1 (discOf C B)).2 := rfl
  show (preCert C B p Psi R).w.natDegree = 0 ∧ (preCert C B p Psi R).w ≠ 0
  rw [haw]
  obtain ⟨e1, e2, -, -⟩ := splitAW_spec (dT := discOf C B) hp hd
  have hb := gcdB_bezout_one e2 (Or.inr hp)
  generalize (splitAW p ((discOf C B).natDegree + 1) 1 (discOf C B)) = aw at e1 e2 hb ⊢
  have hcop : IsCoprime aw.2.toPoly p.toPoly :=
    ⟨(gcdB aw.2 p).2.1.toPoly, (gcdB aw.2 p).2.2.toPoly, by
      have := congrArg CPolynomial.toPoly hb
      simpa [CPolynomial.toPoly_mul, CPolynomial.toPoly_add, CPolynomial.toPoly_one] using this⟩
  obtain ⟨m, hm⟩ := h.discDvd
  have hwd : aw.2.toPoly ∣ p.toPoly ^ m := by
    refine dvd_trans ⟨aw.1.toPoly, ?_⟩ hm
    rw [← CPolynomial.toPoly_mul, mul_comm, e1]
  have hu : IsUnit aw.2.toPoly := (hcop.pow_right (n := m)).isUnit_of_dvd' (dvd_refl _) hwd
  have hw0 : aw.2 ≠ 0 := fun h0 => by rw [h0, CPolynomial.toPoly_zero] at hu; exact not_isUnit_zero hu
  refine ⟨?_, hw0⟩
  rw [CPolynomial.natDegree_toPoly]
  exact Polynomial.natDegree_eq_zero_of_isUnit hu

end Loop

section PowBasis

variable {C : Curve K}

lemma elemR_powBasis (j : Fin C.n) : (powBasis C.n : OrderBasis K).elemR C j = yF C ^ (j : ℕ) := by
  simp only [OrderBasis.elemR, powBasis]
  rw [Finset.sum_eq_single (j : ℕ)]
  · simp [lget, j.2]
  · intro i hi hij
    simp [lget, Finset.mem_range.1 hi, hij]
  · intro h; exact absurd (Finset.mem_range.2 j.2) h

/-- `yⁿ` in the span of `1, …, yⁿ⁻¹`, from `F(y) = 0`. -/
lemma yF_pow_n : yF C ^ C.n = -∑ i ∈ Finset.range C.n,
    algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly (C.low.getD i 0)) * yF C ^ i := by
  have h := Risch.GC.K.eval₂_curve_yF C
  rw [Curve.toPoly, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum] at h
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at h
  exact eq_neg_of_add_eq_zero_left h

lemma pow_mem_spanR (hl : C.low.length = C.n) (hn : 1 ≤ C.n) :
    ∀ k, yF C ^ k ∈ (powBasis C.n : OrderBasis K).spanR C := by
  have hgen : ∀ j < C.n, yF C ^ j ∈ (powBasis C.n : OrderBasis K).spanR C := fun j hj => by
    rw [← elemR_powBasis ⟨j, hj⟩]; exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  -- closure under multiplication by y
  have hy : ∀ x ∈ (powBasis C.n : OrderBasis K).spanR C, yF C * x ∈ (powBasis C.n : OrderBasis K).spanR C := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      rw [elemR_powBasis, ← pow_succ']
      by_cases hj : (j : ℕ) + 1 < C.n
      · exact hgen _ hj
      · have : (j : ℕ) + 1 = C.n := by have := j.2; omega
        rw [this, yF_pow_n]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_)
        rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (hgen i (Finset.mem_range.1 hi))
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a z _ hz => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hz
  intro k
  induction k with
  | zero => simpa using hgen 0 (by omega)
  | succ k ih => rw [pow_succ']; exact hy _ ih

/-- **The power basis satisfies the local invariant** (for any curve and squarefree `p`). -/
theorem powBasis_inv (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {p : Poly K} (hsq : Squarefree p.toPoly)
    (hd : discOf C (powBasis C.n) ≠ 0) : R2InvLoc C (powBasis C.n) p := by
  have hM := pow_mem_spanR hl (by omega)
  refine ⟨hn, hl, by simp [powBasis], by simp [powBasis], fun j hj => ⟨?_, ?_⟩, ?_, hsq, ?_, ?_, ?_, ?_, hd⟩
  · simp [powBasis, lget, hj]
  · simp [powBasis, hj]
  · have : ofL (numMat (powBasis C.n : OrderBasis K) C.n) C.n C.n = 1 := by
      refine Matrix.ext fun i j => ?_
      by_cases hij : i = j
      · subst hij; simp [ofL, numMat, mget, lget, powBasis]
      · have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
        simp [ofL, numMat, mget, lget, powBasis, Matrix.one_apply, hij, Ne.symm hv, hv]
    rw [this, Matrix.det_one]; exact one_ne_zero
  · simpa using hM 0
  · intro x hx z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      rw [elemR_powBasis, mul_comm]
      induction hx using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        rw [elemR_powBasis, ← pow_add]; exact hM _
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
      | smul a u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a w _ hw => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hw
  · simpa using hM 1
  · intro j
    rw [elemR_powBasis]
    exact IsIntegral.pow ⟨C.toPoly, Risch.GC.K.toPoly_monic C, Risch.GC.K.eval₂_curve_yF C⟩ _

end PowBasis


section Total

/-- **`round2_total` (T9, the finite part).** On a valid curve with a nonzero discriminant, the finite run
returns a basis and a certificate that `checkMax` accepts. -/
theorem round2_total [CharZero K] {C : Curve K} (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    (hd : discOf C (powBasis C.n) ≠ 0) : ∃ B c, finite C = some (B, c) ∧ checkMax C B c = true := by
  obtain ⟨hsq, -, hdv, -⟩ := sqfree_spec hd
  have h0 : R2Inv C (powBasis C.n) (sqfree (discOf C (powBasis C.n))) := (powBasis_inv hn hl hsq hd).toInv hdv
  obtain ⟨B, c, h1, h2, h3⟩ := round2_glob _ _ h0 (show discDeg C (powBasis C.n) / 2 + 1 ≤
    (discOf C (powBasis C.n)).natDegree / 2 + 2 by unfold discDeg; omega)
  refine ⟨B, c, h1, ?_⟩
  obtain ⟨hw1, hw2⟩ := stop_w_const h2 h3
  simp only [checkMax, stop_sound' h2.toLoc h3, hw1, hw2, Bool.true_and, beq_self_eq_true, bne_iff_ne, ne_eq,
    not_false_eq_true, decide_true, Bool.and_self]

/-- **`round2_total_at` (T7, the run at infinity).** On a valid curve whose curve at infinity has a nonzero
discriminant, the run at `t` returns a basis and a certificate that `checkMaxAt` accepts on `C.atInf`. -/
theorem round2_total_at [CharZero K] {C : Curve K} (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    (hd : discOf C.atInf (powBasis C.n) ≠ 0) :
    ∃ B c, atInfinity C = some (B, c) ∧ checkMaxAt C.atInf B c = true := by
  have hl' : C.atInf.low.length = C.atInf.n := by simp [Curve.atInf]
  have hsq : Squarefree (CPolynomial.toPoly (pXK : Poly K)) := by
    rw [show CPolynomial.toPoly (pXK : Poly K) = Polynomial.X from CPolynomial.X_toPoly]
    exact Polynomial.irreducible_X.squarefree
  have h0 : R2InvLoc C.atInf (powBasis C.n) pXK := powBasis_inv (C := C.atInf) hn hl' hsq hd
  obtain ⟨B, c, h1, -, -, h4⟩ := round2_loc _ _ h0 (show discDeg C.atInf (powBasis C.n) / 2 + 1 ≤
    (discOf C.atInf (powBasis C.n)).natDegree / 2 + 2 by unfold discDeg; omega)
  exact ⟨B, c, h1, h4⟩

end Total

end Risch.GC.R2
