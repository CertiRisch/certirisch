import Risch.AlgC.M3.GCertG1Prog

/-!
# ADR 0060 stage S5b2: termination of `gcertOf3`'s loop and `LSpec` at its exit (§11ak steps 3–4)

* `cols_ne_zero`: `N·S = I` makes every column `vⱼ` nonzero.
* `g1Loop_good`: from an invariant state (K4, valid reads in `[lo, hi]`) with `Φ = Σ (hi − dⱼ) < fuel`, the loop exits
  through `leftInv` with K4, valid reads and K6 (`progress` decreases `Φ`; a singular `Ψ∞` has a kernel vector).
* `lspec_lcG1`: `LSpec` for `lcG1`'s output on `⟨[], fibreInfAt3 C P⟩`, `P ≥ P(D∞)`; with it `L_basis_of` gives
  `L(D∞) = span basisL`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5 Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

section Cols

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

/-- **`vecL` over the power basis is injective** on coordinates. -/
lemma coords_zero_of_vecL (hv : C.low.length = C.n) (u : List PQ) (h : vecL (powB C.n) C u = 0) :
    ∀ i < C.n, lget u i = 0 := by
  set pb := AdjoinRoot.powerBasis (toPolyK_ne_zero C)
  have hdim : pb.dim = C.n := by rw [AdjoinRoot.powerBasis_dim, natDegree_toPolyK C hv]
  set g : Fin pb.dim → RatFunc ℚ := fun i => algebraMap ℚ[X] (RatFunc ℚ) (tp (lget u i))
  have hsum : ∑ i, g i • pb.basis i = 0 := by
    rw [← h, vecL_powB, ← Fin.sum_univ_eq_sum_range (fun i => algebraMap ℚ[X] (FF C) (tp (lget u i)) * yF C ^ i),
      ← hdim]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis_gen, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
    rfl
  have h0 := Fintype.linearIndependent_iff.1 pb.basis.linearIndependent g hsum
  intro i hi
  have := h0 ⟨i, hdim ▸ hi⟩
  simp only [g, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)] at this
  exact CPolynomial.toPoly_injective (this.trans CPolynomial.toPoly_zero.symm)

/-- **`N·S = I` makes every column nonzero.** -/
lemma cols_ne_zero (hv : C.low.length = C.n) {N S : Mat} (h : Risch.GC.K.toMat (mmul N S C.n C.n C.n) C.n = 1) :
    ∀ j < C.n, vecL (powB C.n) C (colN N C.n j) ≠ 0 := by
  intro j hj h0
  have hz := coords_zero_of_vecL hv _ h0
  have hdet : (Risch.GC.K.toMat N C.n).det = 0 := by
    refine Matrix.det_eq_zero_of_column_eq_zero ⟨j, hj⟩ fun i => ?_
    have := hz i i.2
    rw [lget_colN_q _ _ _ _ i.2] at this
    simp [Risch.GC.K.toMat, this, CPolynomial.toPoly_zero]
  have := congrArg Matrix.det h
  rw [Risch.GC.K.toMat_mmul, Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

end Cols

/-! ### Termination -/

/-- The loop's reads at `(N, d₀)`. -/
def reads (C : Curve) (W : FibreW) (ms : List ℤ) (N : Mat) (d₀ : List ℤ) (lo hi : ℤ) : List ℤ :=
  (List.range C.n).map fun j => readD C W ms N d₀ j lo hi

/-- The measure `Φ = Σⱼ (hi − dⱼ)`. -/
def phiM (n : ℕ) (hi : ℤ) (d : List ℤ) : ℕ := ∑ j ∈ Finset.range n, (hi - d.getD j 0).toNat

/-- The exit's facts: K4, valid reads, K6, no finite data. -/
def Good (C : Curve) [Fact (Irreducible C.toPolyK)] (W : FibreW) (ms : List ℤ) (D : Divisor C) (lc : LCert) : Prop :=
  Risch.GC.K.toMat (mmul lc.N lc.S C.n C.n C.n) C.n = 1 ∧ lc.d.length = C.n ∧ Valid C D lc.N lc.d ∧
    leftInv lc.Linf (psiInf C (infCoords C (powB C.n) lc.N 1 lc.d).1 (infCoords C (powB C.n) lc.N 1 lc.d).2 W ms)
      = true ∧ lc.dexp = [] ∧ lc.hexp = [] ∧ lc.gexp = [] ∧ lc.L = []

section Term

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {W : FibreW} {mD : Mults}
  (hs : SuppFacts C (powB C.n) (mcPow C) (biInf C) (mcInf C) ⟨[], W⟩) (hm : checkMults ⟨[], W⟩ mD = true)
  {D : Divisor C} (hD : ⇑D = wdivFun C ⟨[], W⟩ mD)
  (hS : kumSqf C = true) {P : ℕ} (hW : W = fibreInfAt3 C P) (hP : precD C mD ≤ P)
  (hm0 : ∀ k < W.places.length, 0 ≤ mD.inf.getD k 0)

lemma reads_getD (C : Curve) (W : FibreW) (ms : List ℤ) (N : Mat) (d₀ : List ℤ) (lo hi : ℤ) (j : ℕ) (hj : j < C.n) :
    (reads C W ms N d₀ lo hi).getD j 0 = readD C W ms N d₀ j lo hi := by
  simp [reads, List.getD_eq_getElem?_getD, hj]

include hs hm hD hS hW hP hm0 in
/-- **Termination:** the loop exits through `leftInv`, with K4, valid reads and K6. -/
theorem g1Loop_good (hv : C.low.length = C.n) (lo : ℤ) (hlohi : lo ≤ bnd C mD.inf) :
    ∀ fuel (N S : Mat) (d₀ : List ℤ), Risch.GC.K.toMat (mmul N S C.n C.n C.n) C.n = 1 → d₀.length = C.n →
      Valid C D N d₀ → (∀ j < C.n, lo ≤ d₀.getD j 0 ∧ d₀.getD j 0 ≤ bnd C mD.inf) →
      phiM C.n (bnd C mD.inf) (reads C W mD.inf N d₀ lo (bnd C mD.inf)) < fuel →
      Good C W mD.inf D (g1Loop C W mD.inf lo (bnd C mD.inf) fuel N S d₀) := by
  set hi := bnd C mD.inf with hhi
  intro fuel
  induction fuel with
  | zero => intro N S d₀ _ _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ f ih =>
    intro N S d₀ hK4 hlen hval hbd hphi
    have hne := cols_ne_zero hv hK4
    rw [g1Loop]
    dsimp only
    set d := (List.range C.n).map fun j => readD C W mD.inf N d₀ j lo hi with hd
    have hdr : d = reads C W mD.inf N d₀ lo hi := rfl
    have hdlen : d.length = C.n := by simp [d]
    have hex : ∀ j < C.n, d₀.getD j 0 ≤ d.getD j 0 ∧ d.getD j 0 ≤ hi ∧ inL D (colElt C N j (d.getD j 0)) ∧
        ∀ i, d.getD j 0 < i → i ≤ hi → ¬ inL D (colElt C N j i) := fun j hj => by
      rw [hdr, reads_getD C W mD.inf N d₀ lo hi j hj]
      exact readD_exact hs hm hD hS hW hP hm0 N hne d₀ hlen hval lo hi j hj (hbd j hj).1 (hbd j hj).2
    have hvd : Valid C D N d := fun j hj => (hex j hj).2.2.1
    set SA := infCoords C (powB C.n) N 1 d
    set Ψ := psiInf C SA.1 SA.2 W mD.inf
    have hΨlen : Ψ.length = C.n := by simp [Ψ, psiInf_eq, SA, infCoords]
    by_cases hL : leftInv (leftInvOf Ψ) Ψ = true
    · rw [if_pos hL]
      exact ⟨hK4, hdlen, hvd, hL, rfl, rfl, rfl, rfl⟩
    rw [if_neg hL]
    obtain ⟨c, hc⟩ := kerVec_some hΨlen (by simpa using hL)
    rw [hc]
    dsimp only
    obtain ⟨hc0, hker⟩ := kerVec_spec hc
    obtain ⟨hk, hck, hpiv⟩ := pivot_spec c hc0 d
    set k := pivot C.n c d
    set N' := colUpd C.n N c d k
    have hK4' := k4_step C.n c d k N S hk hck hK4
    have hne' := cols_ne_zero hv hK4'
    obtain ⟨hval', -⟩ := valid_colUpd hs hm hD hvd c k hk hpiv
    have hprog := progress hs hm hD hS hW hP hm0 N hne d hvd c k hk hpiv hker
    have hk1 : d.getD k 0 + 1 ≤ hi := valid_le_bnd hs hm hD hS hW (colN N' C.n k) (hne' k hk) _ hprog
    have hbd' : ∀ j < C.n, lo ≤ d.getD j 0 ∧ d.getD j 0 ≤ hi := fun j hj =>
      ⟨(hbd j hj).1.trans (hex j hj).1, (hex j hj).2.1⟩
    refine ih N' _ d hK4' hdlen hval' hbd' ?_
    -- `Φ` decreases
    have hex' : ∀ j < C.n, d.getD j 0 ≤ (reads C W mD.inf N' d lo hi).getD j 0 ∧
        ((reads C W mD.inf N' d lo hi).getD j 0 ≤ hi) ∧
        ∀ i, (reads C W mD.inf N' d lo hi).getD j 0 < i → i ≤ hi → ¬ inL D (colElt C N' j i) := fun j hj => by
      rw [reads_getD C W mD.inf N' d lo hi j hj]
      obtain ⟨a1, a2, -, a4⟩ := readD_exact hs hm hD hS hW hP hm0 N' hne' d hdlen hval' lo hi j hj
        (hbd' j hj).1 (hbd' j hj).2
      exact ⟨a1, a2, a4⟩
    have hkk : d.getD k 0 + 1 ≤ (reads C W mD.inf N' d lo hi).getD k 0 := by
      by_contra hlt
      push Not at hlt
      exact (hex' k hk).2.2 _ (by omega) hk1 hprog
    have hlt : phiM C.n hi (reads C W mD.inf N' d lo hi) < phiM C.n hi d := by
      unfold phiM
      refine Finset.sum_lt_sum (fun j hj => ?_) ⟨k, Finset.mem_range.2 hk, ?_⟩
      · have := (hex' j (Finset.mem_range.1 hj)).1; omega
      · have := (hex' k hk).2.1; omega
    have hdd : phiM C.n hi d = phiM C.n hi (reads C W mD.inf N d₀ lo hi) := rfl
    omega

include hs hm hD hS hW hP hm0 in
/-- **`lcG1` exits through `leftInv`** with K4, valid reads and K6. -/
theorem good_lcG1 (hv : C.low.length = C.n) : Good C W mD.inf D (lcG1 C W mD) := by
  set lo : ℤ := -((C.n * C.infExp : ℕ) : ℤ)
  set hi := bnd C mD.inf with hhi
  have hhi0 : 0 ≤ hi := by
    simp only [hhi, bnd]; exact Int.ediv_nonneg (mul_nonneg (by positivity) (le_max_left _ _)) (by positivity)
  have hlohi : lo ≤ hi := by simp only [lo]; omega
  have hD0 : ∀ w : InfPlace C, 0 ≤ D (.inr w) := fun w => by
    obtain ⟨k, hk, hDk, -⟩ := inf_data hs hm hD w
    rw [hDk]; exact hm0 k hk
  have hK4 : Risch.GC.K.toMat (mmul (mid C.n : Mat) (mid C.n) C.n C.n C.n) C.n = 1 := by
    rw [Risch.GC.K.toMat_mmul, Risch.GC.K.toMat_mid, one_mul]
  have hst := valid_start (C := C) hD0
  unfold lcG1
  refine g1Loop_good hs hm hD hS hW hP hm0 hv lo hlohi _ _ _ _ hK4 (by simp) hst (fun j hj => ?_) ?_
  · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt hj, Option.getD_some]; exact ⟨le_rfl, hlohi⟩
  · -- every read is `≥ lo`
    have hterm : ∀ j < C.n, (hi - (reads C W mD.inf (mid C.n) (List.replicate C.n lo) lo hi).getD j 0).toNat ≤
        hi.toNat + C.n * C.infExp := fun j hj => by
      rw [reads_getD _ _ _ _ _ _ _ j hj, readD_eq]
      have := (readD_spec (memCol C W mD.inf (mid C.n) (List.replicate C.n lo) j) lo hi hlohi).1
      simp only [lo] at this ⊢
      omega
    unfold phiM
    calc _ ≤ ∑ j ∈ Finset.range C.n, (hi.toNat + C.n * C.infExp) :=
          Finset.sum_le_sum fun j hj => hterm j (Finset.mem_range.1 hj)
      _ = C.n * (hi.toNat + C.n * C.infExp) := by simp
      _ < _ := Nat.lt_succ_self _

end Term

/-! ### `LSpec` at the exit -/

section Spec

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {W : FibreW} {mD : Mults}
  (hs : SuppFacts C (powB C.n) (mcPow C) (biInf C) (mcInf C) ⟨[], W⟩) (hm : checkMults ⟨[], W⟩ mD = true)
  {D : Divisor C} (hD : ⇑D = wdivFun C ⟨[], W⟩ mD)
  (hS : kumSqf C = true) {P : ℕ} (hW : W = fibreInfAt3 C P) (hP : precD C mD ≤ P)
  (hm0 : ∀ k < W.places.length, 0 ≤ mD.inf.getD k 0)

lemma piPow_nil (ex : List ℕ) : piPow ([] : List PQ) ex = 1 := by simp [piPow]

include hs hm hD hS hW hP hm0 in
/-- **`LSpec` from the exit's facts** (claim 5 as restated, §11aj: K4, K2∞, K6 and `checkMults`, with the basis facts
from `checkC01`). -/
theorem lspec_of_good (hv : C.low.length = C.n) {lc : LCert} (hg : Good C W mD.inf D lc) :
    LSpec C (powB C.n) (mcPow C) (biInf C) (mcInf C) ⟨[], W⟩ mD lc := by
  obtain ⟨hK4, hdlen, hval, hK6, hdx, hhx, hgx, hL⟩ := hg
  have hne := cols_ne_zero hv hK4
  have hpi : ∀ ex, piPow ((([] : List FibreW)).map (·.π)) ex = 1 := fun ex => by simp [piPow]
  have hmid : ((mid C.n : Mat).map (·.map ((1 : PQ) * 1 * ·))) = mid C.n := by simp
  refine ⟨hs, hm, hdlen, ?_, fun k hk => absurd hk (by simp), fun k hk => absurd hk (by simp), ?_, ?_,
    by simp [hgx], by simp [hL], by simp [hdx], by simp [hhx]⟩
  · show meq _ ((mid C.n).map (·.map (piPow ((([] : List FibreW)).map (·.π)) lc.hexp *
      piPow ((([] : List FibreW)).map (·.π)) lc.dexp * ·))) C.n C.n = true
    rw [hpi, hpi, hmid]
    exact meq_of_toMat C.n (hK4.trans (Risch.GC.K.toMat_mid C.n).symm)
  · show (W.places.zip mD.inf).all (fun wm =>
      (infCoords C (powB C.n) lc.N (piPow ((([] : List FibreW)).map (·.π)) lc.dexp) lc.d).2.all fun a =>
        memInf C (infCoords C (powB C.n) lc.N (piPow ((([] : List FibreW)).map (·.π)) lc.dexp) lc.d).1 wm.1 wm.2 a)
          = true
    rw [hpi]
    have hcol : ∀ j < C.n, memCol C W mD.inf lc.N lc.d j (lc.d.getD j 0) = true := fun j hj => by
      have hset : lc.d.set j (lc.d.getD j 0) = lc.d := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
          List.set_getElem_self]
      refine (memCol_iff_inL hs hm hD lc.N lc.d hdlen j hj _ ?_).2 (hval j hj)
      rw [hset]; exact prec_of_valid hs hm hD hS hW hP hm0 lc.N lc.d hne hval
    rw [List.all_eq_true]
    intro wm hwm
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
    have hjn : j < C.n := by simpa [infCoords] using hj
    have h := hcol j hjn
    unfold memCol at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.set_getElem_self, List.all_eq_true] at h
    have := h wm hwm
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
  · show leftInv lc.Linf (psiInf C (infCoords C (powB C.n) lc.N (piPow ((([] : List FibreW)).map (·.π)) lc.dexp)
      lc.d).1 (infCoords C (powB C.n) lc.N (piPow ((([] : List FibreW)).map (·.π)) lc.dexp) lc.d).2 W mD.inf) = true
    rw [hpi]; exact hK6

include hs hm hD hS hW hP hm0 in
/-- **`LSpec` for `lcG1`** on `⟨[], fibreInfAt3 C P⟩`, `P ≥ P(D∞)`. -/
theorem lspec_lcG1 (hv : C.low.length = C.n) :
    LSpec C (powB C.n) (mcPow C) (biInf C) (mcInf C) ⟨[], W⟩ mD (lcG1 C W mD) :=
  lspec_of_good hs hm hD hS hW hP hm0 hv (good_lcG1 hs hm hD hS hW hP hm0 hv)

end Spec

end Risch.AlgC.M3
