import Risch.GC.C2.FibreC2
import Risch.GC.C2.ThetaSmooth
import Risch.AlgC.M4.P6.SuppFactsP

/-!
# ADR 0065 C2: the fibre producer over a finite `π` and its totality (P3′–P4′ assembled)

* `checkFibre_fibreP_loc`, `fibreP_ys`: M4's fibre producer under local smoothness (its places pass, with at least `N`
  coefficients each).
* **`fibreC2`**: the θ search (`thetaAt`), M4's fibre on the θ-model at precision `NC + 1`, transported (`fibreTr`);
  `NC` from the fibre's largest ramification index (`emaxOf`, `fibreP_e_le`; amendment D, G1) and from the
  valuations `v_π` of `N(F_y)` and `D` (`precK`; amendment F), except over `π = x`, which keeps the degrees.
* **`checkFibre_fibreC2`**: it always passes `checkFibreK` on `C` through C1's basis.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Risch.GC Risch.GC.K CompPoly Polynomial Risch.AlgC.M4.P6
open Risch.AlgC (IrrCertSystem FactorDeliverable)

local notation "tp" => CPolynomial.toPoly

variable {W : Type} [Inhabited W]

/-- M4's `checkFibre_fibreP` under local smoothness. -/
theorem checkFibre_fibreP_loc (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (D : Curve ℚ)
    [Fact (Irreducible D.toPolyK)] (hn : 2 ≤ D.n) (π : PQ) (hloc : LocSmooth D π) (hπm : π.leadingCoeff = 1)
    (hπirr : Irreducible (tp π)) (N : ℕ) :
    Risch.GC.K.checkFibreK S D (powBK D.n) (fibreP F S D π N) = true := by
  unfold fibreP
  split_ifs with h1
  · exact checkFibre_fibreQP S D hn π hloc hπm hπirr h1 N
  · have h2 : 2 ≤ π.natDegree := by omega
    have hchk : Risch.NumField.checkIrrZ π (Risch.AlgC.zcertOf π) = true := Risch.AlgC.zcertOf_complete π hπm hπirr
    unfold fibreNFP
    rw [dif_pos ⟨h2, hchk⟩]
    haveI := Risch.NumField.fact_irreducible_of_checkIrrZ π h2 (Risch.AlgC.zcertOf π) hchk
    exact checkFibre_NFP_core S D hn π hloc hπm hπirr (Risch.NumField.nfParams_poly π h2 hπm) rfl
      (F (Risch.NumField.nfParams π h2)) N

/-- M4's places carry at least `N` coefficients. -/
theorem fibreP_ys (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (D : Curve ℚ)
    [Fact (Irreducible D.toPolyK)] (hn : 2 ≤ D.n) (π : PQ) (hloc : LocSmooth D π) (hπm : π.leadingCoeff = 1)
    (hπirr : Irreducible (tp π)) (N : ℕ) : ∀ w ∈ (fibreP F S D π N).places, N ≤ w.ys.length := by
  intro w hw
  unfold fibreP at hw
  split_ifs at hw with h1
  · simp only [fibreQP, List.mem_map] at hw
    obtain ⟨ge, hge, rfl⟩ := hw
    exact (checkPlace_placeQP S D hn π hloc hπm hπirr h1 N ge hge).2
  · have h2 : 2 ≤ π.natDegree := by omega
    have hchk : Risch.NumField.checkIrrZ π (Risch.AlgC.zcertOf π) = true := Risch.AlgC.zcertOf_complete π hπm hπirr
    unfold fibreNFP at hw
    rw [dif_pos ⟨h2, hchk⟩] at hw
    haveI := Risch.NumField.fact_irreducible_of_checkIrrZ π h2 (Risch.AlgC.zcertOf π) hchk
    simp only [List.mem_map] at hw
    obtain ⟨ge, hge, rfl⟩ := hw
    exact (checkPlace_placeNFP S D hn π hloc hπm hπirr (Risch.NumField.nfParams_poly π h2 hπm) rfl
      (F (Risch.NumField.nfParams π h2)) N ge hge).2

/-- In a checked fibre every ramification index is at most `n`. -/
lemma e_le_of_checkFibreK {K : Type} [Field K] [DecidableEq K] (S : IrrCertSystem K W) (D : Curve K)
    (B' : OrderBasis K) (fw : Risch.GC.K.FibreWK K W) (h : Risch.GC.K.checkFibreK S D B' fw = true) :
    ∀ w ∈ fw.places, w.e ≤ D.n := by
  intro w hw
  simp only [Risch.GC.K.checkFibreK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hA, hSum⟩, -⟩, -⟩ := h
  obtain ⟨hp, hmod⟩ := hA w hw
  have hpc := hp
  simp only [Risch.GC.K.checkPlaceK, Bool.and_eq_true, beq_iff_eq] at hpc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hcπ⟩, hcμ⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hpc
  have hπpos : 0 < fw.π.natDegree := by
    rw [CPolynomial.natDegree_toPoly]; exact (S.sound _ _ hcπ).natDegree_pos
  have hμpos : 0 < w.μ.natDegree := by
    rw [CPolynomial.natDegree_toPoly]; exact (S.sound _ _ hcμ).natDegree_pos
  have hq : 1 ≤ w.μ.natDegree / fw.π.natDegree := by
    have hdvd : fw.π.natDegree ∣ w.μ.natDegree := Nat.dvd_of_mod_eq_zero hmod
    exact (Nat.one_le_div_iff hπpos).2 (Nat.le_of_dvd hμpos hdvd)
  have hle : w.e * (w.μ.natDegree / fw.π.natDegree) ≤ D.n := by
    rw [← hSum]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨w, hw, rfl⟩)
  calc w.e = w.e * 1 := (mul_one _).symm
    _ ≤ w.e * (w.μ.natDegree / fw.π.natDegree) := Nat.mul_le_mul_left _ hq
    _ ≤ D.n := hle

/-- The largest multiplicity among the factors `fibreP` uses for the fibre over `π` (at least 1): `factorQ`'s over a
linear `π`, the number field's factorization otherwise (ADR 0065 amendment D, G1). -/
def emaxOf (F : FactorDeliverable) (D : Curve ℚ) (π : PQ) : ℕ :=
  if π.natDegree ≤ 1 then ((Risch.AlgC.factorQ (fibAtQ D (-π.coeff 0))).map (·.2)).foldl max 1
  else if h : 2 ≤ π.natDegree ∧ Risch.NumField.checkIrrZ π (Risch.AlgC.zcertOf π) = true then
    haveI := Risch.NumField.fact_irreducible_of_checkIrrZ π h.1 (Risch.AlgC.zcertOf π) h.2
    (((F (Risch.NumField.nfParams π h.1)).factor (fibAtNF (P := Risch.NumField.nfParams π h.1) D)).map (·.2)).foldl
      max 1
  else 1

lemma le_foldl_max_init (l : List ℕ) (b : ℕ) : b ≤ l.foldl max b := by
  induction l generalizing b with
  | nil => exact le_rfl
  | cons x t ih => exact le_trans (le_max_left b x) (ih _)

lemma le_foldl_max_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) (b : ℕ) : a ≤ l.foldl max b := by
  induction l generalizing b with
  | nil => simp at h
  | cons x t ih =>
    rcases List.mem_cons.1 h with rfl | ht
    · exact le_trans (le_max_right b a) (le_foldl_max_init t _)
    · exact ih ht _

/-- **G1.** Every place of `fibreP` has `e ≤ emaxOf`: both branches build each place with its factor's
multiplicity. -/
lemma fibreP_e_le (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (D : Curve ℚ) (π : PQ) (N : ℕ) :
    ∀ w ∈ (fibreP F S D π N).places, w.e ≤ emaxOf F D π := by
  intro w hw
  unfold fibreP at hw
  unfold emaxOf
  split_ifs at hw ⊢ with h1 h2
  · simp only [fibreQP, List.mem_map] at hw
    obtain ⟨ge, hge, rfl⟩ := hw
    have he : (placeQP S D π N ge).e = ge.2 := by unfold placeQP; split_ifs <;> rfl
    rw [he]
    exact le_foldl_max_of_mem (List.mem_map_of_mem hge) 1
  · simp only [fibreNFP, h2, and_self, dite_true, List.mem_map] at hw
    obtain ⟨ge, hge, rfl⟩ := hw
    exact le_foldl_max_of_mem (List.mem_map_of_mem (f := fun x => x.2) hge) 1
  · simp [fibreNFP, h2] at hw

/-- The precision's `k` (`NC = e_max·k + 3`; ADR 0065 amendment F): `v_π(N(F_y)) + v_π(D)`, except over `π = x`,
where it stays `deg N(F_y) + deg D` (decision (α′): the fibre at infinity, always over `x` on `C.atInf`, keeps today's
precision, and with it C4's readings there). -/
def precK (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ) (π : PQ) : ℕ :=
  if π = CPolynomial.X then (normFyE C B mc).natDegree + (denExcept B C.n C.n).natDegree
  else vpi π (normFyE C B mc) + vpi π (denExcept B C.n C.n)

lemma vpi_le_precK_N (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ) (π : PQ) :
    vpi π (normFyE C B mc) + vpi π (denExcept B C.n C.n) ≤ precK C B mc π := by
  unfold precK
  split_ifs with h
  · have hX : 0 < (tp π).natDegree := by rw [h, CPolynomial.X_toPoly, Polynomial.natDegree_X]; exact one_pos
    have h1 := vpi_le_natDegree (π := π) (P := normFyE C B mc) hX
    have h2 := vpi_le_natDegree (π := π) (P := denExcept B C.n C.n) hX
    simp only [CPolynomial.natDegree_toPoly] at h1 h2 ⊢
    omega
  · exact le_rfl

/-- **The fibre producer over a finite `π`** (θ search; M4 on the θ-model; transport). The precision is the
transport's need at the fibre's largest ramification index, by valuations (`precK`; amendment D, G1, then amendment
F: it was `C.n` in place of `emaxOf`, then `deg` in place of `v_π`). -/
def fibreC2 (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ)
    (π : PQ) : Risch.GC.K.FibreWK ℚ W :=
  match thetaAt C.n mc π with
  | none => ⟨π, [], []⟩
  | some u =>
    let NC := emaxOf F (thetaCurve C.n mc u) π * precK C B mc π + 3
    fibreTr C B mc u (fibreP F S (thetaCurve C.n mc u) π (NC + 1)) NC

/-- `fibreC2` with the fibre's factorization done once (amendment D, G1b): `emaxOf` and `fibreP` factor the same
polynomial; here the factor list gives both the precision and the places. Equal to `fibreC2` (`fibreC2_eq_F`). -/
def fibreC2F (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ)
    (π : PQ) : Risch.GC.K.FibreWK ℚ W :=
  match thetaAt C.n mc π with
  | none => ⟨π, [], []⟩
  | some u =>
    let k := precK C B mc π
    if π.natDegree ≤ 1 then
      let gs := Risch.AlgC.factorQ (fibAtQ (thetaCurve C.n mc u) (-π.coeff 0))
      let NC := (gs.map (·.2)).foldl max 1 * k + 3
      fibreTr C B mc u ⟨π, gs.map (placeQP S (thetaCurve C.n mc u) π (NC + 1)),
        Risch.AlgC.M1.sepsOf (gs.map fun ge => Risch.AlgC.M1.coordsQ (thetaCurve C.n mc u).n ge.1)⟩ NC
    else if h : 2 ≤ π.natDegree ∧ Risch.NumField.checkIrrZ π (Risch.AlgC.zcertOf π) = true then
      haveI := Risch.NumField.fact_irreducible_of_checkIrrZ π h.1 (Risch.AlgC.zcertOf π) h.2
      let gs := (F (Risch.NumField.nfParams π h.1)).factor
        (fibAtNF (P := Risch.NumField.nfParams π h.1) (thetaCurve C.n mc u))
      let NC := (gs.map (·.2)).foldl max 1 * k + 3
      fibreTr C B mc u ⟨π, gs.map (placeNFP S (thetaCurve C.n mc u) π (NC + 1)),
        Risch.AlgC.M1.sepsOf (gs.map fun ge => Risch.AlgC.M1.coordsNF (thetaCurve C.n mc u).n ge.1)⟩ NC
    else fibreTr C B mc u ⟨π, [], []⟩ (1 * k + 3)

/-- **G1b.** Compiled code runs `fibreC2F` for `fibreC2`; proofs keep `fibreC2`. -/
@[csimp] theorem fibreC2_eq_F : @fibreC2 = @fibreC2F := by
  funext W F S C B mc π
  unfold fibreC2 fibreC2F
  split
  · rfl
  · simp only [emaxOf, fibreP, fibreQP, fibreNFP]
    split_ifs <;> rfl

/-- **C2 at a finite fibre: the producer's fibre always passes `checkFibreK`.** -/
theorem checkFibre_fibreC2 (F : FactorDeliverable) (S : IrrCertSystem ℚ W) {C : Curve ℚ}
    [Fact (Irreducible C.toPolyK)] {B : OrderBasis ℚ} {mc : MaxCert ℚ} (hB : checkMax C B mc = true)
    (hmax : Risch.GC.K.BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) (π : PQ)
    (hπm : π.leadingCoeff = 1) (hπi : Irreducible (tp π)) :
    Risch.GC.K.checkFibreK S C B (fibreC2 F S C B mc π) = true := by
  have hπm' : (tp π).Monic := Risch.GC.K.monic_of_lc hπm
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (thetaAt_isSome hmax hspan hπm' hπi)
  have hok := thetaOK_of_thetaAt hu
  have hd : thetaDet C.n mc u ≠ 0 := by
    intro h0; have := (thetaOK_iff hmax hspan hπm' u).1 hok
    rw [← toPoly_thetaDet hmax hspan, h0, CPolynomial.toPoly_zero] at this; exact this (Ideal.zero_mem _)
  have : Fact (Irreducible (thetaCurve C.n mc u).toPolyK) := ⟨thetaCurve_irreducible hmax hspan u hd⟩
  have hn : 2 ≤ (thetaCurve C.n mc u).n := hmax.order.valid.2
  have hloc := thetaCurve_locSmooth hmax hspan hπm' hπi u hok
  set NC := emaxOf F (thetaCurve C.n mc u) π * precK C B mc π + 3
  set fw := fibreP F S (thetaCurve C.n mc u) π (NC + 1)
  have hθ := checkFibre_fibreP_loc F S (thetaCurve C.n mc u) hn π hloc hπm hπi (NC + 1)
  have hfπ : fw.π = π := by
    simp only [fw, fibreP, fibreQP, fibreNFP]
    split_ifs <;> rfl
  unfold fibreC2
  rw [hu]
  refine checkFibreK_fibreTr S hB hmax hspan hπm' hπi u hok fw hfπ hθ NC
    (fun w hw => fibreP_ys F S _ hn π hloc hπm hπi (NC + 1) w hw) (fun w hw => ?_)
  have he := fibreP_e_le F S (thetaCurve C.n mc u) π (NC + 1) w hw
  have hk := vpi_le_precK_N C B mc π
  have : w.e * (vpi π (normFyE C B mc) + vpi π (denExcept B C.n C.n)) ≤
      emaxOf F (thetaCurve C.n mc u) π * precK C B mc π :=
    Nat.mul_le_mul he hk
  omega

end Risch.GC.C2
