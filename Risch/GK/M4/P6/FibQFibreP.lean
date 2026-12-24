import Risch.AlgC.M4.P6.FibQFibreP
import Risch.GK.M4.P6.FibQPlaceP
import Risch.Algebraic.Generic.AlgC.M4.P6.FibQFibreP
import Risch.Algebraic.Generic.AlgC.M4.P6.PlaceMainP
import Risch.Algebraic.Generic.AlgC.M4.P6.PlaceProdP
import Risch.Algebraic.Generic.G5.K.PlaceWit

/-!
# ADR 0065 GK group 3 (over a field `K`): the fibres over `π = x − a` pass `checkFibreK`

Ported from `Risch/AlgC/M4/P6/FibQFibreP.lean` (ADR 0065 §28.49, route R), with a constant field `K` for `ℚ` and any
`F : FactorSystem K` for `factorQ`; same proofs. Reused generic twins: `sepOKK`, `checkFibreK_of_parts'`,
`two_le_sum`, `liftYs`, `ysP`, `precP`. The ℚ file is unchanged. Its original description follows.

- `readings_of`: at a witness with `e ≥ 1`, an element `Σ vₖ(x)yᵏ` is read with denominator order `0` and numerator
  order `≥ 1` or `0` according to its value `Σ vₖ(α)ηᵏ`;
- **`checkFibre_fibreQP`**: the degree sum `Σ eᵢ·deg gᵢ = n`, the separators (the factors' coordinates: a factor
  vanishes at its own place and not at another's), and `checkPlace_placeQP`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M4.P6

open Polynomial CompPoly Risch.GC Risch.GC.K
open Risch.AlgC.M4.P6 (placeP liftYs ysP precP sepOKK checkFibreK_of_parts' two_le_sum cc_aeval lget_take' lget_append_lt)
open Risch.AlgC (IrrCertSystem FactorSystem)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]

section Readings


/-- **The readings of `Σ vₖ(x)yᵏ` at a witness** (power basis, `e ≥ 1`): the denominator has order `0`; the numerator
has order `≥ 1` if the value `Σ vₖ(α)·y₀ᵏ` vanishes, and `0` otherwise. -/
lemma readings_of (D : Curve K) [Fact (Irreducible D.toPolyK)] (w : PlaceWK K W) [Fact (Irreducible (tp w.μ))]
    (hμm : (tp w.μ).Monic) (he : 1 ≤ w.e) (hL : 1 ≤ w.ys.length) (v : List (Poly K)) :
    let T := max (w.M + 1) (w.ys.length + 1)
    let val := ∑ k ∈ Finset.range D.n, aeval (Risch.GC.K.ev w.μ w.α) (tp (lget v k)) * Risch.GC.K.ev w.μ (lget w.ys 0) ^ k
    sord w.μ T (w.elemSeries D (powBK D.n) T v).2 = 0 ∧
      (val = 0 → 1 ≤ sord w.μ T (w.elemSeries D (powBK D.n) T v).1) ∧
      (val ≠ 0 → sord w.μ T (w.elemSeries D (powBK D.n) T v).1 = 0) := by
  intro T val
  have hT1 : 1 ≤ T := le_max_of_le_right (by omega)
  have hd : Risch.GC.K.Approx w.μ T (w.elemSeries D (powBK D.n) T v).2 1 := by
    have := Risch.GC.K.approx_elem_den (C := D) (B := powBK D.n) (w := w) hμm T v
    rwa [Risch.GC.K.denExcept_powB, CPolynomial.toPoly_one, map_one] at this
  have hn : Risch.GC.K.Approx w.μ 1 (w.elemSeries D (powBK D.n) T v).1
      (∑ i ∈ Finset.range D.n, aeval (Risch.GC.K.xPS w) (tp (lget (numPolyL (powBK D.n) D.n v) i)) * Risch.GC.K.yPS w ^ i) :=
    Risch.GC.K.approx_elem_num (C := D) (B := powBK D.n) (w := w) hμm hT1 (fun k hk => by rw [Risch.GC.K.yPS, PowerSeries.coeff_mk]) v
  have hval : PowerSeries.coeff 0 (∑ i ∈ Finset.range D.n,
      aeval (Risch.GC.K.xPS w) (tp (lget (numPolyL (powBK D.n) D.n v) i)) * Risch.GC.K.yPS w ^ i) = val := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Risch.GC.K.lget_numPolyL_powB _ _ _ (Finset.mem_range.1 hk), PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      map_pow]
    erw [cc_aeval, Risch.GC.K.constantCoeff_xPS he]
    congr 2
  refine ⟨Risch.G5.K.sord_eq_of_coeff (Risch.GC.K.monic_of_lc (by rw [CPolynomial.leadingCoeff_toPoly]; exact hμm.leadingCoeff))
      hd (fun j hj => absurd hj (Nat.not_lt_zero _)) (by simp) (by omega) (by omega), fun h0 => ?_, fun h0 => ?_⟩
  · exact Risch.G5.K.le_sord_of_coeff (Risch.GC.K.monic_of_lc (by rw [CPolynomial.leadingCoeff_toPoly]; exact hμm.leadingCoeff))
      hn (fun j hj => by obtain rfl : j = 0 := (by omega); rw [hval]; exact h0) le_rfl hT1
  · exact Risch.G5.K.sord_eq_of_coeff (Risch.GC.K.monic_of_lc (by rw [CPolynomial.leadingCoeff_toPoly]; exact hμm.leadingCoeff))
      hn (fun j hj => absurd hj (Nat.not_lt_zero _)) (by rw [hval]; exact h0) one_pos (by omega)

end Readings

section FibreQ


lemma length_liftYs (C : Curve K) (μ α c dinv : (Poly K)) (e : ℕ) :
    ∀ k (l : List (Poly K)), (liftYs C μ α c dinv e k l).length = l.length + k := by
  intro k; induction k with
  | zero => intro l; rfl
  | succ k ih => intro l; show (liftYs C μ α c dinv e k _).length = _; rw [ih]; simp; omega

lemma lget_liftYs (C : Curve K) (μ α c dinv : (Poly K)) (e : ℕ) :
    ∀ k (l : List (Poly K)) i, i < l.length → lget (liftYs C μ α c dinv e k l) i = lget l i := by
  intro k; induction k with
  | zero => intro l i _; rfl
  | succ k ih =>
    intro l i hi
    show lget (liftYs C μ α c dinv e k _) i = _
    rw [ih _ i (by simp; omega), lget_append_lt hi]

/-- `placeP`'s fields. -/
lemma placeP_fields (S : IrrCertSystem K W) (C : Curve K) (π μ α η : (Poly K)) (e N : ℕ) (u r : List (Poly K)) :
    (placeP S C π μ α η e N u r).μ = μ ∧ (placeP S C π μ α η e N u r).α = α ∧
      (placeP S C π μ α η e N u r).e = e ∧ (placeP S C π μ α η e N u r).ys.length = precP e N ∧
      lget (placeP S C π μ α η e N u r).ys 0 = nred μ η := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · show (List.take (precP e N) (ysP C μ α η e N)).length = _
    rw [List.length_take, ysP, length_liftYs]; simp [precP]; omega
  · show lget (List.take (precP e N) (ysP C μ α η e N)) 0 = _
    rw [lget_take' (show 0 < precP e N by simp [precP]), ysP, lget_liftYs _ _ _ _ _ _ _ _ 0 (by simp)]
    rfl

/-- The value of a factor's coordinates. -/
lemma val_coordsQ {E : Type} [CommRing E] [Algebra K E] (n : ℕ) (g : (Poly K)) (hg : g.natDegree < n) (x y : E) :
    ∑ k ∈ Finset.range n, aeval x (tp (lget (Risch.GK.M1.coordsQ n g) k)) * y ^ k = ((tp g).map (algebraMap K E)).eval y := by
  rw [eval_map, eval₂_eq_sum_range' _ (by rw [← CPolynomial.natDegree_toPoly]; exact hg)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Risch.GK.M1.coordsQ, Risch.GC.K.lget_map_range _ (Finset.mem_range.1 hk),
    show tp (pCK (g.coeff k)) = Polynomial.C (g.coeff k) from CPolynomial.C_toPoly _, aeval_C,
    CPolynomial.coeff_toPoly]

lemma natDegree_prod_pow (gs : List ((Poly K) × ℕ)) (hgs : ∀ ge ∈ gs, Irreducible (tp ge.1)) :
    ((gs.map fun ge => tp ge.1 ^ ge.2).prod).natDegree = (gs.map fun ge => ge.2 * ge.1.natDegree).sum := by
  induction gs with
  | nil => simp
  | cons ge gs ih =>
    have h0 : tp ge.1 ≠ 0 := (hgs ge (List.mem_cons_self ..)).ne_zero
    have hrest : (gs.map fun ge => tp ge.1 ^ ge.2).prod ≠ 0 := by
      refine List.prod_ne_zero fun h => ?_
      obtain ⟨g', hg', he⟩ := List.mem_map.1 h
      exact pow_ne_zero _ (hgs g' (List.mem_cons_of_mem _ hg')).ne_zero he
    rw [List.map_cons, List.prod_cons, natDegree_mul (pow_ne_zero _ h0) hrest, natDegree_pow,
      ih fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'), List.map_cons, List.sum_cons,
      ← CPolynomial.natDegree_toPoly]

/-- **The fibre over `π = x − a` passes `checkFibreK`.** -/
theorem checkFibre_fibreQP (F : FactorSystem K) (S : IrrCertSystem K W) (D : Curve K) [Fact (Irreducible D.toPolyK)]
    (hn : 2 ≤ D.n) (π : (Poly K)) (hloc : LocSmooth D π)
    (hπm : π.leadingCoeff = 1) (hπirr : Irreducible (tp π)) (hπ1 : π.natDegree ≤ 1) (N : ℕ) :
    checkFibreK S D (powBK D.n) (fibreQP F S D π N) = true := by
  classical
  obtain ⟨hlin, hdπ⟩ := Risch.GK.M1.toPoly_lin hπm hπirr hπ1
  set a := -π.coeff 0 with ha
  have hf0 := fibAtQ_ne_zero D a
  obtain ⟨-, hnd, hgs⟩ := F.spec _ hf0
  have hfac := tp_factorQ F _ hf0
  set gs := F.factor (fibAtQ D a) with hgsdef
  have hsum0 : (gs.map fun ge => ge.2 * ge.1.natDegree).sum = D.n := by
    have := congrArg Polynomial.natDegree hfac
    rw [natDegree_C_mul (lc_ne_zero _ hf0), natDegree_prod_pow gs (fun ge hge => (hgs ge hge).2.1),
      natDegree_tp_fibAtQ] at this
    exact this.symm
  -- the places' fields
  have hfield : ∀ ge ∈ gs, (placeQP S D π N ge).e = ge.2 ∧
      (placeQP S D π N ge).μ.natDegree = ge.1.natDegree ∧ 2 ≤ (placeQP S D π N ge).ys.length := by
    intro ge hge
    have he1 := (hgs ge hge).2.2
    unfold placeQP
    split_ifs with hl
    · obtain ⟨-, hg1⟩ := Risch.GK.M1.toPoly_lin (hgs ge hge).1 (hgs ge hge).2.1 hl
      obtain ⟨h1, -, h3, h4, -⟩ := placeP_fields S D π π pXK (pCK (-ge.1.coeff 0)) ge.2 N
        (unifP D.n ge.2 π (Risch.GK.M1.coordsQ D.n ge.1)) ((List.range D.n).map fun i => if i = 0 then pXK else 0)
      exact ⟨h3, by rw [h1, hdπ, hg1], by rw [h4]; simp [precP]; omega⟩
    · obtain ⟨h1, -, h3, h4, -⟩ := placeP_fields S D π ge.1 (pCK a) pXK ge.2 N
        (unifP D.n ge.2 π (Risch.GK.M1.coordsQ D.n ge.1)) ((List.range D.n).map fun i => if i = 1 then 1 else 0)
      exact ⟨h3, by rw [h1], by rw [h4]; simp [precP]; omega⟩
  -- the value of a factor at a place: zero exactly at its own
  have hroot : ∀ ge ∈ gs, ∀ g' ∈ gs, ∀ (E : Type) [Field E] [Algebra K E] (η : E),
      ((tp ge.1).map (algebraMap K E)).eval η = 0 → (((tp g'.1).map (algebraMap K E)).eval η = 0 ↔ g'.1 = ge.1) := by
    intro ge hge g' hg' E _ _ η hη
    refine ⟨fun h => ?_, fun h => by rw [h]; exact hη⟩
    have hm : ∀ g : (Poly K), g.leadingCoeff = 1 → (tp g).Monic := fun g hg => by
      rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hg
    have h1 := minpoly.eq_of_irreducible_of_monic (hgs g' hg').2.1
      (by rwa [Polynomial.eval_map, ← Polynomial.aeval_def] at h) (hm _ (hgs g' hg').1)
    have h2 := minpoly.eq_of_irreducible_of_monic (hgs ge hge).2.1
      (by rwa [Polynomial.eval_map, ← Polynomial.aeval_def] at hη) (hm _ (hgs ge hge).1)
    exact CPolynomial.toPoly_injective (h1.trans h2.symm)
  have hwit : ∀ ge ∈ gs, Irreducible (tp (placeQP S D π N ge).μ) ∧ (tp (placeQP S D π N ge).μ).Monic ∧
      1 ≤ (placeQP S D π N ge).e := by
    intro ge hge
    have he1 := (hgs ge hge).2.2
    by_cases hl : ge.1.natDegree ≤ 1
    · have hw : placeQP S D π N ge = placeP S D π π pXK (pCK (-ge.1.coeff 0)) ge.2 N
          (unifP D.n ge.2 π (Risch.GK.M1.coordsQ D.n ge.1)) ((List.range D.n).map fun i => if i = 0 then pXK else 0) := if_pos hl
      rw [hw]
      exact ⟨hπirr, by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hπm, he1⟩
    · have hw : placeQP S D π N ge = placeP S D π ge.1 (pCK a) pXK ge.2 N
          (unifP D.n ge.2 π (Risch.GK.M1.coordsQ D.n ge.1)) ((List.range D.n).map fun i => if i = 1 then 1 else 0) := if_neg hl
      rw [hw]
      exact ⟨(hgs ge hge).2.1, by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact (hgs ge hge).1, he1⟩
  have hval : ∀ ge ∈ gs, ∀ g' ∈ gs, g'.1.natDegree < D.n →
      ((∑ k ∈ Finset.range D.n, aeval (Risch.GC.K.ev (placeQP S D π N ge).μ (placeQP S D π N ge).α)
        (tp (lget (Risch.GK.M1.coordsQ D.n g'.1) k)) *
          Risch.GC.K.ev (placeQP S D π N ge).μ (lget (placeQP S D π N ge).ys 0) ^ k) = 0 ↔ g'.1 = ge.1) := by
    intro ge hge g' hg' hdeg
    by_cases hl : ge.1.natDegree ≤ 1
    · obtain ⟨hglin, -⟩ := Risch.GK.M1.toPoly_lin (hgs ge hge).1 (hgs ge hge).2.1 hl
      have hw : placeQP S D π N ge = placeP S D π π pXK (pCK (-ge.1.coeff 0)) ge.2 N
          (unifP D.n ge.2 π (Risch.GK.M1.coordsQ D.n ge.1)) ((List.range D.n).map fun i => if i = 0 then pXK else 0) := if_pos hl
      rw [hw]
      have h5 := (placeP_fields S D π π pXK (pCK (-ge.1.coeff 0)) ge.2 N
        (unifP D.n ge.2 π (Risch.GK.M1.coordsQ D.n ge.1)) ((List.range D.n).map fun i => if i = 0 then pXK else 0)).2.2.2.2
      rw [h5]
      change (∑ k ∈ Finset.range D.n, aeval (Risch.GC.K.ev π pXK) (tp (lget (Risch.GK.M1.coordsQ D.n g'.1) k)) *
          Risch.GC.K.ev π (nred π (pCK (-ge.1.coeff 0))) ^ k) = 0 ↔ _
      have hπm' : (tp π).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hπm
      rw [val_coordsQ _ _ hdeg, Risch.GC.K.ev_nred hπm']
      haveI : Fact (Irreducible (tp π)) := ⟨hπirr⟩
      refine hroot ge hge g' hg' (Risch.GC.K.Kμ π) _ ?_
      rw [ev_pCQ, hglin]; simp
    · have hw : placeQP S D π N ge = placeP S D π ge.1 (pCK a) pXK ge.2 N
          (unifP D.n ge.2 π (Risch.GK.M1.coordsQ D.n ge.1)) ((List.range D.n).map fun i => if i = 1 then 1 else 0) := if_neg hl
      rw [hw]
      have h5 := (placeP_fields S D π ge.1 (pCK a) pXK ge.2 N
        (unifP D.n ge.2 π (Risch.GK.M1.coordsQ D.n ge.1)) ((List.range D.n).map fun i => if i = 1 then 1 else 0)).2.2.2.2
      rw [h5]
      haveI : Fact (Irreducible (tp ge.1)) := ⟨(hgs ge hge).2.1⟩
      change (∑ k ∈ Finset.range D.n, aeval (Risch.GC.K.ev ge.1 (pCK a)) (tp (lget (Risch.GK.M1.coordsQ D.n g'.1) k)) *
          Risch.GC.K.ev ge.1 (nred ge.1 pXK) ^ k) = 0 ↔ _
      have hgm' : (tp ge.1).Monic := by
        rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact (hgs ge hge).1
      rw [val_coordsQ _ _ hdeg, Risch.GC.K.ev_nred hgm']
      exact hroot ge hge g' hg' _ _ (eval_root_self ge.1)
  -- the assembly
  unfold fibreQP
  dsimp only
  rw [show Risch.GK.M1.sepsOf (gs.map fun ge => Risch.GK.M1.coordsQ D.n ge.1) =
    (Risch.GC.K.fibrePairs (gs.map fun ge => Risch.GK.M1.coordsQ D.n ge.1).length).map fun ij =>
      (gs.map fun ge => Risch.GK.M1.coordsQ D.n ge.1).getD ij.1 [] from rfl]
  refine checkFibreK_of_parts' S D (powBK D.n) π (gs.map (placeQP S D π N)) _ (by simp)
    (fun w hw => ?_) ?_ (fun i j hij hj => ?_)
  · obtain ⟨ge, hge, rfl⟩ := List.mem_map.1 hw
    exact ⟨(checkPlace_placeQP F S D hn π hloc hπm hπirr hπ1 N ge hge).1, by rw [hdπ]; exact Nat.mod_one _⟩
  · rw [List.map_map, hdπ, ← hsum0]
    congr 1
    exact List.map_congr_left fun ge hge => by
      simp only [Function.comp_apply, Nat.div_one]; rw [(hfield ge hge).1, (hfield ge hge).2.1]
  · have hjl : j < gs.length := by simpa using hj
    have hil : i < gs.length := by omega
    have hgi := List.getElem_mem hil
    have hgj := List.getElem_mem hjl
    have hdeg : gs[i].1.natDegree < D.n := by
      have h2 := two_le_sum (fun ge : (Poly K) × ℕ => ge.2 * ge.1.natDegree) gs i j hij hjl
      have h3 := (hgs _ hgj).2.1.natDegree_pos
      have h4 := (hgs _ hgj).2.2
      have h5 := (hgs _ hgi).2.2
      rw [hsum0] at h2
      rw [← CPolynomial.natDegree_toPoly] at h3
      nlinarith
    have hne : gs[i].1 ≠ gs[j].1 := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd (i := i) (j := j) (hi := by simpa using hil)
        (hj := by simpa using hjl)).1 (by simpa [List.getElem_map] using h)
      omega
    rw [List.getD_eq_getElem _ _ (by simpa using hil), List.getD_eq_getElem _ _ (by simpa using hjl),
      List.getD_eq_getElem _ _ (by simpa using hil)]
    simp only [List.getElem_map]
    obtain ⟨hfi, hmi, hei⟩ := hwit _ hgi
    obtain ⟨hfj, hmj, hej⟩ := hwit _ hgj
    have hvi := hval _ hgi _ hgi hdeg
    have hvj := hval _ hgj _ hgi hdeg
    haveI := Fact.mk hfi
    haveI := Fact.mk hfj
    have hLi := (hfield _ hgi).2.2
    have hLj := (hfield _ hgj).2.2
    obtain ⟨hdi, hzi, -⟩ := readings_of D _ hmi hei (by omega) (Risch.GK.M1.coordsQ D.n gs[i].1)
    obtain ⟨hdj, -, hnj⟩ := readings_of D _ hmj hej (by omega) (Risch.GK.M1.coordsQ D.n gs[i].1)
    refine ⟨by rw [hdi]; omega, by rw [hdi]; exact hzi ((hvi).2 rfl), by rw [hdj]; omega, by
      rw [hdj]; exact hnj (fun h => hne ((hvj).1 h))⟩

end FibreQ

end Risch.GK.M4.P6
