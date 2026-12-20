import Risch.G5.K.Det
import Risch.GC.K.Series
import Risch.GC.K.Bridge
import Risch.AlgC.M4.TopDefs
import Risch.G5.K.WFibre2
import Mathlib.LinearAlgebra.Lagrange
import CompPoly.Univariate.Lagrange

/-!
# ADR 0062 P2, I7: the coordinate norms of a witnessed divisor (§2.22)

* `charpoly_leftMulMatrix_eq_minpoly_pow`: multiplication by `a` on a finite extension `L/K` has characteristic
  polynomial `minpoly K a ^ [L : K(a)]` (block-diagonal in a tower basis).
* `charPolyK μ a` (computable): that polynomial on `K[t]/(μ)`, interpolated through `det(c·I − M_a)` at
  `c = 0, …, deg μ − 1`; `toPoly_charPolyK_eq`.
* `charpolyAt_of_check`: at a witnessed place, `charpolyAt` of `x` and `y` are `charPolyK μ α` and
  `charPolyK μ ys₀` (the residue field is `K[t]/(μ)` with `x ↦ α`, `y ↦ ys₀`).
* **I7** `toPoly_normXK`, `toPoly_normYK`: on a checked support, the computed norms are `normCoord` of the
  witnessed divisor.
-/

open Polynomial Matrix

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P2

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

theorem charmatrix_blockDiagonal {n o : Type*} [Fintype n] [DecidableEq n] [Fintype o] [DecidableEq o]
    (M : o → Matrix n n K) :
    charmatrix (blockDiagonal M) = blockDiagonal fun k => charmatrix (M k) := by
  ext ⟨i, k⟩ ⟨j, k'⟩
  by_cases hk : k = k'
  · subst hk
    by_cases hij : i = j
    · subst hij; simp [charmatrix_apply_eq]
    · rw [charmatrix_apply_ne _ _ _ (by simp [hij]), blockDiagonal_apply_eq, blockDiagonal_apply_eq,
        charmatrix_apply_ne _ _ _ hij]
  · rw [charmatrix_apply_ne _ _ _ (by simp [hk]), blockDiagonal_apply_ne _ _ _ hk,
      blockDiagonal_apply_ne _ _ _ hk]
    simp

theorem charpoly_blockDiagonal {n o : Type*} [Fintype n] [DecidableEq n] [Fintype o] [DecidableEq o]
    (M : o → Matrix n n K) : (blockDiagonal M).charpoly = ∏ k, (M k).charpoly := by
  rw [Matrix.charpoly, charmatrix_blockDiagonal, det_blockDiagonal]; rfl

/-- The characteristic polynomial of multiplication by `a` on a finite extension `L/K` is
`minpoly K a ^ [L : K(a)]`, in any basis. -/
theorem charpoly_leftMulMatrix_eq_minpoly_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L)
    (a : L) :
    (Algebra.leftMulMatrix b a).charpoly =
      minpoly K a ^ (Module.finrank K L / (minpoly K a).natDegree) := by
  classical
  have hint : IsIntegral K a := .of_finite K a
  set F := IntermediateField.adjoin K {a}
  let pb := IntermediateField.adjoin.powerBasis hint
  let c := Module.finBasis F L
  have h1 : (Algebra.leftMulMatrix b a).charpoly = (Algebra.lmul K L a).charpoly := by
    rw [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
  have h2 : (Algebra.leftMulMatrix (pb.basis.smulTower c) a).charpoly = (Algebra.lmul K L a).charpoly := by
    rw [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
  rw [h1, ← h2]
  have h3 : Algebra.leftMulMatrix (pb.basis.smulTower c) a =
      blockDiagonal fun _ => Algebra.leftMulMatrix pb.basis (IntermediateField.AdjoinSimple.gen K a) :=
    Algebra.smulTower_leftMulMatrix_algebraMap pb.basis c (IntermediateField.AdjoinSimple.gen K a)
  rw [h3, charpoly_blockDiagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hpbgen : pb.gen = IntermediateField.AdjoinSimple.gen K a := IntermediateField.adjoin.powerBasis_gen hint
  rw [← hpbgen, charpoly_leftMulMatrix, hpbgen, IntermediateField.minpoly_gen]
  congr 1
  have htow := Module.finrank_mul_finrank K F L
  rw [IntermediateField.adjoin.finrank hint] at htow
  have hpos : 0 < (minpoly K a).natDegree := minpoly.natDegree_pos hint
  rw [← htow, Nat.mul_div_cancel_left _ hpos]


/-! ## I7b: the computable multiplication matrix on `K[t]/μ`, and its characteristic polynomial -/

section Comp

open Risch.GC Risch.GC.K Risch.G5.K CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The matrix of multiplication by `a` on `K[t]/(μ)` in the basis `1, t, …, t^{k−1}` (`k = deg μ`), as rows:
entry `(i, j)` is the `i`-th coefficient of `a·tʲ mod μ`. -/
def mulMatK (μ a : Poly K) : List (List K) :=
  (List.range μ.natDegree).map fun i =>
    (List.range μ.natDegree).map fun j => (nred μ (a * pXK ^ j)).coeff i

/-- `c·I − M` for a square list matrix of size `k`. -/
def subScalK (k : ℕ) (c : K) (M : List (List K)) : List (List K) :=
  (List.range k).map fun i => (List.range k).map fun j =>
    (if i = j then c else 0) - sgetK (M.getD i []) j

/-- The characteristic polynomial of multiplication by `a` on `K[t]/(μ)`: monic of degree `k = deg μ`,
interpolated through its values `det(c·I − M)` at `c = 0, …, k − 1`. -/
def charPolyK (μ a : Poly K) : Poly K :=
  let k := μ.natDegree
  let M := mulMatK μ a
  pXK ^ k + CPolynomial.CLagrange.interpolate (Finset.range k) (fun i : ℕ => (i : K))
    (fun i => detK (subScalK k (i : K) M) - (i : K) ^ k)

lemma length_mulMatK (μ a : Poly K) : (mulMatK μ a).length = μ.natDegree := by simp [mulMatK]

lemma toMatK_mulMatK (μ a : Poly K) (i j : Fin μ.natDegree) :
    toMatK μ.natDegree (mulMatK μ a) i j = (nred μ (a * pXK ^ (j : ℕ))).coeff i := by
  simp [toMatK, mulMatK, sgetK, List.getD_eq_getElem?_getD]

lemma toMatK_subScalK (k : ℕ) (c : K) (M : List (List K)) :
    toMatK k (subScalK k c M) = Matrix.scalar (Fin k) c - toMatK k M := by
  ext i j
  simp only [toMatK, subScalK, Matrix.of_apply, sgetK, List.getD_eq_getElem?_getD, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply]
  simp [i.2, j.2, Fin.ext_iff]

lemma detK_subScalK (k : ℕ) (c : K) (M : List (List K)) :
    detK (subScalK k c M) = (Polynomial.eval c (toMatK k M).charpoly) := by
  rw [detK_eq_det_toMatK k _ (by simp [subScalK]) (by intro r hr; simp [subScalK] at hr; obtain ⟨_, _, rfl⟩ := hr; simp),
    toMatK_subScalK, Matrix.eval_charpoly]

/-- **I7b.** The computed characteristic polynomial is the characteristic polynomial of the matrix. -/
theorem toPoly_charPolyK (μ a : Poly K) :
    CPolynomial.toPoly (charPolyK μ a) = (toMatK μ.natDegree (mulMatK μ a)).charpoly := by
  classical
  set k := μ.natDegree
  set P := (toMatK k (mulMatK μ a)).charpoly
  have hmon : P.Monic := Matrix.charpoly_monic _
  have hdeg : P.natDegree = k := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hlt : (P - Polynomial.X ^ k).degree < ((Finset.range k).card : WithBot ℕ) := by
    rw [Finset.card_range]
    by_cases hk : k = 0
    · have : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon (hdeg.trans hk)
      rw [this, hk, pow_zero, sub_self, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have h1 := Polynomial.degree_sub_lt_left (p := P) (q := Polynomial.X ^ k)
        (by rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg])
        hmon.ne_zero (by rw [hmon.leadingCoeff, Polynomial.leadingCoeff_X_pow])
      rwa [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg] at h1
  have hinj : Set.InjOn (fun i : ℕ => (i : K)) (Finset.range k) :=
    fun a _ b _ h => Nat.cast_injective h
  have heq := Lagrange.eq_interpolate hinj hlt
  have hP : P = Polynomial.X ^ k + (P - Polynomial.X ^ k) := by ring
  rw [hP, heq]
  simp only [charPolyK, k]
  rw [CPolynomial.toPoly_add, CPolynomial.toPoly_pow, pXK, CPolynomial.X_toPoly, CPolynomial.CLagrange.cinterpolate_eq_interpolate]
  congr 2
  funext i
  rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, detK_subScalK]

end Comp

section Link

open Risch.GC Risch.GC.K Risch.G5.K CompPoly Polynomial

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The power basis `1, t, …, t^{k−1}` of `K[t]/(μ)`, indexed by `Fin μ.natDegree`. -/
noncomputable def powBasisK {μ : Poly K} (hμ : (CPolynomial.toPoly μ).Monic) :
    Module.Basis (Fin μ.natDegree) K (Kμ μ) :=
  (AdjoinRoot.powerBasis' hμ).basis.reindex (finCongr (CPolynomial.natDegree_toPoly μ).symm)

lemma toPoly_nredK {μ : Poly K} (hμ : (CPolynomial.toPoly μ).Monic) (a : Poly K) :
    CPolynomial.toPoly (nred μ a) = CPolynomial.toPoly a %ₘ CPolynomial.toPoly μ := by
  rw [nred, toPoly_mod_monic hμ, Polynomial.mod_def, hμ.leadingCoeff, inv_one, Polynomial.C_1, mul_one]

theorem toMatK_mulMatK_eq {μ : Poly K} (hμ : (CPolynomial.toPoly μ).Monic) (a : Poly K) :
    toMatK μ.natDegree (mulMatK μ a) = Algebra.leftMulMatrix (powBasisK hμ) (ev μ a) := by
  ext i j
  rw [toMatK_mulMatK, Algebra.leftMulMatrix_eq_repr_mul, powBasisK, Module.Basis.repr_reindex_apply,
    Module.Basis.reindex_apply, PowerBasis.coe_basis]
  simp only [AdjoinRoot.powerBasis'_gen]
  erw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  rw [Risch.GC.K.ev_apply, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul,
    AdjoinRoot.modByMonicHom_mk, CPolynomial.coeff_toPoly, toPoly_nredK hμ, CPolynomial.toPoly_mul,
    CPolynomial.toPoly_pow, pXK, CPolynomial.X_toPoly]
  rfl

/-- **I7b′.** The computed characteristic polynomial is `minpoly(ā)^{[K(t)/μ : K(ā)]}`. -/
theorem toPoly_charPolyK_eq {μ : Poly K} (hμ : (CPolynomial.toPoly μ).Monic)
    [Fact (Irreducible (CPolynomial.toPoly μ))] (a : Poly K) :
    CPolynomial.toPoly (charPolyK μ a) =
      minpoly K (ev μ a) ^ (Module.finrank K (Kμ μ) / (minpoly K (ev μ a)).natDegree) := by
  have : FiniteDimensional K (Kμ μ) := (powBasisK hμ).finiteDimensional_of_finite
  rw [toPoly_charPolyK, toMatK_mulMatK_eq hμ, charpoly_leftMulMatrix_eq_minpoly_pow]

end Link

section Witness

open Risch.GC.K Risch.G5.K CompPoly Polynomial IsDedekindDomain
open Risch.GC (Curve OrderBasis MaxCert lget)
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

omit [CharZero K] in
variable [PerfectField K] [Algebra.IsSeparable (RatFunc K) (Risch.GC.FF C)] in
/-- The residue field of a witnessed place is `K[t]/(μ)`, as a `K`-algebra, with `x ↦ α` and `y ↦ ys₀`. -/
theorem exists_resEquiv (hmax : BasisFacts C B mc) {π : Poly K} {w : PlaceWK K W}
    (h : checkPlaceK S C B π w = true) {v : HeightOneSpectrum (OC C)} (hv : PlaceIs C w v.asIdeal) :
    ∃ e : (OC C ⧸ v.asIdeal) ≃ₐ[K] Kμ w.μ,
      e (Ideal.Quotient.mk v.asIdeal (M4.xOC C)) = ev w.μ w.α ∧
      e (Ideal.Quotient.mk v.asIdeal (yOC C)) = ev w.μ (lget w.ys 0) := by
  have pc : PlaceCheck S C B π w := placeCheck_of h
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨ε, hε, hval⟩ := hv
  have hP : v.asIdeal = placeW hε := eq_placeW hmax pc hε hval
  let eL : (OC C ⧸ v.asIdeal) ≃+* Kμ w.μ :=
    (Ideal.quotEquivOfEq (hP.trans (ker_resW hε).symm)).trans
      (RingHom.quotientKerEquivOfSurjective (resW_surjective hε hmax pc))
  have heL : ∀ z : OC C, eL (Ideal.Quotient.mk v.asIdeal z) = resW hε z := fun z => rfl
  let e : (OC C ⧸ v.asIdeal) ≃ₐ[K] Kμ w.μ :=
    AlgEquiv.ofRingEquiv (f := eL) (fun a => by
      rw [IsScalarTower.algebraMap_apply K (OC C) (OC C ⧸ v.asIdeal), Ideal.Quotient.algebraMap_eq, heL,
        IsScalarTower.algebraMap_apply K K[X] (OC C), Polynomial.algebraMap_eq, resW_C hε pc])
  refine ⟨e, ?_, ?_⟩
  · change eL _ = _
    rw [heL, M4.xOC, RingHom.comp_apply, sigma_algebraMap, constantCoeff_rhoW pc.e_pos, ev2,
      Polynomial.eval₂_X]
  · change eL _ = _
    rw [heL, RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_sigma_yOC hε 0 (by have := pc.unif.1; omega)]

/-- **I7d.** At a witnessed place, `charpolyAt` of `x` and `y` are the computed characteristic polynomials of
`α` and `ys₀` on `K[t]/(μ)`. -/
theorem charpolyAt_of_check (hmax : BasisFacts C B mc) {π : Poly K} {w : PlaceWK K W}
    (h : checkPlaceK S C B π w = true) {v : HeightOneSpectrum (OC C)} (hv : PlaceIs C w v.asIdeal) :
    M4.charpolyAt C v (M4.xOC C) = CPolynomial.toPoly (charPolyK w.μ w.α) ∧
      M4.charpolyAt C v (yOC C) = CPolynomial.toPoly (charPolyK w.μ (lget w.ys 0)) := by
  have pc : PlaceCheck S C B π w := placeCheck_of h
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hμ : (CPolynomial.toPoly w.μ).Monic := monic_of_lc pc.μlc
  obtain ⟨e, hx, hy⟩ := exists_resEquiv hmax h hv
  have hfin : Module.finrank K (OC C ⧸ v.asIdeal) = Module.finrank K (Kμ w.μ) :=
    e.toLinearEquiv.finrank_eq
  refine ⟨?_, ?_⟩
  · rw [M4.charpolyAt, toPoly_charPolyK_eq hμ, ← hx, minpoly.algEquiv_eq, hfin]
  · rw [M4.charpolyAt, toPoly_charPolyK_eq hμ, ← hy, minpoly.algEquiv_eq, hfin]

end Witness

/-! ## I7e: the norm of a witnessed divisor -/

section Generic

/-- `((List.range n).map f).prod` as a `Finset` product. -/
lemma list_prod_map_range {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

/-- Reindexing a product of powers along an injective listing of the support. -/
lemma prod_support_eq {ι V M : Type*} [CommMonoid M] [DecidableEq V] (J : Finset ι) (f : ι → V)
    (hf : Set.InjOn f J) (m : ι → ℤ) (D : V →₀ ℤ) (hD : ∀ j ∈ J, D (f j) = m j)
    (hD0 : ∀ v, (∀ j ∈ J, f j ≠ v) → D v = 0) (g : V → M) :
    ∏ j ∈ J, g (f j) ^ (m j).toNat = ∏ v ∈ D.support, g v ^ (D v).toNat := by
  classical
  have hsub : D.support ⊆ J.image f := by
    intro v hv
    by_contra hno
    rw [Finset.mem_image] at hno
    exact (Finsupp.mem_support_iff.1 hv) (hD0 v fun j hj e => hno ⟨j, hj, e⟩)
  rw [Finset.prod_subset hsub (fun v _ hv => by
      rw [Finsupp.notMem_support_iff.1 hv]; simp), Finset.prod_image hf]
  exact (Finset.prod_congr rfl fun j hj => by rw [hD j hj])

end Generic

section Norm

open Risch.GC.K Risch.G5.K CompPoly Polynomial IsDedekindDomain
open Risch.GC (Curve OrderBasis MaxCert lget Mults)
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

/-- The witness at index `(k, i)` of a support. -/
def wAt (s : WSuppK K W) (k i : ℕ) : PlaceWK K W := (s.fins.getD k default).places.getD i default

/-- The multiplicity at index `(k, i)`. -/
def mAt (E : Mults) (k i : ℕ) : ℤ := (E.fin.getD k []).getD i 0

/-- **P2's coordinate norm (computable).** `Π (charpoly of c at the place)^{E}` over the listed finite places,
with `c` read off each witness by `rd` (`x`: `α`; `y`: `ys₀`). -/
def normRdK (rd : PlaceWK K W → Poly K) (s : WSuppK K W) (E : Mults) : Poly K :=
  ((List.range s.fins.length).map fun k =>
    ((List.range (s.fins.getD k default).places.length).map fun i =>
      charPolyK (wAt s k i).μ (rd (wAt s k i)) ^ (mAt E k i).toNat).prod).prod

/-- `x`'s norm. -/
def normXK (s : WSuppK K W) (E : Mults) : Poly K := normRdK (fun w => w.α) s E
/-- `y`'s norm. -/
def normYK (s : WSuppK K W) (E : Mults) : Poly K := normRdK (fun w => lget w.ys 0) s E

/-- The index set of a support's finite witnesses. -/
def idxS (s : WSuppK K W) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range s.fins.length).sigma fun k => Finset.range (s.fins.getD k default).places.length

lemma toPoly_normRdK (rd : PlaceWK K W → Poly K) (s : WSuppK K W) (E : Mults) :
    CPolynomial.toPoly (normRdK rd s E) =
      ∏ j ∈ idxS s, CPolynomial.toPoly (charPolyK (wAt s j.1 j.2).μ (rd (wAt s j.1 j.2))) ^ (mAt E j.1 j.2).toNat := by
  rw [normRdK, idxS, Finset.prod_sigma, ← CPolynomial.ringEquiv_apply, map_list_prod, List.map_map]
  simp only [Function.comp_def]
  rw [list_prod_map_range]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_list_prod, List.map_map]
  simp only [Function.comp_def]
  rw [list_prod_map_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow]; rfl

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
  {Bi : OrderBasis K} {mci : MaxCert K} {s : WSuppK K W}

lemma mem_idxS {s : WSuppK K W} {j : Σ _ : ℕ, ℕ} :
    j ∈ idxS s ↔ ∃ hk : j.1 < s.fins.length, j.2 < s.fins[j.1].places.length := by
  simp [idxS, List.getD_eq_getElem?_getD]
  constructor
  · rintro ⟨hk, hi⟩; refine ⟨hk, ?_⟩; simpa [List.getElem?_eq_getElem hk] using hi
  · rintro ⟨hk, hi⟩; refine ⟨hk, ?_⟩; simpa [List.getElem?_eq_getElem hk] using hi

lemma wAt_eq {s : WSuppK K W} {k i : ℕ} (hk : k < s.fins.length) (hi : i < s.fins[k].places.length) :
    wAt s k i = s.fins[k].places[i] := by
  simp [wAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hi]

lemma check_wAt (hs : SuppFacts S C B mc Bi mci s) {k i : ℕ} (hk : k < s.fins.length)
    (hi : i < s.fins[k].places.length) : checkPlaceK S C B s.fins[k].π (wAt s k i) = true := by
  rw [wAt_eq hk hi]
  exact (checkFibre_spec (hs.fibs _ (List.getElem_mem hk))).1 _ (List.getElem_mem hi)

lemma exists_place_wAt (hs : SuppFacts S C B mc Bi mci s) {k i : ℕ} (hk : k < s.fins.length)
    (hi : i < s.fins[k].places.length) :
    ∃ v : HeightOneSpectrum (OC C), PlaceIs C (wAt s k i) v.asIdeal := by
  have h := check_wAt hs hk hi
  obtain ⟨ε, hε, hval, hmaxl, hlo, -, -⟩ := placeOf_spec hs.fin _ h
  have hirr := S.sound _ _ (placeCheck_of h).πIrr
  refine ⟨⟨placeOf (wAt s k i) h, hmaxl.isPrime, ?_⟩, ε, hε, hval⟩
  intro hbot
  have := (Ideal.liesOver_iff _ _).1 hlo
  rw [hbot, Ideal.under_bot] at this
  exact (Ideal.span_singleton_eq_bot.not.2 hirr.ne_zero) this

/-- **I7e.** The computed norm of a witnessed divisor is `normCoord`, for any coordinate `c` whose
characteristic polynomial each witness computes (`hrd`). -/
theorem toPoly_normRdK_eq (hs : SuppFacts S C B mc Bi mci s) {E : Mults} (hm : checkMults s E = true)
    (D : Divisor C) (hD : ⇑D = wdivFun C s E) (rd : PlaceWK K W → Poly K) (c : OC C)
    (hrd : ∀ (k i : ℕ) (hk : k < s.fins.length), i < s.fins[k].places.length →
      ∀ v : HeightOneSpectrum (OC C), PlaceIs C (wAt s k i) v.asIdeal →
        M4.charpolyAt C v c = CPolynomial.toPoly (charPolyK (wAt s k i).μ (rd (wAt s k i)))) :
    CPolynomial.toPoly (normRdK rd s E) = M4.normCoord C D c := by
  classical
  rw [toPoly_normRdK]
  by_cases hne : Nonempty (HeightOneSpectrum (OC C))
  swap
  · have hJ : idxS s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨hk, hi⟩ := mem_idxS.1 hj
      obtain ⟨v, -⟩ := exists_place_wAt hs hk hi
      exact hne ⟨v⟩
    have hV : IsEmpty (HeightOneSpectrum (OC C)) := not_nonempty_iff.1 hne
    rw [hJ, Finset.prod_empty, M4.normCoord, Finset.eq_empty_of_isEmpty (D.support.preimage _ _),
      Finset.prod_empty]
  obtain ⟨v0⟩ := hne
  let f : (Σ _ : ℕ, ℕ) → HeightOneSpectrum (OC C) := fun j =>
    if h : ∃ v : HeightOneSpectrum (OC C), PlaceIs C (wAt s j.1 j.2) v.asIdeal then h.choose else v0
  have hf : ∀ j ∈ idxS s, PlaceIs C (wAt s j.1 j.2) (f j).asIdeal := by
    intro j hj
    obtain ⟨hk, hi⟩ := mem_idxS.1 hj
    have h := exists_place_wAt hs hk hi
    simp only [f, h, ↓reduceDIte]
    exact h.choose_spec
  -- a listed witness names its `f`
  have huniq : ∀ j ∈ idxS s, ∀ v : HeightOneSpectrum (OC C), PlaceIs C (wAt s j.1 j.2) v.asIdeal → f j = v := by
    intro j hj v hv
    obtain ⟨hk, hi⟩ := mem_idxS.1 hj
    exact HeightOneSpectrum.ext (Risch.G5.K.placeIs_eq_of_check_of hs.fin hs.span (check_wAt hs hk hi)
      (hf j hj) hv)
  have hinj : Set.InjOn f (idxS s) := by
    rintro ⟨k, i⟩ hj ⟨k', i'⟩ hj' he
    obtain ⟨hk, hi⟩ := mem_idxS.1 hj
    obtain ⟨hk', hi'⟩ := mem_idxS.1 hj'
    have h1 := hf _ hj
    have h2 := hf _ hj'
    simp only at h1 h2 hk hi hk' hi'
    rw [← he] at h2
    rw [wAt_eq hk hi] at h1
    rw [wAt_eq hk' hi'] at h2
    by_cases hkk : k = k'
    · subst hkk
      by_cases hii : i = i'
      · subst hii; rfl
      · exact (placeIs_inj hs.fin s.fins[k] (hs.fibs _ (List.getElem_mem hk)) (i := ⟨i, hi⟩) (i' := ⟨i', hi'⟩)
          (fun e => hii (congrArg Fin.val e)) h1 h2).elim
    · have hne : s.fins[k].π ≠ s.fins[k'].π := by
        have := hs.dist k k' hk hk' hkk
        simpa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] using this
      have : (f ⟨k, i⟩).asIdeal.IsPrime := (f ⟨k, i⟩).isPrime
      exact (placeIs_disjoint (hs.fibs _ (List.getElem_mem hk)) (hs.fibs _ (List.getElem_mem hk')) hne
        (List.getElem_mem hi) (List.getElem_mem hi') h1 h2).elim
  let D' : HeightOneSpectrum (OC C) →₀ ℤ := Finsupp.comapDomain Sum.inl D Sum.inl_injective.injOn
  have hD'apply : ∀ v, D' v = D (.inl v) := fun v => rfl
  have key := prod_support_eq (idxS s) f hinj (fun j => mAt E j.1 j.2) D'
    (fun j hj => by
      obtain ⟨hk, hi⟩ := mem_idxS.1 hj
      have hv := hf j hj
      rw [wAt_eq hk hi] at hv
      rw [hD'apply, hD, wdivFun_inl_of C hs hm j.1 hk j.2 hi _ hv]; rfl)
    (fun v hv => by
      rw [hD'apply, hD]
      refine wdivFun_inl_zero C v fun fw hfw w hw hP => ?_
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hj : (⟨k, i⟩ : Σ _ : ℕ, ℕ) ∈ idxS s := mem_idxS.2 ⟨hk, hi⟩
      refine hv _ hj (huniq _ hj v ?_)
      rw [wAt_eq hk hi]; exact hP)
    (fun v => M4.charpolyAt C v c)
  rw [M4.normCoord]
  refine Eq.trans ?_ (key.trans ?_)
  · refine Finset.prod_congr rfl fun j hj => ?_
    obtain ⟨hk, hi⟩ := mem_idxS.1 hj
    rw [hrd j.1 j.2 hk hi (f j) (hf j hj)]
  · rfl

/-- **I7 (x).** `normXK` is `normCoord` of `x`. -/
theorem toPoly_normXK (hs : SuppFacts S C B mc Bi mci s) {E : Mults} (hm : checkMults s E = true)
    (D : Divisor C) (hD : ⇑D = wdivFun C s E) :
    CPolynomial.toPoly (normXK s E) = M4.normCoord C D (M4.xOC C) :=
  toPoly_normRdK_eq hs hm D hD _ _ fun _ _ hk hi _ hv =>
    (charpolyAt_of_check hs.fin (check_wAt hs hk hi) hv).1

/-- **I7 (y).** `normYK` is `normCoord` of `y`. -/
theorem toPoly_normYK (hs : SuppFacts S C B mc Bi mci s) {E : Mults} (hm : checkMults s E = true)
    (D : Divisor C) (hD : ⇑D = wdivFun C s E) :
    CPolynomial.toPoly (normYK s E) = M4.normCoord C D (yOC C) :=
  toPoly_normRdK_eq hs hm D hD _ _ fun _ _ hk hi _ hv =>
    (charpolyAt_of_check hs.fin (check_wAt hs hk hi) hv).2

end Norm

end Risch.AlgC.M4.P2
