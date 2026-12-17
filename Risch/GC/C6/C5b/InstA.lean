import Risch.GC.C5b.TubeA
import Risch.GC.C6.C5b.ZpTab
import Risch.GC.Irreducible

/-!
# ADR 0065 C5b-2, shared lemma B-A on C1's data: from `checkTubeK` and `checkSepK` to A's tube

The fibre of `tabZp` mod `(p, t)` is `fibMulK`'s algebra: its entries are `res(c_{ijk}(x_A))`. Lists become elements
(`ofL`), `fibMulK` becomes the product, and `checkTubeK`/`checkSepK` give B1.1's hypotheses, so `exists_tube_idem` and
`exists_iota` apply.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC CompPoly

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local notation "tp" => CPolynomial.toPoly

variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)

local notation "ρ" => Risch.AlgC.M4.redPS (p := R.p)

include hR in
theorem res_zero' : R.res 0 = 0 := by
  rw [← hR.res_eq 0 (by simp)]
  have : (⟨σ 0, by simp⟩ : ℤ_[R.p]) = 0 := Subtype.ext (by simp)
  rw [this]; exact map_zero _

include hR in
/-- `polyZp c` reduces to `resPoly c`. -/
theorem polyZp_red (c : Polynomial K) (hc : ∀ j, ‖σ (c.coeff j)‖ ≤ 1) :
    (polyZp σ c).map PadicInt.toZMod = Risch.AlgC.M4.resPoly R c := by
  ext j
  rw [coeff_map, coeff_polyZp, Risch.AlgC.M4.coeff_resPoly R (res_zero' R σ hR),
    Risch.AlgC.M4.toZMod_toZp R σ hR _ (hc j)]

include hR in
/-- `res(c(x_A)) = c̄(x̄_A)` for `p`-integral `c` and `x_A`. -/
theorem res_eval (c : Polynomial K) (hc : ∀ j, ‖σ (c.coeff j)‖ ≤ 1) (xA : K) (hxA : ‖σ xA‖ ≤ 1) :
    R.res (c.eval xA) = (Risch.AlgC.M4.resPoly R c).eval (R.res xA) := by
  set z := Risch.AlgC.M4.toZp (σ xA)
  have hz : zq ((polyZp σ c).eval z) = σ (c.eval xA) := by
    rw [← eval₂_hom, ← eval_map, polyZp_map σ c hc, show zq z = σ xA from Risch.AlgC.M4.toZp_coe _ hxA,
      eval_map, eval₂_hom]
  have hn : ‖σ (c.eval xA)‖ ≤ 1 := by rw [← hz]; exact ((polyZp σ c).eval z).2
  have hzp : Risch.AlgC.M4.toZp (σ (c.eval xA)) = (polyZp σ c).eval z :=
    PadicInt.ext (by rw [Risch.AlgC.M4.toZp_coe _ hn]; exact hz.symm)
  rw [← Risch.AlgC.M4.toZMod_toZp R σ hR _ hn, hzp, ← eval₂_hom, ← eval_map, polyZp_red R σ hR c hc,
    ← Risch.AlgC.M4.toZMod_toZp R σ hR _ hxA]

include hR in
/-- `ρ(c(x_A + t)) = res(c(x_A))`. -/
theorem redPS_shiftZp (c : Polynomial K) (hc : ∀ j, ‖σ (c.coeff j)‖ ≤ 1) (xA : K) (hxA : ‖σ xA‖ ≤ 1) :
    ρ (shiftZp σ xA c) = R.res (c.eval xA) := by
  rw [res_eval R σ hR c hc xA hxA, ← polyZp_red R σ hR c hc, Risch.AlgC.M4.redPS, RingHom.comp_apply, shiftZp,
    Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add,
    eval_map, ← eval₂_hom, ← Risch.AlgC.M4.toZMod_toZp R σ hR _ hxA]

/-- The `p`-integral rationals (for `σ`). -/
noncomputable def zpSub : Subring K := (PadicInt.subring R.p).comap σ

theorem mem_zpSub {r : K} : r ∈ zpSub R σ ↔ ‖σ r‖ ≤ 1 := Iff.rfl

/-- Reduction on `p`-integral rationals, a ring homomorphism. -/
noncomputable def resHom : zpSub R σ →+* ZMod R.p :=
  PadicInt.toZMod.comp
    { toFun := fun r => ⟨σ r, (mem_zpSub R σ).1 r.2⟩
      map_one' := PadicInt.ext (by simp)
      map_mul' := fun a b => PadicInt.ext (by simp; rfl)
      map_zero' := PadicInt.ext (by simp)
      map_add' := fun a b => PadicInt.ext (by simp; rfl) }

include hR in
theorem res_eq_resHom (r : K) (hr : ‖σ r‖ ≤ 1) : R.res r = resHom R σ ⟨r, (mem_zpSub R σ).2 hr⟩ := by
  rw [← Risch.AlgC.M4.toZMod_toZp R σ hR _ hr]
  show _ = PadicInt.toZMod ⟨σ r, hr⟩
  rw [show Risch.AlgC.M4.toZp (σ r) = ⟨σ r, hr⟩ from PadicInt.ext (Risch.AlgC.M4.toZp_coe _ hr)]

/-- A `p`-integral polynomial at a `p`-integral point is `p`-integral. -/
theorem norm_eval_le (c : Polynomial K) (hc : ∀ j, ‖σ (c.coeff j)‖ ≤ 1) (x : K) (hx : ‖σ x‖ ≤ 1) :
    ‖σ (c.eval x)‖ ≤ 1 := by
  rw [← mem_zpSub R σ, eval_eq_sum_range]
  exact Subring.sum_mem _ fun j _ => (zpSub R σ).mul_mem ((mem_zpSub R σ).2 (hc j))
    ((zpSub R σ).pow_mem ((mem_zpSub R σ).2 hx) j)

section Fibre

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
  (xA : K) (hxA : ‖σ xA‖ ≤ 1)

/-- The reduced fibre's table. -/
noncomputable abbrev tabFib : Table (ZMod R.p) C.n := (tabZp hA hgood σ hR xA hxA).map ρ

include hR in
theorem tabFib_T (i j k : Fin C.n) : (tabFib R σ hR hA hgood xA hxA).T i j k = R.res ((m3 mc i j k).eval xA) := by
  show ρ (shiftZp σ xA (tp (m3 mc i j k))) = _
  rw [redPS_shiftZp R σ hR _ (fun l => (table_norm R hR hgood i j k l)) xA hxA,
    CPolynomial.eval_toPoly]

/-- A list as an element of the reduced fibre. -/
noncomputable def ofL (l : List (ZMod R.p)) : TabAlg (tabFib R σ hR hA hgood xA hxA) :=
  TabAlg.ofCoord fun i => l.getD i 0

theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

theorem list_sum_flatMap {α M : Type*} [AddCommMonoid M] (f : α → List M) :
    ∀ l : List α, (l.flatMap f).sum = (l.map fun a => (f a).sum).sum
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, List.sum_append, list_sum_flatMap f l, List.map_cons, List.sum_cons]

theorem flatMap_sum_fin {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ((List.range n).flatMap fun i => (List.range n).map fun j => f i j).sum = ∑ i : Fin n, ∑ j : Fin n, f i j := by
  rw [list_sum_flatMap, Risch.GC.list_sum_range]
  simp only [Risch.GC.list_sum_range]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]

include hR in
/-- `fibMulK` is the product of the reduced fibre. -/
theorem fibMul_getD (u v : List (ZMod R.p)) (k : Fin C.n) :
    (fibMulK R C.n mc xA u v).getD k 0 = TabAlg.coord (ofL R σ hR hA hgood xA hxA u * ofL R σ hR hA hgood xA hxA v) k := by
  rw [fibMulK, getD_map_range _ _ k.2, flatMap_sum_fin, TabAlg.coord_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [tabFib_T R σ hR hA hgood xA hxA]; rfl

/-- Lists of length `n` that agree as coordinates. -/
theorem ofL_ext {u v : List (ZMod R.p)} (h : ∀ k : Fin C.n, u.getD k 0 = v.getD k 0) :
    ofL R σ hR hA hgood xA hxA u = ofL R σ hR hA hgood xA hxA v :=
  TabAlg.ext fun k => h k

theorem ofL_fibE (i : Fin C.n) : ofL R σ hR hA hgood xA hxA (fibEK R C.n i) = TabAlg.basis i := by
  refine TabAlg.ext fun k => ?_
  rw [TabAlg.coord_basis]
  change (fibEK R C.n i).getD k 0 = _
  rw [fibEK, getD_map_range _ _ k.2]
  simp [Fin.ext_iff]

include hR in
/-- **`checkTubeK` in the fibre** (HC10): `ε̄ = ofL ε` is a nonzero idempotent with `w̄ᵢε̄ = āᵢε̄`. -/
theorem tube_of_check (a : List K) (ε : List (ZMod R.p)) (hT : checkTubeK R C.n mc xA a ε = true) :
    ofL R σ hR hA hgood xA hxA ε * ofL R σ hR hA hgood xA hxA ε = ofL R σ hR hA hgood xA hxA ε ∧
      ofL R σ hR hA hgood xA hxA ε ≠ 0 ∧
      ∀ i : Fin C.n, TabAlg.basis i * ofL R σ hR hA hgood xA hxA ε = R.res (a.getD i 0) • ofL R σ hR hA hgood xA hxA ε := by
  simp only [checkTubeK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, List.any_eq_true,
    bne_iff_ne, ne_eq] at hT
  obtain ⟨⟨⟨hlen, x, hx, hx0⟩, hsq⟩, hw⟩ := hT
  refine ⟨TabAlg.ext fun k => ?_, fun h0 => ?_, fun i => TabAlg.ext fun k => ?_⟩
  · rw [← fibMul_getD R σ hR hA hgood xA hxA, hsq]; rfl
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    apply hx0
    have := congrArg (fun v => TabAlg.coord v ⟨k, hlen ▸ hk⟩) h0
    simp only [ofL, TabAlg.coord_ofCoord, TabAlg.coord_zero] at this
    rwa [List.getD_eq_getElem _ _ hk] at this
  · rw [← ofL_fibE R σ hR hA hgood xA hxA i, ← fibMul_getD R σ hR hA hgood xA hxA, hw i i.2, TabAlg.coord_smul]
    change (ε.map (R.res (a.getD i 0) * ·)).getD k 0 = R.res (a.getD i 0) * ε.getD k 0
    have hk : k.1 < ε.length := by rw [hlen]; exact k.2
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getD_eq_getElem _ _ hk]

/-- Rank one: `u·ε̄ = (Σᵢ uᵢāᵢ)·ε̄`. -/
theorem rank_one_of_basis (a : List K) (εb : TabAlg (tabFib R σ hR hA hgood xA hxA))
    (hw : ∀ i : Fin C.n, TabAlg.basis i * εb = R.res (a.getD i 0) • εb) (u : TabAlg (tabFib R σ hR hA hgood xA hxA)) :
    u * εb = (∑ i, TabAlg.coord u i * R.res (a.getD i 0)) • εb := by
  conv_lhs => rw [← TabAlg.basis.sum_repr u]
  rw [Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, hw i, smul_smul]; rfl

include hR in
/-- `checkSepK`'s integrality: every coefficient of every `θᵢ` is `p`-integral. -/
theorem theta_int (a : List K) (ε : List (ZMod R.p)) (θ : List (Poly K)) (η : List (ZMod R.p))
    (hS : checkSepK R C.n mc xA a ε θ η = true) (i j : ℕ) : ‖σ ((tp (lget θ i)).coeff j)‖ ≤ 1 := by
  simp only [checkSepK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hS
  obtain ⟨⟨-, hint⟩, -⟩ := hS
  by_cases hi : i < θ.length
  · have hmem : lget θ i ∈ θ := by rw [lget, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    by_cases hj : j < (lget θ i).natDegree + 1
    · have := hint _ hmem j hj
      rw [← (hR.isInt_iff _), ← CPolynomial.coeff_toPoly]; exact this
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)]; simp
  · rw [lget, List.getD_eq_default _ _ (by omega), CPolynomial.toPoly_zero, Polynomial.coeff_zero]; simp

/-- `θ̂ = (θᵢ(x_A + t))ᵢ` in `Ô`. -/
noncomputable def thetaHat (θ : List (Poly K)) : TabAlg (tabZp hA hgood σ hR xA hxA) :=
  TabAlg.ofCoord fun i => shiftZp σ xA (tp (lget θ i))

include hR in
theorem coord_map_thetaHat (θ : List (Poly K)) (hθ : ∀ i j, ‖σ ((tp (lget θ i)).coeff j)‖ ≤ 1) (k : Fin C.n) :
    TabAlg.coord (TabAlg.map ρ (thetaHat R σ hR hA hgood xA hxA θ)) k = R.res ((lget θ k).eval xA) := by
  rw [TabAlg.coord_map]
  show ρ (shiftZp σ xA (tp (lget θ k))) = _
  rw [redPS_shiftZp R σ hR _ (hθ k) xA hxA, CPolynomial.eval_toPoly]

include hR in
/-- `res` of a `Fin`-sum of products of `p`-integral rationals. -/
theorem res_sum_mul {n : ℕ} (f g : Fin n → K) (hf : ∀ i, ‖σ (f i)‖ ≤ 1) (hg : ∀ i, ‖σ (g i)‖ ≤ 1) :
    R.res (∑ i, f i * g i) = ∑ i, R.res (f i) * R.res (g i) := by
  set F : Fin n → zpSub R σ := fun i => ⟨f i, (mem_zpSub R σ).2 (hf i)⟩
  set G : Fin n → zpSub R σ := fun i => ⟨g i, (mem_zpSub R σ).2 (hg i)⟩
  have hsum : (∑ i, f i * g i) = ((∑ i, F i * G i : zpSub R σ) : K) := by
    rw [AddSubmonoidClass.coe_finsetSum]; rfl
  have hn : ‖σ (∑ i, f i * g i)‖ ≤ 1 := by rw [hsum]; exact (mem_zpSub R σ).1 (Subtype.prop _)
  rw [res_eq_resHom R σ hR _ hn]
  have : (⟨∑ i, f i * g i, (mem_zpSub R σ).2 hn⟩ : zpSub R σ) = ∑ i, F i * G i := Subtype.ext hsum
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, res_eq_resHom R σ hR _ (hf i), res_eq_resHom R σ hR _ (hg i)]

include hR in
/-- **`θ̄ = θ̄(Ā)` on A's tube.** -/
theorem theta_eigen (a : List K) (ha : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1) (ε : List (ZMod R.p)) (θ : List (Poly K))
    (η : List (ZMod R.p)) (hT : checkTubeK R C.n mc xA a ε = true) (hS : checkSepK R C.n mc xA a ε θ η = true) :
    TabAlg.map ρ (thetaHat R σ hR hA hgood xA hxA θ) * ofL R σ hR hA hgood xA hxA ε =
      R.res (thetaAK C.n xA θ a) • ofL R σ hR hA hgood xA hxA ε := by
  have hθ := theta_int R σ hR (mc := mc) xA a ε θ η hS
  rw [rank_one_of_basis R σ hR hA hgood xA hxA a _ (tube_of_check R σ hR hA hgood xA hxA a ε hT).2.2]
  congr 1
  simp only [coord_map_thetaHat R σ hR hA hgood xA hxA θ hθ]
  have hev : ∀ i : Fin C.n, ‖σ ((lget θ i).eval xA)‖ ≤ 1 := fun i => by
    rw [CPolynomial.eval_toPoly]; exact norm_eval_le R σ _ (hθ i) xA hxA
  rw [← res_sum_mul R σ hR _ _ hev fun i => ha i, thetaAK, Risch.GC.list_sum_range, ← Fin.sum_univ_eq_sum_range]

include hR in
/-- **The separator in the fibre**: `(θ̄ − θ̄(Ā))·η̄ = 1 − ε̄`. -/
theorem sep_of_check (a : List K) (ε : List (ZMod R.p)) (θ : List (Poly K)) (η : List (ZMod R.p))
    (hS : checkSepK R C.n mc xA a ε θ η = true) :
    (TabAlg.map ρ (thetaHat R σ hR hA hgood xA hxA θ) - algebraMap (ZMod R.p) _ (R.res (thetaAK C.n xA θ a))) *
      ofL R σ hR hA hgood xA hxA η = 1 - ofL R σ hR hA hgood xA hxA ε := by
  have hθ := theta_int R σ hR (mc := mc) xA a ε θ η hS
  simp only [checkSepK, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨-, heq⟩ := hS
  set θl := (List.range C.n).map fun i => R.res ((lget θ i).eval xA) - if i = 0 then R.res (thetaAK C.n xA θ a) else 0
  have hθl : ofL R σ hR hA hgood xA hxA θl = TabAlg.map ρ (thetaHat R σ hR hA hgood xA hxA θ) -
      algebraMap (ZMod R.p) _ (R.res (thetaAK C.n xA θ a)) := by
    refine TabAlg.ext fun k => ?_
    rw [TabAlg.coord_sub, coord_map_thetaHat R σ hR hA hgood xA hxA θ hθ, Algebra.algebraMap_eq_smul_one,
      TabAlg.coord_smul, TabAlg.coord_one]
    change θl.getD k 0 = _
    rw [getD_map_range _ _ k.2]
    simp only [show (tabFib R σ hR hA hgood xA hxA).z = ⟨0, n_pos_of_accept hA⟩ from rfl, Fin.ext_iff]
    split_ifs <;> ring
  rw [← hθl]
  refine TabAlg.ext fun k => ?_
  rw [← fibMul_getD R σ hR hA hgood xA hxA, heq, getD_map_range _ _ k.2, TabAlg.coord_sub, TabAlg.coord_one]
  simp only [show (tabFib R σ hR hA hgood xA hxA).z = ⟨0, n_pos_of_accept hA⟩ from rfl, Fin.ext_iff]
  rfl

include hR in
/-- **B-A on C1's data (B1.1–B1.4).** From `checkTubeK` and `checkSepK`: an idempotent `ε₀ ∈ Ô` reducing to `ε̄`, with
`θ̂ε₀ = λε₀`, and a ring homomorphism `ι₀ : Ô → ℤ_p⟦t⟧` with `ûε₀ = ι₀(û)ε₀`, reducing to `Ā`. -/
theorem tubeA_C (a : List K) (ha : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1) (ε : List (ZMod R.p)) (θ : List (Poly K))
    (η : List (ZMod R.p)) (hT : checkTubeK R C.n mc xA a ε = true) (hS : checkSepK R C.n mc xA a ε θ η = true) :
    ∃ (ε₀ : TabAlg (tabZp hA hgood σ hR xA hxA)) (ι₀ : TabAlg (tabZp hA hgood σ hR xA hxA) →+* PowerSeries ℤ_[R.p])
      (lam : PowerSeries ℤ_[R.p]),
      ε₀ * ε₀ = ε₀ ∧ TabAlg.map ρ ε₀ = ofL R σ hR hA hgood xA hxA ε ∧
      thetaHat R σ hR hA hgood xA hxA θ * ε₀ = lam • ε₀ ∧ ρ lam = R.res (thetaAK C.n xA θ a) ∧
      (∀ u, u * ε₀ = ι₀ u • ε₀) ∧ (∀ i : Fin C.n, ρ (ι₀ (TabAlg.basis i)) = R.res (a.getD i 0)) := by
  obtain ⟨hε, hε0, hw⟩ := tube_of_check R σ hR hA hgood xA hxA a ε hT
  have hrk := rank_one_of_basis R σ hR hA hgood xA hxA a _ hw
  obtain ⟨lam, ε₀, hlam, hidem, hθε, hred⟩ := exists_tube_idem (thetaHat R σ hR hA hgood xA hxA θ)
    (ofL R σ hR hA hgood xA hxA ε) (ofL R σ hR hA hgood xA hxA η) (R.res (thetaAK C.n xA θ a)) hε hε0
    (fun u => ⟨_, hrk u⟩) (theta_eigen R σ hR hA hgood xA hxA a ha ε θ η hT hS)
    (sep_of_check R σ hR hA hgood xA hxA a ε θ η hS)
  obtain ⟨ι₀, hι, hιred⟩ := exists_iota ε₀ hidem _ hred hε0 (fun u => ⟨_, hrk u⟩)
  refine ⟨ε₀, ι₀, lam, hidem, hred, hθε, hlam, hι, fun i => hιred _ _ ?_⟩
  have : TabAlg.map ρ (TabAlg.basis i : TabAlg (tabZp hA hgood σ hR xA hxA)) = TabAlg.basis i := by
    refine TabAlg.ext fun k => ?_
    rw [TabAlg.coord_map, TabAlg.coord_basis, TabAlg.coord_basis]
    split_ifs <;> simp
  rw [this, hw i]

end Fibre

end Risch.GC.C5b.OverK
