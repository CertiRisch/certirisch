import Risch.GC.C5b.TubeA
import Risch.GC.C5b.ZpTab
import Risch.GC.Irreducible

/-!
# ADR 0065 C5b-2, shared lemma B-A on C1's data: from `checkTube` and `checkSep` to A's tube

The fibre of `tabZp` mod `(p, t)` is `fibMul`'s algebra: its entries are `res(c_{ijk}(x_A))`. Lists become elements
(`ofL`), `fibMul` becomes the product, and `checkTube`/`checkSep` give B1.1's hypotheses, so `exists_tube_idem` and
`exists_iota` apply.
-/

open Polynomial Risch.GC CompPoly

namespace Risch.GC.C5b

local notation "tp" => CPolynomial.toPoly

variable (R : Risch.GC.K.DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]) (hR : R.Realizes σ)

local notation "ρ" => Risch.AlgC.M4.redPS (p := R.p)

include hR in
theorem res_zero' : R.res 0 = 0 := by
  rw [← hR.res_eq 0 (by simp)]
  have : (⟨σ 0, by simp⟩ : ℤ_[R.p]) = 0 := Subtype.ext (by simp)
  rw [this]; exact map_zero _

include hR in
/-- `polyZp c` reduces to `resPoly c`. -/
theorem polyZp_red (c : Polynomial ℚ) (hc : ∀ j, ‖σ (c.coeff j)‖ ≤ 1) :
    (polyZp σ c).map PadicInt.toZMod = Risch.AlgC.M4.resPoly R c := by
  ext j
  rw [coeff_map, coeff_polyZp, Risch.AlgC.M4.coeff_resPoly R (res_zero' R σ hR),
    Risch.AlgC.M4.toZMod_toZp R σ hR _ (hc j)]

include hR in
/-- `res(c(x_A)) = c̄(x̄_A)` for `p`-integral `c` and `x_A`. -/
theorem res_eval (c : Polynomial ℚ) (hc : ∀ j, ‖σ (c.coeff j)‖ ≤ 1) (xA : ℚ) (hxA : ‖σ xA‖ ≤ 1) :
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
theorem redPS_shiftZp (c : Polynomial ℚ) (hc : ∀ j, ‖σ (c.coeff j)‖ ≤ 1) (xA : ℚ) (hxA : ‖σ xA‖ ≤ 1) :
    ρ (shiftZp σ xA c) = R.res (c.eval xA) := by
  rw [res_eval R σ hR c hc xA hxA, ← polyZp_red R σ hR c hc, Risch.AlgC.M4.redPS, RingHom.comp_apply, shiftZp,
    Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add,
    eval_map, ← eval₂_hom, ← Risch.AlgC.M4.toZMod_toZp R σ hR _ hxA]

/-- The `p`-integral rationals (for `σ`). -/
noncomputable def zpSub : Subring ℚ := (PadicInt.subring R.p).comap σ

theorem mem_zpSub {r : ℚ} : r ∈ zpSub R σ ↔ ‖σ r‖ ≤ 1 := Iff.rfl

/-- Reduction on `p`-integral rationals, a ring homomorphism. -/
noncomputable def resHom : zpSub R σ →+* ZMod R.p :=
  PadicInt.toZMod.comp
    { toFun := fun r => ⟨σ r, (mem_zpSub R σ).1 r.2⟩
      map_one' := PadicInt.ext (by simp)
      map_mul' := fun a b => PadicInt.ext (by simp; rfl)
      map_zero' := PadicInt.ext (by simp)
      map_add' := fun a b => PadicInt.ext (by simp; rfl) }

include hR in
theorem res_eq_resHom (r : ℚ) (hr : ‖σ r‖ ≤ 1) : R.res r = resHom R σ ⟨r, (mem_zpSub R σ).2 hr⟩ := by
  rw [← Risch.AlgC.M4.toZMod_toZp R σ hR _ hr]
  show _ = PadicInt.toZMod ⟨σ r, hr⟩
  rw [show Risch.AlgC.M4.toZp (σ r) = ⟨σ r, hr⟩ from PadicInt.ext (Risch.AlgC.M4.toZp_coe _ hr)]

/-- A `p`-integral polynomial at a `p`-integral point is `p`-integral. -/
theorem norm_eval_le (c : Polynomial ℚ) (hc : ∀ j, ‖σ (c.coeff j)‖ ≤ 1) (x : ℚ) (hx : ‖σ x‖ ≤ 1) :
    ‖σ (c.eval x)‖ ≤ 1 := by
  rw [← mem_zpSub R σ, eval_eq_sum_range]
  exact Subring.sum_mem _ fun j _ => (zpSub R σ).mul_mem ((mem_zpSub R σ).2 (hc j))
    ((zpSub R σ).pow_mem ((mem_zpSub R σ).2 hx) j)

section Fibre

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hgood : Risch.GC.C5.goodRedC R.p C B mc Bi mci δ = true)
  (xA : ℚ) (hxA : ‖σ xA‖ ≤ 1)

/-- The reduced fibre's table. -/
noncomputable abbrev tabFib : Table (ZMod R.p) C.n := (tabZp hA hgood σ xA hxA).map ρ

include hR in
theorem tabFib_T (i j k : Fin C.n) : (tabFib R σ hA hgood xA hxA).T i j k = R.res ((m3 mc i j k).eval xA) := by
  show ρ (shiftZp σ xA (tp (m3 mc i j k))) = _
  rw [redPS_shiftZp R σ hR _ (fun l => norm_le_of_den σ _ (table_den R.p hgood i j k l)) xA hxA,
    CPolynomial.eval_toPoly]

/-- A list as an element of the reduced fibre. -/
noncomputable def ofL (l : List (ZMod R.p)) : TabAlg (tabFib R σ hA hgood xA hxA) :=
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
/-- `fibMul` is the product of the reduced fibre. -/
theorem fibMul_getD (u v : List (ZMod R.p)) (k : Fin C.n) :
    (fibMul R C.n mc xA u v).getD k 0 = TabAlg.coord (ofL R σ hA hgood xA hxA u * ofL R σ hA hgood xA hxA v) k := by
  rw [fibMul, getD_map_range _ _ k.2, flatMap_sum_fin, TabAlg.coord_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [tabFib_T R σ hR hA hgood xA hxA]; rfl

/-- Lists of length `n` that agree as coordinates. -/
theorem ofL_ext {u v : List (ZMod R.p)} (h : ∀ k : Fin C.n, u.getD k 0 = v.getD k 0) :
    ofL R σ hA hgood xA hxA u = ofL R σ hA hgood xA hxA v :=
  TabAlg.ext fun k => h k

theorem ofL_fibE (i : Fin C.n) : ofL R σ hA hgood xA hxA (fibE R C.n i) = TabAlg.basis i := by
  refine TabAlg.ext fun k => ?_
  rw [TabAlg.coord_basis]
  change (fibE R C.n i).getD k 0 = _
  rw [fibE, getD_map_range _ _ k.2]
  simp [Fin.ext_iff]

include hR in
/-- **`checkTube` in the fibre** (HC10): `ε̄ = ofL ε` is a nonzero idempotent with `w̄ᵢε̄ = āᵢε̄`. -/
theorem tube_of_check (a : List ℚ) (ε : List (ZMod R.p)) (hT : checkTube R C.n mc xA a ε = true) :
    ofL R σ hA hgood xA hxA ε * ofL R σ hA hgood xA hxA ε = ofL R σ hA hgood xA hxA ε ∧
      ofL R σ hA hgood xA hxA ε ≠ 0 ∧
      ∀ i : Fin C.n, TabAlg.basis i * ofL R σ hA hgood xA hxA ε = R.res (a.getD i 0) • ofL R σ hA hgood xA hxA ε := by
  simp only [checkTube, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, List.any_eq_true,
    bne_iff_ne, ne_eq] at hT
  obtain ⟨⟨⟨hlen, x, hx, hx0⟩, hsq⟩, hw⟩ := hT
  refine ⟨TabAlg.ext fun k => ?_, fun h0 => ?_, fun i => TabAlg.ext fun k => ?_⟩
  · rw [← fibMul_getD R σ hR hA hgood xA hxA, hsq]; rfl
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    apply hx0
    have := congrArg (fun v => TabAlg.coord v ⟨k, hlen ▸ hk⟩) h0
    simp only [ofL, TabAlg.coord_ofCoord, TabAlg.coord_zero] at this
    rwa [List.getD_eq_getElem _ _ hk] at this
  · rw [← ofL_fibE R σ hA hgood xA hxA i, ← fibMul_getD R σ hR hA hgood xA hxA, hw i i.2, TabAlg.coord_smul]
    change (ε.map (R.res (a.getD i 0) * ·)).getD k 0 = R.res (a.getD i 0) * ε.getD k 0
    have hk : k.1 < ε.length := by rw [hlen]; exact k.2
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getD_eq_getElem _ _ hk]

/-- Rank one: `u·ε̄ = (Σᵢ uᵢāᵢ)·ε̄`. -/
theorem rank_one_of_basis (a : List ℚ) (εb : TabAlg (tabFib R σ hA hgood xA hxA))
    (hw : ∀ i : Fin C.n, TabAlg.basis i * εb = R.res (a.getD i 0) • εb) (u : TabAlg (tabFib R σ hA hgood xA hxA)) :
    u * εb = (∑ i, TabAlg.coord u i * R.res (a.getD i 0)) • εb := by
  conv_lhs => rw [← TabAlg.basis.sum_repr u]
  rw [Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, hw i, smul_smul]; rfl

end Fibre

end Risch.GC.C5b
