import Risch.Super.Checks
import Risch.Hyp.Field

/-!
# ADR 0019 S2: the field of a realization

In a realization `R` of a checked curve `yⁿ = T` over `C` (algebraically closed, characteristic
0), `L = C(x)(y)` with `y` of degree `n` over `C(x)`:
- `x` is transcendental over `C`, so `C(X)` embeds (`psi`), and `ev = psi ∘ iota` on `ℚ(x)`;
- `Yⁿ − T` is irreducible over `C(X)` (H1′a), so it is `y`'s minimal polynomial and `L` has the
  power basis `1, y, …, y^{n−1}` over `C(X)` (`pb`): the `n`-coordinate decomposition
  (`decomp`, `decomp_unique`);
- `liftN`: a ring hom out of `C(X)` and an `n`-th root of `T` in the target extend to `L`. It gives
  the automorphism `y ↦ ζ·y` (H4′) and the local expansions at the places (S2).

These are stated for an abstract realization, so H10′ reuses them (review L-1).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Super

open Risch Risch.Run Risch.G0 Risch.Hyp Polynomial
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : SupInput}

/-! ## `x` is transcendental; the embedding of `C(X)` -/

/-- The coordinate `x` of a realization. -/
def SupRealization.x (R : SupRealization inp C L) : L := R.ev (Lvl.x 0)

lemma SupRealization.x_transcendental (R : SupRealization inp C L) : Transcendental C R.x := by
  intro halg
  have hint : IsIntegral C R.x := halg.isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one C R.x hdeg
  have h := R.x_deriv
  rw [← SupRealization.x, ← hc, R.const] at h
  exact zero_ne_one h

/-- The embedding `C(X) → L`, `X ↦ x`. -/
noncomputable def SupRealization.psi (R : SupRealization inp C L) : RatFunc C →+* L :=
  RatFunc.liftRingHom (Polynomial.aeval R.x).toRingHom fun p hp => by
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hp ⊢
    exact fun h => R.x_transcendental ⟨_, hp, h⟩

lemma SupRealization.psi_algebraMap (R : SupRealization inp C L) (p : C[X]) :
    R.psi (algebraMap C[X] (RatFunc C) p) = Polynomial.aeval R.x p := by
  rw [SupRealization.psi, ← div_one (algebraMap C[X] (RatFunc C) p), ← map_one (algebraMap C[X] _),
    RatFunc.liftRingHom_apply_div]
  simp

lemma SupRealization.psi_X (R : SupRealization inp C L) : R.psi RatFunc.X = R.x := by
  rw [← RatFunc.algebraMap_X, R.psi_algebraMap, aeval_X]

lemma SupRealization.psi_C (R : SupRealization inp C L) (c : C) :
    R.psi (RatFunc.C c) = algebraMap C L c := by
  rw [← RatFunc.algebraMap_C, R.psi_algebraMap, aeval_C]

/-- `ev = psi ∘ iota`. -/
lemma SupRealization.ev_eq (R : SupRealization inp C L) (g : Lvl 0) :
    R.ev g = R.psi (iota g) := by
  have h : R.ev = R.psi.comp iota := by
    apply ringHom_eq_of_adjoin (F := ℚ) (Lvl.adjoin_gens 0)
    · intro q; simp
    · rintro s ⟨i, rfl⟩
      simp [Lvl.gens, LvlK.gens, iota_x, R.psi_X, SupRealization.x]
  rw [h, RingHom.comp_apply]

/-- The derivation of a realization on `C(x)` is `d/dX`. -/
lemma SupRealization.psi_deriv (R : SupRealization inp C L) (g : RatFunc C) :
    (R.psi g)′ = R.psi (ratDeriv g) := by
  rw [ratFunc_deriv_eq R.psi (fun z => z′) (fun a b => Derivation.map_add _ a b)
    (fun a b => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
    (fun c => by rw [R.psi_C, R.const]), R.psi_X, SupRealization.x, R.x_deriv, mul_one]

/-! ## `T` in `C[X]` and `C(X)` -/

/-- `T` over `C`. -/
noncomputable def Tk (inp : SupInput) : C[X] := (numQ inp.T).map (algebraMap ℚ C)

/-- `T` in `C(X)`. -/
noncomputable def Tc (inp : SupInput) : RatFunc C := iota inp.T

section Curve

variable {c : SupCert} (hc : checkCurve inp c = true)
include hc

lemma Tc_eq : Tc (C := C) inp = algebraMap C[X] (RatFunc C) (Tk inp) := by
  have hT : isPoly inp.T = true := by
    simp only [checkCurve, Bool.and_eq_true] at hc; exact hc.1.1.1.1.2
  exact iota_algebraMap _ (toRF_of_isPoly hT)

lemma n_ge : 3 ≤ inp.n := (checkCurve_separable hc ℚ).1

lemma Tk_separable : (Tk (C := C) inp).Separable := (checkCurve_separable hc C).2.1

lemma Tk_natDegree : 2 ≤ (Tk (C := C) inp).natDegree := (checkCurve_separable hc C).2.2

lemma Tk_ne_zero : Tk (C := C) inp ≠ 0 := by
  intro h; have := Tk_natDegree (C := C) hc; rw [h, natDegree_zero] at this; omega

lemma Tc_ne_zero : Tc (C := C) inp ≠ 0 := by
  rw [Tc_eq hc]
  exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr (Tk_ne_zero hc)

/-- `Yⁿ − T` is irreducible over `C(X)` (H1′, H1′a). -/
lemma irreducible_Tc : Irreducible (X ^ inp.n - Polynomial.C (Tc (C := C) inp)) := by
  rw [Tc_eq hc]
  exact irreducible_X_pow_sub_of_squarefree (by have := n_ge hc; omega)
    (Tk_separable (C := C) hc).squarefree (by have := Tk_natDegree (C := C) hc; omega)

end Curve

lemma SupRealization.y_pow (R : SupRealization inp C L) : R.y ^ inp.n = R.psi (Tc inp) := by
  rw [R.rad, R.ev_eq]; rfl

/-! ## `L ≅ C(X)[Y]/(Yⁿ − T)` -/

/-- The defining polynomial `Yⁿ − T` over `C(X)`. -/
noncomputable def fT (inp : SupInput) : (RatFunc C)[X] := X ^ inp.n - Polynomial.C (Tc (C := C) inp)

section Iso

variable {c : SupCert} (hc : checkCurve inp c = true) (R : SupRealization inp C L)
include hc

lemma fT_monic : (fT (C := C) inp).Monic := monic_X_pow_sub_C _ (by have := n_ge hc; omega)

lemma fT_ne_zero : fT (C := C) inp ≠ 0 := (fT_monic hc).ne_zero

lemma fT_natDegree : (fT (C := C) inp).natDegree = inp.n :=
  natDegree_X_pow_sub_C

lemma fT_irreducible : Irreducible (fT (C := C) inp) := irreducible_Tc hc

lemma eval₂_fT {M : Type*} [CommRing M] (Φ : RatFunc C →+* M) {yM : M}
    (h : yM ^ inp.n = Φ (Tc inp)) : (fT (C := C) inp).eval₂ Φ yM = 0 := by
  simp [fT, h]

omit hc in
lemma eval₂_fT' {M : Type*} [CommRing M] (Φ : RatFunc C →+* M) {yM : M}
    (h : yM ^ inp.n = Φ (Tc inp)) : (fT (C := C) inp).eval₂ Φ yM = 0 := by
  simp [fT, h]

/-- `C(X)[Y]/(Yⁿ − T) → L`, `Y ↦ y`. -/
noncomputable def SupRealization.jT : AdjoinRoot (fT (C := C) inp) →+* L :=
  AdjoinRoot.lift R.psi R.y (eval₂_fT' R.psi R.y_pow)

omit hc in
lemma SupRealization.jT_of (a : RatFunc C) : R.jT (AdjoinRoot.of _ a) = R.psi a :=
  AdjoinRoot.lift_of _

omit hc in
lemma SupRealization.jT_root : R.jT (AdjoinRoot.root (fT (C := C) inp)) = R.y :=
  AdjoinRoot.lift_root _

lemma SupRealization.jT_bijective : Function.Bijective R.jT := by
  haveI := Fact.mk (fT_irreducible (C := C) hc)
  refine ⟨R.jT.injective, ?_⟩
  let K : IntermediateField C L := R.jT.fieldRange.toIntermediateField
    fun a => ⟨AdjoinRoot.of _ (RatFunc.C a), by rw [R.jT_of, R.psi_C]⟩
  have hS : (Set.range R.ev ∪ {R.y}) ⊆ (K : Set L) := by
    rintro z (⟨g, rfl⟩ | hz)
    · exact ⟨AdjoinRoot.of _ (iota g), by rw [R.jT_of, R.ev_eq]⟩
    · rw [Set.mem_singleton_iff.mp hz]; exact ⟨AdjoinRoot.root _, R.jT_root⟩
  have htop : (⊤ : IntermediateField C L) ≤ K := by
    rw [← R.gen]; exact IntermediateField.adjoin_le_iff.mpr hS
  intro z
  exact RingHom.mem_fieldRange.mp (htop (IntermediateField.mem_top (x := z)))

/-- `L ≅ C(X)[Y]/(Yⁿ − T)`. -/
noncomputable def SupRealization.eT : L ≃+* AdjoinRoot (fT (C := C) inp) :=
  (RingEquiv.ofBijective R.jT (R.jT_bijective hc)).symm

lemma SupRealization.eT_psi (a : RatFunc C) : R.eT hc (R.psi a) = AdjoinRoot.of _ a := by
  rw [SupRealization.eT, RingEquiv.symm_apply_eq, RingEquiv.ofBijective_apply, R.jT_of]

lemma SupRealization.eT_y : R.eT hc R.y = AdjoinRoot.root _ := by
  rw [SupRealization.eT, RingEquiv.symm_apply_eq, RingEquiv.ofBijective_apply, R.jT_root]

lemma SupRealization.jT_eT (z : L) : R.jT (R.eT hc z) = z := by
  rw [SupRealization.eT]
  exact (RingEquiv.ofBijective R.jT (R.jT_bijective hc)).apply_symm_apply z

/-! ## The `n`-coordinate decomposition -/

/-- The power basis `1, Y, …, Y^{n−1}`. -/
noncomputable def pbT : PowerBasis (RatFunc C) (AdjoinRoot (fT (C := C) inp)) :=
  AdjoinRoot.powerBasis (fT_ne_zero hc)

lemma pbT_dim : (pbT (C := C) hc).dim = inp.n := by
  unfold pbT; rw [AdjoinRoot.powerBasis_dim, fT_natDegree hc]

lemma pbT_gen : (pbT (C := C) hc).gen = AdjoinRoot.root _ := by
  unfold pbT; rw [AdjoinRoot.powerBasis_gen]

/-- The coordinates of `z ∈ L`: `z = Σ_{k<n} psi(co z k)·y^k`. -/
noncomputable def SupRealization.co (z : L) (k : ℕ) : RatFunc C :=
  if hk : k < inp.n then
    (pbT hc).basis.repr (R.eT hc z) ⟨k, by rw [pbT_dim hc]; exact hk⟩
  else 0

lemma SupRealization.decomp (z : L) :
    z = ∑ k ∈ Finset.range inp.n, R.psi (R.co hc z k) * R.y ^ k := by
  conv_lhs => rw [← R.jT_eT hc z, ← (pbT hc).basis.sum_repr (R.eT hc z)]
  rw [map_sum, ← Fin.sum_univ_eq_sum_range]
  have hd := pbT_dim (C := C) hc
  refine Fintype.sum_equiv (finCongr hd) _ _ fun i => ?_
  rw [PowerBasis.coe_basis, Algebra.smul_def, map_mul, AdjoinRoot.algebraMap_eq, R.jT_of,
    pbT_gen, map_pow, R.jT_root]
  simp only [SupRealization.co, finCongr_apply, Fin.coe_cast]
  rw [dif_pos (by rw [← hd]; exact i.is_lt)]

lemma SupRealization.decomp_unique {a b : ℕ → RatFunc C}
    (h : ∑ k ∈ Finset.range inp.n, R.psi (a k) * R.y ^ k =
      ∑ k ∈ Finset.range inp.n, R.psi (b k) * R.y ^ k) :
    ∀ k < inp.n, a k = b k := by
  have hd := pbT_dim (C := C) hc
  have e : ∀ f : ℕ → RatFunc C, R.eT hc (∑ k ∈ Finset.range inp.n, R.psi (f k) * R.y ^ k) =
      ∑ i : Fin (pbT (C := C) hc).dim, f i • (pbT hc).basis i := fun f => by
    rw [map_sum, ← Fin.sum_univ_eq_sum_range]
    refine (Fintype.sum_equiv (finCongr hd.symm) _ _ fun i => ?_)
    rw [map_mul, map_pow, R.eT_psi, R.eT_y, PowerBasis.coe_basis, pbT_gen,
      Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    rfl
  have h' := congrArg (R.eT hc) h
  rw [e, e] at h'
  have hli := (pbT (C := C) hc).basis.linearIndependent
  intro k hk
  have := Fintype.linearIndependent_iff.mp hli (fun i => a i - b i) (by
    simp only [sub_smul, Finset.sum_sub_distrib, h', sub_self])
  exact sub_eq_zero.mp (this ⟨k, by rw [hd]; exact hk⟩)

/-! ## `liftN` -/

/-- A ring hom out of `C(X)` and an `n`-th root of `T` in the target extend to `L`. -/
noncomputable def SupRealization.liftN {M : Type*} [CommRing M] (Φ : RatFunc C →+* M) (yM : M)
    (h : yM ^ inp.n = Φ (Tc inp)) : L →+* M :=
  (AdjoinRoot.lift Φ yM (eval₂_fT' Φ h)).comp (R.eT hc).toRingHom

lemma SupRealization.liftN_psi {M : Type*} [CommRing M] (Φ : RatFunc C →+* M) (yM : M)
    (h : yM ^ inp.n = Φ (Tc inp)) (a : RatFunc C) : R.liftN hc Φ yM h (R.psi a) = Φ a := by
  simp [SupRealization.liftN, R.eT_psi]

lemma SupRealization.liftN_y {M : Type*} [CommRing M] (Φ : RatFunc C →+* M) (yM : M)
    (h : yM ^ inp.n = Φ (Tc inp)) : R.liftN hc Φ yM h R.y = yM := by
  simp [SupRealization.liftN, R.eT_y]

end Iso

/-! ## The derivation in coordinates -/

section Deriv

variable {c : SupCert} (hc : checkCurve inp c = true) (R : SupRealization inp C L)
include hc

lemma SupRealization.y_ne_zero : R.y ≠ 0 := by
  intro h0
  have h := R.y_pow
  rw [h0, zero_pow (by have := n_ge hc; omega)] at h
  exact (Tc_ne_zero (C := C) hc) ((map_eq_zero_iff R.psi R.psi.injective).mp h.symm)

/-- `y′ = (T′/(n·T))·y`, in `C(X)`. -/
lemma SupRealization.y_deriv :
    R.y′ = R.psi (ratDeriv (Tc inp) / ((inp.n : RatFunc C) * Tc inp)) * R.y := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have hn := n_ge hc
  have hy := R.y_ne_zero hc
  have h2 : (inp.n : L) * R.y ^ (inp.n - 1) * R.y′ = R.psi (ratDeriv (Tc inp)) := by
    rw [← R.psi_deriv, ← R.y_pow, Derivation.leibniz_pow]; simp [smul_eq_mul]; ring
  have hn' : (inp.n : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hyn : R.y ^ inp.n = R.y ^ (inp.n - 1) * R.y := by
    rw [← pow_succ]; congr 1; omega
  rw [map_div₀, map_mul, map_natCast, ← h2, ← R.y_pow, hyn]
  have hyp : R.y ^ (inp.n - 1) ≠ 0 := pow_ne_zero _ hy
  field_simp

/-- The derivative of `a·y^k`: `(a′ + (k/n)·(T′/T)·a)·y^k`. -/
lemma SupRealization.deriv_mono (a : RatFunc C) (k : ℕ) :
    (R.psi a * R.y ^ k)′ = R.psi (ratDeriv a +
      (k : RatFunc C) * ratDeriv (Tc inp) / ((inp.n : RatFunc C) * Tc inp) * a) * R.y ^ k := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, R.psi_deriv, R.y_deriv hc]
  simp only [smul_eq_mul, nsmul_eq_mul, map_add, map_mul, map_div₀, map_natCast]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have e : R.y ^ k = R.y ^ (k - 1) * R.y := by rw [← pow_succ]; congr 1; omega
    rw [e]; ring

end Deriv

end Risch.Super
