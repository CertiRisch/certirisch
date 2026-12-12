import Risch.AlgC.M4.P8.RemBlocksP
import Risch.AlgC.M2.RB.RemTerm
import Risch.AlgC.M4.P7.RatTailP

/-!
# ADR 0062 P8-S4 (part): `remBlocksP`'s value — the curve-specific lemmas

M2's `RemNorm`/`RemTerm` for `yⁿ = T`, on class P through P6's structure constants (`m3 (mcPowP C)`): products through
`mulMatZ` in `yVal` (`yVal_mulMatZ`), `X·X̃ = N` (`yNorm_mulP`), and the norm is nonzero where `X(ρ)` is
(`yNorm_neP`). M2's `evZ`, `yVal`, `trQ`, `zMat`, `zInv` lemmas are generic and reused.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4
  Risch.AlgC.M4.P6 Risch.AlgC.M4.P7
open scoped Differential

local notation "tp" => CompPoly.CPolynomial.toPoly

local instance instFactMonicRemValP (C : Curve) : Fact C.toPolyK.Monic := ⟨monic_toPolyK C⟩

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

lemma lget_monoUK_one (n i a : ℕ) (hi : i < n) :
    lget (M2.monoUK (K := ℚ) n i 0) a = if a = i then 1 else 0 := by
  by_cases ha : a < n
  · simp [M2.monoUK, lget, List.getD_eq_getElem?_getD, List.getElem?_range ha]
  · have : a ≠ i := by omega
    have hn : (List.range n)[a]? = none := List.getElem?_eq_none (by rw [List.length_range]; omega)
    simp [M2.monoUK, lget, List.getD_eq_getElem?_getD, hn, this]

lemma sum_flatMap' {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma lget_cmul_mono (n : ℕ) (c : MaxCert ℚ) (i j : Fin n) (s : Fin n) :
    lget (cmul c n (M2.monoUK n i 0) (M2.monoUK n j 0)) s = m3 c i j s := by
  rw [cmul, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range s.2, Option.map_some,
    Option.getD_some, sum_flatMap', Risch.GC.list_sum_range]
  simp only [Risch.GC.list_sum_range, lget_monoUK_one _ _ _ i.2, lget_monoUK_one _ _ _ j.2, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (i : ℕ) (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_range.2 i.2) h)]
  simp only [if_true]
  rw [Finset.sum_eq_single (j : ℕ) (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_range.2 j.2) h)]
  simp

/-- `yⁱ·yʲ = Σₛ m3(i, j, s)·yˢ` in a realization (P6's structure constants). -/
lemma y_mul_y (hC : ClassP inp.C) (R : AlgReal inp Ck L) (i j : Fin inp.C.n) :
    R.y ^ (i : ℕ) * R.y ^ (j : ℕ) = ∑ s : Fin inp.C.n, R.vx (m3 (mcPowP inp.C) i j s) * R.y ^ (s : ℕ) := by
  have hmax := basisFacts_powP inp.C hC.1.2.1 (by have := hC.1.1; omega)
  have hF : yF inp.C ^ (i : ℕ) * yF inp.C ^ (j : ℕ) = ∑ s : Fin inp.C.n,
      algebraMap ℚ[X] (FF inp.C) (tp (m3 (mcPowP inp.C) i j s)) * yF inp.C ^ (s : ℕ) := by
    rw [← vecL_monoUK i i.2, ← vecL_monoUK j j.2, ← Risch.GC.K.vecL_cmul hmax, Risch.GC.K.vecL_powB,
      ← Fin.sum_univ_eq_sum_range (fun s => algebraMap ℚ[X] (FF inp.C)
        (tp (lget (cmul (mcPowP inp.C) inp.C.n (M2.monoUK inp.C.n i 0) (M2.monoUK inp.C.n j 0)) s)) *
          yF inp.C ^ s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [lget_cmul_mono]
  have h := congrArg (embR R) hF
  rw [map_mul, map_pow, map_pow, embR_y, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, map_pow, embR_y, embR_ιA, aeval_def]
  rfl

/-- **Products through `mulMatZ`** in `yVal`. -/
lemma yVal_mulMatZ (hC : ClassP inp.C) (R : AlgReal inp Ck L) (ρ : Ck) (X w : Fin inp.C.n → ZQ) :
    yVal R ρ ((mulMatZ inp.C X).mulVec w) = yVal R ρ X * yVal R ρ w := by
  have hR : yVal R ρ X * yVal R ρ w = ∑ i : Fin inp.C.n, ∑ j : Fin inp.C.n, ∑ s : Fin inp.C.n,
      evZ R ρ (X i) * R.vx (m3 (mcPowP inp.C) i j s) * evZ R ρ (w j) * R.y ^ (s : ℕ) := by
    rw [yVal, yVal, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show evZ R ρ (X i) * R.y ^ (i : ℕ) * (evZ R ρ (w j) * R.y ^ (j : ℕ)) =
      evZ R ρ (X i) * evZ R ρ (w j) * (R.y ^ (i : ℕ) * R.y ^ (j : ℕ)) by ring, y_mul_y hC R i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hR, yVal]
  simp only [Matrix.mulVec, dotProduct, mulMatZ, map_sum, map_mul, evZ_C, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- **`X·X̃ = N`** in `yVal`: `X̃ = adj(M_X)e₀`, `N = det M_X`. -/
lemma yNorm_mulP (hC : ClassP inp.C) (R : AlgReal inp Ck L) (ρ : Ck) (hn : 0 < inp.C.n) (X : Fin inp.C.n → ZQ) :
    yVal R ρ X * yVal R ρ (fun i => (mulMatZ inp.C X).adjugate i ⟨0, hn⟩) = evZ R ρ (mulMatZ inp.C X).det := by
  rw [← yVal_mulMatZ hC R ρ]
  have hcol : (mulMatZ inp.C X).mulVec (fun i => (mulMatZ inp.C X).adjugate i ⟨0, hn⟩) =
      fun s => if s = ⟨0, hn⟩ then (mulMatZ inp.C X).det else 0 := by
    funext s
    have h := congrFun (congrFun (Matrix.mul_adjugate (mulMatZ inp.C X)) s) ⟨0, hn⟩
    rw [Matrix.mul_apply] at h
    rw [Matrix.mulVec, dotProduct, h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hcol, yVal, Finset.sum_eq_single ⟨0, hn⟩ (fun s _ hs => by rw [if_neg hs, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, Fin.val_mk, pow_zero, mul_one]

section FFder

/-- **`D_y·y′ = yDerNumP`** in `FF C` (from P7's `valF_ldP`). -/
lemma dy_yprime (C : Curve) [Fact (Irreducible C.toPolyK)] (hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowP C))
    (hv : C.low.length = C.n) (hn : 2 ≤ C.n) :
    algebraMap (Polynomial ℚ) (FF C) (tp (invDenP C (fyP C))) * (yF C)′ =
      Risch.GC.K.vecL (powBK C.n) C (yDerNumP C) := by
  have hn1 : 1 ≤ C.n := by omega
  have hn0 : 0 < C.n := by omega
  have hFy : yval C (fyP C) = Risch.GC.K.vecL (powBK C.n) C (fyP C) :=
    yval_eq_vecL hn1 _ fun i hi => lget_ldy_ge _ _ (by rw [length_fL hv]; omega)
  have hFx : yval C (fxP C) = Risch.GC.K.vecL (powBK C.n) C (fxP C) := by
    refine yval_eq_vecL hn1 _ fun i hi => ?_
    rcases eq_or_lt_of_le hi with h | h
    · rw [fxP, lget_ldx, ← h, lget_fL_n hv]
      exact CPolynomial.toPoly_injective (by rw [CPolynomial.derivative_toPoly, CPolynomial.toPoly_one,
        Polynomial.derivative_one, CPolynomial.toPoly_zero])
    · exact lget_ldx_ge _ _ (by rw [length_fL hv]; omega)
  have hFy0 : Risch.GC.K.vecL (powBK C.n) C (fyP C) ≠ 0 := hFy ▸ yval_fy_ne hv hn
  have hWy := vecL_mul_invNum hmax hn0 (fyP C)
  have h := yprime (C := C) hv
  rw [show ldy (fL C) = fyP C from rfl, show ldx (fL C) = fxP C from rfl, hFy, hFx] at h
  rw [yDerNumP, vecL_neg, Risch.GC.K.vecL_cmul hmax]
  apply mul_left_cancel₀ hFy0
  rw [← hWy]
  linear_combination (Risch.GC.K.vecL (powBK C.n) C (fyP C) * Risch.GC.K.vecL (powBK C.n) C (invNumP C (fyP C))) * h

end FFder

/-- `(vx v)′ = vx v′` (class P). -/
lemma vx_derivative_P (hC : ClassP inp.C) (R : AlgReal inp Ck L) (v : PQ) :
    (R.vx v)′ = R.vx (CPolynomial.derivative v) := by
  set G := P4.toGP R hC
  have hΦ : ∀ q : PQ, G.Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) (tp q)) = R.vx q := fun q => by
    rw [G.Φ₀_algebraMap]; rfl
  rw [← hΦ, ← hΦ, ← G.Φ₀_deriv]
  congr 1
  refine (Risch.ratDeriv_algebraMap _).trans ?_
  rw [CPolynomial.derivative_toPoly]

lemma evZ_dxZ_P (hC : ClassP inp.C) (R : AlgReal inp Ck L) (ρ : Ck) (a : ZQ) :
    evZ R ρ (dxZ a) = (evZ R ρ a)′ := by
  conv_rhs => rw [evZ_eq_sum, map_sum]
  rw [dxZ, map_list_sum, List.map_map, Risch.GC.list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hρ : (algebraMap Ck L ρ ^ i)′ = 0 := by rw [← map_pow]; exact R.const _
  simp only [Function.comp_apply, map_mul, map_pow, evZ_C, evZ_X, Derivation.leibniz, hρ,
    smul_zero, zero_add, smul_eq_mul, vx_derivative_P hC R]
  ring

/-- `Σⱼ yDerNumPⱼ·yʲ = D_y·y′` in a realization. -/
lemma yDN_val (hC : ClassP inp.C) (R : AlgReal inp Ck L) :
    ∑ j : Fin inp.C.n, R.vx (lget (yDerNumP inp.C) j) * R.y ^ (j : ℕ) =
      R.vx (invDenP inp.C (fyP inp.C)) * R.y′ := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  have hv' : (gin inp).C.low.length = (gin inp).C.n := hC.1.2.1
  have hn' : 2 ≤ (gin inp).C.n := by have := hC.1.1; change 2 ≤ inp.C.n; omega
  have hmax := basisFacts_powP (gin inp).C hv' hn'
  set G := P4.toGP R hC
  have h := congrArg G.toFF (dy_yprime (gin inp).C hmax hv' hn')
  rw [map_mul, G.toFF_ιA, show yF (gin inp).C = AdjoinRoot.root (gin inp).C.toPolyK from rfl, G.toFF_root_deriv,
    Risch.GC.K.vecL_powB, map_sum] at h
  calc ∑ j : Fin inp.C.n, R.vx (lget (yDerNumP inp.C) j) * R.y ^ (j : ℕ)
      = ∑ x ∈ Finset.range (gin inp).C.n, G.toFF (algebraMap ℚ[X] (FF (gin inp).C)
          (tp (lget (yDerNumP (gin inp).C) x)) * yF (gin inp).C ^ x) := by
        rw [← Fin.sum_univ_eq_sum_range (fun x => G.toFF (algebraMap ℚ[X] (FF (gin inp).C)
          (tp (lget (yDerNumP (gin inp).C) x)) * yF (gin inp).C ^ x))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_pow, G.toFF_ιA, show yF (gin inp).C = AdjoinRoot.root (gin inp).C.toPolyK from rfl,
          G.toFF_root]
        rfl
    _ = R.vx (invDenP inp.C (fyP inp.C)) * R.y′ := h.symm

lemma evZ_C_pC (R : AlgReal inp Ck L) (ρ : Ck) (q : ℚ) : evZ R ρ (CPolynomial.C (pC q)) = (q : L) := by
  rw [evZ_C]
  simp [AlgReal.vx, pC, CPolynomial.C_toPoly]

/-- `∂_y` in `yVal`: `Σₖ X_k·k·y^{k−1}`. -/
lemma yVal_ldyZ (R : AlgReal inp Ck L) (ρ : Ck) {n : ℕ} (X : Fin n → ZQ) :
    yVal R ρ (ldyZ n X) = ∑ k : Fin n, evZ R ρ (X k) * ((k : ℕ) * R.y ^ ((k : ℕ) - 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [yVal]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [yVal, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hlast : ldyZ (m + 1) X (Fin.last m) = 0 := by simp [ldyZ]
  rw [hlast, map_zero, zero_mul, add_zero]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (Fin.castSucc k : ℕ) + 1 < m + 1 := by simp
  rw [ldyZ, dif_pos hk, map_mul, evZ_C_pC]
  simp only [Fin.coe_castSucc, Fin.val_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have : (⟨(k : ℕ) + 1, hk⟩ : Fin (m + 1)) = k.succ := Fin.ext (by simp)
  rw [this]
  push_cast
  ring

/-- **The derivative:** `D_y·X(ρ)′ = Σₖ (derZ X)ₖ(ρ)·yᵏ`. -/
lemma derZ_val (hC : ClassP inp.C) (R : AlgReal inp Ck L) (ρ : Ck) (X : Fin inp.C.n → ZQ) :
    yVal R ρ (derZ inp.C X) = R.vx (invDenP inp.C (fyP inp.C)) * (yVal R ρ X)′ := by
  have hw : yVal R ρ (fun j : Fin inp.C.n => CPolynomial.C (lget (yDerNumP inp.C) j)) =
      R.vx (invDenP inp.C (fyP inp.C)) * R.y′ := by
    rw [← yDN_val hC R, yVal]
    exact Finset.sum_congr rfl fun j _ => by rw [evZ_C]
  have hsplit : yVal R ρ (derZ inp.C X) = R.vx (invDenP inp.C (fyP inp.C)) *
      ∑ k : Fin inp.C.n, (evZ R ρ (X k))′ * R.y ^ (k : ℕ) +
      yVal R ρ ((mulMatZ inp.C (ldyZ inp.C.n X)).mulVec fun j => CPolynomial.C (lget (yDerNumP inp.C) j)) := by
    rw [yVal, yVal, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [derZ, map_add, map_mul, evZ_C, evZ_dxZ_P hC]
    ring
  rw [hsplit, yVal_mulMatZ hC, hw, yVal_ldyZ, yVal, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
  ring

/-- The row identity for any coefficient vectors in `L`. -/
lemma row_mulZ (hC : ClassP inp.C) (R : AlgReal inp Ck L) (b w : Fin inp.C.n → L) :
    ∑ s : Fin inp.C.n, (∑ j : Fin inp.C.n, (∑ i : Fin inp.C.n, b i * R.vx (m3 (mcPowP inp.C) i j s)) * w j) *
      R.y ^ (s : ℕ) = (∑ i : Fin inp.C.n, b i * R.y ^ (i : ℕ)) * ∑ j : Fin inp.C.n, w j * R.y ^ (j : ℕ) := by
  have hR : (∑ i : Fin inp.C.n, b i * R.y ^ (i : ℕ)) * (∑ j : Fin inp.C.n, w j * R.y ^ (j : ℕ)) =
      ∑ i : Fin inp.C.n, ∑ j : Fin inp.C.n, ∑ s : Fin inp.C.n,
        b i * R.vx (m3 (mcPowP inp.C) i j s) * w j * R.y ^ (s : ℕ) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show b i * R.y ^ (i : ℕ) * (w j * R.y ^ (j : ℕ)) = b i * w j * (R.y ^ (i : ℕ) * R.y ^ (j : ℕ)) by ring,
      y_mul_y hC R i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hR]
  simp only [Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

lemma evZ_mem_P (hC : ClassP inp.C) (R : AlgReal inp Ck L) (ρ : Ck) (a : ZQ) : evZ R ρ a ∈ (P4.toGP R hC).Kx := by
  rw [evZ_eq_sum]
  refine IntermediateField.sum_mem _ fun i _ => IntermediateField.mul_mem _ ?_ ?_
  · exact (P4.toGP R hC).vx_mem (a.coeff i)
  · exact pow_mem (IntermediateField.algebraMap_mem (P4.toGP R hC).Kx ρ) i

/-- **The `y`-norm is nonzero** where `X(ρ)` is (M2's `yNorm_ne_B` on P). -/
lemma yNorm_neP (hC : ClassP inp.C) (R : AlgReal inp Ck L) (ρ : Ck) (X : Fin inp.C.n → ZQ) (hX : yVal R ρ X ≠ 0) :
    evZ R ρ (mulMatZ inp.C X).det ≠ 0 := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  set G := P4.toGP R hC
  set M := mulMatZ inp.C X with hM
  let M' : Matrix (Fin inp.C.n) (Fin inp.C.n) G.Kx := fun i j => ⟨evZ R ρ (M i j), evZ_mem_P hC R ρ _⟩
  have hmap : (algebraMap G.Kx L).mapMatrix M' = (evZ R ρ).mapMatrix M := rfl
  intro h0
  have hdet : M'.det = 0 := by
    apply (algebraMap G.Kx L).injective
    rw [RingHom.map_det, hmap, ← RingHom.map_det, h0, map_zero]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hrow := row_mulZ hC R (fun k => evZ R ρ (X k)) (fun j => algebraMap G.Kx L (v j))
  have hz : ∀ s : Fin inp.C.n, (∑ j : Fin inp.C.n, (∑ i : Fin inp.C.n, evZ R ρ (X i) *
      R.vx (m3 (mcPowP inp.C) i j s)) * algebraMap G.Kx L (v j)) = 0 := by
    intro s
    have h1 := congrArg (algebraMap G.Kx L) (congrFun hv s)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_zero, Pi.zero_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    show _ = evZ R ρ (M s j)
    rw [hM, mulMatZ, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, evZ_C]
  simp only [hz, zero_mul, Finset.sum_const_zero] at hrow
  have hsum : ∑ j : Fin inp.C.n, algebraMap G.Kx L (v j) * R.y ^ (j : ℕ) = 0 :=
    (mul_eq_zero.1 hrow.symm).resolve_left hX
  have hind := G.bL_indep (Risch.K0.Wrap.basisFacts_ofK (basisFacts_powP (gin inp).C hC.1.2.1
    (by have := hC.1.1; change 2 ≤ inp.C.n; omega)))
  have hz' := (Fintype.linearIndependent_iff.1 hind) v (by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]
    congr 1
    exact G.bL_powB (j : ℕ) j.2)
  exact hv0 (funext hz')

/-- `D_y = det M_{F_y}` is nonzero in a realization. -/
lemma vx_Dy_ne (hC : ClassP inp.C) (R : AlgReal inp Ck L) : R.vx (invDenP inp.C (fyP inp.C)) ≠ 0 := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  have hv' : (gin inp).C.low.length = (gin inp).C.n := hC.1.2.1
  have hn' : 2 ≤ (gin inp).C.n := by have := hC.1.1; change 2 ≤ inp.C.n; omega
  have hmax := basisFacts_powP (gin inp).C hv' hn'
  have hFy : yval (gin inp).C (fyP (gin inp).C) = Risch.GC.K.vecL (powBK (gin inp).C.n) (gin inp).C (fyP (gin inp).C) :=
    yval_eq_vecL (by omega) _ fun i hi => lget_ldy_ge _ _ (by rw [length_fL hv']; omega)
  have hFy0 : Risch.GC.K.vecL (powBK (gin inp).C.n) (gin inp).C (fyP (gin inp).C) ≠ 0 := hFy ▸ yval_fy_ne hv' hn'
  have h0 := invDen_ne hmax _ hFy0
  intro hz
  apply (P4.toGP R hC).aeval_x_ne_zero (p := tp (invDenP (gin inp).C (fyP (gin inp).C)))
    (fun h => h0 (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero])))
  rw [← hz, aeval_def]; rfl

/-- **One term's value** (`μ` monic irreducible, `X(ρ) ≠ 0` at its roots; M2's `ldTr_val_B` on P). -/
theorem ldTrP_val (hC : ClassP inp.C) (R : AlgReal inp Ck L) {μ : PQ} (hμ : (tp μ).Monic)
    (hirr : Irreducible (tp μ)) (c : PQ) (X : Fin inp.C.n → ZQ) (hX : ∀ ρ ∈ rootsZ Ck μ, yVal R ρ X ≠ 0) :
    (ldTrP inp.C μ c X).d ≠ 0 ∧
      (P4.toGP R hC).eVal (powB inp.C.n) (ldTrP inp.C μ c X) =
        ∑ ρ ∈ rootsZ Ck μ, algebraMap Ck L (cval ρ c) * (yVal R ρ X)′ / yVal R ρ X := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  have hn : 0 < inp.C.n := by have := hC.1.1; omega
  have hd : 0 < μ.natDegree := by
    rw [CPolynomial.natDegree_toPoly]; exact natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hirr)
  have hsep : (tp μ).Separable := hirr.separable
  have hμ0 : μ ≠ 0 := fun h0 => hμ.ne_zero (by rw [h0, CPolynomial.toPoly_zero])
  set G := P4.toGP R hC
  set M := mulMatZ inp.C X with hM
  set N := M.det with hN
  set w : Fin inp.C.n → ZQ := fun i => M.adjugate i ⟨0, hn⟩ with hw
  set P := (mulMatZ inp.C (derZ inp.C X)).mulVec w with hP
  set S := zInv μ N hd with hSdef
  have hldTr : ldTrP inp.C μ c X = ⟨(List.range inp.C.n).map (fun k => if h : k < inp.C.n then
      trQ μ (zLift c * S * P ⟨k, h⟩) else 0), invDenP inp.C (fyP inp.C) * (zMat μ N).det⟩ := by
    unfold ldTrP; rw [dif_pos hn, dif_pos hd]
  have hNρ : ∀ ρ ∈ rootsZ Ck μ, evZ R ρ N ≠ 0 := fun ρ hρ => yNorm_neP hC R ρ X (hX ρ hρ)
  have hQ : R.vx (zMat μ N).det ≠ 0 := zMat_det_ne R hμ hsep hd N hNρ
  have hDy := vx_Dy_ne hC R
  have hvx : R.vx (invDenP inp.C (fyP inp.C) * (zMat μ N).det) =
      R.vx (invDenP inp.C (fyP inp.C)) * R.vx (zMat μ N).det := by
    rw [← vxHom_apply, map_mul, vxHom_apply, vxHom_apply]
  have hdne : invDenP inp.C (fyP inp.C) * (zMat μ N).det ≠ 0 := by
    intro h0
    have := congrArg R.vx h0
    rw [hvx] at this
    exact mul_ne_zero hDy hQ (by rw [this]; simp [AlgReal.vx, CPolynomial.toPoly_zero])
  refine ⟨by rw [hldTr]; exact hdne, ?_⟩
  rw [hldTr, GReal.eVal]
  have hnum : ∑ j ∈ Finset.range (gin inp).C.n, G.vx (lget ((List.range inp.C.n).map (fun k =>
      if h : k < inp.C.n then trQ μ (zLift c * S * P ⟨k, h⟩) else 0)) j) * G.bL (powB inp.C.n) j =
      ∑ ρ ∈ rootsZ Ck μ, algebraMap Ck L (cval ρ c) * evZ R ρ S * yVal R ρ P := by
    change ∑ j ∈ Finset.range inp.C.n, _ = _
    rw [← Fin.sum_univ_eq_sum_range (fun j => G.vx (lget _ j) * G.bL (powB inp.C.n) j)]
    have h1 : ∀ j : Fin inp.C.n, G.vx (lget ((List.range inp.C.n).map (fun k =>
        if h : k < inp.C.n then trQ μ (zLift c * S * P ⟨k, h⟩) else 0)) j) * G.bL (powB inp.C.n) j =
        ∑ ρ ∈ rootsZ Ck μ, algebraMap Ck L (cval ρ c) * evZ R ρ S * evZ R ρ (P j) * R.y ^ (j : ℕ) := by
      intro j
      rw [Risch.GC.lget_map_range _ j.2, dif_pos j.2, show G.bL (powB inp.C.n) j = R.y ^ (j : ℕ) from
        G.bL_powB (j : ℕ) j.2, show G.vx (trQ μ (zLift c * S * P ⟨j, j.2⟩)) =
          R.vx (trQ μ (zLift c * S * P j)) from rfl, ← sum_evZ R hμ hsep, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [map_mul, map_mul, evZ_zLift]
    rw [Fintype.sum_congr _ _ h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [yVal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hnum, Finset.sum_div]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hXρ := hX ρ hρ
  have hNe := hNρ ρ hρ
  have hρμ : cval ρ μ = 0 := cval_of_mem_rootsZ hμ0 hρ
  have hSN : evZ R ρ S * evZ R ρ N = R.vx (zMat μ N).det := zInv_mul R hμ hd hρμ N
  have hXW : yVal R ρ X * yVal R ρ w = evZ R ρ N := yNorm_mulP hC R ρ hn X
  have hPv : yVal R ρ P = yVal R ρ (derZ inp.C X) * yVal R ρ w := yVal_mulMatZ hC R ρ _ _
  have hD := derZ_val hC R ρ X
  have hW : yVal R ρ w ≠ 0 := fun h0 => hNe (by rw [← hXW, h0, mul_zero])
  have hS0 : evZ R ρ S ≠ 0 := fun h0 => hQ (by rw [← hSN, h0, zero_mul])
  show _ / G.vx _ = _
  rw [show G.vx (invDenP inp.C (fyP inp.C) * (zMat μ N).det) =
    R.vx (invDenP inp.C (fyP inp.C) * (zMat μ N).det) from rfl, hvx, hPv, hD, ← hSN, ← hXW]
  field_simp

end Risch.AlgC.M4.P8
