import Risch.AlgC.M3.InfCondSpec3
import Risch.AlgC.M3.InfMatch3
import Risch.AlgC.M3.PrinK3Aux

/-!
# ADR 0060 stage S5a: the rows of a listed place at infinity and its valuation (for `prinOfK3`)

**Cyclic-specific.** `place_rows_iff`: for a listed place at infinity `i` (`PlaceIs C.atInf s.inf.places[i] w`), on the
unknowns (weights `≤ M`), the rows of `condInfMono` (with `θ_i = thetaW e r' μ cinv ys`) vanish iff
`log v_w(z) ≤ M − c`, `z = Σ uₖ yᵏ` the combination. The roots `τ` of `μ_i^σ` give the points `θ_i(τ)` over `w`
(`overInf_iff_theta`, `resW_z0`), where `ordK3 = −log v_w` (`ordK3_bridge_inf_gen`), and `rows_iff_ordK3` applies.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.GC.K Risch.AlgC.M2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

local notation "tp" => CPolynomial.toPoly

/-- `ev` ignores reduction mod a monic `μ`. -/
lemma ev_modByMonic {μ : Poly K} (hμ : (tp μ).Monic) (a : Poly K) : ev μ (a.modByMonic μ) = ev μ a := by
  rw [Risch.GC.K.ev_apply, Risch.GC.K.ev_apply, AdjoinRoot.mk_eq_mk,
    CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ ((CPolynomial.monic_toPoly_iff _).mpr hμ)]
  have h := Polynomial.modByMonic_add_div (tp a) (tp μ)
  exact ⟨-(tp a /ₘ tp μ), by linear_combination h⟩

/-- The coordinates of a combination, through `σ`, are `bVecL`. -/
lemma map_combUK {L : Type*} [Field L] (σ : K →+* L) (n : ℕ) (us : List (ℕ × ℕ)) (x : Fin us.length → K)
    (k : Fin n) :
    (tp (lget (combUK n us fun c => if h : c < us.length then x ⟨c, h⟩ else 0) k)).map σ =
      Risch.AlgC.M1.bVecL n us (fun j => σ (x j)) k := by
  ext l
  rw [coeff_map, coeff_combUK n us _ k l k.2, Risch.AlgC.M1.coeff_bVecL, map_sum,
    ← Fin.sum_univ_eq_sum_range (fun c => σ (if us.getD c (0, 0) = ((k : ℕ), l) then
      (if h : c < us.length then x ⟨c, h⟩ else 0) else 0))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem _ _ j.2, dif_pos j.2]
  simp only [List.get_eq_getElem, Prod.ext_iff]
  split_ifs <;> simp

open Risch.AlgC (IrrCertSystem) in
/-- **The rows of a listed place at infinity and its valuation** (cyclic-specific). -/
theorem place_rows_iff {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : WSuppK K W}
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) {f : Poly K} (hf : Risch.GC.K.superF C = some f)
    (i : ℕ) (hi : i < s.inf.places.length) (w : InfPlace C)
    (hPl : PlaceIs C.atInf s.inf.places[i] w.1.asIdeal)
    (hlen : (infArith C.n f.natDegree).2.2.2 < (s.inf.places[i]).ys.length)
    (M c : ℕ) (us : List (ℕ × ℕ))
    (hU : ∀ kl ∈ us, kl.1 < C.n ∧ (C.n / Nat.gcd C.n f.natDegree) * kl.2 +
      (f.natDegree / Nat.gcd C.n f.natDegree) * kl.1 ≤ M)
    (x : Fin us.length → K)
    (hz0 : vecL (powBK C.n) C (combUK C.n us fun c => if h : c < us.length then x ⟨c, h⟩ else 0) ≠ 0) :
    (∀ r < C.n / Nat.gcd C.n f.natDegree,
      ∀ j < costK (C.n / Nat.gcd C.n f.natDegree) (f.natDegree / Nat.gcd C.n f.natDegree) M c r,
      ∀ q, ∑ t : Fin us.length, x t * (resCoords (s.inf.places[i]).μ
        ((serInf (C.n / Nat.gcd C.n f.natDegree) (f.natDegree / Nat.gcd C.n f.natDegree) M
          (costK (C.n / Nat.gcd C.n f.natDegree) (f.natDegree / Nat.gcd C.n f.natDegree) M c r) r (s.inf.places[i]).μ
          (auxBranch (Nat.gcd C.n f.natDegree)
            ((List.range (C.n / Nat.gcd C.n f.natDegree)).foldl (fun a r => max a
              (costK (C.n / Nat.gcd C.n f.natDegree) (f.natDegree / Nat.gcd C.n f.natDegree) M c r)) 0)
            (s.inf.places[i]).μ f
            (thetaW (C.n / Nat.gcd C.n f.natDegree) (infArith C.n f.natDegree).2.2.2 (s.inf.places[i]).μ
              (s.inf.places[i]).cinv (s.inf.places[i]).ys))
          (us.get t).1 (us.get t).2).getD j 0)).getD q 0 = 0) ↔
    ((((c : ℤ) - M) : ℤ) : WithTop ℤ) ≤
      ((-(WithZero.log (Place.val C (.inr w)
        (vecL (powBK C.n) C (combUK C.n us fun c => if h : c < us.length then x ⟨c, h⟩ else 0)))) : ℤ) : WithTop ℤ) := by
  classical
  let _ : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  set σ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K) with hσ
  have hf0 := superF_ne_zero3 hf
  have htp0 : tp f ≠ 0 := fun h => hf0 (CPolynomial.toPoly_injective (h.trans CPolynomial.toPoly_zero.symm))
  have hn2 := Risch.G5.K.two_le_n_of_superFK hf
  set F := (tp f).map σ with hF
  have hFd : F.natDegree = f.natDegree := by
    rw [hF, natDegree_map_eq_of_injective σ.injective, CPolynomial.natDegree_toPoly]
  have hmem : s.inf.places[i] ∈ s.inf.places := List.getElem_mem hi
  have pc := Risch.GC.K.placeCheck_of ((checkFibre_spec hs.fibInf).1 _ hmem)
  have hX : tp s.inf.π = X := by rw [hs.piInf, pXK, CPolynomial.X_toPoly]
  haveI : Fact (Irreducible (tp (s.inf.places[i]).μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hμm := Risch.GC.K.monic_of_lc pc.μlc
  obtain ⟨ε, hε, hval⟩ := hPl
  have hw := placeW_eq_of_val hε w hval
  -- `θ` is the residue of `z₀`
  have hE := infExp_eq_of_superF hf
  have hr' : (infArith C.n f.natDegree).2.2.2 = (C.n * C.infExp - f.natDegree) / Nat.gcd C.n f.natDegree := by
    simp only [infArith, hE]
  have hres := resW_z0 hε pc hf hX w hval (by rw [← hr']; exact hlen)
  set θ := thetaW (C.n / Nat.gcd C.n f.natDegree) (infArith C.n f.natDegree).2.2.2 (s.inf.places[i]).μ
    (s.inf.places[i]).cinv (s.inf.places[i]).ys with hθdef
  have hθ : Risch.GC.K.resW hε (z0OC hf) = ev (s.inf.places[i]).μ θ := by
    rw [hres, hθdef, thetaW, ev_modByMonic hμm, map_mul, map_pow, map_pow, hr']
  -- the points over `w`, and `θ(t)ᵍ = lc`
  have hov : ∀ t : AlgebraicClosure K, evK σ t (s.inf.places[i]).μ = 0 → OverPlσ3 σ C f (.inr w) (.inr (evK σ t θ)) :=
    fun t ht => (overInf_iff_theta hε pc hf σ w hw θ hθ _).2 ⟨t, by rw [← evK_apply]; exact ht, by rw [evK_apply]⟩
  have hθg : ∀ t : AlgebraicClosure K, evK σ t (s.inf.places[i]).μ = 0 →
      evK σ t θ ^ Nat.gcd C.n F.natDegree = F.leadingCoeff := by
    intro t ht
    have hR := (hov t ht).1
    have h1 : (infDatumK1 C.n (tp f)).R.map σ = X ^ Nat.gcd C.n F.natDegree - Polynomial.C F.leadingCoeff := by
      show (X ^ Nat.gcd C.n (tp f).natDegree - Polynomial.C (tp f).leadingCoeff).map σ = _
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, hF, natDegree_map_eq_of_injective σ.injective,
        leadingCoeff_map_of_injective σ.injective]
    rw [h1, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hR
    exact hR
  -- a root
  have hμσ : (tp (s.inf.places[i]).μ).map σ ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 hμm.ne_zero
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root ((tp (s.inf.places[i]).μ).map σ)
    (by rw [degree_map_eq_of_injective σ.injective]
        exact (Polynomial.degree_pos_of_irreducible Fact.out).ne')
  have hτ' : evK σ τ (s.inf.places[i]).μ = 0 := by rw [evK_apply, ← eval_map]; exact hτ
  -- the rows at `τ`
  have hU' : ∀ kl ∈ us, kl.1 < C.n ∧ (C.n / Nat.gcd C.n F.natDegree) * kl.2 +
      (F.natDegree / Nat.gcd C.n F.natDegree) * kl.1 ≤ M := by rw [hFd]; exact hU
  have key := rows_iff_ordK3 σ C.n hn2 f htp0 (s.inf.places[i]).μ θ hμm M c us hU' x hθg τ hτ'
  rw [hFd] at key
  rw [key]
  -- the bridge
  set z := vecL (powBK C.n) C (combUK C.n us fun c => if h : c < us.length then x ⟨c, h⟩ else 0) with hz
  set b : Fin C.n → K[X] := fun k => tp (lget (combUK C.n us fun c => if h : c < us.length then x ⟨c, h⟩ else 0) k)
    with hb
  have hzb : Risch.G5.K.InRK C z b := by
    rw [Risch.G5.K.InRK, hz, Risch.GC.K.vecL_powB, ← Fin.sum_univ_eq_sum_range (fun k =>
      algebraMap (Polynomial K) (FF C) (tp (lget (combUK C.n us fun c => if h : c < us.length then x ⟨c, h⟩ else 0) k)) *
        yF C ^ k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← IsScalarTower.algebraMap_apply]
  have hbr := ordK3_bridge_inf_gen σ hf hf0 w z b hzb hz0 (evK σ τ θ) (hov τ hτ')
  have hbm : (fun k => (b k).map σ) = Risch.AlgC.M1.bVecL C.n us (fun j => σ (x j)) := by
    funext k; exact map_combUK σ C.n us x k
  rw [hbm] at hbr
  rw [hbr]

end Risch.AlgC.M3
