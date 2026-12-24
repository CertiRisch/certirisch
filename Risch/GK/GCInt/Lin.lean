import Risch.GK.GCInt.Places
import Risch.Algebraic.Generic.G0.Param

/-!
# ADR 0065 GK group 2 (over a field `K`): ADR 0032 stage GI4: G1's basis over `Ck(x)`, and GI-S6

Ported from `Risch/GCInt/Lin.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's old ℚ run
(`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

* `GReal.bL_basis`: the `bⱼ` are a basis of `L` over `Ck(x)` (they span: the powers of `y` are
  `K(x)`-combinations of them in `FF C`, and `L = Ck(x)⟮y⟯` has dimension `n`).
* GI-S6 (`checkLinG_incons_sound`): a combination `Σ c_{ji} xⁱvⱼ` with derivative `r` gives, by the
  coordinates over `{bⱼ}`, `Σ c col = rhs` over `Ck[x]`; the inconsistency form kills every column
  but not the right side.
-/

set_option autoImplicit false

universe u

open Polynomial CompPoly Module
open scoped Differential

set_option linter.unusedSectionVars false

namespace Risch.GK.GCInt

open Risch.GC.K
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Risch.Hyp
open Risch.GC hiding BasisFacts bK bK_apply bv

local notation "tp" => CPolynomial.toPoly

variable {inp : Risch.AlgCK.AlgInputK K} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [CharZero L] [Algebra K Ck] [IsScalarTower K Ck L]
  (R : GReal inp Ck L)

/-- `Φ₀` lands in `Ck(x)`. -/
lemma GReal.Φ₀_mem (r : RatFunc K) : R.Φ₀ r ∈ R.Kx := by
  let T : Subfield (RatFunc K) := R.Kx.toSubfield.comap R.Φ₀
  have hT := Risch.G0.subfield_top T
    (fun q => by
      show R.Φ₀ (RatFunc.C q) ∈ R.Kx
      rw [← RatFunc.algebraMap_C, R.Φ₀_algebraMap, aeval_C, IsScalarTower.algebraMap_apply K Ck L]
      exact R.Kx.algebraMap_mem _)
    (by
      show R.Φ₀ RatFunc.X ∈ R.Kx
      rw [← RatFunc.algebraMap_X, R.Φ₀_algebraMap, aeval_X]
      exact IntermediateField.subset_adjoin Ck _ (Set.mem_singleton _))
  have : r ∈ T := hT ▸ Subfield.mem_top r
  exact this

/-- **G1's basis spans `L` over `Ck(x)`.** -/
lemma GReal.bL_span [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
    (hmax : BasisFacts inp.C B mc) :
    ⊤ ≤ Submodule.span R.Kx (Set.range fun k : Fin inp.C.n => R.bL B k) := by
  set S := Submodule.span R.Kx (Set.range fun k : Fin inp.C.n => R.bL B k)
  -- the powers of `y`
  have hy : ∀ m : ℕ, R.y ^ m ∈ S := by
    intro m
    have h := (bK hmax).sum_repr (yF inp.C ^ m)
    have e : R.y ^ m = R.toFF (yF inp.C ^ m) := by
      rw [map_pow, show R.toFF (yF inp.C) = R.y from R.toFF_root]
    rw [e, ← h, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [Algebra.smul_def, map_mul, bK_apply, show R.toFF (algebraMap (RatFunc K) (FF inp.C) _) =
      R.Φ₀ _ from R.toFF_of _, show R.toFF (bv B inp.C k) = R.bL B k from R.toFF_bE B k]
    have := Submodule.smul_mem S (⟨R.Φ₀ ((bK hmax).repr (yF inp.C ^ m) k), R.Φ₀_mem _⟩ : R.Kx)
      (Submodule.subset_span ⟨k, rfl⟩ : R.bL B k ∈ S)
    exact this
  -- every element is a `Ck(x)`-combination of powers of `y`
  intro z _
  have hz : z ∈ IntermediateField.adjoin R.Kx {R.y} := by rw [R.adjoin_y_eq_top]; trivial
  let pb := IntermediateField.adjoin.powerBasis R.y_isIntegral
  have h := pb.basis.sum_repr ⟨z, hz⟩
  have h2 : (∑ i, (pb.basis.repr ⟨z, hz⟩) i • pb.basis i : (IntermediateField.adjoin R.Kx {R.y})).1 = z :=
    congrArg Subtype.val h
  rw [← h2, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [IntermediateField.coe_smul, PowerBasis.coe_basis, IntermediateField.adjoin.powerBasis_gen,
    SubmonoidClass.coe_pow, IntermediateField.AdjoinSimple.coe_gen]
  exact Submodule.smul_mem _ _ (hy _)

/-- **G1's basis is a basis of `L` over `Ck(x)`.** -/
lemma GReal.bL_indep [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
    (hmax : BasisFacts inp.C B mc) :
    LinearIndependent R.Kx (fun k : Fin inp.C.n => R.bL B k) := by
  have hfd : FiniteDimensional R.Kx L := by
    refine Module.finite_of_finrank_pos ?_
    rw [R.deg]; exact Nat.pos_of_ne_zero fun h0 => by
      have := R.minpoly_y; have h1 := R.fK_natDegree
      rw [h0] at h1
      have h2 := minpoly.natDegree_pos R.y_isIntegral
      rw [this, h1] at h2; omega
  exact linearIndependent_of_top_le_span_of_card_eq_finrank (R.bL_span hmax)
    (by rw [Fintype.card_fin, R.deg])

lemma GReal.vx_mem (p : (Poly K)) : R.vx p ∈ R.Kx := by
  have : R.vx p = R.Φ₀ (algebraMap K[X] (RatFunc K) (tp p)) := by
    rw [R.Φ₀_algebraMap, aeval_def]; rfl
  rw [this]; exact R.Φ₀_mem _

lemma GReal.vx_mul (p q : (Poly K)) : R.vx (p * q) = R.vx p * R.vx q := by
  simp only [GReal.vx, CPolynomial.toPoly_mul, eval₂_mul]

end Risch.GK.GCInt
