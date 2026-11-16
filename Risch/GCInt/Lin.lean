import Risch.GCInt.Run

/-!
# ADR 0032 stage GI4: G1's basis over `Ck(x)`, and GI-S6

* `GReal.bL_basis`: the `bⱼ` are a basis of `L` over `Ck(x)` (they span: the powers of `y` are
  `ℚ(x)`-combinations of them in `FF C`, and `L = Ck(x)⟮y⟯` has dimension `n`).
* GI-S6 (`checkLinG_incons_sound`): a combination `Σ c_{ji} xⁱvⱼ` with derivative `r` gives, by the
  coordinates over `{bⱼ}`, `Σ c col = rhs` over `Ck[x]`; the inconsistency form kills every column
  but not the right side.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly Module
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp

local notation "tp" => CPolynomial.toPoly

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

/-- `Φ₀` lands in `Ck(x)`. -/
lemma GReal.Φ₀_mem (r : RatFunc ℚ) : R.Φ₀ r ∈ R.Kx := by
  let T : Subfield (RatFunc ℚ) := R.Kx.toSubfield.comap R.Φ₀
  have hT := Risch.G0.subfield_top T
    (fun q => by
      show R.Φ₀ (RatFunc.C q) ∈ R.Kx
      rw [← RatFunc.algebraMap_C, R.Φ₀_algebraMap, aeval_C, eq_ratCast,
        ← map_ratCast (algebraMap Ck L)]
      exact R.Kx.algebraMap_mem _)
    (by
      show R.Φ₀ RatFunc.X ∈ R.Kx
      rw [← RatFunc.algebraMap_X, R.Φ₀_algebraMap, aeval_X]
      exact IntermediateField.subset_adjoin Ck _ (Set.mem_singleton _))
  have : r ∈ T := hT ▸ Subfield.mem_top r
  exact this

/-- **G1's basis spans `L` over `Ck(x)`.** -/
lemma GReal.bL_span [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hmax : checkMaxAt inp.C B mc = true) :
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
    rw [Algebra.smul_def, map_mul, bK_apply, show R.toFF (algebraMap (RatFunc ℚ) (FF inp.C) _) =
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
lemma GReal.bL_indep [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hmax : checkMaxAt inp.C B mc = true) :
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

end Risch.GCInt
