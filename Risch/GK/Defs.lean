import Risch.AlgC.M2.RB.Answer
import Risch.GC.C6c5.Defs
import Risch.Fac.Instances
import Risch.AlgC.F2.Deliver
import Risch.GC.C6a.Flatten
import Risch.GC.C6a.FlattenComplete
import Risch.Linear.Arr

/-!
# ADR 0065 field-generic class C, stage 1: the spec over `K₀` (D-K0) and the base-field interface (D-K1)

Definitions verbatim from the signed draft v1 (`~/scratch/adr65/s1/Draft.v1.lean`, ADR 0065 §28.49, signed off
2026-12-21): the class C specification generic in the constant field `K₀` (`AlgInputK`, `Valid`, `SCK`, the answer
types, the realization `AlgRealK`, `Holds`, `meaningK`, `CompleteOn2K`), the conversions from and to the signed ℚ
types (`toK`, `ofKE`, `ofKA`, `ofK`, `toKR`), and `ClassCBase` with its instances at `ℚ` and `NF P`.
-/

set_option autoImplicit false
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.GCInt
open scoped Differential

namespace Risch.AlgCK

universe u
variable (K₀ : Type) [Field K₀]

structure AlgInputK where
  C : Curve K₀
  num : List (Poly K₀)
  den : Poly K₀

variable {K₀}
def AlgInputK.Valid (inp : AlgInputK K₀) : Prop :=
  inp.C.Valid = true ∧ Irreducible inp.C.toPolyK ∧ inp.den ≠ 0
def SCK (inp : AlgInputK K₀) : Prop := inp.Valid ∧ AbsIrr inp.C

variable (K₀)
structure AEltK where
  num : List (List (Poly K₀))
  den : List (Poly K₀)
structure AlgAntider2K where
  v : AEltK K₀
  blocks : List (Poly K₀ × List (Poly K₀ × AEltK K₀))
inductive AlgResult2K (inp : AlgInputK K₀) where
  | integral (a : AlgAntider2K K₀)
  | notElementary
  | refused (why : AlgRefuse)
variable {K₀}

structure AlgRealK (inp : AlgInputK K₀) (Ck L : Type u) [Field Ck] [Field L] [Differential L]
    [Algebra K₀ L] [Algebra Ck L] [CharZero L] where
  x : L
  y : L
  x_deriv : x′ = 1
  curve : inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap K₀ L) x) y = 0
  const : ∀ k : Ck, (algebraMap Ck L k)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap Ck L).range
  gen : IntermediateField.adjoin Ck {x, y} = ⊤

section Meaning
variable {inp : AlgInputK K₀} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K₀ Ck] [Field L]
  [Differential L] [Algebra K₀ L] [Algebra Ck L] [CharZero L]

noncomputable def AlgRealK.vx (R : AlgRealK inp Ck L) (p : Poly K₀) : L :=
  (CPolynomial.toPoly p).eval₂ (algebraMap K₀ L) R.x
noncomputable def AlgRealK.gVal (R : AlgRealK inp Ck L) : L :=
  (∑ i ∈ Finset.range inp.num.length, R.vx (inp.num.getD i 0) * R.y ^ i) / R.vx inp.den
noncomputable def cvalK (ρ : Ck) (c : Poly K₀) : Ck := (CPolynomial.toPoly c).eval₂ (algebraMap K₀ Ck) ρ
noncomputable def AlgRealK.kx (R : AlgRealK inp Ck L) (ρ : Ck) (a : List (Poly K₀)) : L :=
  ∑ j ∈ Finset.range a.length, algebraMap Ck L (cvalK ρ (a.getD j 0)) * R.x ^ j
noncomputable def AlgRealK.eval (R : AlgRealK inp Ck L) (ρ : Ck) (e : AEltK K₀) : L :=
  (∑ i ∈ Finset.range e.num.length, R.kx ρ (e.num.getD i []) * R.y ^ i) / R.kx ρ e.den
open Classical in
noncomputable def rootsZK (Ck : Type u) [Field Ck] [Algebra K₀ Ck] (R : Poly K₀) : Finset Ck :=
  ((CPolynomial.toPoly R).map (algebraMap K₀ Ck)).roots.toFinset
noncomputable def blockValK (R : AlgRealK inp Ck L) (b : Poly K₀ × List (Poly K₀ × AEltK K₀)) : L :=
  ∑ ρ ∈ rootsZK Ck b.1,
    (b.2.map fun cu => algebraMap Ck L (cvalK ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum
def AlgResult2K.Holds (R : AlgRealK inp Ck L) : AlgResult2K K₀ inp → Prop
  | .integral a =>
      (∀ b ∈ a.blocks, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1)) ∧
      R.kx 0 a.v.den ≠ 0 ∧
      (∀ b ∈ a.blocks, ∀ ρ ∈ rootsZK Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
      R.gVal = (R.eval 0 a.v)′ + (a.blocks.map (blockValK R)).sum
  | .notElementary => ¬ HasElementaryIntegralAnyConstants L R.gVal
  | .refused _ => True
end Meaning

def meaningK (S : AlgInputK K₀ → Prop) (inp : AlgInputK K₀) : AlgRefuse → Prop
  | .invalidCurve => inp.C.Valid = false
  | .reducible => ¬ Irreducible inp.C.toPolyK
  | .zeroDenominator => inp.den = 0
  | .outOfScope => ¬ S inp

variable (K₀)
structure CompleteOn2K (S : AlgInputK K₀ → Prop) (run : (inp : AlgInputK K₀) → AlgResult2K K₀ inp) : Prop where
  sound : ∀ (inp : AlgInputK K₀) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K₀ Ck] [Field L]
    [Differential L] [Algebra K₀ L] [Algebra Ck L] [IsScalarTower K₀ Ck L] [CharZero L]
    (R : AlgRealK inp Ck L), (run inp).Holds R
  total : ∀ inp, inp.Valid → S inp → ∀ why, run inp ≠ .refused why
  refused_of_invalid : ∀ inp, ¬ inp.Valid → ∃ why, run inp = .refused why
  refused_meaning : ∀ inp why, run inp = .refused why → meaningK S inp why
variable {K₀}

/-! ## The instance at `ℚ` -/

def toK (inp : AlgInput) : AlgInputK ℚ := ⟨inp.C, inp.num, inp.den⟩
def ofKE (e : AEltK ℚ) : AElt := ⟨e.num, e.den⟩
def ofKA (a : AlgAntider2K ℚ) : AlgAntider2 := ⟨ofKE a.v, a.blocks.map fun b => (b.1, b.2.map fun cu => (cu.1, ofKE cu.2))⟩
def ofK {inp : AlgInput} : AlgResult2K ℚ (toK inp) → AlgResult2 inp
  | .integral a => .integral (ofKA a)
  | .notElementary => .notElementary
  | .refused w => .refused w

def toKR {inp : AlgInput} {Ck L : Type u} [Field Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
    [CharZero L] (R : AlgReal inp Ck L) : AlgRealK (toK inp) Ck L :=
  ⟨R.x, R.y, R.x_deriv, R.curve, R.const, R.constants, R.gen⟩


/-! ## Stage 1: the base-field interface (D-K1, as amended: amendment A, ADR 0065 §28.52, signed off 2026-12-22)

Verbatim from the signed amendment draft (`~/scratch/adr65/s1/dk1a/Draft.lean`), with its proofs (S-K6
`checkPres_sound`, S-K7a/b `presComplete_Q`/`presComplete_NF`, the `NF P` instance's `coordQ_basis`) and their
helpers. D-K1's earlier `B`/`emb` are replaced. -/

section AmendA
open Risch.NumField
/-- **D-K1a-W. The presentation witness** for `K₀[z]/(π)`: an absolute modulus `M` over ℚ; the images in `ℚ[w]/(M)` of
`K₀`'s ℚ-basis; the image `θ` of `z`; and the back matrix: row `i·d + j` gives, from `NF M`'s ℚ-coordinates, the
ℚ-coordinate `j` of the `K₀`-coordinate `i` (in the basis `θ^i`). Data only. -/
structure PresW where
  M : PQ
  ιb : List PQ
  θ : PQ
  back : List (List ℚ)
deriving Inhabited

/-- **D-K1a. What class C needs of its constant field `K₀`** (amendment A): a factorization service; `K₀`'s
ℚ-coordinates (`d = [K₀ : ℚ]`, additive, ℚ-linear, injective) with a basis having unit coordinates; and a producer of
residue-field presentations (untrusted: its output is used only after `checkPres` passes). -/
class ClassCBase (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] where
  fs : Risch.AlgC.FactorSystem K₀
  d : ℕ
  coordQ : K₀ → Fin d → ℚ
  basis : Fin d → K₀
  coordQ_add : ∀ a b, coordQ (a + b) = coordQ a + coordQ b
  coordQ_ratMul : ∀ (q : ℚ) a, coordQ ((q : K₀) * a) = q • coordQ a
  coordQ_inj : ∀ a, coordQ a = 0 → a = 0
  coordQ_basis : ∀ i, coordQ (basis i) = Pi.single i 1
  pres : Poly K₀ → PresW

variable [DecidableEq K₀] [CharZero K₀] [ClassCBase K₀]

/-- `NF M` for a witness (a dummy `ℚ(i)` when `deg M < 2`, which `checkPres` rejects; as C6a-1's `flatField`). -/
def presField (w : PresW) : CompPoly.Extension.ExtensionParams ℚ :=
  if h : 2 ≤ w.M.natDegree then nfParams w.M h else nfParams (pX ^ 2 + 1) Risch.AlgC.M2.two_le_natDegree_sq_add_one

/-- The map `K₀ → NF M` the witness defines, ℚ-linearly from the basis images. -/
def ιOf (w : PresW) (x : K₀) : NF (presField w) :=
  ((List.finRange (ClassCBase.d K₀)).map fun j =>
    NF.ofRat (ClassCBase.coordQ x j) * NF.ofCPoly (w.ιb.getD j 0)).sum

/-- The back map `NF M → K₀ⁿ` (`n = deg π`), from the matrix and `K₀`'s basis. -/
def backOf (n : ℕ) (w : PresW) (y : NF (presField w)) : List K₀ :=
  let dM := (presField w).d
  (List.range n).map fun i => ((List.finRange (ClassCBase.d K₀)).map fun j =>
    (((List.finRange dM).map fun l => ((w.back.getD (i * ClassCBase.d K₀ + j.val) []).getD l.val 0) * NF.coord y l).sum : ℚ)
      * ClassCBase.basis (K₀ := K₀) j).sum

/-- **D-K1a-C. The check** (rule 9c): `M` monic of degree `≥ 2`, irreducible (`checkIrrZ`), of degree `deg π · d`;
`ι` sends `1` to `1` and is multiplicative on basis pairs (so a ring hom, being ℚ-linear); `π^ι(θ) = 0`; and the back
map inverts `Σᵢ ι(cᵢ) θⁱ` on `NF M`'s power basis. -/
def checkPres (π : Poly K₀) (w : PresW) : Bool :=
  let n := π.natDegree
  let d := ClassCBase.d K₀
  decide (2 ≤ w.M.natDegree) && w.M.leadingCoeff == 1 && checkIrrZ w.M (Risch.AlgC.zcertOf w.M) &&
    w.M.natDegree == n * d &&
    ιOf w (1 : K₀) == 1 &&
    ((List.finRange d).all fun i => (List.finRange d).all fun j =>
      ιOf w (ClassCBase.basis i * ClassCBase.basis j) == ιOf w (ClassCBase.basis i) * ιOf w (ClassCBase.basis j)) &&
    ((List.range (n + 1)).map fun k => ιOf w (π.coeff k) * (NF.ofCPoly w.θ) ^ k).sum == 0 &&
    ((List.range (presField w).d).all fun k =>
      let y : NF (presField w) := NF.gen ^ k
      (((backOf (K₀ := K₀) n w y).zipIdx).map fun (p : K₀ × ℕ) => ιOf w p.1 * (NF.ofCPoly w.θ) ^ p.2).sum == y)

/-- **D-K1a-P. The producer is complete** (a proof obligation of each instance, so that S-K1, which assumes it, holds for
every instance): on a monic irreducible `π` with `deg π · d ≥ 2`, its presentation passes `checkPres`. A separate
`Prop` class over `ClassCBase` because `checkPres` reads the instance. -/
class PresComplete (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [ClassCBase K₀] : Prop where
  complete : ∀ π : Poly K₀, π.leadingCoeff = 1 → Irreducible (CPolynomial.toPoly π) →
    2 ≤ π.natDegree * ClassCBase.d K₀ → checkPres π (ClassCBase.pres π) = true

/-- **S-K6 (soundness of the check).** A passing witness presents `K₀[z]/(π)`: `NF M` is a field, `ιOf w` is a ring hom
`K₀ →+* NF M`, `θ` is a root of `π^ι`, and `c ↦ Σᵢ ι(cᵢ) θⁱ` is a bijection `K₀ⁿ → NF M` with inverse `backOf`. -/
theorem checkPres_sound (π : Poly K₀) (w : PresW) (h : checkPres π w = true) :
    Fact (Irreducible (presField w).poly) ∧
      ∃ ι : K₀ →+* NF (presField w), (∀ x, ι x = ιOf w x) ∧
        ((CPolynomial.toPoly π).map ι).eval (NF.ofCPoly w.θ) = 0 ∧
        (∀ y : NF (presField w), (((backOf π.natDegree w y).zipIdx).map fun p => ι p.1 * (NF.ofCPoly w.θ) ^ p.2).sum = y) ∧
        (∀ c : List K₀, c.length = π.natDegree →
          backOf π.natDegree w ((c.zipIdx.map fun p => ι p.1 * (NF.ofCPoly w.θ) ^ p.2).sum) = c) := by
  classical
  simp only [checkPres, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, List.mem_range, forall_const] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hlc⟩, hirr⟩, hdeg⟩, hone⟩, hmulb⟩, hroot⟩, hback⟩ := h
  have hF : Fact (Irreducible (presField w).poly) := by
    simp only [presField, hd, ↓reduceDIte]; exact fact_irreducible_of_checkIrrZ _ hd _ hirr
  refine ⟨hF, ?_⟩
  have hdM : (presField w).d = w.M.natDegree := by simp only [presField, hd, ↓reduceDIte]; rfl
  -- `K₀ = ⊕ ℚ·basis j`
  let cA : K₀ →+ (Fin (ClassCBase.d K₀) → ℚ) := AddMonoidHom.mk' ClassCBase.coordQ ClassCBase.coordQ_add
  have hcs : ∀ f : Fin (ClassCBase.d K₀) → K₀,
      ClassCBase.coordQ (∑ j, f j) = ∑ j, ClassCBase.coordQ (f j) := fun f => map_sum cA f Finset.univ
  have hcsub : ∀ a b : K₀, ClassCBase.coordQ (a - b) = ClassCBase.coordQ a - ClassCBase.coordQ b :=
    fun a b => map_sub cA a b
  have hcomb : ∀ c : Fin (ClassCBase.d K₀) → ℚ,
      ClassCBase.coordQ (∑ j, (c j : K₀) * ClassCBase.basis j) = c := by
    intro c
    rw [hcs]
    simp only [ClassCBase.coordQ_ratMul, ClassCBase.coordQ_basis]
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hexp : ∀ x : K₀, x = ∑ j, (ClassCBase.coordQ x j : K₀) * ClassCBase.basis j := by
    intro x
    refine (sub_eq_zero.mp (ClassCBase.coordQ_inj _ ?_))
    rw [hcsub, hcomb, sub_self]
  -- `ιOf w` is additive, `ℚ`-linear, multiplicative
  have := hF
  have hιsum : ∀ x : K₀, ιOf w x = ∑ j, (ClassCBase.coordQ x j : NF (presField w)) *
      NF.ofCPoly (w.ιb.getD j 0) := by
    intro x; rw [ιOf, ← Fin.sum_univ_def]; rfl
  have hadd : ∀ a b : K₀, ιOf w (a + b) = ιOf w a + ιOf w b := by
    intro a b
    rw [hιsum, hιsum, hιsum, ClassCBase.coordQ_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, Rat.cast_add, add_mul]
  have hsm : ∀ (q : ℚ) (a : K₀), ιOf w ((q : K₀) * a) = (q : NF (presField w)) * ιOf w a := by
    intro q a
    rw [hιsum, hιsum, ClassCBase.coordQ_ratMul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc]
  let ιA : K₀ →+ NF (presField w) := AddMonoidHom.mk' (ιOf w) hadd
  have hsumι : ∀ {β : Type} (s : Finset β) (f : β → K₀), ιOf w (∑ i ∈ s, f i) = ∑ i ∈ s, ιOf w (f i) :=
    fun s f => map_sum ιA f s
  have hlin : ∀ x : K₀, ιOf w x = ∑ j, (ClassCBase.coordQ x j : NF (presField w)) *
      ιOf w (ClassCBase.basis j) := by
    intro x
    conv_lhs => rw [hexp x]
    rw [hsumι]
    simp only [hsm]
  have hmul : ∀ x y : K₀, ιOf w (x * y) = ιOf w x * ιOf w y := by
    intro x y
    have hxy : x * y = ∑ i, ∑ j, ((ClassCBase.coordQ x i * ClassCBase.coordQ y j : ℚ) : K₀) *
        (ClassCBase.basis i * ClassCBase.basis j) := by
      conv_lhs => rw [hexp x, hexp y]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [hxy, hsumι, hlin x, hlin y, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsumι]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsm, hmulb i j]
    push_cast; ring
  let ι : K₀ →+* NF (presField w) :=
    { toFun := ιOf w
      map_one' := hone
      map_mul' := hmul
      map_zero' := map_zero ιA
      map_add' := hadd }
  have hιapp : ∀ x, ι x = ιOf w x := fun _ => rfl
  refine ⟨ι, hιapp, ?_, ?_⟩
  · -- the root
    rw [Polynomial.eval_eq_sum_range' (n := π.natDegree + 1)]
    · rw [← hroot, Risch.GC.list_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_map, ← CPolynomial.coeff_toPoly]; rfl
    · exact Polynomial.natDegree_map_le.trans_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)
  -- the sums over `zipIdx`
  set θ : NF (presField w) := NF.ofCPoly w.θ with hθ
  have hZ : ∀ (c : List K₀) (m : ℕ), ((c.zipIdx m).map fun p => ι p.1 * θ ^ p.2).sum =
      ∑ i ∈ Finset.range c.length, ι (c.getD i 0) * θ ^ (m + i) := by
    intro c
    induction c with
    | nil => intro m; simp
    | cons a l ih =>
      intro m
      rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (m + 1), List.length_cons,
        Finset.sum_range_succ', add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2; omega
  have hZ0 : ∀ c : List K₀, (c.zipIdx.map fun p => ι p.1 * θ ^ p.2).sum =
      ∑ i ∈ Finset.range c.length, ι (c.getD i 0) * θ ^ i := by
    intro c; rw [hZ c 0]; simp only [zero_add]
  -- the linear maps
  let Φ : (Fin π.natDegree → K₀) →ₗ[ℚ] NF (presField w) :=
    { toFun := fun c => ∑ i, ι (c i) * θ ^ (i : ℕ)
      map_add' := fun a b => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun q a => by
        simp only [Pi.smul_apply, map_rat_smul, Finset.smul_sum, smul_mul_assoc, RingHom.id_apply] }
  let Bn : ℕ → NF (presField w) → K₀ := fun i y =>
    ∑ j : Fin (ClassCBase.d K₀), ((∑ l : Fin (presField w).d,
      ((w.back.getD (i * ClassCBase.d K₀ + j.val) []).getD l.val 0) * NF.coord y l : ℚ) : K₀) *
        ClassCBase.basis j
  let Bk : NF (presField w) →ₗ[ℚ] (Fin π.natDegree → K₀) :=
    { toFun := fun y i => Bn i y
      map_add' := fun a b => by
        funext i
        simp only [Bn, NF.coord_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, Rat.cast_add,
          add_mul]
      map_smul' := fun q a => by
        have hc : NF.coord (q • a) = q • NF.coord a := by
          rw [Rat.smul_def, ratCast_eq_ofRat, ← qsmul_eq_ofRat_mul, NF.coord_qsmul]
        funext i
        simp only [Bn, hc]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, Rat.smul_def]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, ← Rat.cast_mul, Finset.mul_sum]
        congr 2
        exact Finset.sum_congr rfl fun l _ => by ring }
  have hbackOf : ∀ y, backOf π.natDegree w y = (List.range π.natDegree).map fun i => Bn i y := by
    intro y
    simp only [backOf, Bn, ← Fin.sum_univ_def]
  have hLB : ∀ y, ((backOf π.natDegree w y).zipIdx.map fun p => ι p.1 * θ ^ p.2).sum = Φ (Bk y) := by
    intro y
    rw [hZ0, hbackOf, List.length_map, List.length_range]
    show _ = ∑ i : Fin π.natDegree, ι (Bn i y) * θ ^ (i : ℕ)
    rw [Fin.sum_univ_eq_sum_range (fun i => ι (Bn i y) * θ ^ i)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  -- the power basis of `NF M`
  have hne : (presField w).poly ≠ 0 := (presField w).monic_poly.ne_zero
  let pb := AdjoinRoot.powerBasis hne
  let bF : Module.Basis (Fin pb.dim) ℚ (NF (presField w)) := pb.basis.map NF.algEquivAdjoinRoot.toLinearEquiv
  have hpbd : pb.dim = (presField w).d := by
    rw [AdjoinRoot.powerBasis_dim, CompPoly.Extension.ExtensionParams.natDegree_poly]
  have hbF : ∀ i, bF i = NF.gen ^ (i : ℕ) := by
    intro i
    simp only [bF, Module.Basis.map_apply, PowerBasis.basis_eq_pow, AlgEquiv.toLinearEquiv_apply,
      map_pow, pb, AdjoinRoot.powerBasis_gen]
    congr 1
    show (NF.equivAdjoinRoot (presField w)).symm (AdjoinRoot.root _) = _
    exact (NF.equivAdjoinRoot _).symm_apply_eq.mpr equivAdjoinRoot_gen.symm
  have hRI : ∀ y, Φ (Bk y) = y := by
    have hext : Φ ∘ₗ Bk = LinearMap.id := by
      refine bF.ext fun i => ?_
      rw [LinearMap.comp_apply, LinearMap.id_apply, hbF, ← hLB]
      exact hback i (hpbd ▸ i.isLt)
    exact fun y => LinearMap.congr_fun hext y
  refine ⟨fun y => (hLB y).trans (hRI y), ?_⟩
  -- dimensions
  let cL : K₀ →ₗ[ℚ] (Fin (ClassCBase.d K₀) → ℚ) :=
    { toFun := ClassCBase.coordQ
      map_add' := ClassCBase.coordQ_add
      map_smul' := fun q a => by rw [Rat.smul_def, ClassCBase.coordQ_ratMul]; rfl }
  have hcbij : Function.Bijective cL := by
    refine ⟨fun a b hab => ?_, fun c => ⟨_, hcomb c⟩⟩
    refine sub_eq_zero.mp (ClassCBase.coordQ_inj _ ?_)
    rw [hcsub]; exact sub_eq_zero.mpr hab
  let cQ := LinearEquiv.ofBijective cL hcbij
  have : Module.Finite ℚ K₀ := Module.Finite.equiv cQ.symm
  have hfK : Module.finrank ℚ K₀ = ClassCBase.d K₀ := cQ.finrank_eq.trans (Module.finrank_fin_fun ℚ)
  have hfF : Module.finrank ℚ (NF (presField w)) = (presField w).d := by
    rw [← (NF.algEquivAdjoinRoot (P := presField w)).toLinearEquiv.finrank_eq, pb.finrank, hpbd]
  have hfr : Module.finrank ℚ (Fin π.natDegree → K₀) = Module.finrank ℚ (NF (presField w)) := by
    rw [Module.finrank_pi_fintype, hfF, hdM, hdeg]
    simp [hfK]
  have hΦinj : Function.Injective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mpr fun y => ⟨Bk y, hRI y⟩
  intro c hc
  let c' : Fin π.natDegree → K₀ := fun i => c.getD i 0
  have hLc : (c.zipIdx.map fun p => ι p.1 * θ ^ p.2).sum = Φ c' := by
    rw [hZ0, hc]
    show _ = ∑ i : Fin π.natDegree, ι (c.getD i 0) * θ ^ (i : ℕ)
    rw [Fin.sum_univ_eq_sum_range (fun i => ι (c.getD i 0) * θ ^ i)]
  have hBk : Bk (Φ c') = c' := hΦinj (hRI _)
  rw [hLc, hbackOf]
  refine List.ext_getElem (by simp [hc]) fun i h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_range]
  have hi : i < π.natDegree := by simpa using h₁
  have := congrFun hBk ⟨i, hi⟩
  rw [← List.getD_eq_getElem c 0 h₂]
  exact this

/-- The presentation the run uses: the producer's, checked. -/
def presOf (π : Poly K₀) : Option PresW :=
  let w := ClassCBase.pres π
  if checkPres π w then some w else none

/-! ## Instances -/

/-- ℚ: `d = 1`; the presentation of `ℚ[z]/(π)` is `π` itself (`M = π`, `θ = w`, `ι = cast`), as the ℚ run today. -/
instance : ClassCBase ℚ where
  fs := Risch.AlgC.factorSystemQ
  d := 1
  coordQ x := fun _ => x
  basis := fun _ => 1
  coordQ_add a b := by funext; simp
  coordQ_ratMul q a := by funext; simp
  coordQ_inj a h := by simpa using congrFun h 0
  coordQ_basis i := by funext j; fin_cases i; fin_cases j; simp
  pres π := ⟨π, [1], pX, (List.range π.natDegree).map fun i => (List.range π.natDegree).map fun l => if i = l then 1 else 0⟩

/-- The ℚ-inverse of a square matrix (as row arrays), column by column through `solveArr`; `none` if singular. -/
def invQ (A : Array (Array ℚ)) : Option (List (List ℚ)) := do
  let N := A.size
  let cols ← (List.range N).mapM fun l =>
    match Risch.Linear.solveArr N N A ((Array.range N).map fun r => if r = l then (1 : ℚ) else 0) with
    | .inl x => some x.toList
    | .inr _ => none
  pure ((List.range N).map fun r => cols.map fun c => c.getD r 0)

section NFInst
variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

/-- The `NF P` producer: C6a-1's `flattenNF` (`M`, the image `β` of `P`'s generator, a root `α`), the basis images
`βʲ`, `θ = α`, and the back matrix inverting `(i, j) ↦ coords(βʲ αⁱ)`. -/
def presNF (π : Poly (NF P)) : PresW :=
  let f := Risch.GC.C6a.flattenNF π
  let w0 : PresW := ⟨f.M, [], 0, []⟩
  let β : NF (presField w0) := NF.ofCPoly f.β
  let α : NF (presField w0) := NF.ofCPoly f.α
  let n := π.natDegree
  let dM := (presField w0).d
  -- column (i·d + j) is coords(βʲ αⁱ); rows are NF M's coordinates
  let colv (c : ℕ) : NF (presField w0) := β ^ (c % P.d) * α ^ (c / P.d)
  let A : Array (Array ℚ) := (Array.range dM).map fun r => (Array.range (n * P.d)).map fun c =>
    if h : r < dM then NF.coord (colv c) ⟨r, h⟩ else 0
  ⟨f.M, (List.range P.d).map fun j => NF.toCPoly (β ^ j), f.α, (invQ A).getD []⟩

instance : ClassCBase (NF P) where
  fs := Risch.AlgC.F2.factorSystemNF P
  d := P.d
  coordQ := NF.coord
  basis i := NF.ofCoord (Pi.single i 1)
  coordQ_add := NF.coord_add
  coordQ_ratMul q a := by rw [ratCast_eq_ofRat, ← qsmul_eq_ofRat_mul, NF.coord_qsmul]
  coordQ_inj := NF.eq_zero_of_coord
  coordQ_basis i := funext fun j => CompPoly.Extension.Ext.coeff_ofFn (P := P) _ j
  pres := presNF
end NFInst

/-! ## S-K7 helpers (proof-only lemmas; no statement or definition above is changed) -/

/-- `y = Σ coord(y)ᵢ·genⁱ` in any `NF Q`. -/
lemma nf_repr {Q : CompPoly.Extension.ExtensionParams ℚ} (y : NF Q) :
    y = ∑ i : Fin Q.d, NF.ofRat (NF.coord y i) * NF.gen ^ (i : ℕ) := by
  apply (NF.equivAdjoinRoot Q).injective
  rw [equivAdjoinRoot_apply, toPoly_toCPoly, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, equivAdjoinRoot_ofRat, equivAdjoinRoot_gen, AdjoinRoot.mk_C,
    AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]

lemma nf_coord_ofCoord {Q : CompPoly.Extension.ExtensionParams ℚ} (c : Fin Q.d → ℚ) :
    NF.coord (NF.ofCoord c : NF Q) = c :=
  funext fun i => CompPoly.Extension.Ext.coeff_ofFn (P := Q) c i

lemma nf_ext {Q : CompPoly.Extension.ExtensionParams ℚ} {a b : NF Q} (h : NF.coord a = NF.coord b) : a = b :=
  CompPoly.Extension.Ext.ext fun i => congrFun h i

lemma nf_ofCPoly_one {Q : CompPoly.Extension.ExtensionParams ℚ} : (NF.ofCPoly 1 : NF Q) = 1 := by
  apply (NF.equivAdjoinRoot Q).injective
  rw [equivAdjoinRoot_ofCPoly, CPolynomial.toPoly_one, map_one, map_one]

lemma nf_ofCPoly_pX {Q : CompPoly.Extension.ExtensionParams ℚ} : (NF.ofCPoly pX : NF Q) = NF.gen := by
  apply (NF.equivAdjoinRoot Q).injective
  rw [equivAdjoinRoot_ofCPoly, toPoly_pX, AdjoinRoot.mk_X, equivAdjoinRoot_gen]

lemma nf_coord_sum {Q : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible Q.poly)] (s : Finset ℕ)
    (V : ℕ → ℚ) (g : ℕ → NF Q) (r : Fin Q.d) :
    NF.coord (∑ c ∈ s, (V c : NF Q) * g c) r = ∑ c ∈ s, V c * NF.coord (g c) r := by
  let cA : NF Q →+ (Fin Q.d → ℚ) := AddMonoidHom.mk' NF.coord NF.coord_add
  have h := congrFun (map_sum cA (fun c => (V c : NF Q) * g c) s) r
  rw [Finset.sum_apply] at h
  refine h.trans (Finset.sum_congr rfl fun c _ => ?_)
  show NF.coord ((V c : NF Q) * g c) r = _
  rw [ratCast_eq_ofRat, ← qsmul_eq_ofRat_mul, NF.coord_qsmul]; rfl

lemma nf_finrank {Q : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible Q.poly)] :
    Module.finrank ℚ (NF Q) = Q.d := by
  rw [← (NF.algEquivAdjoinRoot (P := Q)).toLinearEquiv.finrank_eq,
    (AdjoinRoot.powerBasis Q.monic_poly.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    CompPoly.Extension.ExtensionParams.natDegree_poly]

lemma sum_range_mul' {M : Type*} [AddCommMonoid M] (F : ℕ → M) (n d : ℕ) :
    ∑ c ∈ Finset.range (n * d), F c = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range d, F (i * d + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

omit [DecidableEq K₀] [CharZero K₀] [ClassCBase K₀] in
lemma zipIdx_sum_eq {R : Type} [CommSemiring R] (ι : K₀ →+* R) (θ : R) (c : List K₀) :
    (c.zipIdx.map fun p => ι p.1 * θ ^ p.2).sum = ∑ i ∈ Finset.range c.length, ι (c.getD i 0) * θ ^ i := by
  have hZ : ∀ (c : List K₀) (m : ℕ), ((c.zipIdx m).map fun p => ι p.1 * θ ^ p.2).sum =
      ∑ i ∈ Finset.range c.length, ι (c.getD i 0) * θ ^ (m + i) := by
    intro c
    induction c with
    | nil => intro m; simp
    | cons a l ih =>
      intro m
      rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (m + 1), List.length_cons,
        Finset.sum_range_succ', add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2; omega
  rw [hZ c 0]; simp only [zero_add]

/-- `checkPres` passes when its conjuncts hold, with `ιOf w` a ring hom and the back map a right inverse. -/
lemma checkPres_of (π : Poly K₀) (w : PresW) (hd : 2 ≤ w.M.natDegree) (hlc : w.M.leadingCoeff = 1)
    (hirr : checkIrrZ w.M (Risch.AlgC.zcertOf w.M) = true)
    (hdeg : w.M.natDegree = π.natDegree * ClassCBase.d K₀) (hF : Fact (Irreducible (presField w).poly))
    (ι : K₀ →+* NF (presField w)) (hι : ∀ x, ιOf w x = ι x)
    (hroot : ((CPolynomial.toPoly π).map ι).eval (NF.ofCPoly w.θ) = 0)
    (hback : ∀ y : NF (presField w),
      (((backOf π.natDegree w y).zipIdx).map fun p => ι p.1 * (NF.ofCPoly w.θ) ^ p.2).sum = y) :
    checkPres π w = true := by
  simp only [checkPres, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, List.mem_range, forall_const]
  refine ⟨⟨⟨⟨⟨⟨⟨hd, hlc⟩, hirr⟩, hdeg⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [hι, map_one]
  · intro i j; rw [hι, hι, hι, map_mul]
  · simp only [hι]
    rw [Polynomial.eval_eq_sum_range' (n := π.natDegree + 1)] at hroot
    · rw [Risch.GC.list_sum_range, ← hroot]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_map, ← CPolynomial.coeff_toPoly]
    · exact Polynomial.natDegree_map_le.trans_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)
  · intro k _
    simp only [hι]
    exact hback _

open scoped Matrix in
/-- The ℚ-inverse from `invQ` is a right inverse when the matrix is onto (`solveArr`'s spec). -/
lemma invQ_spec (A : Array (Array ℚ)) (N : ℕ) (hA : A.size = N)
    (hsurj : ∀ u : Fin N → ℚ, ∃ v, Risch.Linear.Arr.toMatrix N N A *ᵥ v = u) (l : Fin N) :
    Risch.Linear.Arr.toMatrix N N A *ᵥ (fun r : Fin N => ((((invQ A).getD []).getD r []).getD l 0)) =
      Pi.single l 1 := by
  subst hA
  let e : ℕ → Array ℚ := fun l => (Array.range A.size).map fun r => if r = l then (1 : ℚ) else 0
  have hsol : ∀ l, ∃ x, Risch.Linear.solveArr A.size A.size A (e l) = .inl x ∧
      Risch.Linear.Arr.toMatrix A.size A.size A *ᵥ Risch.Linear.Arr.toVec A.size x =
        Risch.Linear.Arr.toVec A.size (e l) := by
    intro l
    have hs := Risch.Linear.solve_spec A.size A.size (Risch.Linear.Arr.toMatrix A.size A.size A)
      (Risch.Linear.Arr.toVec A.size (e l))
    rw [← Risch.Linear.solveArr_eq] at hs
    cases h : Risch.Linear.solveArr A.size A.size A (e l) with
    | inl x => simp only [h, Sum.map_inl] at hs; exact ⟨x, rfl, hs⟩
    | inr y =>
      simp only [h, Sum.map_inr] at hs
      obtain ⟨hy, hyu⟩ := hs
      obtain ⟨v, hv⟩ := hsurj (Risch.Linear.Arr.toVec A.size (e l))
      exact absurd (by rw [← hv, Matrix.dotProduct_mulVec, hy]; simp) hyu
  choose x hx hxs using hsol
  have hm : ((List.range A.size).mapM fun l =>
      match Risch.Linear.solveArr A.size A.size A ((Array.range A.size).map fun r => if r = l then (1 : ℚ) else 0) with
      | .inl x => some x.toList
      | .inr _ => none) = some ((List.range A.size).map fun l => (x l).toList) := by
    show _ = pure _
    rw [← List.mapM_pure]
    congr 1; funext l
    show (match Risch.Linear.solveArr A.size A.size A (e l) with | .inl x => some x.toList | .inr _ => none) = _
    rw [hx l]; rfl
  have hinv : invQ A = some ((List.range A.size).map fun r =>
      ((List.range A.size).map fun l => (x l).toList).map fun c => c.getD r 0) := by
    unfold invQ
    dsimp only
    rw [hm]; rfl
  have hv : (fun r : Fin A.size => ((((invQ A).getD []).getD r []).getD l 0)) =
      Risch.Linear.Arr.toVec A.size (x l) := by
    funext r
    rw [hinv]
    simp [Risch.Linear.Arr.toVec, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, r.isLt, l.isLt]
  rw [hv, hxs]
  funext r
  simp [Risch.Linear.Arr.toVec, e, Array.getD_eq_getD_getElem?, r.isLt, Pi.single_apply, Fin.ext_iff]

/-- **S-K7a/b (the instances' completeness).** -/
theorem presComplete_Q : PresComplete ℚ := ⟨by
  intro π hlc hirr hdeg
  have hd : 2 ≤ (ClassCBase.pres π).M.natDegree := by
    have h1 : ClassCBase.d ℚ = 1 := rfl
    rw [h1, mul_one] at hdeg; exact hdeg
  have hc : checkIrrZ (ClassCBase.pres π).M (Risch.AlgC.zcertOf (ClassCBase.pres π).M) = true :=
    Risch.AlgC.zcertOf_complete π hlc hirr
  have hF : Fact (Irreducible (presField (ClassCBase.pres π)).poly) := by
    simp only [presField, hd, ↓reduceDIte]; exact fact_irreducible_of_checkIrrZ _ hd _ hc
  have hdM : (presField (ClassCBase.pres π)).d = π.natDegree := by simp only [presField, hd, ↓reduceDIte]; rfl
  have hpoly : (presField (ClassCBase.pres π)).poly = CPolynomial.toPoly π := by
    simp only [presField, hd, ↓reduceDIte]; exact nfParams_poly _ hd hlc
  let ι : ℚ →+* NF (presField (ClassCBase.pres π)) := Rat.castHom _
  have hι : ∀ x, ιOf (ClassCBase.pres π) x = ι x := by
    intro x
    rw [ιOf, ← Fin.sum_univ_def]
    show ∑ j : Fin 1, NF.ofRat x * NF.ofCPoly (([1] : List PQ).getD j 0) = _
    rw [Fin.sum_univ_one]
    show NF.ofRat x * NF.ofCPoly 1 = _
    rw [nf_ofCPoly_one, mul_one]; rfl
  refine checkPres_of π (ClassCBase.pres π) hd (by exact hlc) hc (by exact (mul_one _).symm) hF ι hι ?_ ?_
  · show ((CPolynomial.toPoly π).map ι).eval (NF.ofCPoly pX) = 0
    rw [nf_ofCPoly_pX]
    apply (NF.equivAdjoinRoot (presField (ClassCBase.pres π))).injective
    rw [← RingEquiv.coe_toRingHom, Risch.GC.C6a.map_eval_hom, map_zero, RingEquiv.coe_toRingHom,
      equivAdjoinRoot_gen, show ((NF.equivAdjoinRoot (presField (ClassCBase.pres π)) :
        NF (presField (ClassCBase.pres π)) →+* AdjoinRoot (presField (ClassCBase.pres π)).poly).comp ι) =
        AdjoinRoot.of (presField (ClassCBase.pres π)).poly from Subsingleton.elim _ _,
      Polynomial.eval_map]
    conv_lhs => rw [← hpoly]
    exact AdjoinRoot.eval₂_root _
  · intro y
    rw [zipIdx_sum_eq]
    have hlen : (backOf (K₀ := ℚ) π.natDegree (ClassCBase.pres π) y).length = π.natDegree := by simp [backOf]
    have hget : ∀ i (hi : i < π.natDegree), (backOf (K₀ := ℚ) π.natDegree (ClassCBase.pres π) y).getD i 0 =
        NF.coord y ⟨i, hdM ▸ hi⟩ := by
      intro i hi
      rw [backOf, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
        ← Fin.sum_univ_def]
      show ∑ j : Fin 1, (((List.finRange (presField (ClassCBase.pres π)).d).map fun l =>
          ((((List.range π.natDegree).map fun i => (List.range π.natDegree).map fun l =>
            if i = l then (1 : ℚ) else 0).getD (i * 1 + j.val) []).getD l.val 0) * NF.coord y l).sum : ℚ) * 1 = _
      rw [Fin.sum_univ_one, ← Fin.sum_univ_def, mul_one,
        Finset.sum_eq_single (⟨i, hdM ▸ hi⟩ : Fin (presField (ClassCBase.pres π)).d)]
      · simp [List.getD_eq_getElem?_getD, hi]
      · intro l _ hl
        have hl' : l.val < π.natDegree := hdM ▸ l.isLt
        have hne : i ≠ l.val := fun h => hl (Fin.ext h.symm)
        simp [List.getD_eq_getElem?_getD, hi, hl', hne]
      · simp
    have hR : y = ∑ i ∈ Finset.range (presField (ClassCBase.pres π)).d,
        NF.ofRat (if h : i < (presField (ClassCBase.pres π)).d then NF.coord y ⟨i, h⟩ else 0) * NF.gen ^ i := by
      conv_lhs => rw [nf_repr y]
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dif_pos i.isLt]
    have hrg : Finset.range (presField (ClassCBase.pres π)).d = Finset.range π.natDegree := by rw [hdM]
    rw [hrg] at hR
    conv_rhs => rw [hR]
    rw [hlen]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hget i hi, dif_pos (hdM ▸ hi)]
    show ((NF.coord y _ : ℚ) : NF (presField (ClassCBase.pres π))) * (NF.ofCPoly pX) ^ i = _
    rw [nf_ofCPoly_pX]; rfl⟩
section NFComplete
variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

open scoped Matrix in
/-- The NF producer's output passes, given C6a-1's facts (the field, the hom, the root) and the degree. -/
lemma checkPres_NF_of (π : Poly (NF P)) (hirr : Irreducible (CPolynomial.toPoly π)) (w : PresW)
    (hd : 2 ≤ w.M.natDegree) (hlcM : w.M.leadingCoeff = 1)
    (hirrM : checkIrrZ w.M (Risch.AlgC.zcertOf w.M) = true) (hdeg : w.M.natDegree = π.natDegree * P.d)
    (hF : Fact (Irreducible (presField w).poly))
    (β : NF (presField w)) (ι : NF P →+* NF (presField w)) (hgen : ι NF.gen = β)
    (hroot : ((CPolynomial.toPoly π).map ι).eval (NF.ofCPoly w.θ) = 0)
    (hιb : w.ιb = (List.range P.d).map fun j => NF.toCPoly (β ^ j))
    (hback : w.back = (invQ ((Array.range (presField w).d).map fun r =>
        (Array.range (π.natDegree * P.d)).map fun c =>
          if h : r < (presField w).d then NF.coord (β ^ (c % P.d) * (NF.ofCPoly w.θ : NF (presField w)) ^ (c / P.d)) ⟨r, h⟩
          else 0)).getD []) :
    checkPres π w = true := by
  set θ : NF (presField w) := NF.ofCPoly w.θ with hθ
  set N := (presField w).d with hNdef
  set n := π.natDegree with hn
  have hN : N = n * P.d := by simp only [N, presField, hd, ↓reduceDIte]; exact hdeg
  have hdpos : 0 < P.d := P.d_pos
  -- `ι` in coordinates
  have hιx : ∀ x : NF P, ι x = ∑ j : Fin P.d, (NF.coord x j : NF (presField w)) * β ^ (j : ℕ) := by
    intro x
    conv_lhs => rw [nf_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hgen, ← ratCast_eq_ofRat, map_ratCast]
  have hιOf : ∀ x : NF P, ιOf w x = ι x := by
    intro x
    rw [hιx, ιOf, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) < P.d := j.isLt
    rw [hιb, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range,
      Risch.GC.C6a.ofCPoly_toCPoly]
    rfl
  let coordN : NF P → ℕ → ℚ := fun x j => if h : j < P.d then NF.coord x ⟨j, h⟩ else 0
  have hιN : ∀ x : NF P, ι x = ∑ j ∈ Finset.range P.d, (coordN x j : NF (presField w)) * β ^ j := by
    intro x
    rw [hιx, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coordN, dif_pos j.isLt]
  have hιbasis : ∀ j : Fin P.d, ι (NF.ofCoord (Pi.single j 1)) = β ^ (j : ℕ) := by
    intro j
    rw [hιx, nf_coord_ofCoord, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  let colv : ℕ → NF (presField w) := fun c => β ^ (c % P.d) * θ ^ (c / P.d)
  -- the reindexing `c = i·d + j`
  have hcomb : ∀ V : ℕ → ℚ, ∑ c ∈ Finset.range N, (V c : NF (presField w)) * colv c =
      ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range P.d, (V (i * P.d + j) : NF (presField w)) * β ^ j) * θ ^ i := by
    intro V
    rw [hN, sum_range_mul']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have h1 : (i * P.d + j) % P.d = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have h2 : (i * P.d + j) / P.d = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hdpos, Nat.div_eq_of_lt hj, zero_add]
    simp only [colv, h1, h2, mul_assoc]
  -- the matrix
  set A : Array (Array ℚ) := (Array.range N).map fun r =>
      (Array.range (n * P.d)).map fun c =>
        if h : r < N then NF.coord (β ^ (c % P.d) * θ ^ (c / P.d)) ⟨r, h⟩ else 0 with hAdef
  have hAs : A.size = N := by simp [A]
  have hAe : ∀ r c : Fin N, Risch.Linear.Arr.toMatrix N N A r c = NF.coord (colv c) r := by
    intro r c
    have hc : (c : ℕ) < n * P.d := hN ▸ c.isLt
    simp [Risch.Linear.Arr.toMatrix, A, Array.getD_eq_getD_getElem?, r.isLt, hc, colv]
  -- `Φ : K₀ⁿ → NF M` is injective, hence onto
  let Φ : (Fin n → NF P) →ₗ[ℚ] NF (presField w) :=
    { toFun := fun c => ∑ i, ι (c i) * θ ^ (i : ℕ)
      map_add' := fun a b => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun q a => by
        simp only [Pi.smul_apply, map_rat_smul, Finset.smul_sum, smul_mul_assoc, RingHom.id_apply] }
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hc' : ∑ i, ι (c i) * θ ^ (i : ℕ) = 0 := hc
    let r : Polynomial (NF P) := ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    have hr : (r.map ι).eval θ = 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_finsetSum]
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
      exact hc'
    have hr0 : r = 0 := by
      by_contra hne
      have hdr : r.natDegree < n := (Polynomial.natDegree_lt_iff_degree_lt hne).2 (Polynomial.degree_sum_fin_lt c)
      have hnd : ¬ CPolynomial.toPoly π ∣ r := fun hdv => by
        have := Polynomial.natDegree_le_of_dvd hdv hne
        rw [← CPolynomial.natDegree_toPoly] at this; omega
      obtain ⟨a, b, hab⟩ := (Irreducible.coprime_iff_not_dvd hirr).2 hnd
      have := congrArg (fun p => (p.map ι).eval θ) hab
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul, hroot, hr,
        Polynomial.map_one, Polynomial.eval_one, mul_zero, add_zero] at this
      exact zero_ne_one this
    funext i
    have := congrArg (fun p => Polynomial.coeff p i) hr0
    simp only [r, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single i (fun b _ hb => if_neg fun h => hb (Fin.ext h).symm) (by simp)] at this
    simpa using this
  have hfr : Module.finrank ℚ (Fin n → NF P) = Module.finrank ℚ (NF (presField w)) := by
    rw [Module.finrank_pi_fintype, nf_finrank, nf_finrank, ← hNdef, hN]
    simp
  have hΦsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hΦinj
  -- coordinates of a combination of the columns
  have hAv : ∀ (V : ℕ → ℚ) (r : Fin N), (Risch.Linear.Arr.toMatrix N N A *ᵥ fun c : Fin N => V c) r =
      NF.coord (∑ c ∈ Finset.range N, (V c : NF (presField w)) * colv c) r := by
    intro V r
    rw [nf_coord_sum, Matrix.mulVec, dotProduct, Finset.sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hAe, mul_comm]
  have hsurj : ∀ u : Fin N → ℚ, ∃ v, Risch.Linear.Arr.toMatrix N N A *ᵥ v = u := by
    intro u
    obtain ⟨c, hc⟩ := hΦsurj (NF.ofCoord u)
    let cN : ℕ → NF P := fun i => if h : i < n then c ⟨i, h⟩ else 0
    let V : ℕ → ℚ := fun c' => coordN (cN (c' / P.d)) (c' % P.d)
    refine ⟨fun c' => V c', funext fun r => ?_⟩
    rw [hAv, hcomb]
    have hsum : ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range P.d, (V (i * P.d + j) : NF (presField w)) * β ^ j) * θ ^ i =
        Φ c := by
      show _ = ∑ i : Fin n, ι (c i) * θ ^ (i : ℕ)
      have e1 : ∑ i : Fin n, ι (c i) * θ ^ (i : ℕ) = ∑ i ∈ Finset.range n, ι (cN i) * θ ^ i := by
        rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [cN, dif_pos i.isLt]
      rw [e1]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [hιN]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have h1 : (i * P.d + j) % P.d = j := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
        have h2 : (i * P.d + j) / P.d = i := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hdpos, Nat.div_eq_of_lt hj, zero_add]
        simp only [V, h1, h2]
    rw [hsum, hc, nf_coord_ofCoord]
  -- the back matrix is a right inverse
  have hX := invQ_spec A N hAs hsurj
  have hXr : ∀ (l r : Fin N), ∑ c ∈ Finset.range N, NF.coord (colv c) r * (w.back.getD c []).getD l 0 =
      if r = l then 1 else 0 := by
    intro l r
    have := congrFun (hX l) r
    rw [Matrix.mulVec, dotProduct, Pi.single_apply] at this
    rw [← this, hback, Finset.sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hAe]
  refine checkPres_of π w hd hlcM hirrM hdeg hF ι hιOf hroot fun y => ?_
  rw [zipIdx_sum_eq]
  let W : ℕ → ℚ := fun c => ∑ l : Fin N, (w.back.getD c []).getD l.val 0 * NF.coord y l
  have hbk : backOf n w y = (List.range n).map fun i =>
      ∑ j : Fin P.d, ((W (i * P.d + j) : ℚ) : NF P) * NF.ofCoord (Pi.single j 1) := by
    simp only [backOf, W, ← Fin.sum_univ_def]; rfl
  rw [hbk, List.length_map, List.length_range]
  have hlhs : ∑ i ∈ Finset.range n, ι (((List.range n).map fun i =>
      ∑ j : Fin P.d, ((W (i * P.d + j) : ℚ) : NF P) * NF.ofCoord (Pi.single j 1)).getD i 0) * θ ^ i =
      ∑ c ∈ Finset.range N, (W c : NF (presField w)) * colv c := by
    rw [hcomb]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range, map_sum]
    congr 1
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_ratCast, hιbasis]
  rw [hlhs]
  refine nf_ext (funext fun r => ?_)
  rw [nf_coord_sum]
  simp only [W, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ l : Fin N, ∑ c ∈ Finset.range N, (w.back.getD c []).getD l.val 0 * NF.coord y l * NF.coord (colv c) r =
      NF.coord y l * (if r = l then 1 else 0) := by
    intro l
    rw [← hXr l r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end NFComplete

theorem presComplete_NF {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] :
    PresComplete (NF P) := ⟨by
  intro π hlc hirr _
  have hmon : (CPolynomial.toPoly π).Monic := by
    rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hlc
  have hc := Risch.GC.C6a.checkFlat_flattenNF π hlc hirr
  obtain ⟨hF, ι, -, hgen, hroot⟩ := Risch.GC.C6a.checkFlat_sound π _ hc
  have hc' := hc
  simp only [Risch.GC.C6a.checkFlat, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc'
  obtain ⟨⟨⟨⟨hd, hlcM⟩, hirrM⟩, -⟩, -⟩ := hc'
  have hfM : (Risch.GC.C6a.flattenNF π).M = Risch.AlgC.F2.normQ (Risch.AlgC.F2.shiftNF
      ((Risch.AlgC.F2.findShift π (Risch.AlgC.F2.shiftBound π) : ℕ) : ℚ) π) := by
    unfold Risch.GC.C6a.flattenNF; dsimp only; split <;> rfl
  have hdegM : (Risch.GC.C6a.flattenNF π).M.natDegree = π.natDegree * P.d := by
    rw [hfM, CPolynomial.natDegree_toPoly, Risch.GC.C6a.natDegree_normQ_shift π hmon, mul_comm]
  exact checkPres_NF_of π hirr (presNF π) hd hlcM hirrM hdegM hF _ ι hgen hroot rfl rfl⟩
instance : PresComplete ℚ := presComplete_Q
instance {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] : PresComplete (NF P) := presComplete_NF

end AmendA

end Risch.AlgCK
