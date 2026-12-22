import Risch.GK.C4.ResZero
import Risch.GK.M4.P8.RemBlocksP
import Risch.AlgC.M1.ResDivAll
import Risch.AlgC.M1.ResDivSupp

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the residue divisor by coordinates (decision 1, signed off
2026-12-22: the Trager-style generalized rational branch, §28.52)

Replaces C4-D4's `resRatC` and C4-D5's `resSuppC`/`resDivC` over `K` (the ℚ file is unchanged). Over `K` a residue
has no denominator, so the divisor is taken **per coordinate** over `K`'s ℚ-basis (`ClassCBase.coordQ`, `basis`):

* **`resRatC`** ("every residue lies in `K`"): every irreducible factor over `K` (`ClassCBase.fs`, through `factorK`)
  of both residue polynomials is linear;
* **`resSharedK`** (the part computed once per run; the approved compute-once design): the pair at infinity
  (`R2.finite C.atInf`), the factorization of the remainder's denominator over `K`, the support over `K` (the generic
  `fibreC2` with the run's services `Fk`, `FDk`, `Sk`) and the readings' constant terms (the residues, in `K`) at every
  listed place;
* **`resDenK`**: the common denominator of every ℚ-coordinate of every reading (`denLcmL`);
* **`resCoordK`** (the per-coordinate part, taking the shared part as an argument): coordinate `j`'s integer divisor
  `m·coordQ(q)ⱼ` at every listed place;
* **`resDivK`**: `(m, s, [Δ₀, …, Δ_{d−1}])`. At `K = ℚ` (`d = 1`, `coordQ q = q`) this is C4's `resDivC` with one
  coordinate (`Test/Adr65GKRat.lean` compares the answers).

Algebraic facts (proved): `coordQ_sum_basis` (`q = Σⱼ coordQ(q)ⱼ·basisⱼ`), `resCoordK_spec` (each entry is
`m·coordQ(q)ⱼ` exactly, `m ≥ 1`), and the shape lemmas.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4

open CompPoly Risch Risch.GC Risch.GC.K Risch.AlgCK Risch.GK.GCInt
open Risch.GC.C4 hiding readFinC readInfC resFinC resRatC resSuppC resDivC
open Risch.AlgC.M1 (denLcmL denLcmL_pos den_dvd_denLcmL)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-- **GK-D-R1 `resRatC` over `K`: every residue lies in `K`** — every irreducible factor over `K` of the residue
polynomial at the finite places and of the one at infinity is linear (`factorK`: `ClassCBase.fs`, `[]` at `0`). -/
def resRatC (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (R : BElt K) : Bool :=
  (Risch.GK.M4.P8.factorK (resFinC C.n mc R)).all (fun fe => fe.1.natDegree == 1) && match resInfC C B R with
    | some p => (Risch.GK.M4.P8.factorK p).all fun fe => fe.1.natDegree == 1
    | none => false

/-- The shared part of the residue divisor (computed once per run). -/
structure ResShared (K : Type) [Field K] where
  /-- the run's pair at infinity (`R2.finite C.atInf`) -/
  Bs : OrderBasis K
  mcs : MaxCert K
  /-- the residue support over `K` -/
  s : WSuppK K Unit
  /-- the residues (readings' constant terms) at the finite places, per fibre -/
  qs : List (List K)
  /-- the residues at the places over `∞` -/
  qi : List K

/-- **The residue support over `K`** at the pair at infinity `(Bs, mcs)`: C2's fibres (the generic `fibreC2` with the
run's services `Fk`, `FDk`, `Sk`) over the factors over `K` of the remainder's denominator, and over `x` on `C.atInf`.
The one copy of the support, shared by `resSharedK` and the root-block run's `Risch.GK.C6a.suppK`. -/
def resSuppK (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (R : BElt K) (Bs : OrderBasis K) (mcs : MaxCert K) :
    WSuppK K Unit :=
  ⟨(Risch.GK.M4.P8.factorK R.d).map (fun qe => Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc qe.1),
    Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bs mcs pXK⟩

/-- **GK-D-R2 `resSharedK`.** The pair at infinity, the support over `K` (C2's fibres over the factors over `K` of the
remainder's denominator, and over `x` on `C.atInf` with the pair), and the readings' constant terms; `none` if there
is no pair or a reading fails. Every input is computed from the curve and the remainder (rule 9c). -/
def resSharedK (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (R : BElt K) : Option (ResShared K) :=
  match Risch.GC.R2.finite C.atInf with
  | none => none
  | some (Bs, mcs) => do
    let s : WSuppK K Unit := resSuppK C B mc R Bs mcs
    let qs ← s.fins.mapM fun fw => fw.places.mapM fun w => (readFinC C B R w).map (·.coeff 0)
    let qi ← s.inf.places.mapM fun w => (readInfC C B R w).map (·.coeff 0)
    pure ⟨Bs, mcs, s, qs, qi⟩

/-- All ℚ-coordinates of a list of residues. -/
def coordsAll (l : List K) : List ℚ :=
  l.flatMap fun q => (List.finRange (ClassCBase.d K)).map (ClassCBase.coordQ q)

/-- **GK-D-R3 `resDenK`.** The common denominator of every ℚ-coordinate of every residue. -/
def resDenK (sh : ResShared K) : ℕ := denLcmL (coordsAll (sh.qs.flatten ++ sh.qi))

/-- **GK-D-R4 `resCoordK`** (the per-coordinate part): coordinate `j`'s integer divisor `m·coordQ(q)ⱼ`. -/
def resCoordK (sh : ResShared K) (m : ℕ) (j : Fin (ClassCBase.d K)) : Mults :=
  ⟨sh.qs.map (·.map fun q => (ClassCBase.coordQ q j * (m : ℚ)).num),
    sh.qi.map fun q => (ClassCBase.coordQ q j * (m : ℚ)).num⟩

/-- **GK-D-R5 `resDivK`. The residue divisor by coordinates:** `(m, s, [Δⱼ]ⱼ)`, one integer divisor per
coordinate over `K`'s ℚ-basis, all with the common denominator `m`. -/
def resDivK (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (R : BElt K) :
    Option (ℕ × WSuppK K Unit × List Mults) :=
  (resSharedK C B mc R).map fun sh =>
    (resDenK sh, sh.s, (List.finRange (ClassCBase.d K)).map (resCoordK sh (resDenK sh)))

/-! ## Algebraic facts -/

lemma coordQ_zero : ClassCBase.coordQ (0 : K) = 0 := by
  have h := ClassCBase.coordQ_add (0 : K) 0
  rw [add_zero] at h
  simpa using h

lemma coordQ_sub (a b : K) : ClassCBase.coordQ (a - b) = ClassCBase.coordQ a - ClassCBase.coordQ b := by
  have h := ClassCBase.coordQ_add (a - b) b
  rw [sub_add_cancel] at h
  rw [h]; abel

lemma coordQ_finsum {ι : Type} (t : Finset ι) (f : ι → K) :
    ClassCBase.coordQ (∑ i ∈ t, f i) = ∑ i ∈ t, ClassCBase.coordQ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [coordQ_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ClassCBase.coordQ_add, ih]

/-- **`q = Σⱼ coordQ(q)ⱼ·basisⱼ`** (`coordQ` is injective, additive, ℚ-linear, and the basis has unit coordinates):
the residue is recovered from its coordinates, so the log part `Σⱼ basisⱼ·(gⱼ/m)·log uⱼ` has residue `q`. -/
theorem coordQ_sum_basis (q : K) :
    q = ∑ j, ((ClassCBase.coordQ q j : ℚ) : K) * ClassCBase.basis j := by
  apply eq_of_sub_eq_zero
  apply ClassCBase.coordQ_inj
  rw [coordQ_sub, coordQ_finsum]
  funext i
  simp only [ClassCBase.coordQ_ratMul, ClassCBase.coordQ_basis, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb.symm, mul_zero])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

lemma resDenK_pos (sh : ResShared K) : 1 ≤ resDenK sh := denLcmL_pos _

/-- **`resCoordK_spec`.** At a residue `q` listed in the shared part, coordinate `j`'s entry is exactly
`m·coordQ(q)ⱼ` (`m` clears every coordinate's denominator). -/
theorem resCoordK_spec (sh : ResShared K) (q : K) (hq : q ∈ sh.qs.flatten ++ sh.qi) (j : Fin (ClassCBase.d K)) :
    (((ClassCBase.coordQ q j * (resDenK sh : ℚ)).num : ℤ) : ℚ) = (resDenK sh : ℚ) * ClassCBase.coordQ q j := by
  have hmem : ClassCBase.coordQ q j ∈ coordsAll (sh.qs.flatten ++ sh.qi) :=
    List.mem_flatMap.2 ⟨q, hq, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩
  have hdvd := den_dvd_denLcmL _ hmem
  obtain ⟨k, hk⟩ := hdvd
  have hint : ClassCBase.coordQ q j * (resDenK sh : ℚ) = ((ClassCBase.coordQ q j).num * k : ℤ) := by
    rw [resDenK, hk]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  rw [hint, Rat.num_intCast, ← hint, mul_comm]

/-- The shape of `resDivK`: the shared part's support and denominator, one divisor per coordinate. -/
lemma resDivK_eq {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {R : BElt K} {m : ℕ} {s : WSuppK K Unit}
    {Δs : List Mults} (h : resDivK C B mc R = some (m, s, Δs)) :
    ∃ sh, resSharedK C B mc R = some sh ∧ m = resDenK sh ∧ s = sh.s ∧
      Δs = (List.finRange (ClassCBase.d K)).map (resCoordK sh (resDenK sh)) := by
  unfold resDivK at h
  obtain ⟨sh, hsh, he⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at he
  exact ⟨sh, hsh, he.1.symm, he.2.1.symm, he.2.2.symm⟩

lemma length_resDivK {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {R : BElt K} {m : ℕ} {s : WSuppK K Unit}
    {Δs : List Mults} (h : resDivK C B mc R = some (m, s, Δs)) : Δs.length = ClassCBase.d K := by
  obtain ⟨sh, -, -, -, rfl⟩ := resDivK_eq h
  simp

end Risch.GK.C4
