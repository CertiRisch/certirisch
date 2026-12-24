import Risch.GK.C6c.SemRBNotPrin
import Risch.GK.M2.RB.PsiSoundK
import Risch.Algebraic.Generic.AlgC.M2.RB.LogBlocks
import Risch.Algebraic.Generic.AlgC.M2.RB.PsiOf

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the root-block log blocks carry the residues

Port of `Risch/GC/C6c/SemTail2.lean`'s `logBlocks_resC` (and `Risch/AlgC/M2/RB/LogBlocks.lean`'s `res_entry`) over `K`,
with decision (5) (§28.53): factor `Rᵢ`'s block has one entry per coordinate `(k, j)` (`k < deg Rᵢ`, `j < d`), with
coefficient `basisⱼ·gₖⱼ/(m·N)·cₖ` (`logEntriesK`).

* `res_entryK`: one entry's residue, `cₖ(ρ)·(basisⱼ·x)` when `gₖⱼ·ord(uₖⱼ(ρ)) = m·N·x`;
* `sum_basis_coordLin`: `Σⱼ basisⱼ·coordⱼ(x) = x` (`coordQ_sum_basis`);
* `res_blockK`: a block's residue is `Σ_ρ ψ^{(ρ)}(π_ρ(v))` (`π_ρ` relative to `K`), given each coordinate's order
  (`hu`: `gₖⱼ·ord(uₖⱼ(ρ)) = m·N·coordⱼ(coord_k(π_ρ(v)))`);
* `psiAtK_linear_zero`: a linear factor's `ψ` is `0` when some factor is nonlinear (`checkPsi`'s H-1 clause);
* **`logBlocks_resK`**: if every coordinate's log argument has the order `hu` and the residue lies in the `K`-span of
  the factors' roots, `g − Σ blockVal` has zero residue at `p` (`checkPsiK_sound`: `E` is the identity on that span).

Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open Risch.GCInt (DPlace)
open Risch.AlgC.M2 (res_sub res_list_sum resHom filterMap_map_sum)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

attribute [local instance] instInhabitedAEltK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-- `Σⱼ basisⱼ·coordⱼ(x) = x`. -/
lemma sum_basis_coordLin (x : K) : ∑ j, ClassCBase.basis j * ((coordLin j x : ℚ) : K) = x := by
  conv_rhs => rw [Risch.GK.C4.coordQ_sum_basis x]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

section Blocks

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [CharZero L]

omit [ClassCBase K] in
lemma cvalK_pCK_mul (ρ : Ck) (a : K) (c : Poly K) : cvalK ρ (pCK a * c) = algebraMap K Ck a * cvalK ρ c := by
  rw [cvalK, CPolynomial.toPoly_mul, pCK, CPolynomial.C_toPoly, eval₂_mul, eval₂_C]; rfl

omit [ClassCBase K] in
lemma cvalK_zero (ρ : Ck) : cvalK ρ (0 : Poly K) = 0 := by
  rw [cvalK, CPolynomial.toPoly_zero, eval₂_zero]

omit [ClassCBase K] in
/-- One entry's residue over `K` (`res_entry`): `cval(b·g/(m·N)·c)·ord u = cval(c)·(b·x)` under `hu`'s equation. -/
lemma res_entryK (p : DPlace Ck L) (R : AlgRealK inp Ck L) (ρ : Ck) (b : K) (c : Poly K) (g m N : ℕ) (hm : m ≠ 0)
    (hN : N ≠ 0) (u : AEltK K) (x : ℚ)
    (hu : (g : ℚ) * ((p.φ (R.eval ρ u)).order : ℚ) = (m : ℚ) * (N : ℚ) * x) :
    p.res (algebraMap Ck L (cvalK ρ (pCK (b * (((g : ℚ) / ((m : ℚ) * (N : ℚ)) : ℚ) : K)) * c)) *
      (R.eval ρ u)′ / R.eval ρ u) = cvalK ρ c * algebraMap K Ck (b * (x : K)) := by
  have hmN : ((m : ℚ) * (N : ℚ)) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hm) (Nat.cast_ne_zero.2 hN)
  rw [mul_div_assoc, p.res_const_mul, cvalK_pCK_mul]
  by_cases hu0 : R.eval ρ u = 0
  · have hx : x = 0 := by
      rw [hu0, map_zero, HahnSeries.order_zero, Int.cast_zero, mul_zero] at hu
      exact (mul_eq_zero.1 hu.symm).resolve_left hmN
    rw [hu0, div_zero, hx, show p.res 0 = 0 from (resHom p).map_zero]
    simp
  · rw [p.res_logDeriv hu0]
    have hx : x = (g : ℚ) / ((m : ℚ) * (N : ℚ)) * ((p.φ (R.eval ρ u)).order : ℚ) := by
      field_simp; linarith [hu]
    rw [hx]
    simp only [map_mul, map_ratCast]
    push_cast
    ring

/-- **A block's residue** (`logEntriesK`): `Σ_ρ ψ^{(ρ)}(π_ρ(v))`, given each coordinate's order. -/
lemma res_blockK (p : DPlace Ck L) (R : AlgRealK inp Ck L) (Ri : Poly K) (d : ℕ) (c : List (Poly K)) (m N : ℕ)
    (hm : m ≠ 0) (hN : N ≠ 0) (g : List ℕ) (u : List (AEltK K)) (v : Ck)
    (hu : ∀ k < d, ∀ j : Fin (ClassCBase.d K), ∀ ρ ∈ rootsZK Ck Ri,
      ((g.getD (Risch.GK.C6a.crdIdx k j) 1 : ℕ) : ℚ) *
          ((p.φ (R.eval ρ (u.getD (Risch.GK.C6a.crdIdx k j) default))).order : ℚ) =
        (m : ℚ) * (N : ℚ) * coordLin j (Risch.GK.M2.coordAtK (K := K) d ρ (Risch.GK.M2.avgOverF K ρ v) k)) :
    p.res (blockValK R (Ri, logEntriesK d c m N g u)) =
      ∑ ρ ∈ rootsZK Ck Ri, Risch.GK.M2.psiAtK c d ρ (Risch.GK.M2.avgOverF K ρ v) := by
  rw [blockValK, p.res_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [res_list_sum, logEntriesK, List.map_flatMap, List.map_flatMap, List.flatMap_def, List.sum_flatten,
    List.map_map, Risch.AlgC.M2.list_sum_range, Risch.GK.M2.psiAtK]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  simp only [Function.comp_apply, List.map_map]
  rw [← Fin.sum_univ_def]
  simp only [Function.comp_apply]
  rw [Finset.sum_congr rfl fun j _ => res_entryK p R ρ _ _ _ m N hm hN _ _ (hu k hk' j ρ hρ),
    ← Finset.mul_sum, ← map_sum, sum_basis_coordLin]

/-- **A linear factor's `ψ` is `0`** when some factor is nonlinear (`checkPsi` over `K`, H-1). -/
lemma psiAtK_linear_zero (Rs : List (Poly K)) (cs : List (List (Poly K))) (hc : Risch.GK.M2.checkPsi Rs cs = true)
    (hnl : ∃ R ∈ Rs, 2 ≤ R.natDegree) (i : ℕ) (hi : i < Rs.length) (h1 : (Rs.getD i 0).natDegree = 1) (ρ w : Ck) :
    Risch.GK.M2.psiAtK (cs.getD i []) 1 ρ w = 0 := by
  have hany : (Rs.any fun R => decide (2 ≤ R.natDegree)) = true := by
    obtain ⟨R, hR, h2⟩ := hnl; exact List.any_eq_true.2 ⟨R, hR, by simpa using h2⟩
  simp only [Risch.GK.M2.checkPsi, Bool.and_eq_true, hany, Bool.not_true, Bool.false_or, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨-, hlin⟩, -⟩, -⟩ := hc
  have hz : ∀ c ∈ cs.getD i [], c = 0 := by
    rcases hlin i hi with h2 | hz
    · omega
    · intro c hc; simpa using hz c hc
  unfold Risch.GK.M2.psiAtK
  refine Finset.sum_eq_zero fun k _ => ?_
  have h0 : (cs.getD i []).getD k 0 = 0 := by
    rw [List.getD_eq_getElem?_getD]
    rcases h : (cs.getD i [])[k]? with _ | c
    · rfl
    · exact hz c (List.mem_of_getElem? h)
  rw [h0, cvalK_zero, zero_mul]

variable [PresComplete K]

/-- **The log blocks carry the residues over `K`** (`logBlocks_resC` over `K`): for distinct monic irreducible factors
with a passing `ψ`, if each coordinate's log argument has the order `hu` and the residue lies in the `K`-span of the
factors' roots, `g − Σ blockVal` has zero residue at `p`. -/
theorem logBlocks_resK (Rs : List (Poly K)) (hRs : ∀ Ri ∈ Rs, (tp Ri).Monic ∧ Irreducible (tp Ri))
    (cs : List (List (Poly K))) (hcs : Risch.GK.M2.checkPsi Rs cs = true) (hnl : ∃ Ri ∈ Rs, 2 ≤ Ri.natDegree)
    (ms Ns : List ℕ) (gs : List (List ℕ)) (us : List (List (AEltK K))) (hm : ∀ i, ms.getD i 1 ≠ 0)
    (hN : ∀ i, Ns.getD i 1 ≠ 0) (R : AlgRealK inp Ck L) (p : DPlace Ck L)
    (hu : ∀ i < Rs.length, 2 ≤ (Rs.getD i 0).natDegree → ∀ k < (Rs.getD i 0).natDegree,
      ∀ j : Fin (ClassCBase.d K), ∀ ρ ∈ rootsZK Ck (Rs.getD i 0),
      (((gs.getD i []).getD (Risch.GK.C6a.crdIdx k j) 1 : ℕ) : ℚ) *
          ((p.φ (R.eval ρ ((us.getD i []).getD (Risch.GK.C6a.crdIdx k j) default))).order : ℚ) =
        (ms.getD i 1 : ℚ) * (Ns.getD i 1 : ℚ) * coordLin j (Risch.GK.M2.coordAtK (K := K)
          (Rs.getD i 0).natDegree ρ (Risch.GK.M2.avgOverF K ρ (p.res R.gVal)) k))
    (hspan : p.res R.gVal ∈ Submodule.span K (⋃ Ri ∈ Rs, (rootsZK Ck Ri : Set Ck))) :
    p.res (R.gVal - ((logBlocksC0K Rs cs ms Ns gs us).map (blockValK R)).sum) = 0 := by
  classical
  set v := p.res R.gVal with hv
  have hlin : ∀ i < Rs.length, ¬ 2 ≤ (Rs.getD i 0).natDegree →
      ∑ ρ ∈ rootsZK Ck (Rs.getD i 0),
        Risch.GK.M2.psiAtK (cs.getD i []) (Rs.getD i 0).natDegree ρ (Risch.GK.M2.avgOverF K ρ v) = 0 := by
    intro i hi h2
    have hmem : Rs.getD i 0 ∈ Rs := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
    have hirr := (hRs _ hmem).2
    have h1 : (Rs.getD i 0).natDegree = 1 := by
      have := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
      rw [CPolynomial.natDegree_toPoly] at h2 ⊢; omega
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [h1]
    exact psiAtK_linear_zero Rs cs hcs hnl i hi h1 ρ _
  have hsum : p.res ((logBlocksC0K Rs cs ms Ns gs us).map (blockValK R)).sum = Risch.GK.M2.reconEK Rs cs v := by
    rw [logBlocksC0K, filterMap_map_sum, p.res_sum, Risch.GK.M2.reconEK]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    split_ifs with h2
    · exact res_blockK p R _ _ _ _ _ (hm i) (hN i) _ _ v (hu i hi' h2)
    · rw [show p.res 0 = 0 from (resHom p).map_zero]; exact (hlin i hi' h2).symm
  rw [res_sub, hsum, Risch.GK.M2.checkPsiK_sound Rs hRs cs hcs v hspan, sub_self]

end Blocks

end Risch.GK.C6c
