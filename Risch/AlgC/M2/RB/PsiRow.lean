import Risch.AlgC.M2.RB.PsiFactor

/-!
# ADR 0058 part B, stage B2: one block's contribution to a row of the trace equations

`blockRow blk c dᵢ l = Σ_{mk < dᵢ²} blk[mk][l]·coeff_{mk/dᵢ}(c_{mk % dᵢ})` is what block `i` adds to row
`(j, l)` of `psiSystem` against `psiVec`. For a nonlinear `Rᵢ` it is, in `Ck`,
`Σ_{R_j(β)=0} βˡ·Σ_{Rᵢ(ρ)=0} ψᵢ^{(ρ)}(π_ρ(β))` (`blockRow_NF`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.NumField Risch.GC Risch.GCInt

local notation "tp" => CPolynomial.toPoly

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
variable (ρ : Ck) (hρ : aeval ρ P.poly = 0)

/-- `mk ↦ (mk % d, mk / d)` reindexes `range (d·d)` as `range d × range d`. -/
lemma sum_range_sq {M : Type*} [AddCommMonoid M] (d : ℕ) (F : ℕ → ℕ → M) :
    ∑ mk ∈ Finset.range (d * d), F (mk % d) (mk / d) = ∑ k ∈ Finset.range d, ∑ m ∈ Finset.range d, F k m := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun mk => (mk % d, mk / d)) (fun km => km.2 * d + km.1) ?_ ?_ ?_ ?_ ?_
  · intro mk hmk
    simp only [Finset.mem_range] at hmk
    have hd : 0 < d := by rcases Nat.eq_zero_or_pos d with h | h <;> simp_all
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hd, Nat.div_lt_of_lt_mul hmk⟩
  · intro km hkm
    simp only [Finset.mem_product, Finset.mem_range] at hkm
    simp only [Finset.mem_range]; nlinarith
  · intro mk _; simp only; exact Nat.div_add_mod' mk d
  · intro km hkm
    simp only [Finset.mem_product, Finset.mem_range] at hkm
    ext
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hkm.1]
    · simp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hkm.1, zero_add]
  · intro mk _; rfl

lemma embAt_ofCPoly_sum (c : PQ) (hc : c.natDegree < P.d) :
    embAt P ρ hρ (NF.ofCPoly c) = ∑ m ∈ Finset.range P.d, (c.coeff m : Ck) * ρ ^ m := by
  rw [embAt_ofCPoly, cval, eval₂_eq_sum_range' (algebraMap ℚ Ck) (n := P.d)
    (by rw [← CPolynomial.natDegree_toPoly]; exact hc)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eq_ratCast, ← CPolynomial.coeff_toPoly]

/-- `τ_ρ(ψ(y))` as the double sum the block entries use. -/
lemma embAt_psiNF_sum (c : List PQ) (hc : ∀ k < P.d, (c.getD k 0).natDegree < P.d) (y : NF P) :
    embAt P ρ hρ (psiNF P c y) = ∑ mk ∈ Finset.range (P.d * P.d),
      (coordK P y (mk % P.d) : Ck) * ((c.getD (mk % P.d) 0).coeff (mk / P.d) : Ck) * ρ ^ (mk / P.d) := by
  rw [psiNF, map_sum, sum_range_sq P.d (fun k m =>
    (coordK P y k : Ck) * ((c.getD k 0).coeff m : Ck) * ρ ^ m)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_mul, embAt_ofCPoly_sum P ρ hρ _ (hc k (Finset.mem_range.1 hk)), embAt_ofRat, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- `psiBlockNF`'s power sums of a factor `S` (`ts`), seen at `ρ`, are the power sums of `τ_ρ(S)`'s roots. -/
lemma sum_rootsS_pow (S : Poly (NF P)) (hlc : S.leadingCoeff = 1) (hirr : Irreducible (tp S))
    (dj l : ℕ) (hl : l < dj) :
    ∑ β ∈ rootsS P ρ hρ S, β ^ l = embAt P ρ hρ ((psGen NF.ofRat
      ((List.range (S.natDegree + 1)).map fun k => S.coeff k * S.leadingCoeff⁻¹).toArray S.natDegree dj)[l]!) := by
  classical
  let _ : Inhabited Ck := ⟨0⟩
  set a : Array (NF P) := ((List.range (S.natDegree + 1)).map fun k => S.coeff k * S.leadingCoeff⁻¹).toArray
  set f := (tp S).map (embAt P ρ hρ)
  have hmon : (tp S).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
  have hnd : f.roots.Nodup := nodup_roots (hirr.separable.map)
  have hsize : S.natDegree < a.size := by simp [a]
  rw [← psGen_map (embAt P ρ hρ) NF.ofRat a S.natDegree hsize dj l hl]
  have hfun : (fun q : ℚ => embAt P ρ hρ (NF.ofRat q)) = fun q : ℚ => (q : Ck) :=
    funext fun q => embAt_ofRat P ρ hρ q
  rw [hfun, psGen_get f (hmon.map _) (IsAlgClosed.splits _) (a.map (embAt P ρ hρ)) S.natDegree
    (by rw [natDegree_map, CPolynomial.natDegree_toPoly]) (fun k hk => ?_) dj l hl]
  · rw [rootsS, sum_toFinset_of_nodup _ hnd]; rfl
  · rw [getElem!_pos _ k (by simp [a]; omega), Array.getElem_map]
    simp only [a, List.getElem_toArray, List.getElem_map, List.getElem_range, hlc, inv_one, mul_one,
      f, coeff_map]
    rw [CPolynomial.coeff_toPoly]

lemma liftQ_ne_zero (Rj : PQ) (hRj : Rj ≠ 0) : Risch.AlgC.F2.liftQ (P := P) Rj ≠ 0 := by
  intro h
  have := congrArg tp h
  rw [Risch.AlgC.F2.toPoly_liftQ, CPolynomial.toPoly_zero,
    Polynomial.map_eq_zero_iff (algebraMap ℚ (NF P)).injective] at this
  exact hRj (CPolynomial.toPoly_injective (by rw [this, CPolynomial.toPoly_zero]))

end Risch.AlgC.M2

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.NumField Risch.GC Risch.GCInt

local notation "tp" => CPolynomial.toPoly

/-- What block `i` adds to row `l`, against `ψᵢ`'s coefficients `c`. -/
def blockRow (blk : Array (Array ℚ)) (c : List PQ) (di l : ℕ) : ℚ :=
  ∑ mk ∈ Finset.range (di * di), cell blk mk l * (c.getD (mk % di) 0).coeff (mk / di)

lemma blkV_eq (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (Ri Rj : PQ)
    (fe : Poly (NF P) × ℕ) (m k l : ℕ) :
    blkV P Ri Rj fe m k l = coordK P (piOf P fe.1) k * trQv P Ri (NF.gen ^ m *
      (psGen NF.ofRat ((List.range (fe.1.natDegree + 1)).map fun k => fe.1.coeff k * fe.1.leadingCoeff⁻¹).toArray
        fe.1.natDegree Rj.natDegree)[l]!) := rfl

lemma list_sum_finset_comm {α β M : Type*} [AddCommMonoid M] (L : List α) (s : Finset β) (f : α → β → M) :
    (L.map fun x => ∑ y ∈ s, f x y).sum = ∑ y ∈ s, (L.map fun x => f x y).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

section BlockNF

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- **Block `i`'s contribution to row `(j, l)`, nonlinear `Rᵢ`.** -/
theorem blockRow_NF (F : FactorDeliverable) (Ri Rj : PQ) (h2 : 2 ≤ Ri.natDegree)
    (hmi : Ri.leadingCoeff = 1) (hirr : Irreducible (tp Ri))
    [Fact (Irreducible (nfParams Ri h2).poly)] (hRj : Rj ≠ 0) (c : List PQ)
    (hc : ∀ k < Ri.natDegree, (c.getD k 0).natDegree < Ri.natDegree) (l : ℕ) (hl : l < Rj.natDegree) :
    ((blockRow (psiBlockNF F (nfParams Ri h2) Ri Rj) c Ri.natDegree l : ℚ) : Ck) =
      ∑ β ∈ rootsZ Ck Rj, β ^ l * ∑ ρ ∈ rootsZ Ck Ri, psiAt c Ri.natDegree ρ (avgOver ρ β) := by
  classical
  set P := nfParams Ri h2
  have hPd : P.d = Ri.natDegree := rfl
  have hPp : P.poly = tp Ri := nfParams_poly Ri h2 hmi
  have hRi0 : Ri ≠ 0 := fun h => by
    rw [h, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, natDegree_zero] at h2; omega
  have hroot : ∀ ρ ∈ rootsZ Ck Ri, aeval ρ P.poly = 0 := fun ρ hρ => by
    rw [hPp, aeval_def]; exact (mem_rootsZ hRi0 ρ).1 hρ
  set L := (F P).factor (Risch.AlgC.F2.liftQ (P := P) Rj)
  obtain ⟨-, -, hfac⟩ := (F P).spec _ (liftQ_ne_zero P Rj hRj)
  set ts : Poly (NF P) × ℕ → NF P := fun fe => (psGen NF.ofRat ((List.range (fe.1.natDegree + 1)).map
    fun k => fe.1.coeff k * fe.1.leadingCoeff⁻¹).toArray fe.1.natDegree Rj.natDegree)[l]!
  set X : ℕ → Poly (NF P) × ℕ → Ck → Ck := fun mk fe ρ =>
    (coordK P (piOf P fe.1) (mk % P.d) : Ck) * ((c.getD (mk % P.d) 0).coeff (mk / P.d) : Ck) *
      tauV P ρ (NF.gen ^ (mk / P.d) * ts fe)
  -- the left side as a triple sum
  have hL : ((blockRow (psiBlockNF F P Ri Rj) c Ri.natDegree l : ℚ) : Ck) =
      ∑ ρ ∈ rootsZ Ck Ri, ∑ mk ∈ Finset.range (P.d * P.d), (L.map fun fe => X mk fe ρ).sum := by
    unfold blockRow
    rw [Rat.cast_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun mk hmk => ?_
    rw [psiBlockNF_get F P Ri Rj mk l (Finset.mem_range.1 hmk) hl, Rat.cast_mul, Rat.cast_list_sum,
      List.map_map, ← List.sum_map_mul_right, ← list_sum_finset_comm]
    refine congrArg List.sum (List.map_congr_left fun fe _ => ?_)
    simp only [Function.comp_apply]
    rw [blkV_eq, Rat.cast_mul, trQ_eq P Ri hPd hmi hirr, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [X, hPd]
    ring
  rw [hL]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ hρR => ?_
  have hρ := hroot ρ hρR
  have hne : ∀ fe ∈ L, fe.1 ≠ 0 := fun fe hfe h0 => by
    have := (hfac fe hfe).1
    rw [h0, CPolynomial.leadingCoeff_toPoly, CPolynomial.toPoly_zero, leadingCoeff_zero] at this
    exact zero_ne_one this
  have hc' : ∀ k < P.d, (c.getD k 0).natDegree < P.d := hc
  -- left: Σ_mk Σ_fe X = Σ_fe τ(ts)·τ(ψ(π))
  have hLρ : ∑ mk ∈ Finset.range (P.d * P.d), (L.map fun fe => X mk fe ρ).sum =
      (L.map fun fe => embAt P ρ hρ (ts fe) * embAt P ρ hρ (psiNF P c (piOf P fe.1))).sum := by
    rw [← list_sum_finset_comm L (Finset.range (P.d * P.d)) (fun fe mk => X mk fe ρ)]
    refine congrArg List.sum (List.map_congr_left fun fe _ => ?_)
    rw [embAt_psiNF_sum P ρ hρ c hc', Finset.mul_sum]
    refine Finset.sum_congr rfl fun mk _ => ?_
    simp only [X, tauV, ← embAt_apply P ρ hρ, map_mul, map_pow, embAt_gen]
    ring
  -- right: Σ_β βˡ ψ(π_ρ β) = Σ_fe τ(ψ(π))·τ(ts)
  have hRρ : ∑ β ∈ rootsZ Ck Rj, β ^ l * psiAt c Ri.natDegree ρ (avgOver ρ β) =
      (L.map fun fe => embAt P ρ hρ (ts fe) * embAt P ρ hρ (psiNF P c (piOf P fe.1))).sum := by
    rw [sum_rootsZ_factorNF P ρ hρ F Rj hRj]
    refine congrArg List.sum (List.map_congr_left fun fe hfe => ?_)
    have hlc := (hfac fe hfe).1
    have hirrS := (hfac fe hfe).2.1
    have hstep : ∀ β ∈ rootsS P ρ hρ fe.1, β ^ l * psiAt c Ri.natDegree ρ (avgOver ρ β) =
        β ^ l * embAt P ρ hρ (psiNF P c (piOf P fe.1)) := fun β hβ => by
      rw [avgOver_factor P ρ hρ fe.1 hlc hirrS β ((mem_rootsS P ρ hρ fe.1 (hne fe hfe) β).1 hβ),
        ← hPd, psiAt_embAt]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, sum_rootsS_pow P ρ hρ fe.1 hlc hirrS _ l hl, mul_comm]
  rw [hLρ, hRρ]

end BlockNF

end Risch.AlgC.M2
