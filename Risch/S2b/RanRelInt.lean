import Risch.S2b.RanRel
import Risch.S2b.ExtendMap
import Risch.S2b.Amalg

/-!
# ADR 0051 S2b-C2: the `ranRel` answer's `integral` meaning (C-S7's `ranRel` `integral` case)

**`ranRel_integral_sound`** (new statement, for the lead's sign-off; the sibling of C1's
`ranRel_notElementary_sound`, with the same hypotheses): a `ranRel` answer whose certificate passed
the relation route's checks, without a witness generator, all of whose parts answered `integral`,
means that `e₀`'s value has an elementary integral over `L` (C-D4's `Holds`, first conjunct), under
`ranRel`'s `Hyp` (its `κ'`, as amended at S2b-C).

The chain: C1's N6–N10 (the ψ-walk, C-D16's sibling, `descend`, `s_jᵖ = κ'(β)`, the split identity
`e₀ = Σ s_jⁱ·ρ₀(fᵢ⁰)`), copied from `ranRel_notElementary_sound`'s proof; the tower's regularity
from an `integral` part; then `ρ₀` extended to `ψ` on `o.T`'s level over `FQ(k+J)` at `κ'`
(`extend_mapF`), each part's certificate read by `ψ` (`hasElementaryIntegral_of_certK`), the sum
by `anyConstants_sum` and H7 (`hasElementaryIntegral_iff_anyConstants`, `L`'s constants `C`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Polynomial
open Risch.Build (ExpLog)
open scoped Differential
open LocalSpecF

/-- An `integral` answer of the run comes from a regular tower. -/
theorem regular_of_integral {m n : ℕ} (Pm : RunParamsE (FQ m)) (hP : Pm.SoundE.{0} checkTowerS)
    (T : TowerK (FQ m) n) (f : LvlK (FQ m) n) {ct : TowerIntegralCertK T f}
    {hct : checkTowerIntegralK T f ct = true}
    (hi : rischK₀E Pm checkTowerS T f = .integral ct hct) : IsRegularTowerK T := by
  unfold rischK₀E at hi
  beta_reduce at hi
  cases hc : checkTowerS T with
  | relation w => rw [hc] at hi; cases hi
  | failed => rw [hc] at hi; cases hi
  | regular => exact hP.check_regular T hc

set_option maxHeartbeats 1600000 in
/-- **C-S7's `ranRel` `integral` case (new statement, for the lead's sign-off).** For any run
parameters meeting B-S1 (`SoundE`), a `ranRel` answer built as C-D3's `relRoute` builds it — a checked
certificate `c` without a descent and without a witness generator (`hW`), a relation `rc`, a split
`sc` passing the route's checks (`hrc`, `hsc`, `htf`; the irreducibility check and `freeE` are not
needed here) — means, when every
part is `integral`, that `e₀`'s value has an elementary integral over `L` (C-D4's `Holds`, first
conjunct), in every structure meeting `ExpSound`'s premises and the answer's `Hyp`. -/
theorem ranRel_integral_sound (P : (m : ℕ) → RunParamsE (FQ m))
    (hP : ∀ m, (P m).SoundE.{0} checkTowerS) (rep : FQRep) {k : ℕ} (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
    (hd : o.descent = none) (hW : c.hasW = false) (rc : RelCert)
    (sc : SplitCert (m := k + nEL e₀) o.n)
    (hrc : rc.check rep (symVar k rc.j) (cfFQ rep k (nEL e₀)).σ o.ledger = true)
    (hsc : sc.check rep (symVar k rc.j) rc.p ((cfFQ rep k (nEL e₀)).σ.getD rc.j 0)
      (rc.beta (cfFQ rep k (nEL e₀)).σ o.ledger) o.top = true)
    (htf : towerFreeOfVar rep (symVar k rc.j) o.T = true)
    {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : FQ k →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X)
    (hyp : (ResultE.ranRel (rep := rep) c o h hd rc sc
      (sc.fs.map fun fi => ⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩)).Hyp κ S)
    (hall : (sc.fs.map fun fi => (⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩ :
        Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f)).all
      (fun pr => match pr.2 with | .integral .. => true | _ => false) = true) :
    HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X) := by
  classical
  set σ := (cfFQ rep k (nEL e₀)).σ with hσ
  set ι := (cfFQ rep k (nEL e₀)).ι with hιdef
  obtain ⟨s, ψ, hA, hψ, -, κ', hκ'ι, hκ's, -⟩ := hyp
  set j := rc.j with hjdef
  set v := symVar k j with hvdef
  set β := rc.beta σ o.ledger with hβdef
  have hσlen : σ.length = (nEL e₀) := symsFQ_length k (nEL e₀)
  -- the relation check, unpacked
  have hrc' := hrc
  unfold RelCert.check at hrc'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hrc'
  obtain ⟨⟨⟨⟨hprime, hlen⟩, -⟩, hfind⟩, hβfree⟩ := hrc'
  have hp0 : 0 < rc.p := hprime.pos
  -- `j` is a symbol: its ledger entry's index is below `(nEL e₀)`
  obtain ⟨hσJ, hok, -, st, -, -, vv, dsc, -, ho⟩ := repOfC_ok_walk h
  have hjJ : j < (nEL e₀) := by
    revert hfind
    cases hf : o.ledger.find? (fun e => e.idx == rc.j) with
    | none => simp
    | some e =>
      intro _
      have hmem := List.mem_of_find?_eq_some hf
      have hidx : e.idx = rc.j := by simpa using List.find?_some hf
      have hmem' : e ∈ c.ledger := by rw [ho] at hmem; exact hmem
      obtain ⟨hlenJ, hidxs⟩ := ledgerOK_idx hok
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem'
      rcases hidxs i hi with ⟨cc, bb, ab, he⟩ | ⟨aa, he⟩ <;>
      · rw [he] at hidx
        simp only [LedgerE.idx] at hidx
        omega
  have hv : v < k + nEL e₀ + 1 := by simp only [hvdef, symVar]; omega
  have hσj : σ.getD j 0 = FQ.fvar (k + nEL e₀) ⟨v, hv⟩ := symsFQ_getD k (nEL e₀) j hjJ
  -- N6: the ψ-walk
  obtain ⟨P0, hP0, I, htopA, htopF, hsub⟩ :=
    walk_topψ ι (nEL e₀) σ e₀ c o h hW κ hconst S X hX s ψ hA hψ hdef
  obtain ⟨hψι, hψσ, hψL⟩ := hψ
  -- N2′: C-D16's sibling
  set K' := FQ.otherSub (k + nEL e₀) v with hK'
  obtain ⟨T₀, hT₀, -, hcoef, -⟩ := towerFreeOfVar_subOther rep hv o.T htf
  -- the split's length: the parts are `p ≥ 2` many
  have hlen0 : sc.fs.length = rc.p := by
    have hsc0 := hsc
    unfold SplitCert.check at hsc0
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hsc0
    exact hsc0.1.1.1.1
  -- every part is `integral`, with a checked certificate; the tower is regular
  have hint : ∀ i : Fin sc.fs.length, ∃ (ct : TowerIntegralCertK o.T (sc.fs.get i))
      (hct : checkTowerIntegralK o.T (sc.fs.get i) ct = true),
      rischK₀E (P (k + nEL e₀)) checkTowerS o.T (sc.fs.get i) = .integral ct hct := by
    intro i
    have := List.all_eq_true.mp hall _ (List.mem_map.mpr ⟨_, List.get_mem sc.fs i, rfl⟩)
    revert this
    cases rischK₀E (P (k + nEL e₀)) checkTowerS o.T (sc.fs.get i) with
    | integral ct hct => intro _; exact ⟨ct, hct, rfl⟩
    | _ => simp
  have hreg : IsRegularTowerK o.T := by
    obtain ⟨ct, hct, hi⟩ := hint ⟨0, by rw [hlen0]; exact hprime.pos⟩
    exact regular_of_integral _ (hP _) _ _ hi
  have hreg₀ : IsRegularTowerK T₀ := isRegular_descendTo K' T₀ o.T hT₀ hreg
  -- N7: the other variables, read at `κ'`
  have hread : ∀ c ∈ K', c ∈ P0.A ∧ F P0 c = algebraMap C L (κ' c) := by
    refine otherSub_read P0 κ' fun w hw => ?_
    by_cases hwk : (w : ℕ) ≤ k
    · have hw' : FQ.fvar (k + nEL e₀) w = ι (FQ.fvar k ⟨w, by omega⟩) :=
        (liftFn_fvar k (nEL e₀) ⟨w, by omega⟩).symm
      rw [hw']
      obtain ⟨h1, h2⟩ := hP0 _ (mem_subR_ι ι σ (FQ.fvar k ⟨w, by omega⟩))
      exact ⟨h1, by rw [h2, hψι, hκ'ι]⟩
    · obtain ⟨i, hi⟩ : ∃ i, (w : ℕ) = k + 1 + i := ⟨w - (k + 1), by omega⟩
      have hiJ : i < (nEL e₀) := by have := w.isLt; omega
      have hij : i ≠ j := fun hij => hw (by rw [hi, hij]; rfl)
      have hw' : FQ.fvar (k + nEL e₀) w = σ.getD i 0 := by
        have := symsFQ_getD k (nEL e₀) i hiJ
        refine Eq.trans ?_ this.symm
        congr 1; exact Fin.ext hi
      rw [hw']
      obtain ⟨h1, h2⟩ := hP0 _ (mem_subR_σ ι σ i)
      exact ⟨h1, by rw [h2, hψσ i (by rw [hσlen]; exact hiJ), hκ's i hiJ hij]⟩
  -- N8: TB's `descend`
  set ιK := K'.subtype
  have hk : stepKinds (TowerK.mapF ιK T₀) = stepKinds o.T := by rw [hT₀]
  have hwq : ∀ i, (TowerK.mapF ιK T₀).w i = o.T.w i := by intro i; rw [hT₀]
  obtain ⟨ρ₀, hDρ, hxρ, hcρ, hag⟩ := descend ιK (Ttop := o.T) I.P
    ((algebraMap C L).comp (κ'.comp ιK)) (fun c => hconst _) X hX I.hx
    (fun c₀ => by
      obtain ⟨h1, h2⟩ := hread _ c₀.2
      obtain ⟨h3, h4⟩ := I.hc _ h1
      exact ⟨h3, h4.trans h2⟩)
    T₀ o.T (RingHom.id _) hk hwq hreg₀ (fun a => rfl) rfl (fun c => rfl)
    (fun i => ⟨(I.hθ i).1, (I.hθ i).2.1, I.rad_ne_zero i⟩)
  simp only [RingHom.id_apply] at hag
  have hagR : ∀ a, LvlK.mapRH ιK o.n a ∈ I.P.A ∧ F I.P (LvlK.mapRH ιK o.n a) = ρ₀ a := by
    intro a; rw [LvlK.mapRH_coe]; exact hag a
  -- the symbol `σ_j` and its value
  set sj : L := algebraMap C L (ψ ⟨σ.getD j 0, mem_subR_σ ι σ j⟩) with hsjdef
  obtain ⟨hσjA, hσjF⟩ := hP0 _ (mem_subR_σ ι σ j)
  obtain ⟨hcσA, hcσF⟩ := I.hc _ hσjA
  -- N9: `s_jᵖ = κ'(β)`
  have hβK : β ∈ K' := freeOfVar_memOther rep v hβfree
  obtain ⟨hβA, hβF⟩ := hread _ hβK
  choose ha hb hAE using hψL
  have hrel := relCert_sound rep σ o.ledger rc hrc ι S ψ ha hb
    (fun en hz _ => by
      obtain ⟨h1, h2⟩ := hAE en.1 (List.of_mem_zip hz).1
      refine ⟨h1, ?_⟩
      rcases en with ⟨⟨_, _, _, _ | _⟩ | ⟨_, _⟩, _⟩ <;> exact h2) (mem_subR_σ ι σ j)
  have hbread : ∀ e (he : e ∈ o.ledger), e.b σ ∈ P0.A ∧ F P0 (e.b σ) ≠ 0 := by
    intro e he
    obtain ⟨hbA, hbF⟩ := hP0 _ (hb e he)
    refine ⟨hbA, ?_⟩
    rw [hbF]
    have hAa := (hAE e he).1
    have hE := (hAE e he).2
    rcases e with ⟨_, _, _, _ | _⟩ | ⟨_, _⟩
    · rw [← hE]; exact S.P_ne_zero _ (S.E_mem _ hAa)
    · intro h0
      have h2 : (2 : L) * algebraMap C L (ψ ⟨_, ha _ he⟩) ∈ S.A := by
        rw [two_mul]; exact S.A.add_mem hAa hAa
      apply S.P_ne_zero _ (S.E_mem _ h2)
      rw [hE, h0]; ring
    · rw [← hE]; exact S.P_ne_zero _ (S.E_mem _ hAa)
  have hsjp : sj ^ rc.p = algebraMap C L (κ' β) := by
    rw [hsjdef, hrel, ← hβF]
    -- the attached product, read by `P0`
    have hzip : o.ledger.zip rc.ns =
        (o.ledger.attach.zip rc.ns).map (fun en => (en.1.1, en.2)) := by
      conv_lhs => rw [← List.attach_map_subtype_val o.ledger]
      rw [List.zip_map_left]
      rfl
    have hfil : (o.ledger.zip rc.ns).filter (fun en => en.1.idx ≠ rc.j) =
        ((o.ledger.attach.zip rc.ns).filter (fun en => en.1.1.idx ≠ rc.j)).map
          (fun en => (en.1.1, en.2)) := by
      rw [hzip, List.filter_map]
      rfl
    have hβeq : β = ((o.ledger.attach.zip rc.ns).filter (fun en => en.1.1.idx ≠ rc.j)).foldr
        (fun en acc => (fun x : {x // x ∈ o.ledger} => x.1.b σ) en.1 ^ en.2 * acc) 1 := by
      rw [hβdef, RelCert.beta, hfil, List.foldr_map]
    rw [hβeq]
    obtain ⟨-, hFβ⟩ := foldr_zpow_read P0 (fun x : {x // x ∈ o.ledger} => x.1.b σ)
      ((o.ledger.attach.zip rc.ns).filter (fun en => en.1.1.idx ≠ rc.j))
      (fun en _ => hbread en.1.1 en.1.2)
    rw [hFβ]
    congr 1
    funext en acc
    rw [(hP0 _ (hb _ en.1.2)).2]
  -- the split, unpacked
  have hsc' := hsc
  unfold SplitCert.check at hsc'
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hsc'
  obtain ⟨⟨⟨⟨hlenp, hfree⟩, hdenfree⟩, hnumfree⟩, hsplit⟩ := hsc'
  -- N10: `g` is read
  have hgR : sc.g ∈ lvlRing ιK (σ.getD j 0) o.n := by
    refine lvl_mem_closure ιK (σ.getD j 0) o.n sc.g (fun c hc => ?_) (fun c hc =>
      ⟨⟨c, freeOfVar_memOther rep v (hdenfree c hc)⟩, rfl⟩)
    have h1 := denFreeOfVar_memOther rep v (hnumfree c hc)
    refine (Subring.closure_le.mpr ?_) h1
    rintro y (hy | ⟨w, rfl⟩)
    · exact Subring.subset_closure (Or.inl ⟨⟨y, hy⟩, rfl⟩)
    · by_cases hw : (w : ℕ) = v
      · rw [hσj]
        have : w = ⟨v, hv⟩ := Fin.ext hw
        rw [this]
        exact Subring.subset_closure (Or.inr rfl)
      · exact Subring.subset_closure (Or.inl
          ⟨⟨FQ.fvar (k + nEL e₀) w, Subfield.subset_closure ⟨w, hw, rfl⟩⟩, rfl⟩)
  have hgA : sc.g ∈ I.P.A := by
    refine (Subring.closure_le.mpr ?_) hgR
    rintro y (⟨a, rfl⟩ | hy)
    · exact (hagR a).1
    · rw [Set.mem_singleton_iff.mp hy]; exact hcσA
  -- the parts, as elements of `F₀`
  have hfs : ∀ i : Fin sc.fs.length, ∃ f₀ : LvlK K' o.n, LvlK.mapRH ιK o.n f₀ = sc.fs.get i :=
    fun i => hcoef _ (by
      rw [List.all_eq_true]; exact fun c hc => hfree _ (List.get_mem _ _) c hc)
  choose f₀ hf₀ using hfs
  -- the top value
  have hcstβ : LvlK.cst o.n β ∈ I.P.A ∧ F I.P (LvlK.cst o.n β) = algebraMap C L (κ' β) := by
    obtain ⟨h1, h2⟩ := I.hc _ hβA
    exact ⟨h1, h2.trans hβF⟩
  have hcσF' : F I.P (LvlK.cst o.n (σ.getD j 0)) = sj := hcσF.trans hσjF
  have htopv : e₀.eval ((algebraMap C L).comp κ) S X =
      ∑ i : Fin sc.fs.length, sj ^ (i : ℕ) * ρ₀ (f₀ i) := by
    rw [← htopF, hsplit]
    have hterm : ∀ i : Fin sc.fs.length,
        LvlK.cst o.n (σ.getD j 0) ^ (0 + (i : ℕ)) * sc.fs.get i ∈ I.P.A ∧
        F I.P (LvlK.cst o.n (σ.getD j 0) ^ (0 + (i : ℕ)) * sc.fs.get i) =
          sj ^ (i : ℕ) * ρ₀ (f₀ i) := by
      intro i
      obtain ⟨hpA, hpF⟩ := LocalSpecF.pow_mem hcσA (0 + (i : ℕ))
      rw [← hf₀ i]
      obtain ⟨hfA, hfF⟩ := hagR (f₀ i)
      exact ⟨I.P.A.mul_mem hpA hfA, by rw [F_mul hpA hfA, hpF, hfF, hcσF', zero_add]⟩
    have hsum := LocalSpecF.sum_mem (P := I.P) (fun i => (hterm i).1)
    have hsum_eq : (sc.fs.zipIdx.map fun fi => LvlK.cst o.n (σ.getD j 0) ^ fi.2 * fi.1).sum =
        ∑ i : Fin sc.fs.length, LvlK.cst o.n (σ.getD j 0) ^ (0 + (i : ℕ)) * sc.fs.get i :=
      sum_zipIdx_map (fun fi => LvlK.cst o.n (σ.getD j 0) ^ fi.2 * fi.1) sc.fs 0
    rw [hsum_eq]
    obtain ⟨hpA, hpF⟩ := LocalSpecF.pow_mem hcσA rc.p
    have hdA : LvlK.cst o.n (σ.getD j 0) ^ rc.p - LvlK.cst o.n β ∈ I.P.A :=
      I.P.A.sub_mem hpA hcstβ.1
    rw [F_add hsum.1 (I.P.A.mul_mem hdA hgA), hsum.2, F_mul hdA hgA, F_sub hpA hcstβ.1, hpF,
      hcstβ.2, hcσF', hsjp, sub_self, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => (hterm i).2
  -- extend `ρ₀` to `o.T`'s level over `FQ(k+J)`, at `κ'`
  have hregM : IsRegularTowerK (TowerK.mapF ιK T₀) := by rw [hT₀]; exact hreg
  obtain ⟨ψE, hDψ, -, hcψ, hagψ⟩ := extend_mapF ιK ((algebraMap C L).comp κ') (fun c => hconst _)
    X hX T₀ hregM ρ₀ hDρ hxρ (fun c => hcρ c)
  have hDψ' : ∀ a, ψE (o.T.D a) = (ψE a)′ := by rw [← hT₀]; exact hDψ
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  -- each part has an elementary integral
  have hparts : ∀ i : Fin sc.fs.length, HasElementaryIntegralAnyConstants L (ρ₀ (f₀ i)) := by
    intro i
    obtain ⟨ct, hct, -⟩ := hint i
    have := hasElementaryIntegral_of_certK ct hct κ' ψE hDψ' (fun c => hcψ c) hconst
    rw [← hf₀ i] at this
    rw [← hagψ]
    exact this.anyConstants
  have hsj0 : sj′ = 0 := hconst _
  rw [hasElementaryIntegral_iff_anyConstants (constantsAlgClosed_of hconst hC), htopv]
  refine anyConstants_sum _ _ fun i _ => anyConstants_const_mul ?_ (hparts i)
  rw [Derivation.leibniz_pow, hsj0, smul_zero, smul_zero]

end Risch.S2b
