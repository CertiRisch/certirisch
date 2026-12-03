import Risch.S2b.RanRelParts
import Risch.S2b.RanRelWalk
import Risch.S2b.ConstExt
import Risch.S2b.RelSound

/-!
# ADR 0051 S2b-C1: the `ranRel` answer's `notElementary` meaning (C-S7's `ranRel` `notElementary` case)

**`ranRel_notElementary_sound`** (new statement, for the lead's sign-off): a `ranRel` answer whose
certificate passed the relation route's checks (C-D9's `RelCert.check`, C-D11's `irrCheck`, C-D10's
`SplitCert.check`, C-D16's `towerFreeOfVar`), with no witness generator, and some part answered
`notElementary`, means what C-D4's `Holds` says: `e₀`'s value has no elementary integral over `L`,
in every structure meeting `ExpSound`'s premises and `ranRel`'s `Hyp`.

The chain (the S2b-C spike's N1–N13):
* **N6** the ψ-walk (`walk_topψ`): a local specialization `P` of `o.T`'s top level with
  `F P top = e₀`'s value, extending `ψ` on `ι(K₀)[σ]`;
* **N2′** C-D16's sibling (`towerFreeOfVar_subOther`): `o.T = mapF T₀`, `T₀` over
  `K_v' = FQ.otherSub m v`, the split's parts and `β` in its image;
* **N3** `T₀` regular (`isRegular_descendTo`); **N7** `hcR` (`otherSub_read`);
* **N8** TB's `descend`: a differential `ρ₀ : F₀ → L` at `κ'|K_v'`, agreeing with `P`;
* **N9** `s_jᵖ = κ'(β)` (C-S4 `relCert_sound`, read by `P0`);
* **N10** `e₀ = Σ s_jⁱ·ρ₀(fᵢ⁰)` (the split identity; `g ∈ P.A`, `lvl_mem_closure`);
* **N4/H** `hirr` in `F₀`; **N5** C-S5 at `F = F₀[X]/(Xᵖ − β)`; **N1** the part's `notElementary`;
* **N11** `Φ : F → L`, `root ↦ s_j`, differential; **N12** `L` generated over `C` by `Φ F`;
* **N13** `not_anyConst_of_constExt`.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Polynomial
open Risch.Build (ExpLog)
open scoped Differential
open LocalSpecF

/-! ## The symbols and the lift, on variables -/

theorem symsFQ_getD (k J j : ℕ) (hj : j < J) :
    (symsFQ k J).getD j 0 = FQ.fvar (k + J) ⟨k + 1 + j, by omega⟩ := by
  simp [symsFQ, List.getD_eq_getElem?_getD, hj]
  split_ifs with hh
  · rfl
  · omega

theorem liftFn_fvar (k J : ℕ) (i : Fin (k + 1)) :
    FQL.liftFn J (FQ.fvar k i) = FQ.fvar (k + J) ⟨i, by omega⟩ := by
  apply FQ.toFrac_injective
  rw [FQL.toFrac_liftFn, Risch.TB.toFrac_fvar, Risch.TB.toFrac_fvar, FQL.liftFrac,
    IsFractionRing.lift_algebraMap]
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.rename_X]
  rfl

/-! ## `P0`'s reading of products and sums -/

/-- A product of integer powers of read, nonzero elements is read. -/
theorem foldr_zpow_read {K L : Type} [Field K] [Field L] [Differential L]
    {D : Derivation ℤ K K} (P0 : Const.LocalSpec D L) {α : Type} (b : α → K) :
    ∀ l : List (α × ℤ), (∀ en ∈ l, b en.1 ∈ P0.A ∧ F P0 (b en.1) ≠ 0) →
      l.foldr (fun en acc => b en.1 ^ en.2 * acc) 1 ∈ P0.A ∧
      F P0 (l.foldr (fun en acc => b en.1 ^ en.2 * acc) 1) =
        l.foldr (fun en acc => F P0 (b en.1) ^ en.2 * acc) 1
  | [], _ => ⟨P0.A.one_mem, by simp [F_one]⟩
  | en :: l, h => by
    obtain ⟨h1, h2⟩ := foldr_zpow_read P0 b l fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨hb, hb0⟩ := h en List.mem_cons_self
    obtain ⟨hz, hzv⟩ := zpow_mem hb en.2 (fun _ => hb0)
    simp only [List.foldr_cons]
    exact ⟨P0.A.mul_mem hz h1, by rw [F_mul hz h1, hzv, h2]⟩

/-! ## C-S7's `ranRel` `notElementary` case -/

set_option maxHeartbeats 1600000 in
/-- **C-S7's `ranRel` `notElementary` case (new statement, for the lead's sign-off).** For any run
parameters meeting B-S1 (`SoundE`), a `ranRel` answer built as C-D3's `relRoute` builds it — a checked
certificate `c` without a descent and **without a witness generator** (`hW`), a relation `rc`, a
split `sc` and a point `pt` passing the route's checks (`hrc`, `hirr`, `hsc`, `htf`; the route's fifth
check, `freeE` on the remaining ledger, is not needed here), its parts `sc.fs` each run — means, when
some part is `notElementary`, that `e₀`'s value has no elementary integral over `L` (C-D4's `Holds`,
second conjunct), in every structure meeting `ExpSound`'s premises and the answer's `Hyp`. -/
theorem ranRel_notElementary_sound (P : (m : ℕ) → RunParamsE (FQ m))
    (hP : ∀ m, (P m).SoundE.{0} checkTowerS) (rep : FQRep) {k : ℕ} (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
    (hd : o.descent = none) (hW : c.hasW = false) (rc : RelCert)
    (sc : SplitCert (m := k + nEL e₀) o.n) (pt : ℕ → ℚ)
    (hrc : rc.check rep (symVar k rc.j) (cfFQ rep k (nEL e₀)).σ o.ledger = true)
    (hirr : irrCheck rep pt rc.p (rc.beta (cfFQ rep k (nEL e₀)).σ o.ledger) = true)
    (hsc : sc.check rep (symVar k rc.j) rc.p ((cfFQ rep k (nEL e₀)).σ.getD rc.j 0)
      (rc.beta (cfFQ rep k (nEL e₀)).σ o.ledger) o.top = true)
    (htf : towerFreeOfVar rep (symVar k rc.j) o.T = true)
    {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : FQ k →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X)
    (hyp : (ResultE.ranRel (rep := rep) c o h hd rc sc
      (sc.fs.map fun fi => ⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩)).Hyp κ S)
    (hne : (sc.fs.map fun fi => (⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩ :
        Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f)).any
      (fun pr => match pr.2 with | .notElementary => true | _ => false) = true) :
    ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X) := by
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
  -- a `notElementary` part, and the tower's regularity
  obtain ⟨fi, hfi, hfino⟩ : ∃ fi ∈ sc.fs,
      rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi = .notElementary := by
    obtain ⟨pr, hpr, hprn⟩ := List.any_eq_true.mp hne
    obtain ⟨fi, hfi, rfl⟩ := List.mem_map.mp hpr
    refine ⟨fi, hfi, ?_⟩
    revert hprn
    cases rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi <;> simp
  have hreg : IsRegularTowerK o.T := regular_of_notElem _ (hP _) _ _ hfino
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
  -- N4/H: `hirr` in `F₀`
  set β₀ : K' := ⟨β, hβK⟩
  have hH : ∀ b : FQ (k + nEL e₀), b ^ rc.p ≠ (β₀ : FQ (k + nEL e₀)) := irrCheck_sound rep pt rc.p hp0 β hirr
  have hirr₀ := hirr_sub hp0 K' o.T hreg β₀ hH
  -- N5: C-S5 at `F = F₀[X]/(Xᵖ − β)`
  let _ : Differential (LvlK K' o.n) := ⟨T₀.D⟩
  have hβ' : (LvlK.cst o.n β₀)′ = 0 := Risch.StructureK.D_cst T₀ β₀
  have hβ0 : LvlK.cst o.n β₀ ≠ 0 := fun h0 => hirr₀ 0 (by rw [zero_pow hp0.ne', h0])
  have hirrP : Irreducible (Polynomial.X ^ rc.p - Polynomial.C (LvlK.cst o.n β₀)) :=
    X_pow_sub_C_irreducible_of_prime hprime hirr₀
  have : Fact (Irreducible (Polynomial.X ^ rc.p - Polynomial.C (LvlK.cst o.n β₀))) := ⟨hirrP⟩
  have : FiniteDimensional (LvlK K' o.n) (AdjoinRoot (Polynomial.X ^ rc.p - Polynomial.C (LvlK.cst o.n β₀))) :=
    (AdjoinRoot.powerBasis hirrP.ne_zero).finite
  let _ : Differential (AdjoinRoot (Polynomial.X ^ rc.p - Polynomial.C (LvlK.cst o.n β₀))) :=
    Differential.differentialFiniteDimensional (LvlK K' o.n) _
  have : DifferentialAlgebra (LvlK K' o.n) (AdjoinRoot (Polynomial.X ^ rc.p - Polynomial.C (LvlK.cst o.n β₀))) :=
    Differential.differentialAlgebraFiniteDimensional
  have : CharZero (AdjoinRoot (Polynomial.X ^ rc.p - Polynomial.C (LvlK.cst o.n β₀))) :=
    charZero_of_injective_algebraMap
      (algebraMap (LvlK K' o.n) (AdjoinRoot (Polynomial.X ^ rc.p - Polynomial.C (LvlK.cst o.n β₀)))).injective
  set fs : Fin rc.p → LvlK K' o.n := fun i => f₀ (Fin.cast hlenp.symm i)
  -- N1: the `notElementary` part
  have hno : ∃ i, ¬ HasElementaryIntegralAnyConstants (LvlK K' o.n) (fs i) := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfi
    refine ⟨Fin.cast hlenp ⟨i, hi⟩, ?_⟩
    apply notElem_sub (P (k + nEL e₀)) (hP _) K' T₀ o.T hT₀
    have : LvlK.mapRH ιK o.n (fs (Fin.cast hlenp ⟨i, hi⟩)) = sc.fs[i] := by
      simp only [fs, Fin.cast_cast, Fin.cast_eq_self]
      rw [hf₀]; rfl
    rw [this]; exact hfino
  have hnoF := kummer_adjoin_not hprime _ hβ' hirr₀ fs hno
  -- N11: `Φ : F → L`, `root ↦ s_j`
  have hρβ : ρ₀ (LvlK.cst o.n β₀) = algebraMap C L (κ' β) := hcρ β₀
  have hsp : eval₂ ρ₀ sj (Polynomial.X ^ rc.p - Polynomial.C (LvlK.cst o.n β₀)) = 0 := by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hρβ, hsjp, sub_self]
  have hsj' : sj′ = 0 := hconst _
  set Φ := AdjoinRoot.lift ρ₀ sj hsp
  have hΦ := adjoinRoot_lift_deriv hp0 _ hβ' hβ0 ρ₀ hDρ sj hsj' hsp
  have hΦa : ∀ a, Φ (algebraMap (LvlK K' o.n) _ a) = ρ₀ a := fun a => by
    rw [AdjoinRoot.algebraMap_eq]; exact AdjoinRoot.lift_of hsp
  have hΦval : Φ (∑ i : Fin rc.p, AdjoinRoot.root (Polynomial.X ^ rc.p - Polynomial.C (LvlK.cst o.n β₀)) ^ (i : ℕ) *
      algebraMap (LvlK K' o.n) _ (fs i)) = e₀.eval ((algebraMap C L).comp κ) S X := by
    rw [htopv, map_sum]
    simp only [map_mul, map_pow, hΦa, AdjoinRoot.lift_root hsp, Φ]
    exact (Fintype.sum_equiv (finCongr hlenp) _ _ (fun i => by
      simp only [fs, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast])).symm
  -- N12: `L` is generated over `C` by `Φ F`
  have hgenΦ : IntermediateField.adjoin C (Set.range Φ) = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    have hfld : FldC (algebraMap C L).fieldRange X I.P ≤
        (IntermediateField.adjoin C (Set.range Φ)).toSubfield := by
      rw [FldC, Subfield.closure_le]
      rintro y (⟨a, rfl⟩ | rfl | ⟨i, rfl⟩)
      · exact IntermediateField.algebraMap_mem _ a
      · refine IntermediateField.subset_adjoin C _ ⟨algebraMap (LvlK K' o.n) (AdjoinRoot (Polynomial.X ^ rc.p - Polynomial.C (LvlK.cst o.n β₀))) (LvlK.x o.n), ?_⟩
        rw [hΦa, ← hxρ]
      · refine IntermediateField.subset_adjoin C _ ⟨algebraMap (LvlK K' o.n) (AdjoinRoot (Polynomial.X ^ rc.p - Polynomial.C (LvlK.cst o.n β₀))) (genTop T₀ i), ?_⟩
        rw [hΦa, ← (hag (genTop T₀ i)).2, genTop_mapF]
    rintro y (rfl | ⟨st, hst, rfl⟩)
    · refine IntermediateField.subset_adjoin C _ ⟨algebraMap (LvlK K' o.n) (AdjoinRoot (Polynomial.X ^ rc.p - Polynomial.C (LvlK.cst o.n β₀))) (LvlK.x o.n), ?_⟩
      rw [hΦa, hxρ]
    · obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hst
      obtain ⟨w, hw, hwF⟩ := hsub p hp
      rw [← List.getD_eq_getElem _ ExprK.x hp, hw]
      exact hfld hwF
  -- N13
  have := not_anyConst_of_constExt hconst hC Φ hΦ hgenΦ hnoF
  rwa [hΦval] at this

end Risch.S2b
