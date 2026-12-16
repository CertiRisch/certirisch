import Risch.GC.K.Pad
import Risch.GC.K.Sep
import Risch.GC.K.G3b

/-!
# ADR 0038 amendment C, C0: place replacement is sound

* `checkSupp_of_repOld`: `checkRepOld` and `checkSupp` of the replaced, extended support give
  `checkSupp` of the original support (review L-3).
* **C0-S1** `rep_placeIs`: a fibre re-witnessed with the old `π` and `sep` that passes `checkFibre`
  lists the same places in the same order (the least moved index meets a separator in the old place
  that the new check says is a unit there).
* **C0-S2** `wdivFun_repS`: the divisor is the same on the replaced support.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Risch.GC CompPoly

lemma repFibre_π (fw : (FibreWK K W)) (o : Option (List (PlaceWK K W))) : (repFibre fw o).π = fw.π := by
  cases o <;> rfl

lemma repS_map_π (s : (WSuppK K W)) (r : (SRepK K W)) : (repS s r).fins.map (·.π) = s.fins.map (·.π) := by
  apply List.ext_getElem (by simp [repS])
  intro i h1 h2
  simp [repS, List.getElem_mapIdx, repFibre_π]

lemma repS_default (s : (WSuppK K W)) : repS s default = s := by
  cases s with
  | mk fins inf =>
    simp only [repS, WSuppK.mk.injEq]
    refine ⟨List.ext_getElem (by simp) fun i h1 h2 => ?_, rfl⟩
    simp [List.getElem_mapIdx, repFibre, show (default : (SRepK K W)).fin = [] from rfl]

/-- The cheaper conjunct and `checkSupp` of `s′` give `checkSuppK S s` (review L-3). -/
theorem checkSupp_of_repOld (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (s : (WSuppK K W)) (r : (SRepK K W)) (ext : List (FibreWK K W))
    (h₁ : checkRepOldK S C B Bi s r = true)
    (h₂ : checkSuppK S C B mc Bi mci (extS (repS s r) ext) = true) :
    checkSuppK S C B mc Bi mci s = true := by
  have hπ := repS_map_π s r
  simp only [checkRepOldK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Option.isNone_iff_eq_none] at h₁
  obtain ⟨hfin, hinf⟩ := h₁
  simp only [checkSuppK, extS, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, List.map_append, List.length_append, List.length_map] at h₂ ⊢
  obtain ⟨⟨⟨⟨⟨hB, hBi⟩, hf⟩, hi⟩, hX⟩, hd⟩ := h₂
  have hlen : (repS s r).fins.length = s.fins.length := by simp [repS]
  refine ⟨⟨⟨⟨⟨hB, hBi⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro fw hfw
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hfw
    rcases hr : r.fin.getD i none with _ | ps
    · have hmem : (repS s r).fins[i]'(hlen ▸ hi') ∈ (repS s r).fins ++ ext :=
        List.mem_append_left _ (List.getElem_mem _)
      have := hf _ hmem
      simp only [repS, List.getElem_mapIdx] at this
      rw [hr] at this
      exact this
    · rcases hfin i hi' with h | h
      · rw [hr] at h; exact absurd h (by simp)
      · simpa [List.getD_eq_getElem?_getD, hi'] using h
  · rcases hinf with h | h
    · simpa [repS, h, repFibre] using hi
    · exact h
  · simpa [repS, repFibre_π] using hX
  · intro i hi' j hj'
    have := hd i (by simp [hlen]; omega) j (by simp [hlen]; omega)
    rcases this with h | h
    · exact Or.inl h
    · right
      simp only [lget, List.getD_eq_getElem?_getD, hπ] at h
      rw [List.getElem?_append_left (by simpa using hi'),
        List.getElem?_append_left (by simpa using hj')] at h
      simpa [List.getElem?_map, hi', hj', lget, List.getD_eq_getElem?_getD] using h

/-- `checkSupp_of_repOld` on support facts (route (b); restated: the facts of the extended support
give the facts of the original one). -/
theorem checkSupp_of_repOld_of (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (s : (WSuppK K W)) (r : (SRepK K W)) (ext : List (FibreWK K W))
    (h₁ : checkRepOldK S C B Bi s r = true)
    (h₂ : SuppFacts S C B mc Bi mci (extS (repS s r) ext)) :
    SuppFacts S C B mc Bi mci s := by
  have hπ := repS_map_π s r
  simp only [checkRepOldK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Option.isNone_iff_eq_none] at h₁
  obtain ⟨hfin, hinf⟩ := h₁
  have hlen : (repS s r).fins.length = s.fins.length := by simp [repS]
  refine ⟨h₂.fin, h₂.span, h₂.inf, ?_, ?_, ?_, ?_⟩
  · intro fw hfw
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hfw
    rcases hr : r.fin.getD i none with _ | ps
    · have hmem : (repS s r).fins[i]'(hlen ▸ hi') ∈ (extS (repS s r) ext).fins :=
        List.mem_append_left _ (List.getElem_mem _)
      have := h₂.fibs _ hmem
      simp only [repS, List.getElem_mapIdx] at this
      rw [hr] at this
      exact this
    · rcases hfin i hi' with h | h
      · rw [hr] at h; exact absurd h (by simp)
      · simpa [List.getD_eq_getElem?_getD, hi'] using h
  · have hi := h₂.fibInf
    rcases hinf with h | h
    · simpa [extS, repS, h, repFibre] using hi
    · exact h
  · have hX := h₂.piInf
    simpa [extS, repS, repFibre_π] using hX
  · intro i j hi hj hij
    have e : ∀ k, k < s.fins.length →
        ((extS (repS s r) ext).fins[k]?.map (·.π)) = (s.fins[k]?.map (·.π)) := by
      intro k hk
      show ((repS s r).fins ++ ext)[k]?.map (·.π) = _
      rw [List.getElem?_append_left (by omega), ← List.getElem?_map, ← List.getElem?_map, hπ]
    have := h₂.dist i j (by simp [extS]; omega) (by simp [extS]; omega) hij
    rwa [e i hi, e j hj] at this

/-- A checked extended support has a checked prefix. -/
lemma checkSupp_of_extS (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (s : (WSuppK K W)) (ext : List (FibreWK K W))
    (h : checkSuppK S C B mc Bi mci (extS s ext) = true) : checkSuppK S C B mc Bi mci s = true := by
  have h' : checkSuppK S C B mc Bi mci (extS (repS s default) ext) = true := by rw [repS_default]; exact h
  refine checkSupp_of_repOld C B mc Bi mci s default ext ?_ h'
  simp [checkRepOldK, show (default : (SRepK K W)).fin = [] from rfl, show (default : (SRepK K W)).inf = none from rfl]

/-- `checkSupp_of_extS` on support facts (route (b); restated). -/
lemma checkSupp_of_extS_of (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] (B : OrderBasis K) (mc : MaxCert K)
    (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W)) (ext : List (FibreWK K W))
    (h : SuppFacts S C B mc Bi mci (extS s ext)) : SuppFacts S C B mc Bi mci s := by
  have h' : SuppFacts S C B mc Bi mci (extS (repS s default) ext) := by rw [repS_default]; exact h
  refine checkSupp_of_repOld_of C B mc Bi mci s default ext ?_ h'
  simp [checkRepOldK, show (default : (SRepK K W)).fin = [] from rfl, show (default : (SRepK K W)).inf = none from rfl]

section Fibre

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K}

/-- In a checked fibre with S8's family `P`, a separator read as "in `Pᵢ`" by the check is in `P i`. -/
lemma fib_sep_mem (hmax : BasisFacts C B mc) (fw : (FibreWK K W)) (h : checkFibreK S C B fw = true)
    (P : Fin fw.places.length → Ideal (OC C))
    (hP : ∀ i, ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
      IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε (P i))
    (i : Fin fw.places.length) (u : List (Poly K))
    (h1 : sord (fw.places.get i).μ (max ((fw.places.get i).M + 1) ((fw.places.get i).ys.length + 1))
      ((fw.places.get i).elemSeries C B
        (max ((fw.places.get i).M + 1) ((fw.places.get i).ys.length + 1)) u).2 + 1 <
      (fw.places.get i).ys.length)
    (h2 : sord (fw.places.get i).μ (max ((fw.places.get i).M + 1) ((fw.places.get i).ys.length + 1))
      ((fw.places.get i).elemSeries C B
        (max ((fw.places.get i).M + 1) ((fw.places.get i).ys.length + 1)) u).2 <
      sord (fw.places.get i).μ (max ((fw.places.get i).M + 1) ((fw.places.get i).ys.length + 1))
      ((fw.places.get i).elemSeries C B
        (max ((fw.places.get i).M + 1) ((fw.places.get i).ys.length + 1)) u).1) :
    zOC hmax u ∈ P i := by
  have pc := placeCheck_of ((checkFibre_spec h).1 (fw.places.get i) (List.get_mem _ _))
  have : Fact (Irreducible (CPolynomial.toPoly (fw.places.get i).μ)) :=
    ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨ε, hε, hv⟩ := hP i
  rw [eq_placeW hmax pc hε hv]
  exact sep_mem hε hmax (monic_of_lc pc.μlc) (by omega) u h1 h2

/-- In a checked fibre with S8's family `P`, a separator read as "a unit at `Pⱼ`" is not in `P j`. -/
lemma fib_sep_not_mem (hmax : BasisFacts C B mc) (fw : (FibreWK K W)) (h : checkFibreK S C B fw = true)
    (P : Fin fw.places.length → Ideal (OC C))
    (hP : ∀ i, ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
      IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε (P i))
    (j : Fin fw.places.length) (u : List (Poly K))
    (h1 : sord (fw.places.get j).μ (max ((fw.places.get j).M + 1) ((fw.places.get j).ys.length + 1))
      ((fw.places.get j).elemSeries C B
        (max ((fw.places.get j).M + 1) ((fw.places.get j).ys.length + 1)) u).2 <
      (fw.places.get j).ys.length)
    (h2 : sord (fw.places.get j).μ (max ((fw.places.get j).M + 1) ((fw.places.get j).ys.length + 1))
      ((fw.places.get j).elemSeries C B
        (max ((fw.places.get j).M + 1) ((fw.places.get j).ys.length + 1)) u).1 =
      sord (fw.places.get j).μ (max ((fw.places.get j).M + 1) ((fw.places.get j).ys.length + 1))
      ((fw.places.get j).elemSeries C B
        (max ((fw.places.get j).M + 1) ((fw.places.get j).ys.length + 1)) u).2) :
    zOC hmax u ∉ P j := by
  have pc := placeCheck_of ((checkFibre_spec h).1 (fw.places.get j) (List.get_mem _ _))
  have : Fact (Irreducible (CPolynomial.toPoly (fw.places.get j).μ)) :=
    ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨ε, hε, hv⟩ := hP j
  rw [eq_placeW hmax pc hε hv]
  exact sep_not_mem hε hmax (monic_of_lc pc.μlc) (by omega) u h1 h2


/-- `P` restricted to fibre places is onto the primes over `π`, and injective: the lengths of two
families from S8 for the same `π` agree. -/
lemma fib_len_eq (hmax : BasisFacts C B mc) (fw fw' : (FibreWK K W)) (hπ : fw'.π = fw.π)
    (h : checkFibreK S C B fw = true) (h' : checkFibreK S C B fw' = true) :
    fw'.places.length = fw.places.length := by
  obtain ⟨P, hinj, -, hfacts, hcomp⟩ := fibre_complete_of_basis B mc hmax fw h
  obtain ⟨Q, qinj, -, qfacts, qcomp⟩ := fibre_complete_of_basis B mc hmax fw' h'
  have hQ : ∀ k, ∃ i, Q k = P i := fun k => by
    obtain ⟨hmx, hlo, -⟩ := qfacts k
    rw [hπ] at hlo
    exact hcomp _ hmx.isPrime hlo
  have hP : ∀ i, ∃ k, P i = Q k := fun i => by
    obtain ⟨hmx, hlo, -⟩ := hfacts i
    rw [← hπ] at hlo
    exact qcomp _ hmx.isPrime hlo
  choose σ hσ using hQ
  choose τ hτ using hP
  have h1 : Function.Injective σ := fun a b hab => qinj (by rw [hσ, hσ, hab])
  have h2 : Function.Injective τ := fun a b hab => hinj (by rw [hτ, hτ, hab])
  have := Fintype.card_le_of_injective σ h1
  have := Fintype.card_le_of_injective τ h2
  simp only [Fintype.card_fin] at *
  omega

/-- **C0-S1 (identification).** A fibre re-witnessed with the old `π` and `sep` that passes
`checkFibre` lists the same places in the same order. Stated for any curve with a basis
checked at the fibre (`checkMaxAt`), so it serves `C` and `C.atInf` alike. -/
theorem rep_placeIs_of (B : OrderBasis K) (mc : MaxCert K)
    (hB : BasisFacts C B mc) (fw : (FibreWK K W)) (ps : List (PlaceWK K W))
    (h₁ : checkFibreK S C B fw = true) (h₂ : checkFibreK S C B (repFibre fw (some ps)) = true) :
    ∃ hlen : ps.length = fw.places.length, ∀ (k : Fin ps.length) (P : Ideal (OC C)),
      PlaceIs C (ps.get k) P ↔ PlaceIs C (fw.places.get (Fin.cast hlen k)) P := by
  set fw' := repFibre fw (some ps) with hfw'
  have hpl : fw'.places = ps := rfl
  have hlen : ps.length = fw.places.length := fib_len_eq hB fw fw' rfl h₁ h₂
  obtain ⟨P, hinj, hPe, hfacts, hcomp⟩ := fibre_complete_of_basis B mc hB fw h₁
  obtain ⟨Q, qinj, hQe, qfacts, qcomp⟩ := fibre_complete_of_basis B mc hB fw' h₂
  -- `Q k = P k` for every `k`, by strong induction (the least moved index)
  have key : ∀ (n : ℕ) (k : Fin ps.length), k.1 = n → Q k = P (Fin.cast hlen k) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro k hk
    have hQk : ∃ j, Q k = P j := by
      obtain ⟨hmx, hlo, -⟩ := qfacts k
      exact hcomp _ hmx.isPrime hlo
    obtain ⟨j, hj⟩ := hQk
    by_contra hne
    have hjk : j ≠ Fin.cast hlen k := fun e => hne (by rw [hj, e])
    -- `j < k` is impossible: `P j = Q j'` by the induction hypothesis
    have hjgt : (Fin.cast hlen k).1 < j.1 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hlt
      · exfalso
        have hjl : j.1 < ps.length := by omega
        have := ih j.1 (by simp at hlt; omega) ⟨j.1, hjl⟩ rfl
        have hQ : Q k = Q ⟨j.1, hjl⟩ := hj.trans this.symm
        have hv : k.1 = j.1 := congrArg Fin.val (qinj hQ)
        have hc : (Fin.cast hlen k).1 = k.1 := rfl
        omega
      · exact hlt
    -- `P k = Q l` with `l > k`
    obtain ⟨l, hl⟩ : ∃ l, P (Fin.cast hlen k) = Q l := by
      obtain ⟨hmx, hlo, -⟩ := hfacts (Fin.cast hlen k)
      exact qcomp _ hmx.isPrime hlo
    have hlk : k.1 < l.1 := by
      rcases lt_trichotomy l.1 k.1 with hlt | heq | hgt
      · exfalso
        have := ih l.1 (by omega) l rfl
        have hPP : P (Fin.cast hlen k) = P (Fin.cast hlen l) := by rw [hl, this]
        have hv : (Fin.cast hlen k).1 = (Fin.cast hlen l).1 := congrArg Fin.val (hinj hPP)
        have hc : (Fin.cast hlen k).1 = k.1 := rfl
        have hc' : (Fin.cast hlen l).1 = l.1 := rfl
        omega
      · exfalso
        have hlk' : l = k := Fin.ext heq
        rw [hlk'] at hl
        rw [← hl] at hj
        have := hinj hj
        exact hjk this.symm
      · exact hgt
    -- the separator of the pair `(k, l)`: in `P k` (old check), not in `Q l = P k` (new check)
    have h3 := (checkFibre_spec h₁).2.2.1
    have h4 := (checkFibre_spec h₁).2.2.2
    have h3' := (checkFibre_spec h₂).2.2.1
    have h4' := (checkFibre_spec h₂).2.2.2
    have hl2 : l.1 < ps.length := l.2
    have hlr : l.1 < fw.places.length := by omega
    obtain ⟨u, hu⟩ := exists_sep h3 (i := k.1) (j := l.1) hlk hlr
    have hu' : ((k.1, l.1), u) ∈ (fibrePairs fw'.places.length).zip fw'.sep := by
      have e : fibrePairs ps.length = fibrePairs fw.places.length := congrArg fibrePairs hlen
      show ((k.1, l.1), u) ∈ (fibrePairs ps.length).zip fw.sep
      rw [e]; exact hu
    obtain ⟨⟨⟨hi1, hi2⟩, -⟩, -⟩ := h4 _ hu
    obtain ⟨⟨-, hj1⟩, hj2⟩ := h4' _ hu'
    have hk' : fw.places.getD k.1 default = fw.places.get (Fin.cast hlen k) := by
      have hk2 : k.1 < fw.places.length := by have := k.2; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
    have hl' : fw'.places.getD l.1 default = fw'.places.get l := by
      simp [List.getD_eq_getElem?_getD]
    simp only [hk'] at hi1 hi2
    simp only [hl'] at hj1 hj2
    have hmem := fib_sep_mem hB fw h₁ P hPe (Fin.cast hlen k) u hi1 hi2
    have hnot := fib_sep_not_mem hB fw' h₂ Q hQe l u hj1 hj2
    exact hnot (hl ▸ hmem)
  refine ⟨hlen, fun k R => ⟨fun ⟨ε, hε, hv⟩ => ?_, fun ⟨ε, hε, hv⟩ => ?_⟩⟩
  · have hR : R = Q k := eq_of_expansion hB fw' h₂ Q hQe qcomp k hε hv
    obtain ⟨ε', hε', hv'⟩ := hPe (Fin.cast hlen k)
    exact ⟨ε', hε', by rw [hR, key k.1 k rfl]; exact hv'⟩
  · have hR : R = P (Fin.cast hlen k) := eq_of_expansion hB fw h₁ P hPe hcomp _ hε hv
    obtain ⟨ε', hε', hv'⟩ := hQe k
    exact ⟨ε', hε', by rw [hR, ← key k.1 k rfl]; exact hv'⟩

theorem rep_placeIs (B : OrderBasis K) (mc : MaxCert K)
    (hB : checkMaxAt C B mc = true) (fw : (FibreWK K W)) (ps : List (PlaceWK K W))
    (h₁ : checkFibreK S C B fw = true) (h₂ : checkFibreK S C B (repFibre fw (some ps)) = true) :
    ∃ hlen : ps.length = fw.places.length, ∀ (k : Fin ps.length) (P : Ideal (OC C)),
      PlaceIs C (ps.get k) P ↔ PlaceIs C (fw.places.get (Fin.cast hlen k)) P :=
  rep_placeIs_of B mc (checkMaxAt_basis hB) fw ps h₁ h₂

end Fibre

lemma zip_map_congr {α β γ : Type*} (G : α → β → γ) :
    ∀ (A B : List α) (M : List β), A.length = B.length →
      (∀ (i : ℕ) (ha : i < A.length) (hb : i < B.length) (b : β), G A[i] b = G B[i] b) →
      (A.zip M).map (fun p => G p.1 p.2) = (B.zip M).map (fun p => G p.1 p.2)
  | [], [], _, _, _ => rfl
  | a :: as, b :: bs, [], _, _ => rfl
  | a :: as, b :: bs, m :: ms, hl, h => by
    simp only [List.zip_cons_cons, List.map_cons]
    have h0 : G a m = G b m := h 0 (by simp) (by simp) m
    rw [h0, zip_map_congr G as bs ms (by simpa using hl) (fun i ha hb b' => h (i + 1) (by simpa using ha)
        (by simpa using hb) b')]
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

lemma zip_flatMap_congr {α β γ : Type*} (F : α → β → List γ) :
    ∀ (A B : List α) (M : List β), A.length = B.length →
      (∀ (i : ℕ) (ha : i < A.length) (hb : i < B.length) (b : β), F A[i] b = F B[i] b) →
      (A.zip M).flatMap (fun p => F p.1 p.2) = (B.zip M).flatMap (fun p => F p.1 p.2)
  | [], [], _, _, _ => rfl
  | a :: as, b :: bs, [], _, _ => rfl
  | a :: as, b :: bs, m :: ms, hl, h => by
    simp only [List.zip_cons_cons, List.flatMap_cons]
    have h0 : F a m = F b m := h 0 (by simp) (by simp) m
    rw [h0, zip_flatMap_congr F as bs ms (by simpa using hl) (fun i ha hb b' => h (i + 1) (by simpa using ha)
        (by simpa using hb) b')]
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

section Wdiv

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

open Classical in
/-- Summands of `wdivFun` over a re-witnessed fibre equal the old ones. -/
lemma rep_fibre_summands {D : Curve K} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)] (B : OrderBasis K) (mc : MaxCert K)
    (hB : BasisFacts D B mc) (fw : (FibreWK K W)) (o : Option (List (PlaceWK K W)))
    (h₁ : checkFibreK S D B fw = true) (h₂ : checkFibreK S D B (repFibre fw o) = true)
    (Q : Ideal (OC D)) (ms : List ℤ) :
    ((repFibre fw o).places.zip ms).map (fun wk => if PlaceIs D wk.1 Q then wk.2 else 0) =
      (fw.places.zip ms).map (fun wk => if PlaceIs D wk.1 Q then wk.2 else 0) := by
  cases o with
  | none => rfl
  | some ps =>
    obtain ⟨hlen, hiff⟩ := rep_placeIs_of B mc hB fw ps h₁ h₂
    refine zip_map_congr (fun w (k : ℤ) => if PlaceIs D w Q then k else 0) _ _ ms hlen ?_
    intro i ha hb k
    exact if_congr (hiff ⟨i, ha⟩ Q) rfl rfl

open Classical in
/-- **C0-S2 (the divisor is unchanged).** If `s` and its replacement both pass `checkSupp`, every
multiplicity vector denotes the same divisor on both. -/
theorem wdivFun_repS_of (B : OrderBasis K) (mc : MaxCert K)
    (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W)) (r : (SRepK K W)) (m : Mults)
    (hs : SuppFacts S C B mc Bi mci s) (hr : SuppFacts S C B mc Bi mci (repS s r)) :
    wdivFun C (repS s r) m = wdivFun C s m := by
  have hB_basis := hs.fin
  have hB_span := hs.span
  have hBi_basis := hs.inf
  have hf := hs.fibs
  have hi := hs.fibInf
  have hf' := hr.fibs
  have hi' := hr.fibInf
  have hmax := hB_basis
  funext P
  cases P with
  | inl v =>
    have hlen : (repS s r).fins.length = s.fins.length := by simp [repS]
    have key := zip_flatMap_congr (fun (fw : (FibreWK K W)) (ms : List ℤ) => (fw.places.zip ms).map
      (fun wk => if PlaceIs C wk.1 v.asIdeal then wk.2 else 0)) _ _ m.fin hlen
      (fun i ha hb ms => by
        have hget : (repS s r).fins[i] = repFibre s.fins[i] (r.fin.getD i none) := by
          simp [repS, List.getElem_mapIdx]
        have h2 : checkFibreK S C B (repFibre s.fins[i] (r.fin.getD i none)) = true :=
          hget ▸ hf' _ (List.getElem_mem _)
        have := rep_fibre_summands B mc hmax _ _ (hf _ (List.getElem_mem _)) h2 v.asIdeal ms
        simp only [hget]
        exact this)
    simp only [wdivFun, List.map_flatMap]
    rw [key]
  | inr w =>
    exact congrArg List.sum (rep_fibre_summands Bi mci (hBi_basis) s.inf r.inf hi hi' w.1.asIdeal m.inf)

theorem wdivFun_repS (B : OrderBasis K) (mc : MaxCert K)
    (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W)) (r : (SRepK K W)) (m : Mults)
    (hs : checkSuppK S C B mc Bi mci s = true) (hr : checkSuppK S C B mc Bi mci (repS s r) = true) :
    wdivFun C (repS s r) m = wdivFun C s m := by
  classical
  exact wdivFun_repS_of (hs := checkSupp_facts _ hs) (hr := checkSupp_facts _ hr) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (r := r) (m := m)

end Wdiv

end Risch.GC.K
