import Risch.AlgC.M3.GCertG1DInf
import Risch.AlgC.M3.OrdInfSome3
import Risch.AlgC.M3.NonWeier3

/-!
# ADR 0060 §11as: the precision search `precS3` (statement for sign-off with S6a's body)

`gcertL3` reads `dInf` at `P₁ = precR` (the run's bound, 6–30× the need on the corpus; 1.1.3.4:1496's `P₁ = 395`
costs 613 s against 1 s at 51). The search reads at `max (infN3, 1)` and doubles, at most to `P₁`, until **every
reading at infinity is present** (`exactAt3`); a present reading is exact at any precision (`ordInf_some_exact3`),
so the accepted precision reads what `P₁` reads (`exactAt3_sound`). `P₁` itself always passes (`ordInf_precR`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5 Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

/-- **M3-D48 (proposed). The readings at precision `P` are all present:** `r = 0`, or `ordInf` reads some order at
every place of `fibreInfAt3 C P`. -/
def exactAt3 (inp : AlgInput) (P : ℕ) : Bool :=
  let r := (hermOf inp.C (gOf inp)).r
  r.c.all (· == 0) || (fibreInfAt3 inp.C P).places.all fun w => (ordInf inp.C (powB inp.C.n) r.d w r.c).isSome

/-- The search from `P`, doubling, `fuel` steps, then `P₁`. -/
def precSearch3 (inp : AlgInput) (P₁ : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => P₁
  | fuel + 1, P => if P₁ ≤ P then P₁ else if exactAt3 inp P then P else precSearch3 inp P₁ fuel (2 * P)

/-- **M3-D49 (proposed). The certificate's precision:** from `max (infN3, 1)`, doubling, until `exactAt3`; at
most `P₁`. -/
def precS3 (inp : AlgInput) : ℕ :=
  precSearch3 inp (precR inp.C (hermOf inp.C (gOf inp)).r) (Nat.log2 (precR inp.C (hermOf inp.C (gOf inp)).r) + 1)
    (max (infN3 (infData3 inp.C)) 1)

theorem precSearch3_spec (inp : AlgInput) (P₁ : ℕ) : ∀ fuel P,
    precSearch3 inp P₁ fuel P = P₁ ∨ (precSearch3 inp P₁ fuel P < P₁ ∧ exactAt3 inp (precSearch3 inp P₁ fuel P) = true)
  | 0, _ => Or.inl rfl
  | fuel + 1, P => by
    simp only [precSearch3]
    split_ifs with h1 h2
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, h2⟩
    · exact precSearch3_spec inp P₁ fuel _

theorem precS3_spec (inp : AlgInput) :
    precS3 inp = precR inp.C (hermOf inp.C (gOf inp)).r ∨
      (precS3 inp < precR inp.C (hermOf inp.C (gOf inp)).r ∧ exactAt3 inp (precS3 inp) = true) :=
  precSearch3_spec inp _ _ _

section Sound

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- `ordInf_some_exact3` on the fibre at infinity at any precision `M`. -/
lemma ordInf_some_At (hS : kumSqf C = true) (r : BElt) (hd0 : tp r.d ≠ 0) (hu0 : vecL (powB C.n) C r.c ≠ 0) (M : ℕ)
    (i : ℕ) (hi : i < (fibreInfAt3 C M).places.length) {d : ℤ}
    (hd : ordInf C (powB C.n) r.d (fibreInfAt3 C M).places[i] r.c = some d) :
    ∀ w : InfPlace C, PlaceIs C.atInf (fibreInfAt3 C M).places[i] w.1 →
      Place.val C (.inr w) (vecL (powB C.n) C r.c / ιA (tp r.d)) = WithZero.exp (-d) := by
  have hs := suppFacts_toK C (checkSuppP3_facts (checkSuppP3_At hS M))
  obtain ⟨f, hf, -⟩ := squarefree_of_kumSqf hS
  obtain ⟨hn2, -, -⟩ := M2.kumSqf_shape hS hf
  have hmax0 := Risch.K0.Wrap.basisFacts_toK (M1.checkC01_basis (Risch.AlgC.M1.checkC01_mcPow3 C hS))
  have hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowK C) := by rw [← mcPow_eq3]; exact hmax0
  have hi' : i < (Risch.GC.K.WSupp.toK ⟨[], fibreInfAt3 C M⟩).inf.places.length := by
    simpa [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK] using hi
  have hoi : ∀ δ w u, Risch.GC.K.ordInf C (powBK C.n) δ (Risch.GC.K.PlaceW.toK w) u = ordInf C (powB C.n) δ w u :=
    fun _ _ _ => rfl
  have hdK : Risch.GC.K.ordInf C (powBK C.n) r.d ((Risch.GC.K.WSupp.toK ⟨[], fibreInfAt3 C M⟩).inf.places[i]) r.c =
      some d := by
    simp only [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK, List.getElem_map, hoi]; exact hd
  have hv := ordInf_some_exact3 hs hmax (by omega) i hi' r.d hd0 r.c hu0 hdK
  intro w hw
  have := hv w (by
    simp only [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK, List.getElem_map]
    exact (Risch.K0.Wrap.placeIs_iff C.atInf _ _).2 hw)
  rwa [Risch.K0.Wrap.placeVal_eq] at this

end Sound

/-- **`exactAt3` is sound** (§11as, the lead's condition): an accepted precision reads what `P₁` reads. -/
theorem exactAt3_sound (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] (hS : kumSqf inp.C = true)
    (hd : inp.den ≠ 0) {P : ℕ} (hPle : P ≤ precR inp.C (hermOf inp.C (gOf inp)).r) (h : exactAt3 inp P = true) :
    dInf inp.C (gcert0At inp P) = dInf inp.C (gcert0At inp (precR inp.C (hermOf inp.C (gOf inp)).r)) := by
  set P₁ := precR inp.C (hermOf inp.C (gOf inp)).r with hP₁
  set r := (hermOf inp.C (gOf inp)).r with hr
  have hd0 : tp r.d ≠ 0 := by
    have := (herm_facts (checkHerm_hermOf3 inp.C hS (gOf inp) hd)).1
    exact fun h => this (CPolynomial.toPoly_injective (h.trans CPolynomial.toPoly_zero.symm))
  have hlow : inp.C.low.length = inp.C.n := by
    obtain ⟨f, hf, -⟩ := squarefree_of_kumSqf hS
    obtain ⟨hV, -, -⟩ := superF_valid hf
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.2
  have hlen : (fibreInfAt3 inp.C P).places.length = (fibreInfAt3 inp.C P₁).places.length := by simp [fibreInfAt3]
  have hz : (fibreInfAt3 inp.C P).places.map (fun _ => (0 : ℤ)) = (fibreInfAt3 inp.C P₁).places.map (fun _ => 0) := by
    simp [List.map_const', hlen]
  by_cases h0 : (r.c.all fun x => x == 0) = true
  · have e : ∀ M, dInf inp.C (gcert0At inp M) =
        some ⟨[], (fibreInfAt3 inp.C M).places.map fun _ => (0 : ℤ)⟩ := fun M => by
      unfold dInf
      rw [if_pos (show ((gcert0At inp M).hw.r.c.all fun x => x == 0) = true from h0)]; rfl
    rw [e P, e P₁, hz]
  have hu0 : vecL (powB inp.C.n) inp.C r.c ≠ 0 := by
    intro hz0
    apply h0
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    have hkn : k < inp.C.n := by rw [← hermOf_r_len inp.C (gOf inp)]; exact hk
    have := coords_zero_of_vecL hlow r.c hz0 k hkn
    rw [lget, List.getD_eq_getElem _ _ hk] at this
    simp [this]
  have hall : (fibreInfAt3 inp.C P).places.all fun w => (ordInf inp.C (powB inp.C.n) r.d w r.c).isSome := by
    simp only [exactAt3, ← hr, Bool.or_eq_true, h0] at h
    rcases h with h | h
    · exact absurd h (by decide)
    · exact h
  set os : ℕ → List (Option ℤ) := fun M => (fibreInfAt3 inp.C M).places.map (fun w =>
    (ordInf inp.C (powB inp.C.n) r.d w r.c).map fun o => max 0 ((w.e : ℤ) - o)) with hos
  have heq : os P = os P₁ := by
    refine List.ext_getElem (by simp [hos, hlen]) fun i hiP hiP₁ => ?_
    simp only [hos, List.length_map] at hiP hiP₁
    simp only [hos, List.getElem_map]
    obtain ⟨d, hd'⟩ : ∃ d, ordInf inp.C (powB inp.C.n) r.d (fibreInfAt3 inp.C P).places[i] r.c = some d :=
      Option.isSome_iff_exists.1 (List.all_eq_true.1 hall _ (List.getElem_mem hiP))
    have hv := ordInf_some_At hS r hd0 hu0 P i hiP hd'
    obtain ⟨d₁, hd₁, hv₁⟩ := ordInf_At hS r hd0 hu0 (le_refl P₁) i hiP₁
    obtain ⟨w, -, -, -, huniq, -⟩ := val_bridge_inf_of inp.C (biInf inp.C) (mcInf inp.C)
      (checkSuppP3_facts (checkSuppP3_At hS P₁)).inf (fibreInfAt3 inp.C P₁) rfl
      (checkFibre_fibreInfAt3 inp.C hS P₁) ⟨i, hiP₁⟩
    have hw₁ : PlaceIs inp.C.atInf (fibreInfAt3 inp.C P₁).places[i] w.1 := (huniq w).2 rfl
    have hw := placeIs_At_mono hS hPle i hiP hiP₁ _ hw₁
    have hdd : d = d₁ := by
      have := (hv w hw).symm.trans (hv₁ w hw₁)
      simpa using this
    rw [hd', hd₁, hdd, (fibreInfAt3_place (List.getElem_mem hiP)).1,
      (fibreInfAt3_place (List.getElem_mem hiP₁)).1]
  have hsome : (os P₁).all Option.isSome = true := by
    rw [List.all_eq_true]
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ho
    simp only [hos, List.length_map] at hi
    obtain ⟨d, hd', -⟩ := ordInf_At hS r hd0 hu0 (le_refl P₁) i hi
    simp [hos, hd']
  have e1 : dInf inp.C (gcert0At inp P₁) = some ⟨[], (os P₁).map (·.getD 0)⟩ := by
    unfold dInf
    rw [if_neg (show ¬ ((gcert0At inp P₁).hw.r.c.all fun x => x == 0) = true from h0),
      if_pos (show ((gcert0At inp P₁).s.inf.places.map fun w => (ordInf inp.C (gcert0At inp P₁).B
        (gcert0At inp P₁).hw.r.d w (gcert0At inp P₁).hw.r.c).map fun o => max 0 ((w.e : ℤ) - o)).all Option.isSome
          = true from hsome)]; rfl
  have e2 : dInf inp.C (gcert0At inp P) = some ⟨[], (os P₁).map (·.getD 0)⟩ := by
    unfold dInf
    have h' : (os P).all Option.isSome = true := heq ▸ hsome
    rw [if_neg (show ¬ ((gcert0At inp P).hw.r.c.all fun x => x == 0) = true from h0),
      if_pos (show ((gcert0At inp P).s.inf.places.map fun w => (ordInf inp.C (gcert0At inp P).B
        (gcert0At inp P).hw.r.d w (gcert0At inp P).hw.r.c).map fun o => max 0 ((w.e : ℤ) - o)).all Option.isSome
          = true from h')]
    show some (⟨[], (os P).map (·.getD 0)⟩ : Mults) = _
    rw [heq]
  rw [e1, e2]

/-- **The search reads what `P₁` reads.** -/
theorem dInf_precS3 (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] (hS : kumSqf inp.C = true)
    (hd : inp.den ≠ 0) :
    dInf inp.C (gcert0At inp (precS3 inp)) = dInf inp.C (gcert0At inp (precR inp.C (hermOf inp.C (gOf inp)).r)) := by
  rcases precS3_spec inp with h | ⟨hlt, hex⟩
  · rw [h]
  · exact exactAt3_sound inp hS hd hlt.le hex

end Risch.AlgC.M3
