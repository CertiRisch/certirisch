import Risch.Jac.Sound

/-!
# The run's refusals, characterized (ADR 0023 V13, V14, V17–V20; stage J5i)

* `firstZero_spec`: the early-exit enumeration returns the least `n` with `(citer n).u = 1`;
* V18 `torsionOrder_spec`: and then `n·D` is principal (the chain of `cadd`s, V1–V4);
* V14 `searchJac_none_iff`: the search is exhaustive within its bounds;
* V13, V17, V19, V20: `rischJac`'s `torsion` and `noCertificate` refusals, unfolded.
-/

namespace Risch.Jac

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor CompPoly

section FirstZero

variable {F : Type} [Field F] [DecidableEq F]

/-- `firstZero`, started at `citer n`, returns the least `m > n` (within the fuel) with
`(citer m).u = 1`. -/
lemma firstZero_spec (g : ℕ) (P : Poly F) (D : MP F) : ∀ (fuel n m : ℕ),
    firstZero g P D fuel n (citer g P D n) = some m ↔
      n < m ∧ m ≤ n + fuel ∧ (citer g P D m).u = 1 ∧
        ∀ m', n < m' → m' < m → (citer g P D m').u ≠ 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro n m
    simp only [firstZero, reduceCtorEq, false_iff, not_and, not_forall]
    intro h1 h2; omega
  | succ fuel ih =>
    intro n m
    have hc : cadd g P (citer g P D n) D = citer g P D (n + 1) := by
      simp only [citer, Function.iterate_succ_apply']
    simp only [firstZero, hc]
    by_cases h1 : (citer g P D (n + 1)).u = 1
    · simp only [beq_iff_eq, h1, ↓reduceIte]
      constructor
      · rintro ⟨⟩; exact ⟨by omega, by omega, h1, fun m' h h' => by omega⟩
      · rintro ⟨hm1, -, hm3, hm4⟩
        by_contra hne
        have : n + 1 < m := by
          rcases Nat.lt_or_ge (n + 1) m with h | h
          · exact h
          · exfalso; apply hne; congr 1; omega
        exact hm4 (n + 1) (by omega) this h1
    · simp only [beq_iff_eq, h1, ↓reduceIte]
      rw [ih (n + 1) m]
      constructor
      · rintro ⟨hm1, hm2, hm3, hm4⟩
        refine ⟨by omega, by omega, hm3, fun m' h h' => ?_⟩
        rcases Nat.lt_or_ge (n + 1) m' with h'' | h''
        · exact hm4 m' h'' h'
        · have : m' = n + 1 := by omega
          subst this; exact h1
      · rintro ⟨hm1, hm2, hm3, hm4⟩
        have : n + 1 ≠ m := fun h => h1 (h ▸ hm3)
        exact ⟨by omega, by omega, hm3, fun m' h h' => hm4 m' (by omega) h'⟩

end FirstZero

section V18

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

open Classical

/-- **V18 (the cited torsion, computationally; v2, L-1).** `torsionOrder = some n` iff `n` is the
least `1 ≤ n ≤ maxN` with `(citer g P D n).u = 1`; and then `n·D` is principal in every
realization (through V1–V4's chain), so the class's order **divides** `n`. That `n` is the order
itself would need uniqueness of reduced representatives, which no statement here gives. -/
theorem torsionOrder_spec {inp : HypInput} {res : TorCert} (hc : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] (maxN n : ℕ) :
    (torsionOrder inp res maxN = some n ↔
      1 ≤ n ∧ n ≤ maxN ∧
      (citer (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) n).u = 1 ∧
      ∀ n', 1 ≤ n' → n' < n →
        (citer (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) n').u ≠ 1) ∧
    (torsionOrder inp res maxN = some n → ∀ (R : HypRealization inp C L) (σ : QF res.d →+* C),
      ∃ w : L, HasDivG (checkCurve_of_checkRes hc) R w
        ((n : ℤ) • mpDiv σ (resDiv inp.P res))) := by
  have hres := hc
  simp only [checkRes, Bool.and_eq_true, decide_eq_true_eq] at hres
  have hodd : Odd (pdeg inp.P) := hres.1.1.1.1.1.2
  have hdv : checkDivisor inp res = true := hres.1.1.2
  have hspec : torsionOrder inp res maxN = some n ↔
      1 ≤ n ∧ n ≤ maxN ∧
      (citer (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) n).u = 1 ∧
      ∀ n', 1 ≤ n' → n' < n →
        (citer (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) n').u ≠ 1 := by
    rw [torsionOrder, show (MP.zero : MP (QF res.d)) =
      citer (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) 0 from rfl, firstZero_spec]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, by omega, h3, fun n' h h' => h4 n' (by omega) h'⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, by omega, h3, fun n' h h' => h4 n' (by omega) h'⟩
  refine ⟨hspec, fun ht R σ => ?_⟩
  obtain ⟨-, -, hu, -⟩ := hspec.1 ht
  set hcc := checkCurve_of_checkRes hc
  have hD := resDiv_valid (inp := inp) (res := res) hodd hdv
  have h1 : Rel hcc R σ (resDiv inp.P res) (resDiv inp.P res) 1 :=
    ⟨hD, prin_congr hcc R (by simp) (prin_zero hcc R)⟩
  have hrel : ∀ k : ℕ, Rel hcc R σ (resDiv inp.P res)
      (citer (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) k) k := by
    intro k
    induction k with
    | zero => exact_mod_cast rel_zero hcc R σ (resDiv inp.P res)
    | succ k ih =>
      have := rel_add hcc hodd R σ ih h1
      rw [show citer (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) (k + 1) =
        cadd (genus inp.P) (polyQF res.d inp.P)
          (citer (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) k) (resDiv inp.P res) by
        simp only [citer, Function.iterate_succ_apply']]
      push_cast; exact this
  have hz : mpDiv σ (citer (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) n) = 0 :=
    mpDiv_of_u_one σ (by rw [hu, CPolynomial.toPoly_one])
  obtain ⟨w, hw⟩ := (hrel n).2
  exact ⟨w, by rw [hz, sub_zero] at hw; exact hw⟩

end V18


section Run

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **V20 (where `torsion n` comes from; unconditional; v2, M-2).** Any `torsion n` answer comes
after `rischTor`'s refusal `r` and residue witnesses that **passed `checkRes`**, and `n` is the
torsion enumeration's value on the run's `D`. -/
theorem rischJac_torsion_src (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b : SearchBounds) (inp : HypInput) (r : TorResult K inp) (n : ℕ) :
    rischJac prodA prodL prodK prodT prodR b inp = .refused r (.torsion n) →
      rischTor prodA prodL prodK prodT inp = r ∧
      ∃ res, prodR inp = some res ∧ checkRes inp res = true ∧
        ∃ _ : Fact (¬ IsSquare res.d), torsionOrder inp res b.maxN = some n := by
  intro h
  unfold rischJac at h
  split at h
  · next r' hr' =>
    split at h
    · simp at h
    · next res hres =>
      split at h
      · next hc =>
        split at h
        · next hd =>
          split at h
          · next n' hn' =>
            simp only [JacResult.refused.injEq, JacRefuse.torsion.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨hr', res, hres, hc, QF.fact_not_isSquare hd, hn'⟩
          · split at h
            · simp at h
            · split at h <;> simp at h
        · simp at h
      · simp at h
  · simp at h

/-- **V19 (where `noCertificate` comes from; unconditional; v2, M-2).** Any `noCertificate b′`
answer cites the caller's bounds, comes after `rischTor`'s refusal `r`, and after residue witnesses
from `prodR` that **passed `checkRes`**, a torsion enumeration that found nothing, and a bounded
search that found nothing (rule 9c). v3 (M-1′): `checkRes` includes `canonRes`, so `D` is the
canonical residue divisor (unique up to sign, which no check sees), and `sqrtsFor` depends on `d` only
for irrational residue data, where `d` is the squarefree integer of the field: the cited `D` and
search space are then fixed by the input, not chosen by the producer. -/
theorem rischJac_noCertificate_src (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b b' : SearchBounds) (inp : HypInput) (r : TorResult K inp) :
    rischJac prodA prodL prodK prodT prodR b inp = .refused r (.noCertificate b') →
      b' = b ∧ rischTor prodA prodL prodK prodT inp = r ∧
      ∃ res, prodR inp = some res ∧ checkRes inp res = true ∧
        ∃ _ : Fact (¬ IsSquare res.d),
          torsionOrder inp res b.maxN = none ∧ searchJac b inp res = none := by
  intro h
  unfold rischJac at h
  split at h
  · next r' hr' =>
    split at h
    · simp at h
    · next res hres =>
      split at h
      · next hc =>
        split at h
        · next hd =>
          split at h
          · simp at h
          · next hn' =>
            split at h
            · next hs =>
              simp only [JacResult.refused.injEq, JacRefuse.noCertificate.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨rfl, hr', res, hres, hc, QF.fact_not_isSquare hd, hn', hs⟩
            · split at h <;> simp at h
        · simp at h
      · simp at h
  · simp at h

/-- **V17 (the torsion refusal).** With checked residue witnesses, the step refuses with
`torsion n` exactly when the enumeration returns `n`. -/
theorem rischJac_torsion_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b : SearchBounds) (inp : HypInput) {r : TorResult K inp}
    (hr : rischTor prodA prodL prodK prodT inp = r) (hrr : ∃ a b c t, r = .refused a b c t)
    {res : TorCert} (hres : prodR inp = some res) (hc : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] (n : ℕ) :
    rischJac prodA prodL prodK prodT prodR b inp = .refused r (.torsion n) ↔
      torsionOrder inp res b.maxN = some n := by
  have hd : ¬ (IsSquare res.d.num ∧ IsSquare (res.d.den : ℤ)) := by
    have := hc
    simp only [checkRes, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this.1.2
  constructor
  · intro h
    obtain ⟨-, res', hres', -, _, ht⟩ := rischJac_torsion_src prodA prodL prodK prodT prodR b inp r n h
    rw [hres] at hres'
    cases hres'
    exact ht
  · intro ht
    obtain ⟨a, b', c', t, rfl⟩ := hrr
    unfold rischJac
    rw [hr]
    simp only [hres, hc, ↓reduceIte, hd, not_false_eq_true, ↓reduceDIte, ht]

/-- **V13 (the characterized `unknown`).** On `rischTor`'s refusals, with checked residue witnesses
`res`, the genus-`g` step answers `noCertificate b` exactly when the torsion enumeration finds no
`n ≤ b.maxN` with `n·D = 0` and the bounded search found no passing certificate (V14 spells the
search out). No totality claim. -/
theorem rischJac_noCertificate_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b : SearchBounds) (inp : HypInput) {r : TorResult K inp}
    (hr : rischTor prodA prodL prodK prodT inp = r) (hrr : ∃ a b c t, r = .refused a b c t)
    {res : TorCert} (hres : prodR inp = some res) (hc : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] :
    rischJac prodA prodL prodK prodT prodR b inp = .refused r (.noCertificate b) ↔
      torsionOrder inp res b.maxN = none ∧ searchJac b inp res = none := by
  have hd : ¬ (IsSquare res.d.num ∧ IsSquare (res.d.den : ℤ)) := by
    have := hc
    simp only [checkRes, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this.1.2
  constructor
  · intro h
    obtain ⟨-, -, res', hres', -, _, ht, hs⟩ :=
      rischJac_noCertificate_src prodA prodL prodK prodT prodR b b inp r h
    rw [hres] at hres'
    cases hres'
    exact ⟨ht, hs⟩
  · rintro ⟨ht, hs⟩
    obtain ⟨a, b', c', t, rfl⟩ := hrr
    unfold rischJac
    rw [hr]
    simp only [hres, hc, ↓reduceIte, hd, not_false_eq_true, ↓reduceDIte, ht, hs]

end Run


section V14

/-- **V14 (the search is exhaustive within its bounds; v2, M-1).** `searchJac` returns `none` iff
for every prime `p ≤ maxP`, **every** `s ∈ sqrtsFor p inp res` (computed by the run; v3: `[0]` at every odd
`p` for rational residue data), the reduction `D̄`
and its computed `m`, no shift and no `k ≤ maxK` passes `checkJac`. -/
theorem searchJac_none_iff (b : SearchBounds) (inp : HypInput) (res : TorCert)
    [Fact (¬ IsSquare res.d)] (hd : ¬ (IsSquare res.d.num ∧ IsSquare (res.d.den : ℤ))) :
    searchJac b inp res = none ↔
      ∀ p ≤ b.maxP, ∀ (hp : Nat.Prime p), ∀ s ∈ sqrtsFor p inp res,
        haveI : Fact (Nat.Prime p) := ⟨hp⟩
        ∀ Dbar, redMP p s (resDiv inp.P res) = some Dbar →
        ∀ m, ordMod p (genus inp.P) (pbarPoly p inp.P) Dbar (ordFuel p (genus inp.P)) = some m →
          ∀ t < (shiftMenu res.d inp.P).length, ∀ k ≤ b.maxK,
            checkJac inp ⟨res, ⟨p, s, k, m, t⟩⟩ = false := by
  unfold searchJac
  simp only [hd, not_false_eq_true, ↓reduceDIte]
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro H p hp hpr s hs Dbar hD m hm t ht k hk
    have h1 := H p (List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simpa using hpr⟩)
    simp only [hpr, ↓reduceDIte] at h1
    rw [List.findSome?_eq_none_iff] at h1
    have h2 := h1 s hs
    simp only [hD, hm] at h2
    rw [List.find?_eq_none] at h2
    have h3 := h2 ⟨res, ⟨p, s, k, m, t⟩⟩ (by
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨t, ht, k, by omega, rfl⟩)
    simpa using h3
  · intro H p hp
    obtain ⟨hpr', hpp⟩ := List.mem_filter.1 hp
    have hpr : Nat.Prime p := by simpa using hpp
    simp only [hpr, ↓reduceDIte]
    rw [List.findSome?_eq_none_iff]
    intro s hs
    split
    · rfl
    · next Dbar hD =>
      split
      · rfl
      · next m hm =>
        rw [List.find?_eq_none]
        intro x hx
        simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hx
        obtain ⟨t, ht, k, hk, rfl⟩ := hx
        simpa using H p (by simpa using List.mem_range.1 hpr' |> Nat.lt_succ_iff.1) hpr s hs Dbar
          hD m hm t ht k (by omega)

end V14

end Risch.Jac
