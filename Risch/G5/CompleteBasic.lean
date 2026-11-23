import Risch.G5.CompleteDefs
import Risch.G5.Rep
import Risch.G5.Pad
import Risch.G5.PrinComplete
import Risch.G5.RedGood
import Risch.G5.PsiReg

/-!
# G5c milestone 4: amendment F's basic lemmas

* `redPt_ptBar`: `Ā` is `A`'s reduction.
* `oldDiv_of_checkSupp` (C5a-3; review L-1's `rev_oldDiv_of_checkSupp`): old divisors keep their
  meaning on an extended support passing `checkSupp`.
* F-D1's sanity lemmas: `enumProd_inl`, `enumProd_inr`, `enumProd_isSome_of_tor`; F-D3's
  `witnessExt_empty`.
* The Bézout control: `checkK5_false_of_double_root`, `checkK5_false_of_common_factor`.
* **F-S3** `exists_surj_dec` (C5b): a surjective decoder exists (the review's `a/RevF3.lean`).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

section W

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- `Ā` is the reduction of `A` (`x_A` integral). -/
lemma redPt_ptBar (xA yA : ℚ) (hx : ‖algebraMap ℚ 𝕂 xA‖ ≤ 1) :
    redPt (some (algebraMap ℚ 𝕂 xA, algebraMap ℚ 𝕂 yA)) = ptBar (p := p) xA yA :=
  redPt_int _ _ hx

/-- **Old divisors keep their meaning** on `s′ = extS (repS s r) ext` whenever `s` and `s′` pass
`checkSupp` (review L-1's `rev_oldDiv_of_checkSupp`, up to the name; its `rev_checkSupp_of_extS` is milestone 1's
`checkSupp_of_extS` (`Risch/G5/Rep.lean`); C0-S2 `wdivFun_repS` and `wdivFun_extD`; a C5a-3
lemma). -/
lemma oldDiv_of_checkSupp_of {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {s : WSupp} (hs : SuppFacts C B mc Bi mci s)
    (r : SRep) (ext : List FibreW) (h : SuppFacts C B mc Bi mci (extS (repS s r) ext))
    (m : Mults) (hm : checkMults s m = true) :
    wdivFun C (extS (repS s r) ext) (extD m ext) = wdivFun C s m := by
  have hlen : m.fin.length = (repS s r).fins.length := by
    have := (checkMults_spec hm).1
    simp [repS, this]
  funext P
  rw [wdivFun_extD C (repS s r) ext m hlen P,
    wdivFun_repS_of B mc Bi mci s r m hs (checkSupp_of_extS_of C B mc Bi mci _ ext h)]

lemma oldDiv_of_checkSupp {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {s : WSupp} (hs : checkSupp C B mc Bi mci s = true)
    (r : SRep) (ext : List FibreW) (h : checkSupp C B mc Bi mci (extS (repS s r) ext) = true)
    (m : Mults) (hm : checkMults s m = true) :
    wdivFun C (extS (repS s r) ext) (extD m ext) = wdivFun C s m := by
  classical
  exact oldDiv_of_checkSupp_of (hs := checkSupp_facts _ hs) (h := checkSupp_facts _ h) (C := C) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (r := r) (ext := ext) (m := m) (hm := hm)

end W

/-! ## Sanity lemmas -/

section Sanity

/-- The producer returns only passing certificates, a non-torsion one only at its prime. -/
lemma enumProd_inl (dec : ℕ → Option (KCert5 ⊕ TCert5)) (K : ℕ) (inp : TorInput5) (p : ℕ)
    (c : KCert5) (h : enumProd dec K inp p = some (.inl c)) : c.p = p ∧ checkK5 inp c = true := by
  simp only [enumProd] at h
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
  split at hk
  · split_ifs at hk with hc
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [Option.some.injEq, Sum.inl.injEq] at hk
      subst hk; exact hc
  · split_ifs at hk; simp at hk
  · simp at hk

lemma enumProd_inr (dec : ℕ → Option (KCert5 ⊕ TCert5)) (K : ℕ) (inp : TorInput5) (p : ℕ)
    (t : TCert5) (h : enumProd dec K inp p = some (.inr t)) : checkTor5 inp t = true := by
  simp only [enumProd] at h
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
  split at hk
  · split_ifs at hk; simp at hk
  · split_ifs at hk with hc
    · simp only [Option.some.injEq, Sum.inr.injEq] at hk
      subst hk; exact hc
  · simp at hk

/-- A passing torsion certificate below `K` makes the producer answer at every prime. -/
lemma enumProd_isSome_of_tor (dec : ℕ → Option (KCert5 ⊕ TCert5)) (K : ℕ) (inp : TorInput5) (p : ℕ)
    (k : ℕ) (hk : k < K) (t : TCert5) (hdec : dec k = some (.inr t)) (ht : checkTor5 inp t = true) :
    (enumProd dec K inp p).isSome := by
  rcases hfs : enumProd dec K inp p with _ | x
  · simp only [enumProd, List.findSome?_eq_none_iff] at hfs
    have := hfs k (List.mem_range.2 hk)
    simp [hdec, ht] at this
  · rfl

/-- `WitnessExt`'s conclusion is satisfiable: for `V = ∅` the identity replacement works. -/
lemma witnessExt_empty (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (hs : checkSupp C B mc Bi mci s = true) :
    checkSupp C B mc Bi mci (extS (repS s default) []) = true := by
  have hd : (default : SRep) = ⟨[], none⟩ := rfl
  have hr : extS (repS s default) [] = s := by
    rw [hd]
    cases s with
    | mk fins inf =>
      simp only [extS, repS, repFibre, List.append_nil, List.getD_eq_getElem?_getD,
        List.getElem?_nil, Option.getD_none]
      congr 1
      exact List.ext_getElem (by simp) fun i _ _ => by simp
  rw [hr]; exact hs

/-- **The control for the Bézout pair (open question 1, the lead).** If `f` has a double root at
`0` (`f(0) = f′(0) = 0`), no Bézout pair exists, so no prime is good and **every** non-torsion
certificate fails `checkK5`. -/
lemma checkK5_false_of_double_root (inp : TorInput5) (f : PQ) (hf : superF inp.C = some f)
    (h0 : f.coeff 0 = 0) (h1 : f.coeff 1 = 0) (c : KCert5) : checkK5 inp c = false := by
  have hg : goodRed5 c.p inp.C.n f c.gw = false := by
    by_contra h
    rw [Bool.not_eq_false] at h
    have hb := congrArg (fun P => P.coeff 0) (bezout_toPoly (bezout_of_goodRed5 h))
    simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_add, Polynomial.coeff_derivative,
      Polynomial.coeff_one_zero] at hb
    rw [CPolynomial.coeff_toPoly] at h0 h1
    simp [h0, h1] at hb
  simp only [checkK5, hf, hg, Bool.and_false, Bool.false_and]

/-- **The Bézout control, general form (v2, review nit).** If `f` and `f′` have a common non-unit
factor over `ℚ` (i.e. `f` is not squarefree), every non-torsion certificate fails `checkK5`. -/
lemma checkK5_false_of_common_factor (inp : TorInput5) (f : PQ) (hf : superF inp.C = some f)
    (g : ℚ[X]) (hg : ¬ IsUnit g) (hgf : g ∣ CompPoly.CPolynomial.toPoly f)
    (hgf' : g ∣ derivative (CompPoly.CPolynomial.toPoly f)) (c : KCert5) : checkK5 inp c = false := by
  have hgood : goodRed5 c.p inp.C.n f c.gw = false := by
    by_contra h
    rw [Bool.not_eq_false] at h
    have hb := bezout_toPoly (bezout_of_goodRed5 h)
    exact hg (isUnit_of_dvd_one (hb ▸ dvd_add (dvd_mul_of_dvd_right hgf _) (dvd_mul_of_dvd_right hgf' _)))
  simp only [checkK5, hf, hgood, Bool.and_false, Bool.false_and]

end Sanity

/-! ### F-S3's proof (v2: the review's `a/RevF3.lean`, the instances verbatim) -/

/-- `CPolynomial ℚ` injects into `List ℚ` (its coefficient array). -/
instance countablePQ : Countable PQ :=
  Function.Injective.countable (f := fun (q : PQ) => q.1.toList) (by
    intro a b h
    exact Subtype.ext (Array.ext' h))

instance : Countable IrrCert :=
  Function.Injective.countable (f := fun (c : IrrCert) => (c.q, c.rabin))
    (by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl)
instance : Countable Risch.NumField.ModFac :=
  Function.Injective.countable (f := fun (c : Risch.NumField.ModFac) => (c.p, c.facs, c.rabin))
    (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl)
instance : Countable Risch.NumField.ZCert :=
  Function.Injective.countable (f := fun (c : Risch.NumField.ZCert) => (c.D, c.pats, c.k, c.lifts))
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl)
instance : Countable PlaceW :=
  Function.Injective.countable (f := fun (w : PlaceW) =>
      (w.πIrr, w.μ, w.μIrr, w.α, w.e, w.c, w.cinv, w.ys, w.M, w.z0, w.dinv, w.unif, w.resgen, w.πZ, w.μZ))
    (by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ h
        cases h; rfl)
instance : Countable FibreW :=
  Function.Injective.countable (f := fun (w : FibreW) => (w.π, w.places, w.sep))
    (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl)
instance : Countable Mults :=
  Function.Injective.countable (f := fun (m : Mults) => (m.fin, m.inf))
    (by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl)
instance : Countable PCert :=
  Function.Injective.countable (f := fun (c : PCert) => (c.u, c.aexp, c.u', c.aexp'))
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl)
instance : Countable GoodW :=
  Function.Injective.countable (f := fun (c : GoodW) => (c.s, c.t))
    (by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl)
instance : Countable SRep :=
  Function.Injective.countable (f := fun (c : SRep) => (c.fin, c.inf))
    (by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl)
instance : Countable KCert5 :=
  Function.Injective.countable (f := fun (c : KCert5) => (c.p, c.m, c.ext, c.A, c.E, c.pc, c.gw, c.L, c.rep))
    (by rintro ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ h; cases h; rfl)
instance : Countable TCert5 :=
  Function.Injective.countable (f := fun (c : TCert5) => (c.m, c.ext, c.pc, c.rep))
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl)

/-- **F-S3 (C5b), C5-S1's non-vacuity debt.** A surjective decoder exists (v2: proved). -/
theorem exists_surj_dec : ∃ dec : ℕ → Option (KCert5 ⊕ TCert5), ∀ c, ∃ k, dec k = some c := by
  obtain ⟨g, hg⟩ := exists_surjective_nat (KCert5 ⊕ TCert5)
  exact ⟨fun k => some (g k), fun c => (hg c).imp fun k hk => by simp only [hk]⟩

end Risch.G5
