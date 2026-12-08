import Risch.FF.CanonCheck

/-!
# ADR 0051 route A (A2): a computable lawful representative of `FQ k`

**DRAFT for sign-off of the text (A2-D1–D8, A2-S1–S7); statements marked `sorry` are unproved.**

`canon x` is the reduced pair of `x`'s class: numerator and denominator coprime (certified), the
denominator's leading integer coefficient positive. It is the same for every pair of the class
(A2-S4–S6), so `repCanon := Quotient.lift canon canon_respects` is a computable representative
with `FQ.mk (repCanon x) = x` (A2-S7), without `implemented_by`.

* A2-D1–D2: the coprimality certificate `CopCert` and its checker `CopCert.check` (trusted).
* A2-D3: the sign normalization is `SP.lint` (P-D, `Risch/FF/Poly.lean`), reused.
* A2-D4: `okCanon`, the decidable acceptance (trusted).
* A2-D5: `canonFast`, the fast path (untrusted: gcd, exact division, sign, an extended
  pseudo-remainder sequence for the certificate). Nothing about it is proved or needed.
* A2-D6: the enumerations `decSP`, `decCert`, `cand` (the fallback's candidates).
* A2-D7: `canonWith fast`: `fast`'s answer if `okCanon` accepts it, else the first accepted
  candidate (`Nat.find`, compiled as a
  tail-recursive loop: `findFirst`). By A2-S6 the result does not depend on `fast`.
* A2-D8: `canon := canonWith canonFast`, `repCanon`.
-/

set_option autoImplicit false

namespace Risch.FF

open SP MvPolynomial

open Enum

/-! ## Statements A2-S1–S4 -/

/-- **A2-S1 (unproved). Canonicity of `SP`:** well-formed bounded polynomials with the same meaning
are equal. -/
theorem SP.eq_of_denK_eq {k : ℕ} {x y : SP} (hx : WF x) (hy : WF y) (bx : varsBelow (k + 1) x)
    (by' : varsBelow (k + 1) y) (h : denK k x = denK k y) : x = y := by
  sorry

/-- **A2-S2. The checker is sound:** a certified list of well-formed bounded
polynomials has only units as common divisors. -/
theorem CopCert.check_sound {k : ℕ} (cert : CopCert) (L : List SP)
    (hc : CopCert.check (k + 1) cert L = true) (hL : ∀ l ∈ L, WF l ∧ varsBelow (k + 1) l)
    (g : MvPolynomial (Fin (k + 1)) ℤ) (hg : ∀ l ∈ L, g ∣ denK k l) : IsUnit g :=
  CanonProof.check_sound' cert L hc hL g hg

/-- **A2-S3 (unproved). Existence:** every pair has an accepted candidate. -/
theorem exists_okCanon {k : ℕ} (x : FQpair k) :
    ∃ i, okCanon x (cand i).1 (cand i).2.1 (cand i).2.2 = true := by
  sorry

/-- **A2-S4 (unproved). Uniqueness:** two accepted pairs for the same `x` are equal. -/
theorem okCanon_unique {k : ℕ} {x : FQpair k} {n d n' d' : SP} {cert cert' : CopCert}
    (h : okCanon x n d cert = true) (h' : okCanon x n' d' cert' = true) : n = n' ∧ d = d' := by
  sorry

/-! ## A2-D7–D8: `canonWith`, `canon`, `repCanon` -/

/-- The fallback search: the first accepted candidate (`Nat.find`, through `findFirst`). -/
def fallback {k : ℕ} (x : FQpair k) : FQpair k :=
  have h : okCanon x (cand (findFirst (exists_okCanon x))).1
      (cand (findFirst (exists_okCanon x))).2.1 (cand (findFirst (exists_okCanon x))).2.2 = true :=
    Nat.find_spec (exists_okCanon x)
  ofOk x _ _ _ h

/-- **A2-D7.** `fast`'s answer if `okCanon` accepts it, else the fallback search. -/
def canonWith {k : ℕ} (fast : FQpair k → Option (SP × SP × CopCert)) (x : FQpair k) : FQpair k :=
  match fast x with
  | some t => if h : okCanon x t.1 t.2.1 t.2.2 = true then ofOk x _ _ _ h else fallback x
  | none => fallback x

/-- **A2-D8.** -/
def canon {k : ℕ} (x : FQpair k) : FQpair k := canonWith canonFast x

/-! ## Statements A2-S5–S7 -/

/-- The class check, in meaning (P-S5, P-S6). -/
theorem cls_iff {k : ℕ} (x : FQpair k) {n d : SP} (hn : WF n) (bn : varsBelow (k + 1) n)
    (hd : WF d) (bd : varsBelow (k + 1) d) :
    (sub (mul n x.d.val) (mul x.n.val d)).isZero = true ↔
      denK k n * denK k x.d.val = denK k x.n.val * denK k d := by
  have h1 := wf_mul hn x.d.wf bn x.d.bd
  have h2 := wf_mul x.n.wf hd x.n.bd bd
  have h3 := wf_neg h2.1 h2.2
  have h4 := wf_add h1.1 h3.1 h1.2 h3.2
  rw [show sub (mul n x.d.val) (mul x.n.val d) = add (mul n x.d.val) (neg (mul x.n.val d)) from rfl,
    ← denK_eq_zero_iff h4.1 h4.2, denK_add, denK_neg, denK_mul, denK_mul, ← sub_eq_add_neg,
    sub_eq_zero]

theorem okCanon_congr_imp {k : ℕ} {x y : FQpair k} (h : (FQpair.setoid k).r x y) {n d : SP}
    {cert : CopCert} (hx : okCanon x n d cert = true) : okCanon y n d cert = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := okCanon_parts hx
  have hc : (sub (mul n y.d.val) (mul y.n.val d)).isZero = true := by
    rw [cls_iff y (wfB_sound h1) (bdB_sound h2) (wfB_sound h3) (bdB_sound h4)]
    rw [cls_iff x (wfB_sound h1) (bdB_sound h2) (wfB_sound h3) (bdB_sound h4)] at h7
    have hxd := x.d.denK_ne_zero x.hd
    change denK k x.n.val * denK k y.d.val = denK k y.n.val * denK k x.d.val at h
    apply mul_right_cancel₀ hxd
    calc denK k n * denK k y.d.val * denK k x.d.val
        = (denK k n * denK k x.d.val) * denK k y.d.val := by ring
      _ = (denK k x.n.val * denK k d) * denK k y.d.val := by rw [h7]
      _ = (denK k x.n.val * denK k y.d.val) * denK k d := by ring
      _ = (denK k y.n.val * denK k x.d.val) * denK k d := by rw [h]
      _ = denK k y.n.val * denK k d * denK k x.d.val := by ring
  simp only [okCanon, h1, h2, h3, h4, h5, h6, hc, h8, decide_true, Bool.not_false, Bool.and_self]

/-- **A2-S5. Class invariance** of the acceptance. -/
theorem okCanon_congr {k : ℕ} {x y : FQpair k} (h : (FQpair.setoid k).r x y) (n d : SP)
    (cert : CopCert) : okCanon x n d cert = okCanon y n d cert := by
  rw [Bool.eq_iff_iff]
  exact ⟨okCanon_congr_imp h, okCanon_congr_imp ((FQpair.setoid k).symm h)⟩

/-- `ofOk`'s pair depends only on `n` and `d`. -/
theorem ofOk_eq {k : ℕ} {x y : FQpair k} {n d n' d' : SP} {c c' : CopCert}
    {h : okCanon x n d c = true} {h' : okCanon y n' d' c' = true} (hn : n = n') (hd : d = d') :
    ofOk x n d c h = ofOk y n' d' c' h' := by
  subst hn hd; rfl

theorem fallback_spec {k : ℕ} (x : FQpair k) :
    ∃ n d c, ∃ h : okCanon x n d c = true, fallback x = ofOk x n d c h :=
  ⟨_, _, _, (Nat.find_spec (exists_okCanon x) : okCanon x (cand (findFirst (exists_okCanon x))).1
      (cand (findFirst (exists_okCanon x))).2.1 (cand (findFirst (exists_okCanon x))).2.2 = true),
    rfl⟩

/-- `canonWith`'s answer is an accepted pair. -/
theorem canonWith_spec {k : ℕ} (f : FQpair k → Option (SP × SP × CopCert)) (x : FQpair k) :
    ∃ n d c, ∃ h : okCanon x n d c = true, canonWith f x = ofOk x n d c h := by
  unfold canonWith
  split
  · split
    · exact ⟨_, _, _, ‹_›, rfl⟩
    · exact fallback_spec x
  · exact fallback_spec x

/-- **A2-S6.** The result does not depend on the fast producer. -/
theorem canonWith_eq {k : ℕ} (f g : FQpair k → Option (SP × SP × CopCert)) (x : FQpair k) :
    canonWith f x = canonWith g x := by
  obtain ⟨n, d, c, h, hf⟩ := canonWith_spec f x
  obtain ⟨n', d', c', h', hg⟩ := canonWith_spec g x
  obtain ⟨hn, hd⟩ := okCanon_unique h h'
  rw [hf, hg]; exact ofOk_eq hn hd

/-- **A2-S6.** `canon` is constant on classes. -/
theorem canon_respects {k : ℕ} {x y : FQpair k} (h : (FQpair.setoid k).r x y) :
    canon x = canon y := by
  obtain ⟨n, d, c, hx, ex⟩ := canonWith_spec canonFast x
  obtain ⟨n', d', c', hy, ey⟩ := canonWith_spec canonFast y
  obtain ⟨hn, hd⟩ := okCanon_unique (okCanon_congr_imp h hx) hy
  unfold canon; rw [ex, ey]; exact ofOk_eq hn hd

/-- An accepted pair is in `x`'s class. -/
theorem ofOk_equiv {k : ℕ} (x : FQpair k) {n d : SP} {c : CopCert} (h : okCanon x n d c = true) :
    (FQpair.setoid k).r (ofOk x n d c h) x := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, -⟩ := okCanon_parts h
  exact (cls_iff x (wfB_sound h1) (bdB_sound h2) (wfB_sound h3) (bdB_sound h4)).1 h7

/-- **A2-S6.** `canon x` is in `x`'s class. -/
theorem canon_equiv {k : ℕ} (x : FQpair k) : (FQpair.setoid k).r (canon x) x := by
  obtain ⟨n, d, c, h, e⟩ := canonWith_spec canonFast x
  unfold canon; rw [e]; exact ofOk_equiv x h

/-- **A2-D8. The representative** (the type is `Risch.TB.FQRep`'s). -/
def repCanon : ∀ {k : ℕ}, FQ k → FQpair k :=
  fun {k} => Quotient.lift (canon (k := k)) (fun _ _ h => canon_respects h)

/-- **A2-S7.** `repCanon` is lawful. -/
theorem repCanon_lawful {k : ℕ} (x : FQ k) : FQ.mk (repCanon x) = x := by
  induction x using Quotient.ind with
  | _ a => exact Quotient.sound (canon_equiv a)

end Risch.FF
