import Risch.Rational.Squarefree

/-!
# Henrici's product and sum of reduced fractions (ADR 0051, FQ fix (B))

For reduced `a/b` and `c/d` (monic denominators, coprime to their numerators):

* `RatFn.mulH`: with `g₁ = gcd(a, d)` and `g₂ = gcd(c, b)`, the product is
  `((a/g₁)·(c/g₂)) / ((b/g₂)·(d/g₁))`, already reduced.
* `RatFn.addH`: with `g = gcd(b, d)`, `t = a·(d/g) + c·(b/g)` and `h = gcd(t, g)`, the sum is
  `(t/h) / ((b/g)·(d/h))`, already reduced (`0` when `t = 0`).

These compute gcds of the factors instead of the gcd of the full product, which is what
`RatFn.normalizeR (f * g)` and `RatFn.normalizeR (f + g)` do. `isReduced_mulH`/`isReduced_addH`
and `equiv_mulH`/`equiv_addH` prove that the results are reduced and denote `f * g` and `f + g`;
`Risch/Tower/Frac.lean` uses them for `@[csimp]` lemmas on `Frac`'s `Mul` and `Add` instances.
Compiled code only: no definition changes (the lead, 2026-12-10).

Reference: P. Henrici, "A subroutine for computations with rational numbers", J. ACM 3 (1956);
the same scheme as `FQpair.mul`/`add` (ADR 0047). Unverified citation (not checked against the
paper); the algebra is proved here.
-/

open CompPoly CPolynomial

namespace Risch.Henrici

open Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

/-- Dividing by the normalized gcd leaves coprime cofactors. -/
theorem isCoprime_div_ngcd (p q : F[X]) (hq : q ≠ 0) :
    IsCoprime (p / normalize (EuclideanDomain.gcd p q)) (q / normalize (EuclideanDomain.gcd p q)) := by
  set g := normalize (EuclideanDomain.gcd p q) with hg
  have hg0 : g ≠ 0 := by
    rw [hg, Ne, normalize_eq_zero, EuclideanDomain.gcd_eq_zero_iff]; exact fun h => hq h.2
  have hgp : g ∣ p := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hgq : g ∣ q := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
  apply IsRelPrime.isCoprime
  intro r h1 h2
  have hp' : g * r ∣ p := by
    rw [← EuclideanDomain.mul_div_cancel' hg0 hgp]; exact mul_dvd_mul_left g h1
  have hq' : g * r ∣ q := by
    rw [← EuclideanDomain.mul_div_cancel' hg0 hgq]; exact mul_dvd_mul_left g h2
  have : g * r ∣ g * 1 := by
    rw [mul_one, hg]; exact dvd_normalize_iff.mpr (EuclideanDomain.dvd_gcd hp' hq')
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg0).mp this)

theorem ngcd_ne_zero_right (p q : F[X]) (hq : q ≠ 0) : normalize (EuclideanDomain.gcd p q) ≠ 0 := by
  rw [Ne, normalize_eq_zero, EuclideanDomain.gcd_eq_zero_iff]; exact fun h => hq h.2

theorem ngcd_ne_zero_left (p q : F[X]) (hp : p ≠ 0) : normalize (EuclideanDomain.gcd p q) ≠ 0 := by
  rw [Ne, normalize_eq_zero, EuclideanDomain.gcd_eq_zero_iff]; exact fun h => hp h.1

/-- `g · (p / g) = p` for the normalized gcd `g` of `p` and `q` (left factor). -/
theorem ngcd_mul_div_left (p q : F[X]) (h : normalize (EuclideanDomain.gcd p q) ≠ 0) :
    normalize (EuclideanDomain.gcd p q) * (p / normalize (EuclideanDomain.gcd p q)) = p :=
  EuclideanDomain.mul_div_cancel' h (normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _))

theorem ngcd_mul_div_right (p q : F[X]) (h : normalize (EuclideanDomain.gcd p q) ≠ 0) :
    normalize (EuclideanDomain.gcd p q) * (q / normalize (EuclideanDomain.gcd p q)) = q :=
  EuclideanDomain.mul_div_cancel' h (normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _))

/-- **The product.** For `a/b`, `c/d` with coprime numerators and denominators, monic `b`, `d`,
and `a, c ≠ 0`. -/
theorem mul_facts (a b c d : F[X]) (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hb : b.Monic) (hd : d.Monic) (ha0 : a ≠ 0) (hc0 : c ≠ 0) :
    let g₁ := normalize (EuclideanDomain.gcd a d)
    let g₂ := normalize (EuclideanDomain.gcd c b)
    IsCoprime (a / g₁ * (c / g₂)) (b / g₂ * (d / g₁)) ∧ (b / g₂ * (d / g₁)).Monic ∧
      a / g₁ * (c / g₂) * (b * d) = a * c * (b / g₂ * (d / g₁)) := by
  intro g₁ g₂
  have h1 : g₁ ≠ 0 := ngcd_ne_zero_left a d ha0
  have h2 : g₂ ≠ 0 := ngcd_ne_zero_left c b hc0
  have ea := ngcd_mul_div_left a d h1
  have ed := ngcd_mul_div_right a d h1
  have ec := ngcd_mul_div_left c b h2
  have eb := ngcd_mul_div_right c b h2
  have cad := isCoprime_div_ngcd a d hd.ne_zero
  have ccb := isCoprime_div_ngcd c b hb.ne_zero
  have dvd_of {x y g : F[X]} (e : g * y = x) : y ∣ x := Dvd.intro_left g e
  have hab' : IsCoprime (a / g₁) (b / g₂) :=
    (hab.of_isCoprime_of_dvd_left (dvd_of ea)).of_isCoprime_of_dvd_right (dvd_of eb)
  have hcd' : IsCoprime (c / g₂) (d / g₁) :=
    (hcd.of_isCoprime_of_dvd_left (dvd_of ec)).of_isCoprime_of_dvd_right (dvd_of ed)
  refine ⟨?_, ?_, ?_⟩
  · exact IsCoprime.mul_left (hab'.mul_right cad) (ccb.symm.symm.mul_right hcd')
  · have mg₁ : g₁.Monic := monic_normalize fun h0 => h1 (by simp [g₁, h0])
    have mg₂ : g₂.Monic := monic_normalize fun h0 => h2 (by simp [g₂, h0])
    exact (Monic.of_mul_monic_left mg₂ (by rw [eb]; exact hb)).mul
      (Monic.of_mul_monic_left mg₁ (by rw [ed]; exact hd))
  · conv_rhs => rw [← ea, ← ec]
    conv_lhs => rw [← eb, ← ed]
    ring

/-- **The sum.** For `a/b`, `c/d` with coprime numerators and denominators and monic `b`, `d`.
With `g = gcd(b, d)`, `t = a·(d/g) + c·(b/g)`: if `t = 0` the sum is `0`; otherwise, with
`h = gcd(t, g)`, it is `(t/h) / ((b/g)·(d/h))`, reduced. -/
theorem add_facts (a b c d : F[X]) (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hb : b.Monic) (hd : d.Monic) :
    let g := normalize (EuclideanDomain.gcd b d)
    let t := a * (d / g) + c * (b / g)
    (t = 0 → a * d + c * b = 0) ∧
    (t ≠ 0 →
      let h := normalize (EuclideanDomain.gcd t g)
      IsCoprime (t / h) (b / g * (d / h)) ∧ (b / g * (d / h)).Monic ∧
        t / h * (b * d) = (a * d + c * b) * (b / g * (d / h))) := by
  intro g t
  have hg0 : g ≠ 0 := ngcd_ne_zero_right b d hd.ne_zero
  have eb : g * (b / g) = b := ngcd_mul_div_left b d hg0
  have ed : g * (d / g) = d := ngcd_mul_div_right b d hg0
  have mg : g.Monic := monic_normalize fun h0 => hg0 (by simp [g, h0])
  have cbd : IsCoprime (b / g) (d / g) := isCoprime_div_ngcd b d hd.ne_zero
  have ht : t = a * (d / g) + c * (b / g) := rfl
  have dvd_of {x y k : F[X]} (e : k * y = x) : y ∣ x := Dvd.intro_left k e
  have ha_b' : IsCoprime a (b / g) := hab.of_isCoprime_of_dvd_right (dvd_of eb)
  have hc_d' : IsCoprime c (d / g) := hcd.of_isCoprime_of_dvd_right (dvd_of ed)
  have mb' : (b / g).Monic := Monic.of_mul_monic_left mg (by rw [eb]; exact hb)
  set b' := b / g
  set d' := d / g
  clear_value t b' d'
  have hsum : a * d + c * b = g * t := by rw [ht, ← eb, ← ed]; ring
  refine ⟨fun h0 => by rw [hsum, h0, MulZeroClass.mul_zero], fun ht0 => ?_⟩
  intro h
  have hh0 : h ≠ 0 := ngcd_ne_zero_left t g ht0
  have et : h * (t / h) = t := ngcd_mul_div_left t g hh0
  have eg : h * (g / h) = g := ngcd_mul_div_right t g hh0
  have mh : h.Monic := monic_normalize fun h0 => hh0 (by simp [h, h0])
  have ctg : IsCoprime (t / h) (g / h) := isCoprime_div_ngcd t g hg0
  have ht_b' : IsCoprime t b' := by
    rw [ht]; exact IsCoprime.add_mul_right_left (ha_b'.mul_left cbd.symm) c
  have ht_d' : IsCoprime t d' := by
    have := IsCoprime.add_mul_right_left (hc_d'.mul_left cbd) a
    rwa [add_comm, ← ht] at this
  set t' := t / h
  set g' := g / h
  clear_value h t' g'
  -- `d = h · (g' · d')`, so `d / h = g' · d'`.
  have edh : d / h = g' * d' := by
    have : d = h * (g' * d') := by rw [← ed, ← eg]; ring
    rw [this]; exact mul_div_cancel_left₀ _ hh0
  have hth : t' ∣ t := dvd_of et
  rw [edh]
  refine ⟨?_, ?_, ?_⟩
  · exact (ht_b'.of_isCoprime_of_dvd_left hth).mul_right
      (ctg.mul_right (ht_d'.of_isCoprime_of_dvd_left hth))
  · refine mb'.mul (Monic.of_mul_monic_left mh ?_)
    have : h * (g' * d') = d := by rw [← ed, ← eg]; ring
    rw [this]; exact hd
  · rw [hsum, ← et, ← eb, ← ed, ← eg]
    ring

end Risch.Henrici
namespace Risch.RatFn

variable {K : Type*} [Field K] [DecidableEq K]

/-- `gcdU`, answering `1` at once when either argument is `1` (equal to `gcdMonic`: `gcdT_eq`). -/
def gcdT (p q : Poly K) : Poly K := if p == 1 || q == 1 then 1 else gcdU p q

/-- `p * q`, skipping the multiplication when either factor is `1` (`mulT_eq`). -/
def mulT (p q : Poly K) : Poly K := if p == 1 then q else if q == 1 then p else p * q

theorem gcdT_eq (p q : Poly K) : gcdT p q = gcdMonic p q := by
  unfold gcdT
  split_ifs with h
  · rcases Bool.or_eq_true _ _ ▸ h with h | h <;> rw [beq_iff_eq] at h <;> subst h
    · exact (Poly.gcdMonic_eq_one_of_bezout (u := 1) (v := 0) (by simp)).symm
    · exact (Poly.gcdMonic_eq_one_of_bezout (u := 0) (v := 1) (by simp)).symm
  · exact gcdU_eq p q

theorem mulT_eq (p q : Poly K) : mulT p q = p * q := by
  unfold mulT
  split_ifs with h1 h2
  · rw [beq_iff_eq] at h1; subst h1; exact (one_mul q).symm
  · rw [beq_iff_eq] at h2; subst h2; exact (mul_one p).symm
  · rfl

/-- Henrici's product (see the module docstring). Meant for reduced `f`, `g`; the fallback
`f * g` is unreachable for them (`mulH_spec`). -/
def mulH (f g : RatFn K) : RatFn K :=
  if f.num = 0 ∨ g.num = 0 then 0 else
  let g₁ := gcdT f.num g.den
  let g₂ := gcdT g.num f.den
  let d := mulT (divR f.den g₂) (divR g.den g₁)
  if h : d = 0 then f * g else ⟨mulT (divR f.num g₁) (divR g.num g₂), d, h⟩

/-- Henrici's sum (see the module docstring). Meant for reduced `f`, `g`; the fallback
`f + g` is unreachable for them (`addH_spec`). -/
def addH (f g : RatFn K) : RatFn K :=
  let g₀ := gcdT f.den g.den
  let b' := divR f.den g₀
  let d' := divR g.den g₀
  let t := mulT f.num d' + mulT g.num b'
  if t = 0 then 0 else
  let h := gcdT t g₀
  let d := mulT b' (divR g.den h)
  if hd : d = 0 then f + g else ⟨divR t h, d, hd⟩

private lemma toPoly_div'' (p q : Poly K) :
    CPolynomial.toPoly (p / q) = CPolynomial.toPoly p / CPolynomial.toPoly q :=
  div_toPoly_eq_div p q

private lemma zero_isReduced : (0 : RatFn K).IsReduced := by
  refine ⟨?_, ?_⟩
  · show (1 : Poly K).monic = true
    rw [monic_toPoly_iff, toPoly_one]; exact Polynomial.monic_one
  · show gcdMonic 0 1 = 1
    exact Poly.gcdMonic_eq_one_of_bezout (u := 0) (v := 1) (by simp)

private lemma isReduced_of {n d : Poly K} (hd : d ≠ 0)
    (hc : IsCoprime (toPoly n) (toPoly d)) (hm : (toPoly d).Monic) :
    (⟨n, d, hd⟩ : RatFn K).IsReduced :=
  ⟨(monic_toPoly_iff d).mpr hm, Poly.gcdMonic_eq_one_of_isCoprime hc⟩

omit [DecidableEq K] in
private lemma ne_zero_of_monic {d : Poly K} (hm : (toPoly d).Monic) : d ≠ 0 := by
  rintro rfl; rw [toPoly_zero] at hm; exact Polynomial.not_monic_zero hm

/-- The negation of a reduced fraction is reduced. -/
theorem neg_isReduced {f : RatFn K} (hf : f.IsReduced) : (-f).IsReduced :=
  ⟨hf.1, Poly.gcdMonic_eq_one_of_isCoprime (by
    show IsCoprime (toPoly (-f.num)) (toPoly f.den)
    rw [toPoly_neg]; exact (Poly.isCoprime_of_gcdMonic_eq_one hf.2).neg_left)⟩

/-- `mulH` of reduced fractions is reduced and denotes the product. -/
theorem mulH_spec {f g : RatFn K} (hf : f.IsReduced) (hg : g.IsReduced) :
    (mulH f g).IsReduced ∧ (mulH f g).Equiv (f * g) := by
  have hab := Poly.isCoprime_of_gcdMonic_eq_one hf.2
  have hcd := Poly.isCoprime_of_gcdMonic_eq_one hg.2
  have hb := (monic_toPoly_iff _).mp hf.1
  have hd := (monic_toPoly_iff _).mp hg.1
  unfold mulH
  simp only [gcdT_eq, mulT_eq, divR_eq]
  split_ifs with h0 hd0
  · refine ⟨zero_isReduced, ?_⟩
    show (0 : Poly K) * (f.den * g.den) = f.num * g.num * 1
    rcases h0 with h0 | h0 <;> simp [h0]
  · exfalso
    have ha0 : toPoly f.num ≠ 0 := fun h => h0 (Or.inl (toPoly_injective (h.trans toPoly_zero.symm)))
    have hc0 : toPoly g.num ≠ 0 := fun h => h0 (Or.inr (toPoly_injective (h.trans toPoly_zero.symm)))
    have := (Henrici.mul_facts _ _ _ _ hab hcd hb hd ha0 hc0).2.1
    refine ne_zero_of_monic ?_ hd0
    simpa only [toPoly_mul, toPoly_div'', gcdMonic_toPoly_eq_normalize_gcd] using this
  · have ha0 : toPoly f.num ≠ 0 := fun h => h0 (Or.inl (toPoly_injective (h.trans toPoly_zero.symm)))
    have hc0 : toPoly g.num ≠ 0 := fun h => h0 (Or.inr (toPoly_injective (h.trans toPoly_zero.symm)))
    obtain ⟨c1, c2, c3⟩ := Henrici.mul_facts _ _ _ _ hab hcd hb hd ha0 hc0
    refine ⟨isReduced_of _ ?_ ?_, ?_⟩
    · simpa only [toPoly_mul, toPoly_div'', gcdMonic_toPoly_eq_normalize_gcd] using c1
    · simpa only [toPoly_mul, toPoly_div'', gcdMonic_toPoly_eq_normalize_gcd] using c2
    · show _ * (f.den * g.den) = f.num * g.num * _
      apply toPoly_injective
      simpa only [toPoly_mul, toPoly_div'', gcdMonic_toPoly_eq_normalize_gcd] using c3

/-- `addH` of reduced fractions is reduced and denotes the sum. -/
theorem addH_spec {f g : RatFn K} (hf : f.IsReduced) (hg : g.IsReduced) :
    (addH f g).IsReduced ∧ (addH f g).Equiv (f + g) := by
  have hab := Poly.isCoprime_of_gcdMonic_eq_one hf.2
  have hcd := Poly.isCoprime_of_gcdMonic_eq_one hg.2
  have hb := (monic_toPoly_iff _).mp hf.1
  have hd := (monic_toPoly_iff _).mp hg.1
  obtain ⟨z, nz⟩ := Henrici.add_facts _ _ _ _ hab hcd hb hd
  unfold addH
  simp only [gcdT_eq, mulT_eq, divR_eq]
  split_ifs with ht hd0
  · refine ⟨zero_isReduced, ?_⟩
    show (0 : Poly K) * (f.den * g.den) = (f.num * g.den + g.num * f.den) * 1
    have := z (by simpa only [toPoly_add, toPoly_mul, toPoly_div'', gcdMonic_toPoly_eq_normalize_gcd,
      toPoly_zero] using congrArg toPoly ht)
    have h2 : f.num * g.den + g.num * f.den = 0 :=
      toPoly_injective (by simpa only [toPoly_add, toPoly_mul, toPoly_zero] using this)
    rw [h2]; simp
  · exfalso
    have ht' : toPoly (f.num * (g.den / gcdMonic f.den g.den) + g.num * (f.den / gcdMonic f.den g.den))
        ≠ 0 := fun h => ht (toPoly_injective (h.trans toPoly_zero.symm))
    obtain ⟨-, c2, -⟩ := nz (by simpa only [toPoly_add, toPoly_mul, toPoly_div'',
      gcdMonic_toPoly_eq_normalize_gcd] using ht')
    refine ne_zero_of_monic ?_ hd0
    simpa only [toPoly_add, toPoly_mul, toPoly_div'', gcdMonic_toPoly_eq_normalize_gcd] using c2
  · have ht' : toPoly (f.num * (g.den / gcdMonic f.den g.den) + g.num * (f.den / gcdMonic f.den g.den))
        ≠ 0 := fun h => ht (toPoly_injective (h.trans toPoly_zero.symm))
    obtain ⟨c1, c2, c3⟩ := nz (by simpa only [toPoly_add, toPoly_mul, toPoly_div'',
      gcdMonic_toPoly_eq_normalize_gcd] using ht')
    refine ⟨isReduced_of _ ?_ ?_, ?_⟩
    · simpa only [toPoly_add, toPoly_mul, toPoly_div'', gcdMonic_toPoly_eq_normalize_gcd] using c1
    · simpa only [toPoly_add, toPoly_mul, toPoly_div'', gcdMonic_toPoly_eq_normalize_gcd] using c2
    · show _ * (f.den * g.den) = (f.num * g.den + g.num * f.den) * _
      apply toPoly_injective
      simpa only [toPoly_add, toPoly_mul, toPoly_div'', gcdMonic_toPoly_eq_normalize_gcd] using c3

end Risch.RatFn
