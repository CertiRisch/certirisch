import Risch.Rational.RatFn

/-!
# Faster division and gcd for nested coefficient fields (ADR 0005, P2)

CompPoly's `gcdMonic` is slow because `Raw.mod` scales the dividend by `lc(q)⁻¹`,
and along the Euclidean loop these unit factors compound. On a degree-31/30
example over `ℚ`, the largest coefficient at remainder degree 11 has about
291,000 bits with the scaling and about 1,600 without. Over a coefficient field
whose operations are themselves expensive (reduced fractions over `ℚ(x)`, ADR 0005
"P1 results"), a degree-4 gcd took 33 s. The quotient work in `mod` and `div`
(`q * X ^ k` by general multiplication, in `divModByMonicAux`) is a secondary cost.

This file gives drop-in replacements, each **proved to compute the same result**
as CompPoly's operation:

* `CPolynomial.modU`, `gcdU`: the Euclidean gcd with the **unscaled** remainder
  `p %ₘ (q / lc q)` (Mathlib's `p % q`). `gcdU_eq : gcdU p q = gcdMonic p q`, proved
  through `toPoly = normalize (gcd p q)`. This is the fix that matters;

* `Raw.modR` / `CPolynomial.modR`: `mod` by the remainder-only reduction
  (`modByMonicRemainderOnly`, with CompPoly's agreement lemma);
* `Raw.gcdMonicR` / `CPolynomial.gcdMonicR`: the monic Euclidean gcd using `modR`
  (still scaled, so it is not faster in practice);
* `Raw.divR` / `CPolynomial.divR`: `div`, with the subtraction `p − c·q·Xᵏ` done by
  `subScaledShift` (CompPoly's `subScaledShift_eq_sub_C_mul_X_pow`).

Because each is equal to CompPoly's operation, every lemma about `mod`, `div` and
`gcdMonic` applies unchanged. `Risch.RatFn.normalizeR` is `RatFn.normalize` built
from them (`normalizeR_eq`).
-/

namespace CompPoly

namespace CPolynomial.Raw

variable {R : Type*} [Field R] [BEq R]

/-- `p % q` by the remainder-only reduction. -/
def modR (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  (C (q.leadingCoeff)⁻¹ • p).modByMonicRemainderOnly (C (q.leadingCoeff)⁻¹ * q)

theorem modR_eq_mod [LawfulBEq R] (p q : CPolynomial.Raw R) : modR p q = mod p q := by
  unfold modR mod
  exact modByMonicRemainderOnly_eq_modByMonic _ _

/-- `gcdMonicWithFuel` with `modR`. -/
def gcdMonicRWithFuel : Nat → CPolynomial.Raw R → CPolynomial.Raw R → CPolynomial.Raw R
  | 0, p, _ => monicNormalize p
  | fuel + 1, p, q =>
      let p := p.trim
      let q := q.trim
      if q == 0 then
        monicNormalize p
      else
        gcdMonicRWithFuel fuel q (modR p q)

theorem gcdMonicRWithFuel_eq [LawfulBEq R] :
    ∀ (n : Nat) (p q : CPolynomial.Raw R), gcdMonicRWithFuel n p q = gcdMonicWithFuel n p q := by
  intro n
  induction n with
  | zero => intro p q; rfl
  | succ n ih =>
    intro p q
    unfold gcdMonicRWithFuel gcdMonicWithFuel
    simp only [modR_eq_mod]
    split
    · rfl
    · exact ih _ _

/-- The monic gcd with `modR`. -/
def gcdMonicR (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  gcdMonicRWithFuel (p.size + q.size + 1) p q

theorem gcdMonicR_eq [LawfulBEq R] (p q : CPolynomial.Raw R) : gcdMonicR p q = gcdMonic p q :=
  gcdMonicRWithFuel_eq _ _ _

/-- `divModByMonicAux.go` with the subtraction done by `subScaledShift`. -/
def divModByMonicR (p q : CPolynomial.Raw R) : CPolynomial.Raw R × CPolynomial.Raw R :=
  go p.size p q
where
  go : Nat → CPolynomial.Raw R → CPolynomial.Raw R → CPolynomial.Raw R × CPolynomial.Raw R
  | 0, p, _ => ⟨0, p⟩
  | n + 1, p, q =>
      if p.size < q.size then
        ⟨0, p⟩
      else
        let k := p.size - q.size
        let (e, f) := go n (subScaledShift p q p.leadingCoeff k) q
        ⟨e + C p.leadingCoeff * X ^ k, f⟩

theorem divModByMonicR_go_eq [LawfulBEq R] :
    ∀ (n : Nat) (p q : CPolynomial.Raw R),
      divModByMonicR.go n p q = divModByMonicAux.go n p q := by
  intro n
  induction n with
  | zero => intro p q; rfl
  | succ n ih =>
    intro p q
    unfold divModByMonicR.go divModByMonicAux.go
    by_cases hsize : p.size < q.size
    · simp [hsize]
    · simp only [hsize, ↓reduceIte]
      have hle : p.size - q.size + q.size ≤ p.size := by omega
      rw [subScaledShift_eq_sub_C_mul_X_pow p q p.leadingCoeff (p.size - q.size) hle, ih]
      rfl

/-- `p / q` with `divModByMonicR`. -/
def divR (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  (divModByMonicR (C (q.leadingCoeff)⁻¹ • p) (C (q.leadingCoeff)⁻¹ * q)).1

theorem divR_eq_div [LawfulBEq R] (p q : CPolynomial.Raw R) : divR p q = div p q := by
  unfold divR div divByMonic divModByMonicR divModByMonicAux
  rw [divModByMonicR_go_eq]

end CPolynomial.Raw

namespace CPolynomial

variable {R : Type*} [Field R] [BEq R] [LawfulBEq R]

/-- `gcdMonic` with the remainder-only reduction; equal to `gcdMonic`. -/
def gcdMonicR (p q : CPolynomial R) : CPolynomial R :=
  CPolynomial.ofArray (Raw.gcdMonicR p.val q.val)

theorem gcdMonicR_eq (p q : CPolynomial R) : gcdMonicR p q = gcdMonic p q := by
  unfold gcdMonicR gcdMonic
  rw [Raw.gcdMonicR_eq]

/-- `div` with the scaled-shift subtraction; equal to `div`. -/
def divR (p q : CPolynomial R) : CPolynomial R :=
  ⟨Raw.divR p.val q.val, by rw [Raw.divR_eq_div]; exact (p.div q).property⟩

theorem divR_eq (p q : CPolynomial R) : divR p q = p / q := by
  apply Subtype.ext
  exact Raw.divR_eq_div _ _

/-- The unscaled remainder `p %ₘ (q / lc q)`, i.e. Mathlib's `p % q`. Unlike `mod`, it
does not scale `p` by `lc(q)⁻¹`. Over a field such as `ℚ(x)` that scaling makes the
Euclidean remainders accumulate rational-function factors, which dominated
`gcdMonic`'s cost. -/
def modU (p q : CPolynomial R) : CPolynomial R :=
  p.modByMonicRemainderOnly (C q.leadingCoeff⁻¹ * q)

omit [LawfulBEq R] in
private lemma monic_C_inv_mul [LawfulBEq R] {q : CPolynomial R} (hq : q ≠ 0) :
    (C q.leadingCoeff⁻¹ * q).monic = true := by
  rw [monic_toPoly_iff, toPoly_mul, C_toPoly, leadingCoeff_toPoly]
  exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (by rw [← leadingCoeff_toPoly]; exact leadingCoeff_ne_zero hq))

theorem modU_toPoly [DecidableEq R] (p q : CPolynomial R) (hq : q ≠ 0) :
    (modU p q).toPoly = p.toPoly % q.toPoly := by
  unfold modU
  rw [modByMonicRemainderOnly_eq_modByMonic, modByMonic_toPoly_eq_modByMonic _ _ (monic_C_inv_mul hq),
    toPoly_mul, C_toPoly, Polynomial.mod_def, ← leadingCoeff_toPoly, _root_.mul_comm]

/-- The monic Euclidean gcd with unscaled remainders. -/
def gcdUWithFuel : Nat → CPolynomial R → CPolynomial R → CPolynomial R
  | 0, p, _ => monicNormalize p
  | fuel + 1, p, q => if q == 0 then monicNormalize p else gcdUWithFuel fuel q (modU p q)

theorem gcdUWithFuel_toPoly [DecidableEq R] (fuel : Nat) (p q : CPolynomial R)
    (hfuel : q.toPoly.degree < fuel) :
    (gcdUWithFuel fuel p q).toPoly = normalize (EuclideanDomain.gcd p.toPoly q.toPoly) := by
  induction fuel generalizing p q with
  | zero =>
    have hq : q = 0 := (toPoly_eq_zero_iff q).mp
      (Polynomial.degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp hfuel))
    subst hq
    rw [gcdUWithFuel, monicNormalize_toPoly_eq_normalize, toPoly_zero,
      EuclideanDomain.gcd_zero_right]
  | succ fuel ih =>
    by_cases hq : q = 0
    · subst hq
      rw [gcdUWithFuel]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [monicNormalize_toPoly_eq_normalize, toPoly_zero, EuclideanDomain.gcd_zero_right]
    · have hqb : (q == 0) = false := by simpa using hq
      have hqp : q.toPoly ≠ 0 := (toPoly_eq_zero_iff q).not.mpr hq
      rw [gcdUWithFuel, hqb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih, modU_toPoly _ _ hq]
      · refine normalize_eq_normalize_iff_associated.mpr (associated_of_dvd_dvd ?_ ?_)
        · refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_left _ _)
          exact (EuclideanDomain.dvd_mod_iff (EuclideanDomain.gcd_dvd_left _ _)).mp
            (EuclideanDomain.gcd_dvd_right _ _)
        · refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right _ _) ?_
          exact (EuclideanDomain.dvd_mod_iff (EuclideanDomain.gcd_dvd_right _ _)).mpr
            (EuclideanDomain.gcd_dvd_left _ _)
      rw [modU_toPoly _ _ hq]
      exact lt_of_lt_of_le (Polynomial.degree_mod_lt _ hqp) (Order.le_of_lt_succ hfuel)

/-- The monic gcd with unscaled remainders. -/
def gcdU (p q : CPolynomial R) : CPolynomial R :=
  gcdUWithFuel (p.val.size + q.val.size + 1) p q

/-- `gcdU` computes the same polynomial as `gcdMonic`. -/
theorem gcdU_eq [DecidableEq R] (p q : CPolynomial R) : gcdU p q = gcdMonic p q := by
  apply toPoly_injective
  rw [gcdMonic_toPoly_eq_normalize_gcd]
  apply gcdUWithFuel_toPoly
  have hqdeg : q.toPoly.degree < q.val.size := by
    rw [← degree_toPoly]
    exact mem_degreeLT.mp (mem_degreeLT_iff_size_le.mpr le_rfl)
  have hleNat : q.val.size ≤ p.val.size + q.val.size + 1 := by omega
  have hle : (q.val.size : WithBot ℕ) ≤ (p.val.size + q.val.size + 1 : ℕ) :=
    WithBot.coe_le_coe.2 hleNat
  exact lt_of_lt_of_le hqdeg hle

end CPolynomial

end CompPoly

namespace Risch.RatFn

open CompPoly CPolynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- `normalize` with `gcdU` (unscaled remainders) and `divR`. -/
def normalizeR (f : RatFn K) : RatFn K :=
  let g := gcdU f.num f.den
  let c := C (divR f.den g).leadingCoeff⁻¹
  let d := c * divR f.den g
  if h : d = 0 then f else ⟨c * divR f.num g, d, h⟩

theorem normalizeR_eq (f : RatFn K) : normalizeR f = normalize f := by
  unfold normalizeR normalize
  simp only [gcdU_eq, divR_eq]

end Risch.RatFn

/-! ## Compiled fast paths (ADR 0051 "FQ performance", fixes (A) and (A′); lead, 2026-12-10)

Two `@[csimp]` lemmas, each a proved equality of functions, so compiled code runs the fast version
and proofs still see the original definition. No definition changes.

* (A′) `CPolynomial.divR p q`: when `q = 1` the quotient is `p`; when `q` is monic the scaling by
  `lc(q)⁻¹ = 1` is skipped (`divMonicR`). Over a `Frac` level each skipped coefficient
  multiplication by 1 was a full normalization one level down.
* (A) `RatFn.normalizeR`: when the quotient's denominator is already monic, the final scaling by
  `C 1` is skipped. -/

namespace CompPoly.CPolynomial

variable {R : Type*} [Field R] [BEq R] [LawfulBEq R]

theorem Raw.divModByMonicR_fst_eq (p q : CPolynomial.Raw R) :
    (Raw.divModByMonicR p q).1 = Raw.divByMonic p q := by
  unfold Raw.divModByMonicR Raw.divByMonic Raw.divModByMonicAux
  rw [Raw.divModByMonicR_go_eq]

/-- The quotient by `q` with no scaling: `divByMonic` with `divModByMonicR`'s subtraction. -/
def divMonicR (p q : CPolynomial R) : CPolynomial R :=
  ⟨(Raw.divModByMonicR p.val q.val).1, by
    rw [Raw.divModByMonicR_fst_eq]; exact (p.divByMonic q).property⟩

theorem divMonicR_eq (p q : CPolynomial R) : divMonicR p q = p.divByMonic q :=
  Subtype.ext (Raw.divModByMonicR_fst_eq _ _)

theorem divR_eq_divMonicR (p q : CPolynomial R) (hq : q.monic = true) :
    divR p q = divMonicR p q := by
  have hl : q.leadingCoeff = 1 := by simpa [monic] using hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact zero_ne_one (α := R) (by rw [← hl]; rfl)
  rw [divMonicR_eq]
  apply toPoly_injective
  rw [divR_eq]
  show (p.div q).toPoly = _
  rw [div_toPoly_eq_divByMonic p q hq0, divByMonic_toPoly_eq_divByMonic p q hq, hl, inv_one,
    one_smul, one_smul]

theorem divR_one (p : CPolynomial R) : divR p 1 = p := by
  apply toPoly_injective
  rw [divR_eq]
  show (p.div 1).toPoly = _
  rw [div_toPoly_eq_div, toPoly_one, EuclideanDomain.div_one]

/-- `divR` with the fast paths: `q = 1`, then `q` monic; otherwise `divR`'s own body. -/
def divRFast (p q : CPolynomial R) : CPolynomial R :=
  if q == 1 then p
  else if q.monic then divMonicR p q
  else ⟨Raw.divR p.val q.val, by rw [Raw.divR_eq_div]; exact (p.div q).property⟩

/-- (A′) Compiled code may run `divRFast` for `divR`. -/
@[csimp] theorem divR_eq_divRFast : @divR = @divRFast := by
  funext R _ _ _ p q
  unfold divRFast
  by_cases h1 : q = 1
  · subst h1; simp [divR_one]
  · have h1' : (q == 1) = false := by simpa using h1
    simp only [h1', Bool.false_eq_true, ↓reduceIte]
    by_cases hm : q.monic = true
    · simp only [hm, ↓reduceIte, divR_eq_divMonicR p q hm]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]; rfl

end CompPoly.CPolynomial

namespace Risch.RatFn

open CompPoly CPolynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- `normalizeR` without the final scaling when the quotient's denominator is already monic. -/
def normalizeRFast (f : RatFn K) : RatFn K :=
  let g := gcdU f.num f.den
  let n := divR f.num g
  let dn := divR f.den g
  if dn.leadingCoeff = 1 then
    if h : dn = 0 then f else ⟨n, dn, h⟩
  else
    let c := C dn.leadingCoeff⁻¹
    let d := c * dn
    if h : d = 0 then f else ⟨c * n, d, h⟩

/-- (A) Compiled code may run `normalizeRFast` for `normalizeR`. -/
@[csimp] theorem normalizeR_eq_normalizeRFast : @normalizeR = @normalizeRFast := by
  funext K _ _ f
  unfold normalizeR normalizeRFast
  simp only
  have lc0 : (0 : CPolynomial K).leadingCoeff = 0 := rfl
  split_ifs <;> simp_all [inv_one]

end Risch.RatFn
