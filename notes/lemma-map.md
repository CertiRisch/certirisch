# Lemma map: paper → Lean

**Status:** maintained; reconciled 2026-11-03 for the v0.5 review (P10c done: every statement
of ADR 0005 Appendix I v2 and the headlines `risch_correct_logTower`,
`risch_ne_unknown_of_logTower` are proved, rows RISCH-62–RISCH-74). Rows replaced by later work
are marked `superseded` with what replaced them (rule 4: never deleted). Created 2026-10-29.
**Purpose:** every mathematical ingredient in `PLAN.md` gets one row. The map
is the contract between the informal literature and the Lean development: if a
lemma is not here, it is either infrastructure or it is missing.

**Status vocabulary**

| Code | Meaning |
|---|---|
| `todo` | identified, not started |
| `wip` | Lean statement exists, proof incomplete |
| `proved` | compiles with no `sorry`, axiom-audited |
| `mathlib` | already available in Mathlib (record the exact name) |
| `blocked` | needs a design decision or upstream change |
| `partial` | part of the statement is proved (the row says which part) |
| `superseded` | replaced by later work; the row names what replaced it (`→ ID` of a `proved` row, or an audited declaration) |
| `drop` | decided not to formalize (record why) |

**Rules**

1. The *Lean name* column is authoritative once a declaration exists. Before
   that it is the planned name and may change.
2. Do not fill in a Mathlib name from memory. Check it with `#check` or
   `loogle` and paste the real signature.
3. A source locator is a section or theorem label, not a page number, unless
   the numbering has been confirmed against the PDF.
4. New rows are added when a proof needs a lemma that is not already listed;
   rows are never silently deleted.
5. `scripts/check_lemma_map.py` checks every `proved` and `superseded` row, requires a `proved`
   row for each headline theorem (`risch_sound`, `risch_correct_logTower`,
   `risch_ne_unknown_of_logTower`, every `theorem` in `Risch/Examples/`), and warns when a
   `todo` row's planned name already exists.

---

## 0. Infrastructure and Mathlib prerequisites

Citation key: **Bronstein SI-I** = Bronstein, *Symbolic Integration I*, 2nd ed. (Springer, 2005); page numbers are the book's printed pages (local copy, see `sources/SOURCES.md`).

| ID | Statement | Source | Lean name | Status |
|---|---|---|---|---|
| INF-1 | `Derivation R A M` is additive, Leibniz, and `R`-linear | Mathlib | `Derivation` | `mathlib` |
| INF-2 | A derivation kills the base ring | Mathlib | `Derivation.map_algebraMap`, `Derivation.map_intCast` | `mathlib` |
| INF-3 | Product rule for `n` factors | Mathlib | `Derivation.leibniz_pow` | `mathlib` |
| INF-4a | A self-derivation over `ℤ`, with `x′` notation | Mathlib | `Differential`, `Differential.deriv` | `mathlib` |
| INF-4b | Compatibility of derivations in a field extension | Mathlib | `DifferentialAlgebra`, `DifferentialAlgebra.deriv_algebraMap` | `mathlib` |
| INF-4c | Logarithmic derivative and its product/power rules | Mathlib | `Differential.logDeriv`, `Differential.logDeriv_mul`, `Differential.logDeriv_pow` | `mathlib` |
| INF-4 | Chain rule / derivation of a polynomial evaluation | Mathlib | building blocks: `Derivation.compAlgebraMap`, `LinearMap.compDer`, `Derivation.llcomp`, `Derivation.mapCoeffs`, `Polynomial.derivative'`, `Polynomial.mkDerivation`; the bridge lemma itself not found | `todo` |
| INF-5 | `K[X]` is a UFD; squarefree factorization | Mathlib | `UniqueFactorizationMonoid`, `Squarefree` (`mathlib`); a squarefree *factorization* `D = D₁D₂²⋯Dₘᵐ` of polynomials was not found (`todo`) | `mathlib` / `todo` |
| INF-6 | Partial fractions over a field | Mathlib | `Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow`, `Polynomial.div_eq_quo_add_rem_div_add_rem_div` | `mathlib` |
| INF-7 | Fraction field universal property | Mathlib | `IsFractionRing.lift` | `mathlib` |
| INF-8 | `IntermediateField` and `Algebra` towers | Mathlib | `IntermediateField`, `Algebra` | `mathlib` |
| INF-9 | Resultants and subresultants | Mathlib | `Polynomial.resultant` | `mathlib` |

---

## 1. Differential algebra (`Risch/DifferentialAlgebra/`)

| ID | Statement | Source | Lean name | Status |
|---|---|---|---|---|
| DA-1 | `D(x⁻¹) = -x⁻² D(x)` | elementary | `Derivation.leibniz_inv` | `mathlib` |
| DA-2 | `D(xⁿ) = n xⁿ⁻¹ D(x)` | elementary | `Derivation.leibniz_pow` | `mathlib` |
| DA-3 | The constants `ker D` form a subfield | elementary | `Risch.Constants` | `proved` |
| DA-4 | `D` is `C`-linear on constants | elementary | no named lemma: `C`-linearity is `Derivation.leibniz` with `c′ = 0`, used inline (`Risch.Constants.deriv_eq_zero` only unfolds membership) | `drop` (reason: `Derivation.leibniz` with `c′ = 0`; no named lemma needed; lead, 2026-11-03) |
| DA-8 | The derivation kills integers and naturals | elementary | `Risch.deriv_intCast`, `Risch.deriv_natCast` | `proved` |
| DA-5 | Constants of `K(x)` with `D x = 1` are `C` | elementary; no proof located in `sources/` (Rosenlicht §2, p.965, only defines constants) | planned name constants_rational, not created. Model form: `Risch.modelNoNewConstants_of_primitive` with `a = 1` (`1` is not a derivative in `K` when `D = 0`); on towers `Risch.IsRegularTower.base` (the constants of `ℚ(x)` are `ℚ`) | `superseded` → MON-6; → TOW-5 |
| DA-6 | A primitive monomial with `D t = 0` is constant | immediate from the definition of constant (Bronstein SI-I Def. 3.1.1, p.75); the real criterion is Bronstein SI-I Thm 5.1.1, p.130 | `Risch.primitive_const` | `todo` |
| DA-7 | If `t` is a regular hyperexponential monomial over `K` (MON-4), then `D t / t ≠ D u / u` for every `u ∈ K*` (otherwise `t/u` is a constant of `K(t)`, so lies in `K` by regularity, and `t ∈ K` contradicts transcendence) | Bronstein SI-I Thm 5.1.2 converse, case `n = 1`, p.130; `t/u` constant: Lemma 5.12.1, p.178 (case n = m = 1) | `Risch.IsRegular.hyperexp_logDeriv_ne` | `todo` |

---

## 2. Monomials and towers (`Risch/DifferentialAlgebra/`)

| ID | Statement | Source | Lean name | Status |
|---|---|---|---|---|
| MON-0a | Definition: the derivation `κ_D + w·d/dt` of `K(t)` extending `D` with `t ↦ w` | Bronstein SI-I Thm 3.2.2, p.81 (existence; ADR 0004 S1) | `Risch.monomialDerivation`, `Risch.coeffDerivation`, `Risch.monomialDerivation_eq_coeffDerivation_add` | `proved` |
| MON-0b | Uniqueness of that derivation | Bronstein SI-I Thm 3.2.2, p.81 (uniqueness) | `Risch.monomialDerivation_unique` | `proved` |
| MON-0c | For `K` with the zero derivation, `w = 1` gives Phase 1's `d/dt` | consistency (ADR 0004 D1) | `Risch.monomialDerivation_one` | `proved` |
| MON-0d | The model `K(t)`, `t′ = η(t)`: `t` transcendental, `K⟮t⟯ = ⊤`, `t′ = η(t)`; extends `K` and every differential field below | Bronstein SI-I Thm 3.2.2, p.81 (existence); ADR 0004 D2, S2 | `Risch.MonomialExt`, `Risch.MonomialExt.transcendental_t`, `Risch.MonomialExt.adjoin_t`, `Risch.MonomialExt.deriv_t` | `proved` |
| MON-0e | H1: every `K(t)` with `t` transcendental, `K⟮t⟯ = E`, `t′ = η(t)` is differentially isomorphic to the model | Bronstein SI-I Thm 3.2.2, p.81 (uniqueness); ADR 0004 H1 | `Risch.exists_monomialExt_equiv` | `proved` |
| MON-0f | `IsLiouville` transfers along a differential `F`-algebra isomorphism (Mathlib's `IsLiouville.equiv` needs algebraic targets) | elementary; ADR 0004 D3 | `Risch.isLiouville_of_algEquiv` | `proved` |
| MON-0g | Definition: monomial (`t` transcendental, `t′ ∈ K[t]`) | Bronstein SI-I Def. 3.4.1, p.91 | `Risch.IsMonomial` | `proved` (definition, T4) |
| MON-8a | In `K(x)`, a nonzero polynomial is not a logarithmic derivative, nor (char 0) the logarithmic derivative of a radical; so `−2x` is not | elementary (degrees); ADR 0004 D7 | `Risch.logDeriv_ne_algebraMap_polynomial`, `Risch.not_isLogDerivRadical_algebraMap_polynomial` | `proved` |
| MON-T1 | Pole orders at a normal `p`: no pole stays no pole; order `r+1 → r+2`; `u′/u − e·p′/p` has no pole; `p′/p` has a simple pole | Bronstein SI-I Thm 4.4.2(i) and Cor. 4.4.2, p.120 (Thm 4.4.2(i) checked against the page image) | `Risch.valuation_deriv_le_one`, `Risch.valuation_deriv_of_pole`, `Risch.valuation_logDeriv_sub_le_one`, `Risch.valuation_logDeriv_self` | `proved` |
| MON-T2 | No poles ⇒ polynomial; poles only at `t` ⇒ `q/tᵏ` | elementary | `Risch.eq_algebraMap_num_of_valuation_le_one`, `Risch.exists_eq_div_X_pow_of_valuation_le_one` | `proved` |
| MON-T3 | With no new constants: every irreducible is normal (primitive); every irreducible `≠ t` is normal (hyperexponential) | Bronstein SI-I Thms 5.1.1–5.1.2, p.130 (`S = k`, `S^irr = {t}`); Rosenlicht 1972 §4 Lemma, pp.966–967 | `Risch.not_dvd_implicitDeriv_of_primitive`, `Risch.not_dvd_implicitDeriv_of_hyperexp` | `proved` |
| MON-T4 | Rosenlicht §4 consequences: primitive, `D q ∈ K ⇒ q = c·t + d`, `c′ = 0`; hyperexponential, `Δ(q/tᵏ) ∈ K ⇒ q/tᵏ ∈ K` | Bronstein SI-I Lemma 5.1.2, p.131; Rosenlicht 1972 pp.966–967, p.970 | `Risch.eq_C_mul_X_add_C_of_implicitDeriv_eq_C`, `Risch.mem_range_of_deriv_mem_range_of_hyperexp` | `proved` |
| MON-T5 | The lift `K(t) → E`, `t ↦ t`, commutes with derivations and has image `K⟮t⟯`; so `NoNewConstants K t` iff the model has no new constants | elementary | `Risch.ratFuncLift_deriv`, `Risch.adjoin_eq_fieldRange`, `Risch.noNewConstants_iff_model` | `proved` |
| MON-T6 | Logarithmic part: `Δu/u = w′/w + Σₚ (aₚ − bₚ)·Δp/p`; the coefficient of `Δp/p` vanishes at a normal `p` where the sum has no pole | Rosenlicht 1972 §5, pp.969–970; Bronstein SI-I Thm 5.5.1 proof, p.143 (eq. (5.5)) | `Risch.deriv_div_eq_sum`, `Risch.eq_zero_of_valuation_sum_le_one`, `Risch.exists_sum_logDeriv_eq` | `proved` |
| MON-0h | Definition: `L`'s derivation restricted to a `D`-stable intermediate field (a reducible `def`); `F⟮S⟯` is `D`-stable when each `s′ ∈ F⟮S⟯`; agrees with Mathlib's instance on finite-dimensional fields | ADR 0004 S6, D6 | `Risch.restrictDifferential`, `Risch.adjoin_deriv_mem`, `Risch.restrictDifferential_eq_finiteDimensional` | `proved` |
| MON-1 | Definition: primitive monomial (`D t ∈ K`) | Bronstein SI-I Def. 5.1.1, p.129 (primitive); Def. 3.4.1, p.91 (monomial) | `Risch.IsPrimitive` | `todo` |
| MON-2 | Definition: hyperexponential monomial (`D t / t ∈ K`) | Bronstein SI-I Def. 5.1.1, p.129 (hyperexponential); Def. 3.4.1, p.91 (monomial) | `Risch.IsHyperexponential` | `todo` |
| MON-3 | Definition: logarithmic / exponential monomial | Risch 1969 §1; Bronstein SI-I Def. 5.1.3, p.133 (logarithm, exponential, elementary monomial) | `Risch.IsLogarithmic`, `Risch.IsExponential` | `proved` (definitions, T4; tests `Test/Monomial.lean`) |
| MON-4 | Definition: regular monomial: `t` transcendental over `K` and `Constants(K(t)) = Constants(K)` | Risch 1969 §1, p.168; Bronstein SI-I Def. 5.1.2, p.131 (Liouvillian monomial) and Def. 5.1.3, p.133 (elementary monomial) | `Risch.IsRegular`, `Risch.NoNewConstants`, `Risch.IsElementaryMonomial` | `proved` (definitions, T4) |
| MON-5 | A regular monomial is transcendental over `K` | immediate from MON-4 (transcendence is Bronstein SI-I Def. 3.4.1(i), p.91) | `Risch.IsRegular.transcendental` | `todo` |
| MON-6 | For `t` primitive over `K`: if `D t ∉ D(K)` then `t` is a regular monomial; conversely, a regular primitive monomial has `D t ∉ D(K)` | Bronstein SI-I Thm 5.1.1, p.130 | forward direction with transcendence assumed (H2a): `Risch.noNewConstants_of_primitive`, `Risch.noNewConstants_of_logarithm`; model: `Risch.modelNoNewConstants_of_primitive`. The iff for log steps on towers (P7, RISCH-23): `Risch.IsRegularTower.snoc_log_iff`, converse `Risch.not_isRegularTower_snoc_log`. The general monomial iff (planned name isRegular_primitive_iff) is not formalized. *Corrected 2026-11-03: the row named the planned iff as if it existed (`scripts/check_lemma_map.py`).* | `proved` (forward, weakened; iff for log steps on towers) |
| MON-7 | For `t` hyperexponential over `K`: if `D t / t` is not a logarithmic derivative of a `K`-radical then `t` is a regular monomial; and conversely | Bronstein SI-I Thm 5.1.2, p.130 | forward direction, exponential case, transcendence assumed (H2b): `Risch.noNewConstants_of_exponential`; model (general hyperexponential): `Risch.modelNoNewConstants_of_hyperexp`. The iff for exp steps on towers (P7, RISCH-23): `Risch.IsRegularTower.snoc_exp_iff`, converse `Risch.not_isRegularTower_snoc_exp`. The general monomial iff (planned name isRegular_hyperexponential_iff) is not formalized. *Corrected 2026-11-03, as MON-6.* | `proved` (forward, weakened; iff for exp steps on towers) |
| MON-8 | Definition: `u` is a logarithmic derivative of a `K`-radical (`∃ v ≠ 0, ∃ n : ℤ, n ≠ 0 ∧ n • u = D v / v`) | Bronstein SI-I Def. 3.4.3, p.97 | `Risch.IsLogDerivRadical` | `proved` (definition, T4) |
| TOW-1 | Definition: elementary tower (alg/log/exp steps); `IsElementaryOver`; `HasElementaryIntegral` (same constants) | Bronstein SI-I Defs. 5.1.3–5.1.4, p.133; Rosenlicht 1972 §5, p.968; formal-spec §3.1–§3.2 | `Risch.ElementaryTower`, `Risch.IsElementaryOver`, `Risch.HasElementaryIntegral` | `proved` (definitions, T10); tail `Risch.ElementaryTower.tail` |
| TOW-2 | Definition: transcendental elementary tower | Risch 1969 §1 | planned name TranscendentalTower, not created; the executable log/exp towers `Risch.Tower` with `Risch.IsRegularTower` (ADR 0005 S10, S13) | `superseded` → TOW-5 |
| TOW-3 | Constants of a regular tower equal constants of the base | Risch 1969 §1, p.168 (true by definition for monomial steps: a monomial adds no new constants); algebraic steps: unverified. Rosenlicht §5, p.968 *assumes* it as a hypothesis | planned name Tower.constants_eq, not created. For transcendental towers it is the definition of `Risch.IsRegularTower` (constants of `Lvl n` are rational, S13); in the models over `C`, `Risch.MO_constants`. Algebraic steps: not in scope | `superseded` → TOW-5 |
| TOW-4 | Every element of a tower is a rational function in the top generator | field theory | planned name Tower.top_surjective, not created: by construction `Lvl (n + 1)` is `Frac (Lvl n)` (S11, `rfl`), the reduced rational functions over the level below | `superseded` → TOW-5 |
| TOW-5 | Executable transcendental towers: steps `log u` (`u ≠ 0`) and `exp b`; levels `Lvl (n + 1) = Frac (Lvl n)`; the derivation; regularity (constants rational); the models `MO C n` over an algebraically closed `C` (constants `C` on regular towers) and realizations | design (ADR 0005 S10–S13, P2–P3) | `Risch.Tower`, `Risch.Lvl`, `Risch.Tower.D`, `Risch.IsRegularTower`, `Risch.IsRegularTower.base`, `Risch.MO_constants`, `Risch.exists_realization` | `proved` |

---

## 3. Liouville's theorem (`Risch/DifferentialAlgebra/Liouville.lean`)

| ID | Statement | Source | Lean name | Status |
|---|---|---|---|---|
| LIO-1 | Logarithmic derivative identity: `D(uv) / uv = D u / u + D v / v` | elementary | `Differential.logDeriv_mul` | `mathlib` |
| LIO-2 | `D(uⁿ)/uⁿ = n · D u / u` | elementary | `Differential.logDeriv_pow` | `mathlib` |
| LIO-3a | **Liouville, algebraic case:** every finite-dimensional extension is Liouville | Mathlib | `isLiouville_of_finiteDimensional` | `mathlib` |
| LIO-3b | **Liouville, transcendental case:** one elementary monomial step satisfies `IsLiouville` (H3) | Rosenlicht 1972 §5, pp.969–970; Bronstein SI-I Thm 5.5.1, Cases 1a–1b, pp.143–144 | `Risch.isLiouville_of_isElementaryMonomial` (H3); model cases `Risch.isLiouville_model_log`, `Risch.isLiouville_model_exp` | `proved` |
| LIO-3c | Assembled Liouville theorem for elementary towers (H4) | Rosenlicht 1972 §5, p.968; Bronstein SI-I Thm 5.5.1, p.142 | `Risch.liouville` (via `Risch.isLiouville_of_elementaryTower`) | `proved` |
| LIO-8 | H5: for `t = e^g` regular over `F` generating `E`, `∫ f·t` elementary over `E` iff `f = a′ + a·g′` for some `a ∈ F` | Rosenlicht 1972 §6, pp.970–971 | `Risch.hasElementaryIntegral_mul_exp_iff`; model core `Risch.exists_eq_deriv_add_mul_of_hyperexp` | `proved` |
| LIO-9 | H7: new constants do not help. If `Const(F)` is algebraically closed and `f` has an antiderivative in some elementary extension (new constants allowed, S8), then `f` has a Liouville form over `F`; so S7 ↔ S8 there | Bronstein SI-I Thm 5.5.2, pp.144–145; S8 is Def. 5.1.4, p.133 | `Risch.liouville_anyConstants` (H7), `Risch.hasElementaryIntegral_iff_anyConstants`; definitions `Risch.HasElementaryIntegralAnyConstants` (S8), `Risch.ConstantsAlgClosed` (S9) | `proved` |
| LIO-9a | Linear independence over the constants is preserved in differential extensions | Bronstein SI-I Cor. 3.3.2, p.89 (proved by induction on the support instead of by the Wronskian, Lemma 3.3.5, p.88) | `Risch.exists_const_dependence`, `Risch.eq_zero_of_sum_const_mul` | `proved` |
| LIO-9b | Constants of an extension satisfying `h = 0`, `g ≠ 0` can be replaced by constants of `F` (algebraically closed constants) | Bronstein SI-I Lemma 3.3.6, pp.89–90 (one equation, one inequation) | `Risch.exists_const_specialization`; Liouville identities `Risch.exists_liouville_form_of_const` | `proved` |
| LIO-4 | Converse: any Liouville form is elementary (H8) | Rosenlicht 1972 §5, p.968 ("the theorem has an easy converse") | `Risch.hasElementaryIntegral_of_liouville`; the extension `Risch.exists_logExtension` (adjoins the `log uᵢ` that are not already integrable, each by H2a) | `proved` |
| LIO-5 | Corollary: `f ∈ K` is elementary iff it has a Liouville form in `K` (characteristic 0, same-constants meaning) | Rosenlicht 1972 §5, p.968 | `Risch.elementary_iff_liouville_form` (H4 and H8) | `proved` |
| LIO-6 | Corollary: a nonzero residue forces a logarithm | Risch 1969 §1, pp.169–170 (part (c) and the proof of Liouville's theorem); Bronstein tutorial §3.4, pp.24–25 | `Risch.residue_forces_log` | `todo` |
| LIO-7 | No new constants in a regular tower (needed by LIO-3) | Risch 1969 §1, p.168 (definition of monomial); Rosenlicht §5, p.968 takes it as a hypothesis | planned name Tower.constants_eq (shared with TOW-3), not created; a hypothesis of the headlines (`Risch.IsRegularTower`), used in the models through `Risch.MO_constants` | `superseded` → TOW-5 |

**Notes.** LIO-3 is the load-bearing theorem of the whole project. Rosenlicht's
proof is the model: reduce to a simple tower, use the fact that a derivation on
a purely transcendental extension is determined by its value on the generator,
and compare principal parts. The algebraic-closedness hypothesis on `C` is not
cosmetic; see `notes/formal-spec.md` §3.3.

---

## 4. Rational integration (`Risch/Rational/`)

| ID | Statement | Source | Lean name | Status |
|---|---|---|---|---|
| RAT-0a | The quotient-rule formula `(p′q − pq′)/q²` depends only on `p/q` | Conrad Remark 4.5, pp.8–9 (d/dX on `C(X)` via the quotient rule) | `Risch.ratDerivAux_wellDefined` | `proved` |
| RAT-0b | `d/dX` on `K(X)` is additive and satisfies Leibniz | Conrad Remark 4.5, pp.8–9 | `Risch.ratDeriv_add`, `Risch.ratDeriv_mul`, `Risch.ratDeriv_zero`, `Risch.ratDeriv_one` | `proved` |
| RAT-0c | `d/dX` is a `Derivation ℤ`, giving `Differential (RatFunc K)` | design | `Risch.ratDerivation`; scoped instance `Risch.instDifferentialRatFunc` (`open scoped Risch`; needs `[Differential K] [Fact (∀ c : K, c′ = 0)]`) | `proved` |
| RAT-0d | `d/dX` extends the polynomial derivative | elementary | `Risch.ratDeriv_algebraMap` | `proved` |
| RAT-0e | `X′ = 1` and `(C c)′ = 0` | elementary | `Risch.deriv_X`, `Risch.deriv_C` (for `K` with the trivial derivation) | `proved` |
| RAT-0f | Mathlib's generic `Derivation` lemmas (`Derivation.leibniz`, …) apply to this instance | design | scoped instance `Risch.ratFuncIntAlgebra` (workaround for the `Algebra ℤ` diamond, `notes/mathlib-diamond.md`); regression test `Test/Diamond.lean` | `proved` |
| RAT-0g | For `K` with the trivial derivation, `d/dX` on `K(X)` extends it (`DifferentialAlgebra K (RatFunc K)`) | elementary | `Risch.differentialAlgebra_ratFunc` (test in `Test/Diamond.lean`; does not apply at `K = ℚ` because of the `Algebra ℚ` diamond, `notes/mathlib-diamond.md`) | `proved` |
| RAT-0h | Executable rational functions `num/den` (`den ≠ 0`) and their meaning in `RatFunc K` (ADR 0003 §2, task 3) | design | `Risch.RatFn`, `Risch.RatFn.toRatFunc`, `Risch.RatFn.IsReduced`, `Risch.RatFn.Equiv` (definitions; signed off 2026-10-29) | `proved` |
| RAT-0i | `RatFn` operations commute with `toRatFunc`; `Equiv` is semantic equality | elementary | `Risch.RatFn.toRatFunc_ofPoly`, `toRatFunc_zero`, `toRatFunc_one`, `toRatFunc_add`, `toRatFunc_neg`, `toRatFunc_sub`, `toRatFunc_mul`, `toRatFunc_inv`, `equiv_iff` | `proved` |
| RAT-0j | `RatFn.deriv` (quotient rule on executable data) is `d/dx` on `K(x)` | elementary (via RAT-0a) | `Risch.RatFn.toRatFunc_deriv` | `proved` |
| RAT-0k | `normalize` preserves the value and produces reduced representatives | elementary (gcd, Bézout) | `Risch.RatFn.toRatFunc_normalize`, `Risch.RatFn.normalize_isReduced` | `proved` |
| RAT-0l | A Bézout certificate `u·p + v·q = 1` gives `gcdMonic p q = 1` (kernel checks multiply instead of computing gcds; ADR 0003 §6) | elementary | `Risch.Poly.gcdMonic_eq_one_of_bezout`, `Risch.Poly.gcdMonic_eq_one_of_isCoprime` | `proved` |
| RAT-0m | Every derivation of `ℚ` is zero; scoped instances `Differential ℚ := ⟨0⟩` and `Fact (∀ c : ℚ, c′ = 0)` (approved 2026-10-29) | design | `Risch.rat_deriv_eq_zero`, `Risch.instDifferentialRat`, `Risch.instFactRatDerivZero`; tests `Test/RatInstances.lean` | `proved` |
| RAT-1 | Squarefree factorization of a polynomial: `squarefreeFactor A = some l` implies `A = lc(A) · ∏ lᵢ^(i+1)`, each `lᵢ` squarefree, pairwise coprime (soundness; ADR 0003 task 4) | Bronstein SI-I Def. 1.7.2, p.28; Yun's algorithm p.32; Bronstein tutorial §1.2, p.8 | `Risch.Poly.yun`, `Risch.Poly.squarefreeFactor`, `Risch.Poly.squarefreeFactor_spec`; Bézout certificate for squarefreeness: `Risch.Poly.squarefree_of_bezout` | `proved` |
| RAT-1a | Completeness of Yun's algorithm: `squarefreeFactor A = some (yun A)` for `A ≠ 0`, characteristic 0 (ADR 0003 task 4a) | Bronstein SI-I Lemma 1.7.1, p.28; Lemma 1.7.2 and eqs. (1.16)–(1.18), p.30; algorithm p.32 | `Risch.Poly.squarefreeFactor_eq_some`; Yₖ is `Risch.Yun.ys`, (1.18) is `Risch.Yun.ys_one_cons_sub`, factor list from `Risch.Yun.exists_good` (via Mathlib `UniqueFactorizationMonoid.radical`); tests `Test/YunComplete.lean` | `proved` |
| RAT-2 | Partial fraction decomposition with respect to a squarefree denominator | Bronstein tutorial §1.1, pp.6–7 | planned name partialFraction, not created: the logarithmic part is computed by Rothstein–Trager without partial fractions; Mathlib's partial fractions are INF-6 | `superseded` → RAT-9a |
| RAT-3 | **Hermite reduction (executable):** `hermiteReduce f = (g, h)` with `f = g′ + h`, `h.denom` squarefree, `g.denom ∣ f.denom`, `h.denom ∣ f.denom` (ADR 0003 §1, task 6) | Bronstein SI-I §2.2, pp.40–41 (quadratic variant; `V` found by gcds, not by squarefree factorization); Bronstein tutorial §1.2, p.8; Hermite 1872 (not in `sources/`) | `Risch.RatFn.hermiteReduce`, `Risch.RatFn.hermiteReduce_spec` (via `Risch.Poly.hermiteLoop_spec`, `findSplit_spec`, `hermiteStep_spec`); Example 2.2.1 reproduced in `Test/HermiteReduce.lean` | `proved` |
| RAT-3a | Hermite reduction, existence form: `f = g′ + h` with `h.denom` squarefree, `g.denom ∣ f.denom`, `h.denom ∣ f.denom` (ADR 0003 §1, task 5) | Bronstein SI-I §2.2, p.40 (specification of `HermiteReduce`); reduction step from the quadratic variant, p.41 | `Risch.exists_hermite` (via `Risch.hermite_step`, `Risch.exists_hermite_aux`); sanity tests incl. Example 2.2.1 in `Test/Hermite.lean` | `proved` |
| RAT-3b | `1/x` is not a derivative in `K(x)`, `K` of characteristic 0 (ADR 0003 §1) | elementary: order of vanishing at `0` (proved directly, not via residues) | `Risch.not_exists_deriv_eq_inv_X`; test `Test/Hermite.lean` | `proved` |
| RAT-4 | Hermite reduction preserves the integral (soundness): `f = g′ + h` | Bronstein tutorial §1.2, p.8 | first conjunct of `Risch.RatFn.hermiteReduce_spec` | `proved` |
| RAT-5 | Residue of `a/b` at a root of `b` is `a(α)/b'(α)` | Bronstein tutorial §1.3, pp.8–9 discusses the residues; the formula itself is unverified | at points of `K`: `Risch.residue`, `Risch.residue_div_X_sub_C` (RAT-5a); at algebraic points the residues are the roots of the Rothstein–Trager resultant (RAT-7, RISCH-57) | `superseded` → RAT-5a |
| RAT-5a | `residue f a`: coefficient of `(x − a)⁻¹` in the Laurent expansion of `f ∈ K(x)` at `a ∈ K`, via translation and `K(x) → K((x))`. Covers poles at points of `K` only; residues at algebraic points (needed for Rothstein–Trager over `ℚ`) will need a base-change lemma or a per-irreducible-factor definition later | design (ADR 0003 §1) | `Risch.shiftRatFunc`, `Risch.residue` (definitions approved 2026-10-29); computation lemmas `Risch.residue_eq_zero_of_eval_ne_zero`, `Risch.residue_div_X_sub_C_pow_succ`, `Risch.residue_div_X_sub_C` (simple pole `p/((x − a)q)` ↦ `p(a)/q(a)`, the special form of RAT-5); sanity tests in `Test/Residue.lean` | `proved` |
| RAT-5b | The residue at `a ∈ K` of a derivative is zero | design (ADR 0003 §1, task 6a); proof by power series: translation commutes with `d/dx`, and at `0` the `k`-th coefficient of `x·h′ − k·h` vanishes | `Risch.residue_deriv_eq_zero` (via `Risch.shiftRatFunc_ratDeriv`, `Risch.residue_ratDeriv_zero`); test `Test/Residue.lean` | `proved` |
| RAT-6 | **Rothstein–Trager:** logarithmic part is `Σ cᵢ log(gcd(a - cᵢ b', b))` | Bronstein tutorial §1.3, p.9, eqs. (5)–(6); Rothstein 1977 and Trager 1976 not in `sources/` | planned name rothsteinTrager, not created: `Risch.RT.rt_identity` (RAT-7), used by RAT-9a; in a monomial extension RISCH-18, RISCH-69 | `superseded` → RAT-7; → RAT-9a |
| RAT-6a | The Rothstein–Trager resultant `R(z) = res_x(D, A − z·D′)` (sizes `(d, d − 1)`) computed by the Euclidean resultant at `z = 0, …, 2d − 1` and Lagrange interpolation equals Mathlib's `Polynomial.resultant` over `K[z]` (ADR 0003 §3 step 1, task 8) | Bronstein SI-I Thm 2.4.1, p.47 (definition of `R`); design | `Risch.Poly.resultant` (`toPoly_resultant`, `toPoly_resultantMN`), `Risch.Poly.rtResultant` (`toPoly_rtResultant`), `Risch.rtResultantMath` | `proved` |
| RAT-6b | Rational roots of `R ∈ ℚ[z]` (rational root theorem): `rationalRoots R` lists exactly the rational roots when `R(0) ≠ 0`; and `R(0) = res(D, A) ≠ 0` when `gcd(A, D) = 1` (ADR 0003 §3 step 2, task 8) | rational root theorem (Mathlib `num_dvd_of_is_root`, `den_dvd_of_is_root`) | `Risch.Poly.rationalRoots`, `mem_rationalRoots`, `mem_rationalRoots_of_eval_eq_zero`, `Risch.rtResultantMath_eval_zero_ne_zero`; corollary `R ≠ 0` for `D ≠ 0`, `deg A < deg D`, `gcd(A, D) = 1` (squarefree not needed): `Risch.rtResultantMath_ne_zero` | `proved` |
| RAT-6c | Fast rational roots: roots mod a small prime, Hensel lifting, rational reconstruction; every output checked by exact evaluation (ADR 0003 task 8b, cheap version) | Bronstein SI-I does not use it; standard `p`-adic method | `Risch.Poly.fastRationalRoots`; proved: `mem_fastRationalRoots` (each is a root), `nodup_fastRationalRoots`; completeness not proved (original task 8b, conditional) | `proved` (soundness only) |
| RAT-6d | No root modulo a prime `q ∤ lc(F)` implies no rational root of `F ∈ ℤ[z]` | rational root theorem (Mathlib `den_dvd_of_is_root`, `num_isRoot_scaleRoots_of_aeval_eq_zero`) | `Risch.eval_ne_zero_of_noRoot_zmod`; executable search over the first 20 primes `Risch.Poly.noRootPrime` with `noRootPrime_spec` | `proved` |
| RAT-7 | Logarithmic part of `∫ a/b` (`b` squarefree, `deg a < deg b`): it equals `Σ_{R(c)=0} c·log gcd(b, a − c b′)` with `R = res_x(b, a − z b′)`, and any expression of the integral as a sum of logarithms needs all roots of `R` | Bronstein SI-I Thm 2.4.1, p.47 and (2.8); Bronstein tutorial §1.3, p.9 | first half (the identity, when every root of `R` lies in a given finite set): `Risch.RT.rt_identity`; second half (Thm 2.4.1(iii), every logarithmic integral needs all roots of `R`): Phase 2 task 12 | `partial` |
| RAT-7a | Uniqueness of the logarithmic part: if `g₁′ + P₁ + A₁/D₁ = g₂′ + P₂ + A₂/D₂` with `Dᵢ` squarefree and `deg Aᵢ < deg Dᵢ`, then `A₁/D₁ = A₂/D₂` (characteristic 0); key step: if `h′·S` is a polynomial with `q² ∤ S` for every irreducible `q`, then `h` is a polynomial. Hence the canonical `rationalLogPart f` and `logResultant f` (definitions approved 2026-10-29) | Uniqueness itself: not found stated in Bronstein SI-I (searched ch. 2 and §4.4); the key step is Bronstein SI-I Thm 4.4.2(i), p.120 (`ν_p(Df) = ν_p(f) − 1` for normal `p` with `ν_p(f) ≠ 0`), with every irreducible normal for `d/dx`, p.124; checked against the page images 2026-10-29 | `Risch.logPart_unique`, `Risch.exists_eq_algebraMap_of_deriv_mul`, `Risch.IsLogPart`, `Risch.isLogPart_unique`, `Risch.rationalLogPart`, `Risch.rationalLogPart_eq`, `Risch.logResultant`, `Risch.logResultant_eq`; tests `Test/LogResultant.lean` | `proved` |
| RAT-8 | Decision procedure for `∫ p/q` over `ℚ(x)`: `integral` (checked certificate) / `needsAlgebraicExtension p` / `internalError` (ADR 0003 §3, task 8) | composition of RAT-3..7 | `Risch.integrateRational`, `Risch.RationalIntegral`, `Risch.decompose` (soundness RAT-9 proved; never-`internalError` is RAT-9a) | `proved` |
| RAT-9a | `integrateRational` never returns `internalError`, on any input (ADR 0003 task 4b, which asked for rational-residue inputs only) | Bronstein SI-I Thm 2.4.1(i)–(ii) and (2.8), p.47 | `Risch.integrateRational_ne_internalError`; core `Risch.RT.rt_identity` (`A/D = Σ a·Gₐ′/Gₐ` when every root of `R` is in `s`), `Risch.checkIntegral_rationalCert` (any duplicate-free root list over which `R` deflates to a constant) | `proved` |
| RAT-9 | Correctness of RAT-8: `integral` gives the Liouville-form identity with all `Gᵢ ≠ 0`; `needsAlgebraicExtension p` gives `p` nonconstant, no rational root, `p ∣ logResultant f` (restated 2026-10-29 after the independent review; previously `p ∣ res_x(D, A − z·D′)` for an existentially chosen decomposition); `internalError` no claim (task 9). No instance arguments (scoped `Differential ℚ`) | composition | `Risch.integrateRational_sound`, `Risch.logResultant_decompose` | `proved` |
| RAT-9b | Completeness of RAT-8 in the provable form: if `logResultant f` splits over `ℚ`, `integrateRational f` returns `integral`; with RAT-9 and RAT-9a, `integral` is returned exactly when `logResultant f` splits (ADR 0003 §5 exit criterion, revised 2026-10-29). Not Thm 2.4.1(i) (roots of `R` are the residues), which is Phase 2 task 12 | composition | `Risch.integrateRational_complete`, `Risch.logResultant_splits_of_integral`, `Risch.integrateRational_integral_iff`; tests `Test/Complete.lean` | `proved` |
| RAT-10 | Certificate checker for rational integrals: `checkIntegral f c = true` iff `f = v′ + Σ cᵢ·Gᵢ′/Gᵢ` in `K(x)` with every `Gᵢ ≠ 0` (ADR 0003 §6, task 7) | design | `Risch.IntegralCert`, `Risch.checkIntegral` (definitions approved 2026-10-29), `Risch.checkIntegral_sound`, `Risch.checkIntegral_complete`; tests in `Test/Checker.lean` | `proved` |
| RAT-11 | Transport `ℚ(x) → C(x)`: the coefficient map along `φ : K →+* L` commutes with `d/dx` (hence with `′` and `logDeriv`); an `integral` answer of `integrateRational` is a Liouville-form identity in `C(x)` for every `C` of characteristic 0 with the trivial derivation, in particular `AlgebraicClosure ℚ` (ADR 0002, ADR 0003 §2, task 10) | design | `Risch.ratFuncMap`, `Risch.ratDeriv_ratFuncMap`, `Risch.integrateRational_integral_map`, `Risch.integrateRational_integral_algebraicClosure` | `proved` |

---

## 5. Transcendental Risch (`Risch/Risch/`)

| ID | Statement | Source | Lean name | Status |
|---|---|---|---|---|
| RISCH-1 | Polynomial part, primitive case: degree bound and ansatz | Bronstein SI-I §5.8, Thm 5.8.1, pp.157–158; Risch 1969 §3, Main Theorem (a), proof of Case 1 (θ = log), pp.182–183 (logarithmic monomials only, not general primitives) | planned name polynomialPartPrimitive, not created: the reduction step `Risch.Rde.ipp_next` (RISCH-43), the no exit `Risch.Rde.ipp_no` (RISCH-44), the executable loop `Risch.Run.ippLoop` with its soundness `Risch.Run.ippLoop_spec` (RISCH-58) and totality `Risch.Run.ippLoop_ne_err` (RISCH-64) | `superseded` → RISCH-43; → RISCH-44; → RISCH-64 |
| RISCH-2 | Polynomial part, hyperexponential case (`D t / t` not a logarithmic derivative of a `K`-radical): for `p = Σ a_i tⁱ ∈ K[t, t⁻¹]`, either some Risch d.e. `D v_i + i (D t / t) v_i = a_i` (`i ≠ 0`) has no solution in `K`, and then `p` has no elementary integral over `K(t)`, or `p − D(Σ_{i≠0} v_i tⁱ) = a_0 ∈ K` | Bronstein SI-I §5.9, Thm 5.9.1 and proof, pp.160–161; Risch 1969 §3 (the paper has no §4), Main Theorem (a), Case 2 (θ = exp), p.183, which reduces to part (b), the Risch d.e. | `Risch.polynomialPartExponential` (planned). Not superseded: the exponential case is P11. The stages valid for any monomial are done (RISCH-26–RISCH-31) | `todo` (P11) |
| RISCH-3 | Residue criterion in a monomial extension | Bronstein SI-I §5.6, Thm 5.6.1, p.149; Risch 1969 has no §5 and no separate residue criterion: the logarithmic coefficients are found by partial fractions inside the proof of Main Theorem (a), §3, pp.179–181 (K(z) case) and p.182 (Case 1) | planned name residueCriterion, not created: `Risch.residue_criterion` (Thm 5.6.1(ii), algebraically closed constants) | `superseded` → RISCH-17 |
| RISCH-4 | Logarithmic part in a monomial extension (Rothstein–Trager variant) | Bronstein SI-I §5.6: Thm 5.6.1 and formula (5.8), p.149; Lazard–Rioboo–Trager variant pp.152–153 | planned name logarithmicPart, not created: `Risch.rothsteinTrager_monomial` (RISCH-18); the executable log part `Risch.Run.logPartB` and its correctness (RISCH-66–RISCH-70) | `superseded` → RISCH-18; → RISCH-70 |
| RISCH-5 | **Risch differential equation** `D y + a y = b` in `K`, exponential case | Bronstein SI-I Ch. 6, pp.181–216 (§6.1 is only the normal part of the denominator); Risch 1969 §3 (the paper has no §6), Main Theorem (b), stated p.179 (parametric form `y′ + f y = Σ cᵢ gᵢ`), proved pp.181–182 (K(z) case) and pp.184–187 (log and exp cases) | planned name solveRDE, not created. The RDE stages for any monomial `k(t)`: weak normalization, normal denominator, degree bound (base case), SPDE, no-cancellation, stage composition (RISCH-26, RISCH-27, RISCH-29–RISCH-32), and the parametric forms for limited integration (RISCH-33–RISCH-40). The exponential special part and the hyperexponential cancellation cases are P11 | `partial` (stages; exponential special part P11) |
| RISCH-6 | RDE solvability criterion (no solution certificate) | Bronstein SI-I Ch. 6, §§6.1–6.6, pp.181–216 (nonexistence is decided by the algorithm; no separate certificate theorem) | planned name solveRDE_spec, not created: each stage's no exit is a soundness lemma (`Risch.Rde.normalDenom_no`, `Risch.Rde.spde_no`, `Risch.Rde.noCancel1_spec`), composed by the stage forms; by design there is no negative certificate, the negatives are proved about the run (ADR 0005 P7.5 §8–9) | `superseded` → RISCH-27; → RISCH-30; → RISCH-31; → RISCH-32 |
| RISCH-7 | Limited integration: bounded-degree search in the primitive case | Bronstein SI-I §7.2, pp.245–250 (arises in Thm 5.8.1, p.157) | planned name limitedIntegrate, not created: limited integration as a parametric RDE (RISCH-33–RISCH-38), on `Lvl n` `Risch.Run.limitedIntegrateX` (RISCH-54), its totality and solutions (RISCH-63, RISCH-64) | `superseded` → RISCH-33; → RISCH-54; → RISCH-63; → RISCH-64 |
| RISCH-8 | Top-level procedure over a tower | Bronstein SI-I §5.2, pp.134–137 (outline, Fig. 5.1) and Chs. 5–7 | `Risch.risch` (the checked run on log towers; exp steps answer `unknown .notYetImplemented` until P11), over `Risch.Run.runX`, `Risch.Run.stepRunG`, `Risch.Run.baseRun` | `superseded` → RISCH-58; → RISCH-74 |
| RISCH-9 | Termination (well-founded measure on tower height × degree) | Bronstein SI-I §5.2, p.136 (recursion on the tower) | planned name risch_terminates, not created: termination holds by construction (`Risch.Run.runX` recurses structurally on the tower; the IPP loop, the split recursion and Euclid are fuel-bounded); that the fuel never runs out on regular log towers is `Risch.Run.runX_total` | `superseded` → RISCH-72 |
| RISCH-10 | Soundness: `integral` case differentiates back; `notElementary` case is a proof | composition | `Risch.risch_sound` | `superseded` → RISCH-58 |
| RISCH-11 | Totality on the advertised class: `unknown` is impossible | composition + LIO | planned name risch_total, not created: on regular log towers `Risch.risch_ne_unknown_of_logTower`, in the headline `Risch.risch_correct_logTower`; the exp-tower clause (`unknown` only from the §7.3 heuristic, `risch_unknown_spec`) is P11 | `superseded` → RISCH-74 (log towers; exp towers P11) |
| RISCH-12 | Normal and special polynomials; simple and reduced elements (S23, signed off 2026-11-01) | Bronstein SI-I Def. 3.4.2, p.92; Def. 3.5.2, p.103 | `Risch.IsNormalPoly`, `Risch.IsSpecialPoly`, `Risch.IsSimpleElt`, `Risch.IsReducedElt` (`Risch/Monomial/Hermite.lean`) | `proved` (definitions; sanity tests in `Test/MonomialHermite.lean`) |
| RISCH-13 | Products and factors of normal / special polynomials | Bronstein SI-I Thm 3.4.1(i)–(iii), p.93 (via Lemma 3.4.4, p.93) | `Risch.IsNormalPoly.mul`, `.of_dvd`; `Risch.IsSpecialPoly.mul`, `.pow`, `.of_dvd` (char 0) | `proved` |
| RISCH-14 | Splitting a squarefree polynomial into special and normal parts by `gcd(p, Dp)` | Bronstein SI-I Thm 3.5.1(ii), p.99 | `Risch.split_squarefree`, `Risch.Poly.split_spec` | `proved` |
| RISCH-15 | Hermite reduction in `k(t)`: `f = Dg + h + r`, `h` simple, `r` reduced, denominators dividing `f`'s (without the `μ(g) < μ(f)` clause, by the lead's decision) | Bronstein SI-I Thm 5.3.1, pp.138–139 (quadratic step p.138) | `Risch.hermite_exists`, `Risch.RatFn.hermiteReduceM_spec`, `Risch.hermite_step_eq` (`Risch/Monomial/HermiteReduce.lean`) | `proved` |
| RISCH-16 | Rothstein–Trager resultant in `k(t)`; "monic part has constant coefficients"; `r ≠ 0` for coprime `a, d` (S24) | Bronstein SI-I Thm 5.6.1, p.149; p.151 | `Risch.monoRTResultant`, `Risch.MonicConstCoeffs`, `Risch.monoRTResultant_ne_zero` | `proved` |
| RISCH-17 | Residue criterion, Thm 5.6.1(ii) (negative direction), with algebraically closed constants (amended, decision A) | Bronstein SI-I Thm 5.6.1(ii), p.149; Lemmas 5.6.1–5.6.2, pp.147–148 | `Risch.residue_criterion` | `proved` (general form without `ConstantsAlgClosed`: optional, `todo`) |
| RISCH-20 | `∫ 1/log x` is not elementary over `Q̄(x)(log x)`; positive control `∫ (1/x)/log x = log log x` | Liouville 1835; via Bronstein Thm 5.6.1(ii), p.149 | `Risch.li_not_elementary`, `Risch.loglog_elementary` (`Risch/Examples/Li.lean`); model forms `Risch.li_not_elementary_model`, `Risch.loglog_elementary_model`, with `Risch.constantsAlgClosed_ratFunc`, `Risch.logX_noNewConstants`, `Risch.not_monicConstCoeffs_li` | `proved` |
| RISCH-21 | Exact linear solving: a solution or an inconsistency vector (`yᵀA = 0`, `y·u ≠ 0`); a kernel spanning list | linear algebra (Gaussian elimination); used by Bronstein Chs. 6–7 | `Risch.Linear.solve_spec`, `Risch.Linear.kernel_spec` | `proved` |
| RISCH-22 | ConstantSystem: a constant-coefficient system with the same constant solutions; termination | Bronstein SI-I Lemma 7.1.2, pp.224–225 (termination only asserted) | `Risch.Linear.constantSystem_spec`, `Risch.Linear.no_const_solution` | `proved` |
| RISCH-23 | Regularity of one log / exp step on a tower (Thms 5.1.1–5.1.2 in full; converses of H2a/H2b) | Bronstein SI-I Thms 5.1.1–5.1.2, p.130 | `Risch.IsRegularTower.snoc_log_iff`, `Risch.IsRegularTower.snoc_exp_iff`, `Risch.not_isRegularTower_snoc_log`, `Risch.not_isRegularTower_snoc_exp` | `proved` |
| RISCH-24 | Risch structure theorem and Cor. 9.3.1 (the tower check) | Bronstein SI-I Thm 9.3.1, p.283; Cor. 9.3.1, p.284; algorithm p.285; Rosenlicht Cor. 9.2.2, pp.279–282 | `Risch.checkTower`, `Risch.checkTower_eq_none_iff` | `todo` (route to be decided, ADR 0005 "P7 status") |
| RISCH-25 | Elementary integrability (any constants) invariant under a differential isomorphism; transfer of negatives from the model to realizations | project lemma (ADR 0005 review I-4; via Bronstein Thm 5.5.2 = H7 and H8) | `Risch.hasElementaryIntegralAnyConstants_congr`, `Risch.constantsAlgClosed_MO`, `Risch.transfer_negative` | `proved` |
| RISCH-26 | Weak normalization: equivalence for any `q ≠ 0`; the witnessed weak-normality check implies weak normality | Bronstein SI-I Thm 6.1.1, p.182; WeakNormalizer, p.183; Def. 6.1.1, p.181 | `Risch.Rde.weakNorm_iff`, `Risch.Rde.weakNormCheck_sound` | `proved` |
| RISCH-27 | Normal part of the denominator: bound on the normal denominator of solutions; next problem in `k⟨t⟩`; "no" exit | Bronstein SI-I Thm 6.1.2, p.184; Cor. 6.1.1, p.185 | `Risch.Rde.valuation_mul_h_le_one`, `Risch.Rde.normalDenom_next`, `Risch.Rde.normalDenom_no` | `proved` |
| RISCH-28 | The special part, primitive case: `k⟨t⟩ = k[t]` | Bronstein SI-I §6.2 | `Risch.Rde.special_prim`, `Risch.Rde.normalDenom_next_prim_denom` | `proved` |
| RISCH-29 | Degree bound, base case (`D = d/dt`) | Bronstein SI-I Lemma 6.3.1, p.193; RdeBoundDegreeBase, p.199 | `Risch.Rde.boundBase_sound` | `proved` |
| RISCH-30 | SPDE step (bounded, with recovery) | Bronstein SI-I Thm 6.4.1, p.202; SPDE, p.203 | `Risch.Rde.spde_no`, `Risch.Rde.spde_next_bounded`, `Risch.Rde.spde_next_recover`, `Risch.Rde.spdeStage_sound` | `proved` |
| RISCH-31 | No-cancellation cases: leading monomials; NoCancel1, NoCancel2 | Bronstein SI-I Lemma 6.5.1, p.206; PolyRischDENoCancel1–2, pp.208–209 | `Risch.Rde.lead_noCancel1`, `Risch.Rde.lead_noCancel2`, `Risch.Rde.noCancel1_spec`, `Risch.Rde.noCancel2_spec` | `proved` (NoCancel2 departs from the pseudo-code for `δ ≥ 2`; paper-notes) |
| RISCH-32 | Stage forms and their composition | project (ADR 0005 P8, signed off) | `Risch.Rde.Outcome.SoundBounded.bind`, `Risch.Rde.Outcome.Sound.bind` | `proved` |
| RISCH-33 | Parametric problems, stage forms (`PSound`, `PSoundBounded`) and limited integration as a parametric RDE | Bronstein SI-I (7.1), p.217; (7.30), p.245; Cor. 7.2.1, p.247 | `Risch.Rde.limInt_iff_param`, `Risch.Rde.PSound.trans`, `Risch.Rde.PSoundBounded.trans`, `Risch.Rde.intLim_of_limInt` | `proved` |
| RISCH-34 | Parametric normal denominator with `f = 0` (monic `h`) | Bronstein SI-I Thm 7.1.1, p.218; Cor. 7.1.1, p.219; Thm 7.2.1(i), p.246 | `Risch.Rde.limIntNormalDenom_sound`, `Risch.Rde.limInt_valuation_mul_h_le_one` | `proved` |
| RISCH-35 | Parametric special part (primitive, rational `gᵢ`) and LinearConstraints | Bronstein SI-I p.220; Lemma 7.1.1, p.223 | `Risch.Rde.paramSpecial_prim`, `Risch.Rde.linearConstraints_sound` | `proved` |
| RISCH-36 | The limited-integration degree bound, primitive case | Bronstein SI-I Cor. 7.2.1(ii), p.247; LimitedIntegrateReduce, p.248 | `Risch.Rde.limIntBound_sound`, `Risch.Rde.implicitDeriv_C_natDegree_ge` | `proved` |
| RISCH-37 | Parametric SPDE step and divide-by-`gcd(a, b)` | Bronstein SI-I Thm 7.1.2, p.230; ParSPDE, p.231 | `Risch.Rde.parSpde_sound`, `Risch.Rde.divGcd_sound` | `proved` |
| RISCH-38 | The invariant `b_final = 0` on the limited-integration path (monic witnesses) | project (ADR 0005 P9.8) | `Risch.Rde.invariant_chain`, `Risch.Rde.invariant_run` | `proved` |
| RISCH-39 | The Liouvillian cancellation case with `b = 0`, primitive `t` | Bronstein SI-I pp.241–242, (7.22) | `Risch.Rde.paramLiouvillian_spec`, `Risch.Rde.liouRound`, `Risch.Rde.liouRun_spec`, `Risch.Rde.paramLiouvillian_rowsConst` | `proved` (under `Spans` for the queries made; discharged in P10) |
| RISCH-40 | Level-below answers: checked sound direction, re-encoding (block (7.18)), `W` by `solve`, the constant-field answer | Bronstein SI-I (7.18), p.234 | `Risch.Rde.ParamRdeAns.sound`, `Risch.Rde.reencode_spans`, `Risch.Rde.findW_spec`, `Risch.Rde.constFieldAns_spec`, `Risch.Rde.paramRde_constField` | `proved` |
| RISCH-41 | Parametric base-case degree bound | Bronstein SI-I ParamRdeBoundDegreeBase, p.227 | `Risch.Rde.boundBase_param_sound` | `proved` (not needed on the path; see ADR 0005 P9 status) |
| RISCH-42 | A prefix of a regular tower is regular (needed by `down`, `constantsAlgClosed_MO` at the prefix, and the row-7 induction; ADR 0005 P7.5 L-1, moved into `Risch/` after the P10 design review M-3(d)) | elementary (constants of `T` lift by `Lvl.up`) | `Risch.IsRegularTower.of_snoc`; tests and the converse control in `Test/RegularIff.lean` | `proved` |
| RISCH-43 | IntegratePrimitivePolynomial, the reduction step: with `lc p = Db + c·Dt`, `deg(p − Dq₀) < deg p` | Bronstein SI-I IntegratePrimitivePolynomial, p.158; proof of Thm 5.8.1, p.158 | `Risch.Rde.ipp_next`; executed in `Test/P10a.lean` | `proved` |
| RISCH-44 | Thm 5.8.1, the "no" exit: LimitedIntegrate(`lc p`, `Dt`) has no solution and `deg p > 0` ⇒ `p` has no elementary integral over `k(t)` (primitive, algebraically closed constants, no new constants) | Bronstein SI-I Thm 5.8.1, (5.12)–(5.13), pp.157–158 | `Risch.Rde.ipp_no` (via `Risch.reduced_integral_form`); `Risch.Rde.natDegree_eq_zero_of_isSpecialPoly_prim`, `Risch.Rde.eq_algebraMap_num_of_isReducedElt_prim` (`S = k`, Thm 5.1.1, p.130) | `proved` |
| RISCH-45 | Subtracting a derivative or a constant multiple of a logarithmic derivative preserves elementary integrability; an elementary tower extends by a logarithm | elementary (Def. 5.1.4, p.133) | `Risch.hasElemAny_sub_deriv`, `Risch.hasElemAny_sub_logDeriv`, `Risch.hasElemAny_add_logDeriv`, `Risch.ElementaryTower.snocLog`, `Risch.IsElementaryOver.map` | `proved` |
| RISCH-46 | `down`: for `t` elementary over `k` (a regular log or exp step), `f ∈ k` is elementary over `k(t)` iff over `k` | Bronstein SI-I p.136 (stated without proof); proof via H3 (Rosenlicht 1972 §5, pp.969–970) | `Risch.down_iff` (models `MO C m`), `Risch.hasElemAny_up`, `Risch.hasElemAny_down_log`, `Risch.hasElemAny_down_exp`, `Risch.exists_const_preimage` | `proved` |
| RISCH-47 | Base change of the Rothstein–Trager resultant and of the residue exit's test along an injective differential ring hom | design (ADR 0005 P10 review M-2) | `Risch.implicitDeriv_map`, `Risch.monoRTResultant_map`, `Risch.monicConstCoeffs_map_iff` | `proved` |
| RISCH-48 | The kernel of a constant matrix is spanned by constant vectors; `W` exists on honest data | Bronstein SI-I Lemma 7.1.2 context, p.225 (ConstantSystem); design (ADR 0005 P10 review M-1) | `Risch.Linear.kernel_mem_subfield`, `Risch.Rde.findW_inl`, `Risch.Rde.exists_W`; hypothesis `hA` load-bearing (`Test/P10a.lean`) | `proved` |
| RISCH-49 | Array-based elimination equal to P6's closure-based `kernel`, `solve`, `constantSystem` | design (ADR 0005 P10a.1) | `Risch.Linear.kernelArr_eq`, `Risch.Linear.solveArr_eq`, `Risch.Linear.constantSystemArr_eq`, `Risch.Linear.csStepArr_eq`, `Risch.Linear.csAuxArr_eq`; timing `Test/ArrayTiming.lean`, `scripts/array_timing.py` | `proved` |
| RISCH-50 | The executable witnesses and stages on `Lvl n` (CompPoly) transfer to the model along a differential ring hom: check transfer (A1–A3, A5, A8, A10, A11, A17, A24) and computation agreement (A0, A4, A6, A7, A9, A12–A16, A18–A23, A25) | design (ADR 0005 P10b, Appendix H v5; review M-3 for the rescaled A3/A5) | `Risch.Run.pm_polyDM`, `Risch.Run.GcdEvX.check_map`, `Risch.Run.SplitEvX.check_map`, `Risch.Run.ParamNormalDenomEvX.checkLI_map`, `Risch.Run.ndNextX_agree`, `Risch.Run.linConsCheckX_map`, `Risch.Run.linRowsX_agree`, `Risch.Run.limIntBoundX_agree`, `Risch.Run.LIStepX.valid_map`, `Risch.Run.LIStepX.apply_agree`, `Risch.Run.divQCheckX_map`, `Risch.Run.spdeQCheckX_map`, `Risch.Run.spdeNextQ_agree`, `Risch.Run.kernel_map`, `Risch.Run.solve_map`, `Risch.Run.constantSystem_map`, `Risch.Run.liouInitX_agree`, `Risch.Run.ParamRdeAns.check_map_iff`, `Risch.Run.LStateX.next_agree`, `Risch.Run.liouRunX_agree`, `Risch.Run.liouQueriesX_agree`, `Risch.Run.oracleL_spec`, `Risch.Run.junkAns_check_iff`, `Risch.Run.LStateX.toOut_agree`, `Risch.Run.reencodeX_agree`, `Risch.Run.findW_agree`, `Risch.Run.constFieldAns_map`, `Risch.Run.hermiteReduceM_map`, `Risch.Run.ippCheckX_map`, `Risch.Run.ippNextX_agree` | `proved` |
| RISCH-51 | The composite chain: P9's stage lemmas composed into `reencode_spans`'s `hsound` and `findW_inl`'s `hvec` | design (ADR 0005 P10b review M-2) | `Risch.Run.chain_sound`, `Risch.Run.chain_hsound`, `Risch.Run.chain_hvec` | `proved` |
| RISCH-52 | **Row 7 on `Lvl`**: the executable level-below answer, when it succeeds, passes `Check` and spans in every model | Bronstein SI-I (7.18), p.234; design (ADR 0005 P10b review H-1) | `Risch.Run.pipeline_spec`, `Risch.Run.paramAns_spec` | `proved` (conditional on success; totality `paramAns_isSome` is P10c) |
| RISCH-53 | The model hypotheses at level `n + 1` (`t` not a derivative, no new constants, algebraically closed constants) | design (ADR 0005 P10b review L-3) | `Risch.Run.MO_log_not_deriv`, `Risch.Run.MO_log_noNewConstants`, `Risch.Run.MO_exp_noNewConstants`, `Risch.Run.MO_constantsAlgClosed` | `proved` |
| RISCH-54 | LimitedIntegrate on `Lvl n` through `paramAns`: `fail` iff `paramAns` fails; its "no" is sound in every model | Bronstein SI-I Cor. 7.2.1, p.247 | `Risch.Run.limitedIntegrateX_fail`, `Risch.Run.limitedIntegrateX_no` | `proved` |
| RISCH-55 | The executable Rothstein–Trager resultant in a monomial extension (fixed sizes, interpolation) is `monoRTResultant` | Bronstein SI-I Thm 5.6.1, p.149 (the resultant); design (ADR 0005 P10 review M-2, F1) | `Risch.Run.toPoly_rtResultantM`, `Risch.Run.natDegree_monoRTResultant_le`, `Risch.Run.natDegree_rtPoly` | `proved` |
| RISCH-56 | The residue exit's inputs on the model, normalized; the IPP entry | design (ADR 0005 P10b review M-3) | `Risch.Run.rm_num_denom_of_isReduced`, `Risch.Run.residueInputsX_spec`, `Risch.Run.ippEntryX_some` | `proved` |
| RISCH-57 | S14′: the positive certificate on `Lvl n` (rational logs and trace-form root sums), sound over the distinct roots in every model or realization; power sums by Newton and Vieta; lifting | design (ADR 0005 P10, Q1; review M-1, L-3, M-3 (c)) | `Risch.checkTowerIntegral_sound_gen`, `Risch.checkTowerIntegral_sound`, `Risch.contrib_sound`, `Risch.emb_logTerm`, `Risch.checkTowerIntegral_up`, `Risch.Run.contribG_sound`, `Risch.Run.powerSumsQ_spec`, `Risch.Run.esymmQ_eq` | `proved` |
| RISCH-58 | **`risch_sound`** on regular towers: `integral` by the checked S14′ certificate; `notElementary` by the residue exit (Thm 5.6.1(ii)), IPP's no (Thm 5.8.1) and `down`, in every model, then every realization | Bronstein SI-I Thm 5.6.1(ii), p.149; Thm 5.8.1, p.158; p.136 (`down`); design (ADR 0005 P0, P7.5 §9) | `Risch.risch_sound`, `Risch.integral_holds`, `Risch.Run.runX_no`, `Risch.Run.stepRunG_no`, `Risch.Run.logStage_no`, `Risch.Run.logStage_ok`, `Risch.Run.ippLoop_spec` | `proved` (totality is P10c) |
| RISCH-59 | F-1: the LinearConstraints and divide-by-`g` rows (7.8) reduced to constant coefficients by ConstantSystem, with the same constant solutions; a homogeneous system stays homogeneous; executable agreement | Bronstein SI-I Lemma 7.1.1, p.223; p.224 ("we need to reduce it to an equivalent system with coefficients in Const(k)"); Lemma 7.1.2, pp.224–225 | `Risch.Linear.constantSystem_rhs_zero`, `Risch.Run.ChainEv.consRows_const`, `Risch.Run.ChainEv.consRows_iff`, `Risch.Run.ChainEv.rows_iff`, `Risch.Run.consRowsX_map` | `proved` |
| RISCH-60 | O3: elimination with the constant matrix over `ℚ` (right-hand side in `K`), on a rational witness checked entrywise; agreement with the array `solve` for any reader | design (ADR 0005 P10c status 2, O3) | `Risch.Linear.solveArrQ_map`, `Risch.Linear.solveArrQ_eq`, `Risch.Linear.solveSel_eq`, `Risch.Linear.ratWitnessOk_toMatrix` | `proved` |
| RISCH-61 | O4: re-encoding a parametric RDE answer by the kernel of its constant matrix preserves `Check` and `Spans` (constant selector `P·V = I`); the executable step, in any model | design (ADR 0005 P10c status 2, O4); the answer form is Bronstein SI-I p.217 (7.1) | `Risch.Run.reduceAns_check`, `Risch.Run.reduceAns_spans`, `Risch.Run.reduceAns_map`, `Risch.Run.reduceX_spec`, `Risch.Run.deriv_ratCast` | `proved` |
| RISCH-62 | The level reader `lvlToRat`: it reads every rational, and a read rational is the element | design (ADR 0005 P10c status 7, Appendix I v2 §1; M-4, L-4) | `Risch.Run.lvlToRat_ratCast`, `Risch.Run.lvlToRat_sound` | `proved` |
| RISCH-63 | LimitedIntegrate's `sol` is a solution: the elimination output is constant (M-1) | Bronstein SI-I Cor. 7.2.1, p.247; design (ADR 0005 P10c status 7, Appendix I v2 §7) | `Risch.Run.solveArrQ_inl_mem`, `Risch.Run.liSolve_const`, `Risch.Run.limitedIntegrateX_sol` | `proved` |
| RISCH-64 | Rows 1–4 of the failure-site table: the level-below answer always exists on regular log towers; LimitedIntegrate never fails; the IPP loop never fails (the degree drops) | Bronstein SI-I (7.18), p.234; Cor. 7.2.1, p.247; IntegratePrimitivePolynomial, p.158; design (ADR 0005 P10b Appendix H v5; P10c Appendix I v2 §8) | `Risch.Run.paramAns_isSome`, `Risch.Run.limitedIntegrateX_ne_fail`, `Risch.Run.ippLoop_ne_err` (via `Risch.Run.ippLoop_ne_err_of`, `Risch.Run.ippNextX_natDegree_lt`) | `proved` |
| RISCH-65 | Producer correctness for the pipeline's witnesses: extended Euclid, squarefree splitting, normal denominators, the Liouvillian chain, the answer rows | design (ADR 0005 P10c status 8, row 1) | `Risch.Run.xgcdUFuel_spec`, `Risch.Run.gcdWit_check`, `Risch.Run.gcdWit_monic`, `Risch.Run.squarefree_div_gcd_derivative`, `Risch.Run.dvd_div_gcd_derivative`, `Risch.Run.isNormalPoly_of_squarefree_prim`, `Risch.Run.splitWit_check`, `Risch.Run.lcmX_spec`, `Risch.Run.ndWit_checkLI`, `Risch.Run.pipeData_linCons`, `Risch.Run.stepsWit_spec`, `Risch.Run.pipeData_checks`, `Risch.Run.liouRunX_isSome`, `Risch.Run.ansRowsX_map`, `Risch.Run.basisX_map`, `Risch.Run.ChainEv.ansRows_const`, `Risch.Run.pipeline_isSome` | `proved` |
| RISCH-66 | The (b′) producer, dynamic evaluation over `K[z]/(R)`: core 2 (a monic divisor of a rational polynomial is rational); the unit test (checked inverse or checked proper split) never fails on `Lvl n`; core 3, Euclid half (at every root `α` of `R` the gcd evaluates to the monic `gcd(d, a − αB)`); `dynGcd` never fails at the call's shape. **Revised (status 9, revision 1, lead):** `dynGcd_ne_fail` gained `deg a < deg d`, `deg B < deg d` (fuel counterexample `R = z − 1`, `d = t² + 1`, `a = t³`, `B = 0` in `Test/P10cProducer.lean`) | design (ADR 0005 P10c status 7, Appendix I v2 §2–§4; status 9) | `Risch.Run.monic_dvd_toK_rat`, `Risch.Run.unitTest_spec`, `Risch.Run.unitTest_ne_fail`, `Risch.Run.dynRem_spec`, `Risch.Run.dynGcd_spec`, `Risch.Run.dynGcd_split`, `Risch.Run.dynGcd_ne_fail`; generic forms over any field with a complete rational reader `Risch.Run.unitTest_ne_fail_gen`, `Risch.Run.dynGcd_ne_fail_gen` (status 10) | `proved` |
| RISCH-67 | The root sums `rootSumsB`: leaves are monic and multiply to `R`; core 3, leaf form (`S(α) = gcd(d, a − α·Dd)`, monic); core 4 (the output passes `rootOkG`); totality for every monic squarefree nonconstant `R`. **Revised (status 9, revision 1, lead):** `rootSumsB_isSome` gained `deg a < deg d`, `deg B < deg d` | Bronstein SI-I Thm 5.6.1, p.149 (the gcds of (5.8)); design (ADR 0005 P10c Appendix I v2 §4; status 9) | `Risch.Run.rootSumsB_prod`, `Risch.Run.rootSumsB_leaf`, `Risch.Run.rootSumOfS_spec`, `Risch.Run.rootSumsB_root_gcd`, `Risch.Run.rootSumsB_rootOk`, `Risch.Run.rootSumOfS_isSome`, `Risch.Run.rootSumsB_isSome`; generic `Risch.Run.rootSumsB_isSome_gen` | `proved` |
| RISCH-68 | The log part's data and totality: the monic part of `R` is read (`monicConstB`, regularity; level 0); squarefree part and rest; the checked factor list; `R(0) ≠ 0`; `deg d = 0` gives a nonzero constant `R`; the call-site degrees; the rational logs are nonzero; the root sums pass; `logPartB` succeeds for every factor source; the IPP entry accepts a polynomial | design (ADR 0005 P10c status 7, Appendix I v2 §5–§6; M-2, M-4, H-2) | `Risch.Run.readMonic_spec`, `Risch.Run.readMonic_isSome`, `Risch.Run.readMonic_base`, `Risch.Run.monicConstB_of_natDegree_eq_zero`, `Risch.Run.sqfreeQ_spec`, `Risch.Run.restQ_spec`, `Risch.Run.factorsOf_spec`, `Risch.Run.logInputs_den_monic`, `Risch.Run.logInputs_eval_zero`, `Risch.Run.rtResultantM_deg_zero`, `Risch.Run.logInputs_deg_lt`, `Risch.Run.logPartB_logs_ne_zero`, `Risch.Run.logPartB_roots_ok`, `Risch.Run.logPartB_isSome`, `Risch.Run.ippEntryX_isSome`; generic `Risch.Run.logPartB_isSome_gen` | `proved` |
| RISCH-69 | Rothstein–Trager polynomiality over any finite set covering the residues of the poles (and with monic gcds) | Bronstein SI-I Thm 5.6.1, p.149; formula (5.8) | `Risch.rothsteinTrager_sum`, `Risch.rothsteinTrager_sum_normalize` | `proved` |
| RISCH-70 | **M-3 (a):** after the log part the remainder is a polynomial in the model. **Revised (status 9, revision 2, lead):** `logPartB_rem_poly` gained `hreg'` (regularity of the new step; counterexample `log 1`, `f = 1/t` in `Test/P10cProducer.lean`) | Bronstein SI-I Thm 5.6.1, p.149 (via RISCH-69); Thm 5.1.1, p.130 (reduced elements are polynomials, RISCH-44); design (ADR 0005 P10c Appendix I v2 §6; status 9) | `Risch.Run.logPartB_rem_poly`; generic `Risch.Run.logRem_mem_range_gen` (via `Risch.Run.psiF_contribG_leaf`, `Risch.Run.psiF_logTerm`) | `proved` |
| RISCH-71 | The stages before IPP never fail on regular log towers (rows 5–8, every factor source); level 0 answers neither `no` nor `err` (M-3 (e), in `C(x)`) | design (ADR 0005 P10c Appendix I v2 §8) | `Risch.Run.logStage_ne_err`, `Risch.Run.logStage_base_ok`, `Risch.Run.constantsAlgClosed_zero` | `proved` |
| RISCH-72 | The run never answers `internalError` or `notYetImplemented` on regular log towers | design (ADR 0005 P10c Appendix I v2 §8) | `Risch.Run.runX_total` (via `Risch.Run.stepRunG_total`); exp steps `Risch.Run.runX_exp` | `proved` |
| RISCH-73 | Certificate completeness: the run's own `int` answer passes S14′ (no log-tower or regularity hypothesis, L-4) | Bronstein SI-I IntegratePrimitivePolynomial, p.158 (the identity `p = Dq + a₀`); design (ADR 0005 P10c Appendix I v2 §8, row 10) | `Risch.Run.runX_int_check` (via `Risch.Run.eq_of_ippEntryX`, `Risch.Run.ippLoop_done_eq`, `Risch.Run.logStage_ok_eq`, `Risch.Run.deriv_polyIntQ`) | `proved` |
| RISCH-74 | **Headlines for log towers:** `risch` never answers `unknown` on regular log towers; realizations exist, every answer holds in every realization, and `unknown` never occurs | design (ADR 0005 P0, review M-1, as signed off); composition of RISCH-58, RISCH-72, RISCH-73 and TOW-5 | `Risch.risch_ne_unknown_of_logTower`, `Risch.risch_correct_logTower` | `proved` |
| RISCH-18 | Rothstein–Trager in `k(t)` (Thm 5.6.1(i)–(ii), formula (5.8)), algebraically closed constants | Bronstein SI-I pp.149–150 | `Risch.rothsteinTrager_monomial` | `proved` |
| RISCH-19 | Integration of reduced elements | Bronstein SI-I Thm 5.7.1, p.155 | `Risch.reduced_integral_form` | `proved` |

**Dependency order.** RISCH-5 is the recursion point: solving the RDE in `K`
may itself require integration in `K`, so the termination proof must be
structured by tower height, not by a naive recursive call. This is the main
proof-engineering risk in Phase 3.

---

## 6. Certificates (`Risch/Certificate/`)

| ID | Statement | Source | Lean name | Status |
|---|---|---|---|---|
| CERT-1 | Positive certificate: `F` with `D F = f` | design | planned name IntegralCertificate, not created: on towers `Risch.TowerIntegralCert` (S14′: `v`, rational logs, root sums); over `ℚ(x)` `Risch.IntegralCert` (RAT-10) | `superseded` → RISCH-57; → RAT-10 |
| CERT-2 | Negative certificate language (degree violation, residue obstruction, RDE obstruction) | design | `Risch.NonElementaryCertificate` (planned). Not superseded: negatives are proved about the reference run (RISCH-58), and certificates are a post-exit milestone (ADR 0005 P7.5 §8–9) | `todo` (post-exit) |
| CERT-3 | Checker is total and decidable | design | planned name check, not created: `Risch.checkTowerIntegral` and `Risch.checkIntegral` are `Bool`-valued functions, total by construction | `superseded` → RISCH-57; → RAT-10 |
| CERT-4 | **Soundness:** `check c = true →` the corresponding mathematical statement | design | planned name check_sound, not created: `Risch.checkTowerIntegral_sound_gen` (every model or realization), `Risch.checkIntegral_sound` | `superseded` → RISCH-57; → RAT-10 |
| CERT-5 | Checker size and axiom audit documented | design | — | `todo` |

---

## 7. Headline examples (`Risch/Examples/`)

| ID | Statement | Source | Lean name | Status |
|---|---|---|---|---|
| EX-1 | `∫ exp(-x²) dx` is not elementary (H6: same-constants meaning, any `C` of characteristic 0; H6′ on the model; closed corollary at `AlgebraicClosure ℚ`); plain meaning, new constants allowed, at `C = AlgebraicClosure ℚ` (H6c, from H6′, H7 and H8) | Rosenlicht 1972 §6, p.971; Conrad Ex. 4.6 | `Risch.gaussian_not_elementary`, `Risch.gaussian_not_elementary_model`, `Risch.gaussian_not_elementary_algebraicClosure_sameConstants`; H6c `Risch.gaussian_not_elementary_algebraicClosure` (via `Risch.gaussian_not_elementary_model_anyConstants`, `Risch.constantsAlgClosed_gaussianModel`, `Risch.gaussianModel_mem_range_of_deriv_eq_zero`); the RDE `Risch.not_exists_deriv_add_mul_neg_two_X_eq_one` | `proved` |
| EX-2 | `∫ exp(x)/x dx` is not elementary | Bronstein SI-I Example 6.1.1, p.186; Rosenlicht 1972 §6, p.971; Conrad Ex. 4.7, p.10 | `Risch.exp_div_x_not_elementary` | `todo` |
| EX-3 | `∫ sin(x)/x dx` is not elementary | standard, via `exp(ix)` | `Risch.sin_div_x_not_elementary` | `todo` |
| EX-4 | `∫ 1/log(x) dx` is not elementary (`li(x)`) | standard | planned name inv_log_not_elementary, not created: `Risch.li_not_elementary` | `superseded` → RISCH-20 |
| EX-5 | `∫ x exp(x) dx = (x-1) exp(x)` | elementary | `Risch.example_poly_exp` | `todo` |
| EX-6 | `∫ dx/(x²-2)` needs `√2` (algebraic residue) | `notes/formal-spec.md` §3.3 | planned name example_algebraic_residue, not created: `integrateRational` answers `needsAlgebraicExtension (1 − 8z²)` with a proved meaning (RAT-9; `Risch.integrateRational_sound`), tests `Test/Integrate.lean` and `Test/LogResultant.lean` (`logResultant_one_div`, `1 − 8z²` does not split); on towers `risch` answers `integral` with a root sum over `1 − 8z²` (`Test/P10bPath.lean`) | `superseded` → RAT-9; → RAT-9b |
| EX-7 | `2x/(x² − 2) = logDeriv (x² − 2)` in `ℚ(x)`, i.e. `∫ 2x/(x² − 2) = log(x² − 2)` (statement signed off 2026-10-29) | ADR 0003 §6 toy example | `Risch.RationalExamples.integral_two_x_div` (`Risch/Examples/Positive.lean`) | `proved` |
| EX-8 | `1/(x³ + x) = logDeriv x − ½ logDeriv (x² + 1)` (corpus B-2.1.3; signed off 2026-10-29) | Bronstein SI-I (2.2), p.37 (Example 2.1.1); the corpus's Example 2.1.3, p.38, integrates the same `f` over `ℚ(√−1)`; checked against the page images | `Risch.RationalExamples.integral_B_2_1_3` | `proved` |
| EX-9 | `36/(x⁵ − 2x⁴ − 2x³ + 4x² + x − 2) = ((12x + 6)/(x² − 1))′ + 4 logDeriv (x − 2) − 4 logDeriv (x + 1)` (corpus B-2.5.2; signed off 2026-10-29) | Bronstein SI-I Example 2.5.2, p.53, (2.9), with the roots `α = ±4` of `α² − 16` expanded; checked against the page image | `Risch.RationalExamples.integral_B_2_5_2` | `proved` |

---

## 8. Open mapping questions

These are not lemmas yet; they are places where the literature and the Lean
development may not line up.

1. **Risch 1969 numbering.** The theorem numbers in the 1969 paper are being
   used from memory in this template. Confirm each locator against the PDF
   before marking a row `proved`. *Status 2026-11-03:* the rows that cite Risch 1969 (MON-3, MON-4,
   TOW-2, TOW-3, LIO-6, LIO-7, RISCH-1–RISCH-3, RISCH-5) give section and page locators, and no `proved`
   row rests on Risch 1969 alone (each also cites Bronstein or Rosenlicht). Whether every
   locator was checked against the PDF is not recorded; open until re-checked.
2. **Rosenlicht's regularity.** Rosenlicht works with a slightly different
   notion of elementary extension than Bronstein. The two must be proved
   equivalent, or the project must pick one and state the other as a theorem.
   *Addressed (Phase 2):* the project fixes one definition (`IsElementaryOver`,
   `HasElementaryIntegral`; formal-spec §3.1–§3.2; TOW-1) and proves Liouville's theorem
   (LIO-3b, LIO-3c, following Rosenlicht's argument) and its converse (LIO-4) for it, plus the
   any-constants variant (LIO-9). No equivalence with Rosenlicht's own notion is stated; not
   needed so far.
3. **Algebraic-closed constants.** LIO-3 assumes `C` algebraically closed.
   The executable algorithm over `ℚ` does not. The bridge is a separate
   lemma: residues algebraic over `ℚ` can be adjoined in a finite extension.
   *Resolved (ADR 0005):* the algorithm runs over `ℚ` and its answers are stated in
   the models `MO C n` and in every realization over an algebraically closed `C` of
   characteristic 0 (TOW-5, RISCH-25, RISCH-58, RISCH-74); algebraic residues appear only as
   root sums over `ℚ`-polynomials (S14′, RISCH-57), so no extension is adjoined.
4. **Tower representation.** `IntermediateField` towers are mathematically
   clean but awkward to recurse on. If TOW-4 and RISCH-8 fight the
   representation, switch to a bundled structure and record the change here.
   *Resolved (ADR 0005 S10–S11):* the algorithm uses the inductive `Tower n` with
   `Lvl (n + 1) = Frac (Lvl n)` (TOW-5); `IntermediateField` towers stay in the Liouville
   development (TOW-1), connected by realizations (S12).
5. **The "unknown" case.** RISCH-11 is a theorem about the advertised class,
   not about all inputs. The exact class must be written down before the
   theorem can be stated. *Resolved for log towers (ADR 0005 D7, Q1, Q3; P0):* regular log
   towers, `risch_ne_unknown_of_logTower` (RISCH-74). *Open for exp towers:* `unknown` only when
   the §7.3 parametric logarithmic derivative heuristic fails (`risch_unknown_spec`, P11).
