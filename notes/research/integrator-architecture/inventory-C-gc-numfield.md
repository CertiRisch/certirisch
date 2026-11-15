# Inventory: general-curves and number-field tracks, and what a non-constant base would need

I changed no files and ran no builds. I used grep, `git show`, and reads only. Paths below are relative to `/home/claude/scratch/wt-arch` unless noted.

**Where the drafts are:**
- **ADR 0032:** the file on `main` is identical to `origin/adr32-gc-integrate` (`git diff --stat` was empty). It is signed off as draft v2, but nothing is built and every statement is `sorry`.
- **ADR 0033:** exists only on `origin/numfield-adr` (draft v1, under review).
- **ADR 0026:** no `origin/adr26-constants` branch exists. Its local worktree `~/scratch/wt-spike-interval-arithmetic` is at the reservation commit `44f2b50`. The draft text is only in `~/scratch/adr26/adr-main.md` (v1, not signed off).

---

## 1. ADR 0025 (G1/G2: orders and places). Built on `main`.

**Coefficient types: hard-coded to ℚ. Nothing in the computable layer is parametric.**
- `abbrev PQ := Poly ℚ` (`Risch/GC/Defs.lean:22`).
- `structure Curve where n : ℕ; low : List PQ` (`:72`).
- `Curve.toPoly : Polynomial (Polynomial ℚ)` (`:81`).
- `toPolyK : Polynomial (RatFunc ℚ)` (`:86`).
- `abbrev FF C := AdjoinRoot C.toPolyK` (`:90`).
- `OC C := integralClosure (Polynomial ℚ) (FF C)` (`Places/Defs.lean:173`).
- Residue fields are `Kμ μ := AdjoinRoot (toPoly μ)` with `μ : PQ` (`Places/Series.lean:26`).
- ADR 0025 D1 says so explicitly: "Constants are `ℚ`… `Poly ℚ` (CompPoly)" (`0025…md:78, 196`).
- This contradicts the roadmap's principle "Generic in the base… the computable checkers over a computable field `K`" (`notes/research/general-curves-roadmap.md:26-31`). That principle is not realized in code.

**Already generic (Mathlib side):**
- Round-2 theory, over `{A K L} [CommRing A] [Field K] [Field L] … [IsIntegrallyClosed A]` (`Risch/GC/Round2.lean:147, 359`): `discr_smul_mem_span`, `traceRad`, `Sp`, `smith_traceRad`, `mem_of_local`.
- `σ : x ↦ 1/x` (`sigG`, `Infinity.lean:27,38`, `{k} [Field k]`).
- The Hensel lemmas (`Places/Hensel.lean`).
- `Places/Valuation.lean:54,87` `{K} [Field K]` for the `sigma`/`placeIdeal` construction (but with `C : Curve`, so `FF` is still over ℚ).

**Computed vs witnessed (rule 9c):**
- **Witnesses:**
  - `IrrCert` (`Defs.lean:100`): a prime `q` and Rabin–Bézout pairs. `checkIrrQ` (`:139`) does Rabin mod `q`; `checkIrr C a c` (`:154`) specializes `x = a ∈ ℚ`.
  - `OrderBasis` (`:159`) and `MaxCert` (`:176`), checked by `checkMaxAt` / `checkMax` (`:225`, `:272`). `checkMax` additionally requires the cofactor `w` to be a nonzero constant (`natDegree == 0`).
  - `PlaceW` (`Places/Defs.lean:48`): `x = α + c tᵉ` over `ℚ[z]/(μ)`, truncated `ys`, Hensel root `z0`/`dinv`, uniformizer, and residue generator. Checked by `checkPlace` (`:97`).
  - `FibreW` (`:124`), checked by `checkFibre` (`:133`), with `Σ eᵢ·deg μᵢ/deg π = n`.
- **Computed:** `Curve.atInf` (`Defs.lean:289`), the trace matrix, and the discriminant.

**Theorems provided:**
- `irreducible_of_checkIrr(Q)` (`Irreducible.lean`).
- `span_eq_integralClosure : B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule` (`Maximal.lean:962`).
- `atInf_equiv` (`Infinity.lean`).
- `exists_expansion`: `∃ ε : FF C →+* LaurentSeries (AdjoinRoot μ), IsExpansion …` (`Places/Expansion.lean:216`).
- `place_ideal`: P maximal, lies over `(π)`, `ramificationIdx = e`, `inertiaDeg = deg μ / deg π` (`Places/Ideal.lean:322`).
- `fibre_complete`: every prime over `π` is listed exactly once (`Places/Fibre.lean:235`), via `Ideal.sum_ramification_inertia_eq_finrank`.
- The meanings are purely algebraic over ℚ: no derivation, no realization, no "every embedding". `grep Differential Risch/GC` finds nothing.

---

## 2. ADR 0029 (G3/G4: divisors, `L(D)`, `Pic⁰` reduction). Built on `main`, Amendment 1 included.

**Types (`Risch/GC/Div/Defs.lean`):**
- `phiInf : FF C ≃+* FF C.atInf` (`:31`).
- `InfPlace` = height-one primes of `OC C.atInf` containing `X` (`:35`).
- `Place := HeightOneSpectrum (OC C) ⊕ InfPlace C` (`:39`), with `Place.val` (`:43`).
- `Divisor := Place C →₀ ℤ` (`:48`).
- `LSpace D` (`:51`), `PrincipalRel` (`:54`).
- `Place.IsRational` (`:58`): every `z` is congruent to some `q : ℚ`, i.e. "residue field is ℚ".
- `IsReducedAlong` (`:66`).
- `PlaceIs` (`:79`), `WSupp` (`:85`), `Mults`.
- `LCert` (`:151`): `N, d, S, dexp, hexp, gexp, L, Linf`. The left inverses are `List (List ℚ)`.
- `PCert` (`:280`), `checkRed` (`:338`). `checkRed` requires `(s.placeAt A).μ.natDegree == 1`.
- `L(D)` is a ℚ-space: `LSub : Submodule ℚ (FF C)` (`G3b.lean:293`).

**Theorems:**
- `L_basis`: `LSpace C D = Submodule.span ℚ (range basisL) ∧ LinearIndependent ℚ …` (`G3b.lean:921`).
- `L_eq_bot` (`:933`).
- `prin_sound` (`G4a.lean:187`).
- `reduced_unique` and `reduced_principal` (`G4b.lean:190, 212`; both take `Place.IsRational C A`).
- `reduced_of_check` (`:461`).
- `residue_rat` (`G4b.lean:37`): at a rational prime, `v(x) ≤ 1 ⇒ ∃ q : ℚ, v(x − q) < 1`.
- D-S10 `constField_eq_rat` (`G4c.lean:52`): a rational place gives `IsAlgebraic ℚ z → ∃ q, z = q`. D-S11 and D-S12 are its certificate forms (`:75, :87`).
- Proof helpers in `Div/Key.lean:43-49`: `LocalData` is over a generic field `F` and residue fields `R i`, but `ψ : ℚ[X] →+* F` and `π : ℚ[X]` are fixed. Also `fin_dvd` (`:137`) and `inf_deg` (`:159`).
- `G4b.lean:17` says verbatim: "No Riemann–Roch, no genus, no constants lemma beyond the residue lemma". So there are **no dimension counts and no genus** anywhere in `Risch/GC` (grep confirms).

---

## 3. ADR 0031 (G0-F: genus 0 by parametrization). Signed off as draft v3, docs-only.

I read only the section list (`0031…md:84-300`; `checkParamF`, `checkG0F`, `runG0F` appear in the tests at `:1197-1248`). I did not read its statements in detail, so I make no specific claims about them (unverified).

---

## 4. ADR 0032 (GI1–GI4: residue-free integration on general curves). Signed off as v2, unbuilt, all `sorry`.

**Problem data and witnesses** (Appendix A; line numbers are in `notes/decisions/0032-gc-residue-free.md`):
- **Problem data:** `GInput {C : Curve; num : List PQ; den : PQ}` (`~736`). The integrand is in `ℚ(x)[y]`.
- **Witnesses:** `GCert` (`~764`). Its fields:
  - `a : ℚ`, `irr`, `B`, `mc`, `Bi`, `mci`, `s : WSupp`;
  - `A` (the rational place);
  - `cov : CoverW`: `A·f + Bc·f_y = Π πₖ^{exₖ}` lists the bad primes;
  - `dw : DerivW`, `g`, `hw : HermW`;
  - `k`, `Q` (nilpotency);
  - `qs`, `lc`, `lin`.
- **Computed:** `dInf` (`~838`, `D∞` from `ordInf`).

**The derivation is d/dx by construction:**
- `ldx u := u.map CPolynomial.derivative` (`~652`).
- `checkDeriv` (`~674`) builds `bᵢ′` from `y′ = −f_x/f_y` and `∂ₓ` of the ℚ[x] coefficients. This is valid only if `x′ = 1` and the coefficients are constants.

**Realization `GReal`** (`~921`):
- Fields: `x y : L`, `x_deriv : x′ = 1`, `curve`, `const`, `constants : z′ = 0 → z ∈ range Ck`, `gen : adjoin Ck {x,y} = ⊤`.
- Ambient assumptions: `[IsAlgClosed Ck] [CharZero Ck]`.
- `GResult.Holds`: `integral` means `gVal = (antider c)′`; `notElementary` means `¬ HasElementaryIntegralAnyConstants L gVal`.

**Statements:**

| name | shape | where |
|---|---|---|
| GI-S1 `checkCurveG_absIrr` | `Irreducible (C.toPoly.map (… RatFunc Ck))`, i.e. absolute irreducibility from D-S10–12 | `~973` |
| GI-S2 `GReal.deriv_bL` | the derivative matrix holds in every realization | |
| GI-S3 `GReal.herm_sound` | `gVal = (eVal h)′ + eVal r` in every realization | |
| GI-S4 `residueFree_algebraic` | `checkNil` + `checkResInf` + `HasElementaryIntegralAnyConstants L r → ∃ v : L, v′ = r` | `~994` |
| GI-S5 `antideriv_bound` | `v = a + Σ cs·eVal(wElt)` with `a, cs ∈ Ck`, using `L(D∞)` | `~1003` |
| GI-S6 `checkLinG_incons_sound` | an inconsistency vector excludes every `Ck`-combination | |
| GI-S7 `rischGC_sound` | every answer holds in every realization | |
| GI-S8 `rischGC_refused_iff` | 7 ordered refusals | |
| GI-S9 `exists_gReal` | non-vacuity, over every algebraically closed `Ck` of char 0 | `~1054` |
| GI-S10 `rischGC_consistent` | two producers never disagree | |

**Planned proof assumptions** (ADR §Statements, proof sketches):
- **GI-S4:**
  - Places in the realization are ring homs `φ_p : L → Ck⸨t⸩` "compatible with the derivation". Generic places are Hensel roots over `α ∈ Ck`; witnessed places are G2 expansions composed with `θ ↦ θⱼ ∈ Ck`.
  - It uses `Laurent.res_deriv` and `res_logDeriv` (`Risch/Hyp/Laurent.lean:114,129`). These are over `C⸨X⸩` with `ld` = the formal d/dX, so the coefficients are constants.
  - The last step, "no zeros or poles ⇒ constant", runs through `χ_w ∈ Ck(x)[Z]` whose coefficients have no poles in `Ck ∪ {∞}`.
- **GI-S5** (route (a)): generalize `Key` from `ℚ[X]` to `K[X]`, applied at `K = Ck`.
- **Decision 5:** `ord_P(r dx) = ord_P G − e_P + (e_P − 1)` uses `dx` with `x` the uniformizing coordinate.
- **Decision 6:** the residue at ∞ uses `t = c·sᵉ`.

---

## 5. ADRs 0012 and 0021: constant fields at level 0. Built.

**Part R (generic towers):**
- `levelDataK (K) [Field K] [DecidableEq K] [CharZero K]` (`Risch/Tower/Level.lean:40`).
- `abbrev LvlK K n` (`:52`); `Lvl := LvlK ℚ` (`:63`).
- ADR 0012 decision 2: "No new class: `LvlK` asks only `[Field K] [DecidableEq K] [CharZero K]`" (`0012…md:~215`).

**Fields:**
- `abbrev QF d := QuadraticAlgebra ℚ d 0` (`Risch/Const/Quadratic.lean:30`).
- `abbrev BQ a b := QuadraticAlgebra (QF a) ⟨b,0⟩ 0` (`Biquadratic.lean:34`).
- `BQ.lift` (`:101`).
- `checkSplit` (`:123`): degree-1 primes, `ℚ_p` embedding.

**K0:** `deriv_eq_zero_of_isAlgebraic : IsAlgebraic ℚ a → a′ = 0` in any char-0 differential field (`Quadratic.lean:42`).

**G0K over K** (`Risch/G0K/Defs.lean`):
- `G0KInput` (`:51`): radicand `a : Lvl 0` (rational, so every embedding gives the same problem); `coord`, `f : LvlK K 0`.
- `OrigRealizationK` (`:134`): `ρ ev : LvlK K 0 →+* L`, `x_deriv : (ev x)′ = 1`, `agree : ρ (const c) = ev (const c)`, `constants`, `gen`.
- Embeddings are not a parameter. ADR 0012 decision 4: K0 forces `ρ(K) ⊆ C`, so quantifying over realizations quantifies over embeddings.
- K1 `rischG0K_sound [Algebra.IsAlgebraic ℚ K]` (`Answer.lean:165`).
- K2 `exists_origRealizationK … (σ : K →+* C)`: one realization per embedding, `R.ρ (const c) = algebraMap C L (σ c)` (`Exists.lean:108`).

---

## 6. ADR 0033 (general number fields `NF P`). Draft v1 on `origin/numfield-adr`.

- **N1:** `ZCert`, `checkIrrZ m c` (multi-prime degree patterns plus Zassenhaus under the Mignotte bound). S1 `irreducible_of_checkIrrZ : Irreducible (toPoly m)`, where `m : PQ`, i.e. over ℚ only.
- **N2:**
  - `nfParams m h : ExtensionParams ℚ`; `def NF P := Ext P` (CompPoly).
  - `NF.inv` via `normXgcd`. The Fermat `Inv` of `Ext` is hidden: over ℚ it returns 1.
  - `NF.instField [Fact (Irreducible P.poly)]`, `NF.charZero`.
  - `checkInv x y := x*y == 1`: a kernel-side inverse witness.
- **Statements:**
  - S2a `fact_irreducible_of_checkIrrZ`.
  - S2b `eq_inv_of_checkInv`.
  - S2c `isRoot_emb (σ : NF P →+* ℂ)`.
  - S2d `existsUnique_emb`.
  - S2e `card_emb : Nat.card (NF P →+* ℂ) = P.d`: the non-vacuity of "every embedding".
  - S2f `deriv_algebraMap_eq_zero`.
  - S2g `ConstCoords (NF P)`, `dim = d`.
- **N3:** `checkIrrQZ g c z := checkIrrQ g c || z.any (checkIrrZ g)`. `PlaceW` gains `πZ μZ : Option ZCert := none` (ADR 0025 Amendment 2). Trial branch `numfield-trial`: 66 proof lines in 11 GC files.
- **Out of scope:** N4 (towers over `NF P`, `LvlK (NF P)`) and N5 (ℚ_p embeddings). Stop trigger T5 checks that `NF P` is usable as `LvlK`'s `K`.
- "No realization (ADR 0012's `ρ`) appears in N1–N3" (`0033 §Non-vacuity`).

---

## 7. ADR 0026 (transcendental constants). Draft v1, local only (`~/scratch/adr26/adr-main.md`).

**This is not a constant-field interface.**
- Constants such as `log 2` and `e` are **derivative-0 tower steps over ℚ**, found by `decideC`/`visitOrderC` (Decision 1).
- **Meaning is a specialization, not an embedding** (KC1 `walkC_sound`): a ring hom `ψ` from a D-closed subring of the formal tower to `L`, with `X′ = 1` and char 0, compatible with `D`. There is no regularity or transcendence assumption: "ψ(c) = Lg 2, whatever Lg 2 is."
- An interval layer (`evalI`, `checkReal`, I-a…I-h) certifies real-only side conditions.
- Non-vacuity requires the run check `famOK` (KC6). `integral` only: no `notElementary`.

---

## Constant-field interface as it exists today

There is no single class. The de-facto interface is a stack of typeclasses plus per-field lemmas:

1. **Computation:** `[Field K] [DecidableEq K] [CharZero K]`. This is all `LvlK`/`TowerK`/`G0K` require (`Level.lean:40,52`). Zero test is `DecidableEq`. Inverse is the `Field` instance. In NF, kernel-side code must use `checkInv` witnesses instead.
2. **ℚ-coordinates:** `class ConstCoords (K) [Field K]` (`Risch/TowerK/Check.lean:117`). Verbatim:
   ```lean
   class ConstCoords (K : Type) [Field K] where
     dim : ℕ
     coords : K → Fin dim → ℚ
     coords_add : ∀ a b, coords (a + b) = coords a + coords b
     coords_ratMul : ∀ (q : ℚ) (a : K), coords ((q : K) * a) = q • coords a
     coords_eq_zero : ∀ a, coords a = 0 → a = 0
   ```
   - Instances: ℚ (`:124`), `QF d` (`:131`), `BQ a b` (`Biquadratic.lean:83`); `NF P` is planned (S2g).
   - It gives `Algebra.IsAlgebraic ℚ K` via `constCoords_isAlgebraic` (`Risch/TowerK/Algebraic.lean:16`).
   - It feeds `flatQK`/`spanQK`, the structure-theorem ℚ-span checks.
3. **Constancy:** `[Algebra.IsAlgebraic ℚ K]` plus K0 `deriv_eq_zero_of_isAlgebraic`. Constants of `K` are automatically constants in any realization.
4. **Embeddings:** never a parameter. Meanings quantify over realizations `ρ : LvlK K 0 →+* L`, which K0 pins to an embedding `K → C`. Non-vacuity is per embedding: K2 `σ : K →+* C` for any algebraically closed char-0 `C`, and S2e counts embeddings into ℂ.
5. **Not in any interface:**
   - Factorization or irreducibility over `K` (`checkIrrQ`/`checkIrrZ` take only `PQ` over ℚ).
   - Conjugates or a Galois action.
   - Primes and reduction mod p of `K`: `checkSplit` exists for BQ only.

---

## General-curve work: what carries over to a non-constant base, what does not, and what ADR 0032 should expose

**Structural blocker.** Every computable GC definition is monomorphic in ℚ: `PQ`, `Curve.low`, `IrrCert`/Rabin over `ZMod q`, `MaxCert`, `PlaceW`, `LCert` left inverses in `ℚ`, `resCoords : List ℚ`. Every Mathlib-side meaning is over `RatFunc ℚ` / `Polynomial ℚ`. A curve `F(t, y)` over `K(t)` with `K = ℚ(x)` or `ℚ(x)(eˣ)` would need `Curve`/`FF`/`OC` re-parametrized over `K[t]`, with `K` a computable field such as `LvlK ℚ n`, which already has `Field`/`DecidableEq`/`CharZero`. This is a Part-R-style refactor of `Risch/GC`, comparable to ADR 0012's, but nothing has measured its cost.

**Would survive (algebraic, base-agnostic in the mathematics):**
- **Round-2 maximality theory:** already generic in `A K L` (`Round2.lean`). The checker `checkMaxAt` is arithmetic in `A[y]`, given exact division/remainder in `A = K[t]`.
- **Fibre completeness:** via `Ideal.sum_ramification_inertia_eq_finrank` (Dedekind and finite over `K[t]`).
- **Valuation bridge and `Key.LocalData`:** `F` and the residue fields are already generic; 0032's route (a) plans to generalize `ψ, π` to `K[X]`.
- **Divisors, `LSpace`, `PrincipalRel`, `prin_sound`, Hess `L(D)`:** these are stated with places as height-one primes. The `L(D)` span would be over `K` (the constant field of the base) rather than ℚ: `L_basis` currently says `Submodule.span ℚ`.
- **The Hermite certificate shape** (`E·bᵢ′ = Σ Mᵢₖbₖ`, `g = h′ + r`, `checkNil`): algebraic identities in `FF`. But see `ldx` below.

**Depends on the base being a constant field (ℚ or ℚ-bar):**
- **`checkIrr`:** specializes `x = a ∈ ℚ` and reduces mod a prime `q` (`Defs.lean:139-154`). Over `K(t)` this needs a specialization of the base's own transcendentals plus Hilbert irreducibility, or a different certificate.
- **`checkIrrQ`/`checkIrrZ` for `π` and `μ`:** fibres over `K[t]` need irreducibility of `π ∈ K[t]` and residue fields `K[z]/(μ)` with `K` non-constant. Neither certificate covers this.
- **Places:** the residue fields `Kμ` would be finite over `K`, not over ℚ.
- **`Place.IsRational`, `residue_rat`, D-S10–12 `constField_eq_rat` (`IsAlgebraic ℚ z → ∃ q : ℚ`), and `checkRed`'s `deg μ = 1`:** all name ℚ as the residue and constant field. Over `K(t)` the right statement is "constant field of `FF` is exactly `K`". GI-S1 (absolute irreducibility via `IsAlgClosed Ck`) would become "`f` irreducible over `K̄(t)`", where `K̄` is the algebraic closure of `K`, not a field of constants.
- **`checkDeriv` / `ldx`:** `ldx := map derivative` encodes `t′ = 1` and constant coefficients. Over `K(t)` with `t` a monomial, the derivation acts on coefficients too (`κ_D` plus `t′·∂_t`). The derivative matrix must be checked against the tower's `D`, as `TowerK.D` does for `LvlK`.
- **GI-S4's residue argument:**
  - `Laurent.res_deriv` / `res_logDeriv` assume `ld` = formal d/dX over constant coefficients.
  - The step "χ_w has no poles in `Ck ∪ {∞}` ⇒ constant coefficients" uses that the base is `Ck(x)` with `x′ = 1` and that pole-free means constant.
  - In Bronstein 1990's `k(θ, y)`, residues at places over `p ∈ k[θ]` are elements of `k[θ]/(p)` (the τ_p values), not constants. Pole-free elements of `k(θ)` are in `k`, not in the constants, so the conclusion becomes a sub-problem in `k`.
  - Decisions 5–6 (the `ord_P(r dx)` arithmetic, the residue at ∞ via `t = c·sᵉ`) are likewise specific to `dx` with `x′ = 1`.
- **GI-S5 / `D∞`:** Trager's Lemma 3 at ∞ (`v_p u′ = v_p u + r`) assumes `x′ = 1`. For a primitive or exponential `θ` the order shift at ∞ differs (Bronstein's δ(θ)). The `L(D∞)` ansatz with `cs ∈ Ck` becomes coefficients in `k` satisfying a sub-problem.
- **GReal:** `x_deriv : x′ = 1`, `[IsAlgClosed Ck]`, `gen : adjoin Ck {x, y} = ⊤`. All assume a curve over constants.
- **No genus or Riemann–Roch counts exist in code** (`G4b.lean:17`), so nothing there needs porting. G5's reduction mod p is deferred.

**What ADR 0032 could expose to be reusable by a generic integrator** (this is my reading; ADR 0032 states none of it):
- The Hermite step as a statement relative to an arbitrary derivation on the base, with the derivative matrix checked against a supplied `D` on `A[y]`, instead of hard-wiring `ldx`.
- The finite-residue condition as a per-place statement (`ord_P(r) ≥ −e_P + 1`, or residue = 0 at P), separate from the "residue ⇒ constant" consequence. The latter is where Bronstein 1990 recurses into `k`.
- GI-S4 split into "Liouville ⇒ `Σ cᵢ ord_P(uᵢ) = res_P` per place" and the constant-base closing step.
- The bound (GI-S5) stated with the coefficient field of the ansatz as a parameter.
- `Key`'s `K[X]` generalization (route (a)) done in a form that admits `K` non-constant.
- Exact constant field stated as "constant field = `K`" rather than "= ℚ".
