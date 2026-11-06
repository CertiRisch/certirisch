# Notes on the sources (for the paper)

Points where a source is imprecise, or where the formalization had to make an implicit
assumption explicit. Citations use the printed page numbers of the edition listed in
`sources/SOURCES.md`.

## Bronstein, *Symbolic Integration I* (2nd ed.)

- **Lemma 5.6.2 (p.148) silently identifies `Const(k(t))` with `Const(k)`.** The lemma
  assumes that `Const(k)` is algebraically closed and concludes `residue_p(f) ∈ Const(k)`.
  Its proof applies Thm 5.5.1 to `k(t)`, which gives constants of `k(t)`. The two fields
  agree only when `t` adds no new constants, and §5.6 assumes only that `t` is a monomial
  (p.147; Def. 3.4.1 says nothing about constants). Thm 5.7.1 (p.155), by contrast, works
  with `Const(k(t))` explicitly. The formalization makes the identification a hypothesis,
  `ModelNoNewConstants η`, on `residue_criterion` and `reduced_integral_form` (ADR 0005,
  "P5 status"). It holds in every regular tower.
- **Thm 5.6.1(ii) (p.149) relies on the constant extension of p.146.** The proof of (ii)
  passes from `k` to its algebraic closure and uses Lemma 5.6.2 there. In the form that
  allows new constants, the elementary integral must first be carried from `K` to `C̄K`.
  That is done on p.146, in the corollary of Thm 5.5.2 ("`g ∈ C̄E`, which is an elementary
  extension of `C̄K`"). The formalization proves (ii) with algebraically closed constants
  (`residue_criterion`, hypothesis `ConstantsAlgClosed k`, ADR 0005 decision A). The
  general form, which needs this constant-extension step, is an optional later task.
- Thm 5.3.1 (pp.138–139): the formalization drops the clause `μ(g) < μ(f)` (not used
  later) and keeps the polynomial part in `h` (ADR 0005, "P4 status").
- **Degree bound in the exponential case asks for an element, not a radical.**
  RdeBoundDegreeExp (p.200) needs to know whether `α = m·Dθ/θ + Dz/z` with `z ∈ k*` (element
  form). The parametric logarithmic derivative problem of §7.3 ((7.37), p.250) allows any
  nonzero integer multiple, i.e. logarithmic derivatives of radicals. That is the form the
  heuristic (p.253) addresses: its specification is `nf = Dv/v + m·Dθ/θ` with `n ≠ 0`. The
  two differ: for `f = exp(x/2 + e⁻ˣ)` the (7.37) radical form is solvable (with `n = 2`), the
  element form is not, and `∫ f` is not elementary. So "∫ f elementary iff the cited instance is
  solvable" is false with the radical form. This is machine-checked in
  `Test/UnknownIffControl.lean`. The formalization states the `unknown` guarantee with the
  element form (ADR 0005, P7.5 §10–11).
  - Bronstein (1990) asks the question at the same site in a third form (Def. 3.2, p.160, image
    checked): "If `∫u` is elementary over `k`, and `exp(∫u) = vθ^m` where `m ∈ ℤ` and `v ∈ k̄`",
    for the special-place bound of the Risch equation on curves (Prop. 3.4 (iii), p.161). Since
    `v ∈ k̄`, this is the **integer-`m` radical form** `N·(u − m·η) = Dz/z`, `z ∈ k*`. It coincides
    with the element form only over `k̄`. On `exp(x/2 + e⁻ˣ)` it is unsolvable, like the element
    form (`integer_m_radical_unsolvable`); `structure-theorems-scope.md` §6 compares the three
    forms. [Source: `sources/bronstein-1990.pdf`.]
- **§7.3's parametric logarithmic derivative algorithm is a heuristic.** Bronstein titles it
  "Heuristic" (p.253) and says the method "is not a complete algorithm" (p.251). The
  exponential case of the Risch differential equation needs it. So the formalization claims
  totality only for logarithmic towers, and on exponential towers it returns `unknown`, with a
  precise guarantee, when the heuristic fails.
  - **Bronstein's earlier view was stronger.** In 1990 he claimed the question, in the integer-`m`
    radical form of Def. 3.2, "can be computed by integrating `u`" (p.160), with no further
    argument. The 2005 book calls its method a heuristic (pp.251, 253). That the book revises the
    1990 claim is our inference; no text by Bronstein comments on the change. [Source: `sources/bronstein-1990.pdf`
    p.160; `r1-parametric-logderiv.md`, Follow-ups 2.]
  - Bronstein (2007, *JSC* 42) does not return to it: its parallel method never meets the RDE, and
    the paper calls parallel integration "currently heuristic" (p.758). [Source:
    `sources/bronstein-2007-parallel.pdf`.]
- **Thm 5.5.2's proof (p.145) asserts that `Const(E)` is finitely generated without proof**
  ("Write … `Const(E) = C(a₁, …, a_m)` for some constants"). This is an omitted standard
  argument, not a gap; an independent review sketched it. The formalization avoids it by
  rebasing at `F⟮Const(L)⟯` (ADR 0004, "Departures"). The theorem is stated on p.144.
- **Lemma 7.1.2 (ConstantSystem, pp.224–225): termination is asserted, not proved.** The
  proof says "Repeating this, we eventually obtain a matrix `B` …" (p.225). The formalization
  proves it via the invariant that the columns up to `j` are constant (`csStep_colsConst`,
  `Risch/Linear/ConstantSystem.lean`).
- Minor: p.145 writes `u₁, …, u_m ∈ F*` (next to `c₁, …, c_n`) where `u_n` is meant.

- **PolyRischDENoCancel2 (p.209) is incomplete when `δ(t) ≥ 2`** *(pending independent check)*. Both cases were found while
  proving its completeness (P8); neither arises on log/exp towers (`δ ≤ 1`).
  1. In the degree-0 step, "if `deg(b) ≠ deg(c)` then no solution" is wrong for `b = 0`,
     `deg c = 0`. `Dq = c` may have a solution `q ∈ k`: for example `Dt = t²` over `ℚ(x)` and
     `c = 1`, solved by `q = x`. The text before the algorithm covers only `b ∈ k*` and
     `deg b > 0`.
  2. For `n > 0`, `m = deg(c) − δ(t) + 1 < 0` returns "no solution", though a solution in `k` may
     exist: for example `δ = 3`, `b = t`, `c = t`, `q = 1`. The text does treat `q ∈ k`
     separately.

  The formalization sends every `m ≤ 0` case to the degree-0 branch and hands a constant
  remainder back to `k` (with `b₀ = 0` when `b = 0`). `noCancel2_spec` is proved for the
  corrected version (`Risch/Rde/NoCancel.lean`).

  Bronstein (2007) does not discuss the RDE or NoCancel2. It does use a natural nonlinear monomial
  with `δ(t) = 2` and no special polynomials: `Dt = x − t²` over `ℚ(x)` (Example 2, p.766, via
  "Bronstein, 1997, Theorem 3.4.3", the first edition as cited there). Our observation: that field is a candidate for further `δ ≥ 2` tests if
  any are wanted. [Source: `sources/bronstein-2007-parallel.pdf` p.766.]

  **Comparison with FriCAS** (side check, 2026-11-02; `~/scratch/fricas-nc2/REPORT.md`):
  - **Current FriCAS (1.3.11)** integrates the corner inputs correctly, but this says nothing about
    p.209. It never treats `tan` as a monomial: `tan u` is rewritten through `exp(2iu)`, so the
    tower has `δ ≤ 1`, and its RDE code has no NoCancel2 counterpart.
  - **Bronstein's Axiom code** `RDETR` `SPDEnocancel2` (`rderf.spad`, dated 2 November 1995; shipped
    in FriCAS ≤ 1.2.3) has the corner-2 exit too, and its degree-0 branch is unreachable. It was
    never called on a nonlinear monomial, since `polyRDE`'s callers have `deg Dt ≤ 1`.
  - **Caveats.**
    - The old FriCAS behaviour comes from a literal transcription of that source, which was **not
      executed** (old FriCAS was not run).
    - That the p.209 box derives from the 1995 code (it adds `if n = 0 then m ← 0`) is an
      **inference**, not stated by any source.

  Machine-checked:
  - `Test/RdeExec.lean` transcribes the p.209 pseudo-code faithfully (`bronsteinNoCancel2`;
    control: it reproduces Example 6.5.2) and traces it to "no" on both inputs;
  - `Test/Rde.lean` proves that solutions exist (`q = x` and `q = 1`) and that both inputs lie in
    the algorithm's domain.

- **The `unknown` exit on exp towers is a design choice, not a mathematical limit.** Bronstein's
  §7.3 gives only a heuristic (pp.251, 253), but complete procedures for the parametric logarithmic
  derivative problem exist: Raab's thesis (2012, Thm 4.21, p.81; admissible towers, with
  factorization) and the structure theorems (Bronstein Ch. 9). See
  `notes/research/r1-parametric-logderiv.md` and the pre-exit decision item in `PLAN.md`.

## Other systems (cross-checks)

- **SymPy 1.14.0 answers `NonElementaryIntegral` for two elementary integrals:**
  - `∫ e^{x+eˣ} = e^{eˣ}`;
  - `∫ e^{x+eˣ+e^{eˣ}} = e^{e^{eˣ}}`.

  The exp/log corpus found both (`corpus/EXPLOG_TRIAGE.md`, R-exp-1197 and R-exp-1198, from Rubi's
  test suite). Our answers are checked certificates.
  - **A third instance** came with the hyperbolic inputs added after the exit review (L-1):
    `∫ log(cosh²x)·sinh x = cosh x·log(cosh²x) − 2 cosh x` (R-log-423, written with `eˣ`). The
    cause is the same, at `α = η = −1` (`m = 1`).
  - **The cause is one defect.** `parametric_log_deriv_heu` returns `None` ("proven no solution")
    when Bronstein's heuristic *fails*, i.e. when the residue equations are vacuous because
    `z ∈ k` (p.253). On `α = −1`, `η = 1` over `ℚ(x)` this loses Bronstein's Example 6.2.1
    (p.190, `m = −1`). `special_denom` then misses the denominator `eˣ`, and the RDE's false "no"
    becomes a definite non-elementarity claim.
  - **The nested integral** reaches the same call one level down: the exp case of
    `is_log_deriv_k_t_radical_in_field` recurses into it.
  - **Upstream:** SymPy master fixed the root cause on 2026-08-04 (commit 5418d73; issue #28407 is
    the first integral). By reading the source, the nested one is fixed too; master was not run.
  - **For the paper:** this is the failure the project's `unknown` exists to avoid. A heuristic's
    failure is reported as `unknown` with its cited question (`risch_unknown_sound`,
    `risch_cited_undecided`), never as "not elementary".
  - Reproduction and a draft (not posted): `~/scratch/sympy-nc2/ISSUE2.md`, `repro2.py`.

## Proof-route departures

Where the formalization proves a source result by a different route. Details are in the
ADRs' "Departures" and status sections.

- **Cor. 3.3.2 (p.89) without the Wronskian.** Lemma 3.3.5 (pp.88–89) is not formalized.
  `exists_const_dependence` proves the corollary by induction on the support of a dependence
  (ADR 0004).
- **Lemma 3.3.6 only in the form used.** The formalization covers one equation and one
  inequation, via `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical` over `Const(F)`
  (ADR 0004).
- **Thm 5.5.2 (p.145)** by rebasing at `F⟮Const(L)⟯`, as above. H8 adjoins `log uᵢ` only when
  `uᵢ′/uᵢ` has no antiderivative yet (ADR 0004).
- **Thm 5.6.1(ii) (p.149)** with algebraically closed constants, avoiding the p.146
  constant extension; no-new-constants is an explicit hypothesis (above; ADR 0005, P5).
- **Thm 5.3.1 (pp.138–139)** without the `μ(g) < μ(f)` clause (above; ADR 0005, P4).
- **Lemma 7.1.2** via a column-constancy invariant (above; ADR 0005, P6).
- **Ch. 6 stages in witness-passing form** (ADR 0005, P8; CLAUDE.md rule 9c). Each stage checks
  supplied gcds, splittings and Bézout identities instead of computing them. Weak normality is
  certified via the constants: a positive-integer root of `r` is also a root of `κ_D r`, after
  taking `r`'s squarefree part. Thm 6.1.2 is proved locally with `p`-adic valuations, with `gcd`
  taken against `D` instead of `d/dt` (they agree for normal factors). SPDE's degree-bounded step
  is stated as "bounded ⇒ bounded" plus unbounded recovery, since the bounded `⇔` is false.
- **Negative answers of the transcendental algorithm** are proved about the reference
  algorithm's run, not checked by a certificate. Certificates follow after Phase 3, and the
  algorithm's stages carry only checkable witnesses (ADR 0005, P7.5 §8–9).

- **p.252's descent, extended (proved 2026-11-04).** In the parametric logarithmic derivative
  heuristic (p.253), Bronstein descends to `k` when the top monomial `t` is primitive and both
  `f` and `Dθ/θ` lie in `k`; then any `v` lies in `k*`. `expLogDerivX` (ADR 0005 "P11a status 3")
  also descends when only `η = Dθ/θ` lies in `k`. With `Dt ∈ k`, every `z ∈ k(t)*` is `c·∏ pᵢ^eᵢ`,
  so `α − m·η` and `α` have the same part proper in `t`. That part must be `Σ eᵢ·Dpᵢ/pᵢ`, with
  integer residues (`stripG`), and the rest is `m·η + Dc/c` in `k`: the question one level down.
  Proved as the log-top case of `Risch.Exp.OracleSpec.expLogDerivX_no` (`stripG_add_C`,
  `polyLogDeriv_prim`; ADR 0005 "P11a status 4").
- **Lemma 7.3.1's deflation against `D`.** `candG` (p.253's `z = l_s·gcd(l_n, dl_n/dt)`) takes
  `gcd(l_n, D l_n)`; on normal factors both have order `ord − 1` (`valuation_implicitDeriv_poly`),
  as in the Thm 6.1.2 departure. At `ℚ(x)` the polynomial parts are compared exactly (`Dv/v` has
  none there), which decides some inputs Lemma 7.3.1 alone leaves open.

## Mathlib and dependencies

- **Pinned:** Lean 4.35, Mathlib v4.35.0, CompPoly `9be21b0` (computable polynomials with a
  proved correspondence to `Polynomial`; ADR 0003).
- **Derivations** are Mathlib's `Differential` (`Derivation ℤ R R`). Mathlib's Liouville
  development (`IsLiouville`) is extended, not duplicated. Mathlib has no derivation on
  `RatFunc`; the project builds one (`Risch/Rational/Derivation.lean`).
- **Instance diamonds** (`notes/mathlib-diamond.md`):
  - `Algebra ℤ (RatFunc K)`: Mathlib's instance is not definitionally `Ring.toIntAlgebra`,
    which `Differential` bakes in. It is worked around by the scoped instance
    `Risch.ratFuncIntAlgebra`, and is a candidate upstream report.
  - `Algebra ℚ (RatFunc ℚ)`, `Algebra ℚ (MonomialExt K η)` and `Algebra ℚ (MO ℚ n)`: these
    agree only propositionally. They are accepted by test policy (ADR 0003 §4) and pinned by
    regression tests (`Test/ModelOverDiamond.lean`).
