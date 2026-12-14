# v2 planning note: the structure theorems beyond Part A (2026-11-06)

Status: planning note, no decision. Part A of ADR 0006 proves Thm 9.3.1 (S1) by tower descent,
for towers of transcendental log/exp steps over `ℚ(x)` with constants `ℚ`. This note records what
that route does **not** give v2 (algebraic steps, Bronstein 1990; larger constant fields), from the
Rosenlicht 1976 read (`rosenlicht-1976-read.md`, §3; unreviewed research output). Everything
below is *our reading* unless a page is cited.

## 1. The descent does not extend to algebraic steps

- Rosenlicht 1976 allows algebraic steps: Thm 2 (p.490) has `K` algebraic over `k(t)`, and Thm 3
  (p.491) handles an algebraic step by passing to a normal closure, summing over `Aut(k(t)/k)` and
  replacing `v` by `Σ_σ σv`.
- **That averaging loses the given `v`.** It suffices for Liouville's theorem (some `v`), but S1
  is about the given `v`: an averaged `Σ_σ σv` says nothing about `v − Tr(v)/m`. Mathlib's
  `isLiouville_of_finiteDimensional` is the same kind of untracked descent.
- A descent through algebraic steps would follow Thm 2's own form: S1 restated for elements
  **algebraic over** each level, with the base case Thm 9.3.1 over an algebraic extension of
  `C(x)` (a curve's function field). That needs Prop. 4's full argument (normal closure, sums over
  `Aut`, partial fractions) or Bronstein's trace and residues (Lemmas 9.2.1–9.2.2): the scoping
  note's component 9, Mathlib-contribution scale.
- The project's `Lvl` has no algebraic steps today, so this is v2 work, together with the
  Bronstein 1990 scoping (`algebraic-case-bronstein-1990.md`).

## 2. Constants beyond ℚ likely need Lemma 9.3.1

- The per-step statements hold over any constant field (Rosenlicht Thm 2), but S1's radical shape
  does not survive: after a log step the descended equation has `c·Da/a` with `c ∈ C \ ℚ`.
- The induction hypothesis must then take Rosenlicht's parametric shape (`Σ cᵢDuᵢ/uᵢ + Dv = 0`,
  `cᵢ ∈ C` ℚ-independent), renormalized after every step (p.491). This confirms the descent
  review's I-2.
- The descent then gives `v + Σ γᵢθᵢ ∈ C` with `γᵢ ∈ C`. Thm 9.3.1 claims `rᵢ ∈ ℚ`; in Bronstein
  the rationality comes from Lemma 9.3.1 (p.283). So **Lemma 9.3.1, "Out" of ADR 0006's Part A,
  likely comes back** (*unverified*).
- The check would also have to decide ℚ-linear relations among constants (Bronstein's p.285
  footnote).

## 3. The general route may be cheaper for v2

- Rosenlicht's Thm 1 (= Bronstein Thm 9.2.1) plus Prop. 4 handles algebraic steps and arbitrary
  constants uniformly, through transcendence degree and Kähler differentials, with no per-step
  tracking.
- Extending the descent to v2 means S1 for algebraic elements plus curve-level residues at the
  base, which is most of the general route's work anyway.
- So when v2 needs the structure theorems with algebraic steps or larger constants, **compare the
  general route against extending the descent before committing** (`rosenlicht-1976-read.md` §3;
  scoping note §3, component 9). Not decided.

## 4. Inputs for that decision

- `notes/research/rosenlicht-1976-read.md` (§1 the Kähler machinery vs Bronstein Ch. 9; §3).
- `notes/research/structure-theorems-scope.md` (component 9 estimate: 5,000–10,000 lines).
- `notes/research/algebraic-case-bronstein-1990.md` (the "outside test", p.171).
- ADR 0006 Part A's proofs, for what transfers.

## 5. To read for v2

When this list was written (2026-11-06), none of these had been read or obtained, and the
descriptions were the lead's. Miller's and Masser–Zannier's entries were updated on 2026-12-14;
Raab's is as written then.

- **Brian L. Miller, "On the Integration of Elementary Functions: Computing the Logarithmic
  Part"**, PhD dissertation, Texas Tech University, May 2012 (advisor Lourdes Juan).
  *Obtained (copyrighted, outside the repository): `~/sources-local/MILLER-DISSERTATION.pdf`,
  recorded in `sources/SOURCES.md`.* *Corrected 2026-12-14*, following the reading in
  `notes/research/v2-scope.md` §0.2 (its Miller row) and `notes/research/v2-stage2-scope.md` §0.3:
  its main algorithm (Ch. III–IV) computes the logarithmic part of **purely algebraic** integrands
  on curves whose minimal polynomial "has no singularities" (p.2), with Gröbner bases, after Kauers
  2008. Only Ch. VI ("Transcendental case", pp.30–40) treats transcendental towers: it extends
  Czichowski's Gröbner-basis observation to integrands with elementary and Liouvillian monomials
  (p.2). The earlier description here was wrong on two points, both readings of Ch. I's survey
  (pp.1–2): "a transcendental tower followed by an algebraic extension" is its description of
  Bronstein's setting, not Miller's, and the incompleteness it states is Kauers' algorithm's. Its
  `not elementary` exit rests on a torsion bound (pp.21–22), so for this project only its
  `integral` answers are usable, through a checker: a **candidate untrusted producer, not a decision
  procedure**. Read so far: the abstract and Ch. I (pp.1–2); Ch. IV pp.18–22 skimmed.
- **D. Masser and U. Zannier, "Torsion points, Pell's equation, and integration in elementary
  terms"**, *Acta Math.* 225(2) (2020) 227–312. *Obtained (copyrighted, outside the repository):
  `~/sources-local/masser-zannier-torsion-points-pells-equation-integration-in-finite-terms.pdf`,
  recorded in `sources/SOURCES.md` (complete, pp.227–313).* On deciding the torsion question that
  arises in the algebraic case; its setting is families with a transcendental parameter
  (`notes/research/v2-scope.md` §0.2, its Masser–Zannier row; `notes/research/v2-stage2-scope.md`
  §1.3). *Updated 2026-12-14* from the project's reading records. Read so
  far, only §1 and isolated passages:
  - pp.227–232 read (`notes/reviews/2026-11-15-arch-spike.md`), including Thm 1.1 and the Remark
    after it (p.229, checked; `notes/research/integrator-architecture/ARCHITECTURE-v1.md`, GAP-2);
  - §1 (pp.227–233) grep-read for the stage 2 scoping (`v2-stage2-scope.md` §0.1), and again for
    the stage 2b scoping (`notes/research/v2-stage2b-scope.md`, on the polynomial Pell equation);
  - single passages found by search: p.232 (Risch's method on a single curve) and p.253 (Serre–Tate's
    good-reduction criterion), both in `v2-stage2-scope.md` §1.3.

  **Not read:** pp.234–313 apart from the p.253 passage, i.e. the proofs and everything after §1.
- **C. G. Raab, "Using Gröbner Bases for Finding the Logarithmic Part of the Integral of
  Transcendental Functions"**, DK-Report 2011-03, JKU Linz. *Not yet read or obtained.*
  Background for the Gröbner-basis approach.
