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

None of these has been read or obtained; nothing below is checked against the source. The
descriptions are the lead's (2026-11-06).

- **Brian L. Miller, "On the Integration of Elementary Functions: Computing the Logarithmic
  Part"**, PhD dissertation, Texas Tech University, May 2012 (advisor Lourdes Juan).
  *Not yet read or obtained.* It computes the logarithmic part for a transcendental tower followed
  by an algebraic extension, with Gröbner bases and primary decomposition. By its own account it is
  incomplete, so for this project it is a **candidate untrusted solver for mixed-case "yes"
  answers** (whose output a checker would verify), **not a decision procedure**.
- **D. Masser and U. Zannier, "Torsion points, Pell's equation, and integration in elementary
  terms"**, *Acta Math.* 225(2) (2020) 227–312. *Not yet read or obtained.* On deciding the torsion
  question that arises in the algebraic case.
- **C. G. Raab, "Using Gröbner Bases for Finding the Logarithmic Part of the Integral of
  Transcendental Functions"**, DK-Report 2011-03, JKU Linz. *Not yet read or obtained.*
  Background for the Gröbner-basis approach.
