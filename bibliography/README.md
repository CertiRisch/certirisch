# Annotated bibliography

`references.bib` is the machine-readable list; this file is the reading
order and the "why it matters" map. Local PDFs live in `../sources/` and are
indexed in `../sources/SOURCES.md`.

## Read these first

1. **Rosenlicht (1972), *Integration in finite terms*** — 10 pages, purely
   algebraic, proves Liouville's theorem and explains exactly what an
   "elementary" antiderivative can look like. If you read one thing before
   writing Lean, read this.
2. **Bronstein (1998), *Symbolic Integration Tutorial*** — 6 dense pages that
   map the algorithm: rational functions, Hermite reduction,
   Rothstein–Trager, algebraic functions, transcendental functions, the
   Risch differential equation.
3. **Risch (1969), *The problem of integration in finite terms*** — the
   original transcendental algorithm. Read §1–§3 for definitions and the
   structure theorem; the later sections are the algorithmic core.
4. **Bronstein (1990), *Integration of elementary functions*** — extends
   Trager's algebraic-function algorithm to **mixed** towers (algebraic
   extensions of `k(θ)`, `θ` a liouvillian monomial; Theorems 1–2, p.120).
   It is *not* the transcendental algorithm (it cites Risch 1969b for that;
   p.120); for v1 follow Bronstein's book (item 6). Read it before the
   algebraic phase (v2/v3): `../notes/research/algebraic-case-bronstein-1990.md`.
   Local copy (not committed).
5. **Raab (2013), *Generalization of Risch's Algorithm to Special
   Functions*** — a clear survey of where the algorithm sits in the wider
   landscape, including definite integration and special functions.

## Then, from the local copies

These are in `~/sources-local/` on the maintainer's machine only, outside
any checkout (see `../sources/SOURCES.md`, "Local copies"). Page numbers are the printed ones.

6. **Bronstein, *Symbolic Integration I*, 2nd ed. (2005)**, Ch. 5–6 — the
   proofs behind the algorithm; most `notes/lemma-map.md` citations point
   here.
7. **Geddes, Czapor & Labahn (1992)**, Ch. 11–12 (pp. 473–573) — a gentler
   textbook account of the same steps.
8. **Raab & Singer (2022)** — Singer's comments on Rosenlicht (pp. 11–30),
   then Risch's algebraic-case report with Raab's comments (pp. 203–233);
   Trager's thesis (pp. 235–296) for the algebraic case.
9. **Risch (1979)** — the structure theorem; read after Risch (1969).
10. **Ritt (1948)** — Liouville's theory in classical form; background only.
11. **Kaplansky (1957)**, then **Kolchin (1973)** and **van der Put & Singer**
    as references for differential fields and Liouvillian extensions.
12. **Richardson (1992)** and **Richardson & Fitch (1994)** — with
    Richardson (1968), the limits on zero-testing constants.
13. **Du, Gao, Li & Li (2025)** — current work on reduction in primitive
    towers; not needed for v1.
14. **Bronstein (2007), *Structure theorems for parallel integration***
    (received 2004) — Darboux polynomials and the denominator and logands
    of an elementary integral, for the Risch–Norman method and
    non-monomial fields such as Lambert W. Not the Risch (1979) structure
    theorems, and it does not treat the parametric logarithmic derivative
    problem. Optional; read after Ch. 3 and 5 of the book. Notes:
    `../notes/research/structure-theorems-scope.md` §5.

## Primary sources

| Work | Why it matters | Access |
|---|---|---|
| Liouville (1837), *Mémoire sur la classification des transcendantes...* | The origin of the whole subject. | Numdam, open |
| Risch (1969), *The problem of integration in finite terms* | Defines elementary functions, proves the structure theorem, gives the transcendental algorithm. | Local PDF |
| Risch (1970), *The solution of the problem of integration in finite terms* | Announces the algebraic case; reduces it to torsion bounds on Jacobians. | Local PDF |
| Risch (1968), *On the integration of elementary functions which are built up using algebraic operations* | The full algebraic-case report; reprinted with commentary in Raab–Singer (2022). | Paywalled reprint |
| Risch (1979), *Algebraic properties of the elementary functions of analysis* | Structure theory; the mature statement of the transcendental/algebraic dichotomy. | Local copy (not committed) (JSTOR scan) |
| Rosenlicht (1968), *Liouville's theorem on functions with elementary integrals* | First purely algebraic proof of Liouville. | Open (PJM) |
| Rosenlicht (1972), *Integration in finite terms* | The best short exposition; the proof to formalize first. | Local PDF |
| Ritt (1948), *Integration in Finite Terms* | Classical book; historical notation but complete. | Local copy (not committed) |
| Ostrowski (1946) | Early differential-field treatment. | Paywalled |

## The algorithm and its extensions

| Work | Why it matters | Access |
|---|---|---|
| Bronstein (1990), *Integration of elementary functions* | Trager's method extended to algebraic extensions of `k(θ)`, `θ` a liouvillian monomial: Hermite-type reduction, a generalized Rothstein condition (Prop. 2.9, p.138), divisors and torsion, the Risch equation on curves. Not the transcendental algorithm. | Local copy (not committed); paywalled (JSC) |
| Bronstein (2007), *Structure theorems for parallel integration* | Darboux-polynomial structure theorems behind Risch–Norman (Thms 1–4, pp.761–768); parallel integration is still heuristic (no degree bound, p.758). | Local copy (not committed); paywalled (JSC) |
| Bronstein (2005, 2nd ed.; 1st ed. 1997), *Symbolic Integration I* | The standard textbook. Ch. 5 = Risch, Ch. 6 = Risch differential equation. | Paywalled |
| Bronstein (1998), *Symbolic Integration Tutorial* | The fastest technical overview. | Local PDF |
| Davenport (1981), *On the Integration of Algebraic Functions* | First book on the algebraic case. | Paywalled |
| Trager (1984), *On the Integration of Algebraic Functions* | Hermite reduction, Trager resultant, logarithmic part. | Local PDF |
| Trager (1976), *Algebraic factoring and rational function integration* | The resultant method for the logarithmic part. | Paywalled |
| Geddes, Czapor & Labahn (1992), *Algorithms for Computer Algebra* | Ch. 11 (rational functions, p. 473) and Ch. 12 (the Risch algorithm, pp. 511–573) are a readable textbook account. | Local copy (not committed) |
| Raab (2013), *Generalization of Risch's Algorithm to Special Functions* | Survey; connects to special functions and definite integration. | Local PDF |
| Raab & Singer (2022), *Integration in Finite Terms: Fundamental Sources* | Reprints the four key primary texts with modern commentary. | Local copy (not committed) |
| Raab (2022), *Comments on Risch's algebraic-case report* | Explains what the algebraic case actually establishes. | Paywalled |
| Kauers (2008), *Integration of Algebraic Functions: A Simple Heuristic...* | Practical alternative for the logarithmic part. | Local PDF |
| Du, Gao, Li & Li (2025), *Complete Reduction for Derivatives in a Primitive Tower* | Recent progress on the reduction step. | Local PDF (arXiv:2510.13456 preprint, CC BY 4.0) |
| Chen (2022), *Stability Problems in Symbolic Integration* | Complexity/stability of the algorithms. | Local PDF |
| Hebisch (2021), *Symbolic integration in the spirit of Liouville, Abel and Lie* | Modern differential-algebraic viewpoint. | Local PDF |
| Jaoui & Kirby (2025), *Integration in finite terms and exponentially algebraic functions* | Current research frontier; model theory and exponential algebraicity. | Local PDF |

## Limits: undecidability and the constant problem

| Work | Why it matters | Access |
|---|---|---|
| Richardson (1968), *Some undecidable problems involving elementary functions of a real variable* | The identity problem for elementary functions is undecidable. This is why "for any elementary function" needs a precise caveat. | Paywalled |
| Richardson (1992), *The elementary constant problem* | Zero recognition; conditional on Schanuel. | Local copy (not committed) |
| Richardson & Fitch (1994), *The identity problem for elementary functions and constants* | Further development. | Local copy (not committed) |
| Chow (1999), *What Is a Closed-Form Number?* | Accessible account of elementary numbers and the limits of closed-form decision procedures. | Open (arXiv math/9805045) |

## Differential algebra background

| Work | Why it matters | Access |
|---|---|---|
| Kaplansky (1957), *An Introduction to Differential Algebra* | Short classical introduction. | Local copy (not committed) |
| Kolchin (1973), *Differential Algebra and Algebraic Groups* | The comprehensive reference. | Local copy (not committed) |
| van der Put & Singer (2003), *Galois Theory of Linear Differential Equations* | Liouvillian extensions and the Galois-theoretic view of the Risch differential equation. | Local copy (not committed): authors' 2002 manuscript, not the published edition |
| Singer (1992), *Liouvillian first integrals of differential equations* | Integration beyond the elementary case. | Paywalled |

## Formal verification and Lean

| Work | Why it matters | Access |
|---|---|---|
| mathlib Community (2020), *The Lean Mathematical Library* | What Mathlib is and how it is organized. | Open |
| de Moura & Ullrich (2021), *The Lean 4 Theorem Prover and Programming Language* | Lean 4 itself. | Paywalled (CADE) |
| Mathlib4 repository | `Mathlib.Algebra.Derivation` exists; differential algebra towers and Risch do not. | GitHub |
| Xu, Li & Zhan (2021), *Verified Interactive Computation of Definite Integrals* | The closest existing formal-integration work; definite integrals, not Risch. | Local PDF |
| Mahboubi (2021), *Machine-checked computer-aided mathematics* | Survey of verified computer algebra; names Risch as a challenge. | Open (HAL) |

## Software and state of the art

| Work | Why it matters | Access |
|---|---|---|
| SymPy `risch.py` | Transcendental Risch in Python; algebraic extensions raise `NotImplementedError`. Useful as a test oracle and a source of examples. | GitHub |
| SymbolicIntegration.jl | Julia implementation of Bronstein's algorithms. | Open docs |
| FriCAS *Risch Implementation Status* | Honest status: transcendental core largely complete, algebraic case full of gaps. | Wiki |
| Wolfram blog (2021), *New Methods for Computing Algebraic Integrals* | "The algebraic case ... has not been completely implemented in any computer algebra system." | Web |
| MathOverflow 374089 | Bronstein's own 2003 comment and Trager's confirmation that Axiom's implementation is incomplete. | Web |

## History and exposition

| Work | Why it matters | Access |
|---|---|---|
| Marchisotto & Zakeri (1994), *An Invitation to Integration in Finite Terms* | Historical motivation and examples. | Local PDF |
| Conrad, *Impossibility theorems for elementary integration* | Short rigorous notes; Gaussian integral, logarithmic integral, elliptic integrals. | Local PDF |
| Churchill (2006), *Liouville's Theorem on Integration in Terms of Elementary Functions* | Lecture notes; algebraic proof plus the Gaussian example. | Local PDF |
| Siu (1996), *Integration in Finite Terms: From Liouville's Work to the Calculus Classroom of Today* | Historical survey for teachers. | Local PDF (scan) |
| Davenport (2016), *Complexity of Integration, Special Values, and Recent Developments* | Bird's-eye view of complexity and open problems. | Local PDF |

## How to use this list

- For the **first Lean milestone**, read Rosenlicht (1972) and Churchill
  (2006), then formalize Liouville's theorem. Keep Risch (1969) open for the
  precise definition of "elementary tower".
- For the **transcendental algorithm** (v1), follow Bronstein's book and
  the tutorial. For the **algebraic case**, read Trager's thesis, then
  Bronstein (1990) for mixed algebraic–transcendental towers.
- For the **negative results**, read Richardson (1968) and Chow (1999)
  before promising a total decision procedure.
- For **state-of-the-art claims**, cite the FriCAS wiki, the Wolfram blog,
  and MathOverflow 374089 rather than asserting "no one has done this".
