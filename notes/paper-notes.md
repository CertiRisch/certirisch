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
