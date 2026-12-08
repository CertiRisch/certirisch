# Review note: ADR 0062 §2 (the plane Theorem K′, milestone 4), 2026-12-08

An independent review of ADR 0062 §2 (`eafc7efa`, branch `adr62-m4`). The lead requested it, and it ran as a
top-level session. For a top-level review the report file is the canonical copy (CLAUDE.md rule 10).
`~/scratch/review-adr62-s2/REPORT.md` (sha256 `08eb9705c7085925c3c400a00fb67ed5434e226135ed4eff17cb454b09db2eee`) is copied below verbatim, between the two `---`
separators. The lead's brief asked this session to commit the note itself, on branch `adr62-review`; how each
finding is resolved is left to the ADR's author.

---
# Independent review: ADR 0062 §2, the plane Theorem K′ (Theorem PK′) for smooth plane curves

**Reviewer:** an independent top-level review session, 2026-12-08. I did not write ADR 0062.
**Reviewed:** `notes/decisions/0062-m4-plane.md` at `eafc7efa` (branch `adr62-m4`): §0, §1, §2.1–§2.8,
§2.10, §2.11 first, then §2.9 (only after forming a view of §2.1–§2.8, as the brief asks).
**Also read, for the interfaces:** ADR 0038's "The mathematics" (steps 1–7); the library's
`Risch/JacK/Cp/TinyAbel.lean` (`Disc`, `Disc.Hyp`, `tiny_abel`), `Risch/JacK/DiscSpec.lean`
(`discOf_hyp`), `Risch/JacK/Ell.lean` (`ell_congr`), `Risch/JacK/KernelCore.lean` (`kernel_core`),
`Risch/JacK/ResChange.lean` (`res_change`); ADR 0060 §11o and the text of `torsion_iff_red_bK3`.
**Method:** paper reading only. I ran no Lean and no numerics, and changed no file of §2.

Severity scale (from the brief): **gap** (asserted, not proved, or relies on an unstated fact),
**error** (a false statement), **unclear**, **minor**.

## Summary

The argument is sound in substance. Steps 1, 3, 4 and 6 are correct as written. The new Lemma S′
(steps 3–4: CRT plus the degree bound (1)) is correct and is cleaner than ADR 0038's
Vandermonde-and-units route. Step 6 (Euler's trace with the `cdeg` bound) is correct. It does not
need global holomorphy of the `ω_h`. Step 5's conclusion is exactly `Disc.Hyp.spec` with `Z = W^N`,
`D = s^{Nd}`, `B = B′` (checked against `TinyAbel.lean`). Step 6's condition is exactly
`tiny_abel`'s `hres` for one disc.

I found no false mathematical step in §2.1–§2.8. The issues:
- **Three gaps:**
  - step 2's per-tube zero count is asserted (G1);
  - the theorem is stated over ℚ, but milestone 3's consumer is over a number field `K` with a
    degree-one prime (G2);
  - the completeness side's link from H9 to `ℓ(dĀ) = 1` is not stated (G3).
- **Two errors:**
  - §2.11 says the y-chart rows exercise the y-chart pieces; they cannot (E1);
  - §2.11's "`p > n`" bound for the coordinate change is false at `p = n + 1` (E2).
- **Unclear points and minor slips**, listed below.

**Sanity anchor (context, not an issue).** Theorem PK′ is true by a classical argument. Under H3–H4,
`X` lies in the kernel of reduction of the Jacobian (by H7), and that kernel is torsion-free (the
formal group over ℤ_p, `e = 1 < p − 1`). So `N·X` principal implies `X` principal, that is
`E ~ d·A`. H9 gives `ℓ(dĀ) = 1` on `C̄` (see G3), so `ℓ(d·A) = 1` by semicontinuity, and `E = d·A`,
against H8. So the statement cannot be false. The project's risk is in the elementary,
formalizable proof, not in the claim. This matters for judging §2.9 (below).

## Issues

### G1. Step 2's per-tube zero count is asserted, not proved — **gap**

*Location:* §2.3, step 2, "Norms", the bullet "Zeros and poles", answering §2.10 question 1.

The formula itself is right, including at ramified points. At each `t₀ ∈ 𝔪`:

`ord_{t₀} N_j(a) = Σ_{P ∈ T_j, x(P) = x_A + t₀} ord_P(a)`.

There is no factor `e_P`, because the norm–valuation formula carries `f_P` (here 1), not `e_P`. The
"Specialization" bullet's product "with multiplicity" is also right: at a point with `e_P > 1`, `y(P)`
is a root of `R_j(t₀, ·)` of multiplicity `e_P`. But it is only used heuristically.

What is missing is the bridge from `N_j = Res_y(R_j, ·)`, a resultant over `ℤ_p⟦t⟧` against one
Hensel factor, to the local norms at the points over `t₀`. A proof needs four things:
1. re-centring a series of `ℤ_p⟦t⟧` at `t₀ ∈ 𝔪`: it converges on the open disc, and its expansion
   lies in `ℂ_p⟦t − t₀⟧`;
2. the roots of `R_j(t₀, ·)` and of `R_k(t₀, ·)` are disjoint for `j ≠ k`, since they reduce to
   different `q`'s. So the factorization `F(x_A + t, y) = Π_j R_j` stays a factorization into
   pairwise coprime factors over `ℂ_p⟦t − t₀⟧`;
3. smoothness of `C` over `ℂ_p` (H4, §2.1) gives
   `ℂ_p⟦t − t₀⟧[y]/(R_j) ≅ Π_{P ∈ T_j over t₀} Ô_{C,P}`, by CRT plus Hensel in characteristic 0;
4. the norm–valuation formula in each `Ô_{C,P}` over `ℂ_p⟦t − t₀⟧`, with `f_P = 1`.

This is the characteristic-0 twin of Lemma 6, at a moving centre `t₀`.

Two smaller points in the same paragraph:
- **"Extension to K"** needs `N_j(c) ≠ 0` for `c ≠ 0`. It holds because every root of `R_j` is a root
  of `F`, and `F` is irreducible over `ℚ(x)`, so `c` cannot vanish at one. That is one line, but it is
  not there.
- The paragraph calls the formula "`v_t(N a) = Σ_P f_P·ord_P(a)` at each `t₀`". That names the right
  formula but not the step from `N_j` to it.

*Suggested fix.* Add a Lemma 6′ ("the tube norm at `t₀`"), stating items 1–4, and cite it in step 2.
Add it to §2.11's Lean list. In my estimate it is the largest new Lean piece of the proof: an
analytic re-centring plus a CRT and norm lemma over `ℂ_p⟦t − t₀⟧`. It is ADR 0038's P3-type bridge,
which was its least certain row. It is missing from §2.11's list entirely.

### G2. The theorem is over ℚ; milestone 3's consumer is over a number field — **gap** (brief item 6)

*Location:* §2.1, the setting (`A ∈ C(ℚ)`, `E` over ℚ, `ℤ_(p)`), and the Theorem PK′ statement;
compare ADR 0060 §11o and `torsion_iff_red_bK3`.

Milestone 3 consumes Theorem K′ as `kprime5_ofR3`, inside `torsion_iff_red_bK3`. That text is over
an algebraic field `K`:
- with a degree-one prime `R` and `σ : K →+* ℚ_[p]`;
- with `A ∈ C(K)` and `D` over `K`.

`torsion_iff_red_a3` reaches it at `K = ℚ` and at `K = ℚ[x]/F` (`tora_K`). A plane analogue of
milestone 3's completeness will need PK′ over `K`.

The proof transfers essentially verbatim:
- `ℤ_(p)` becomes the local ring of `𝒪_K` at `R`, and the completion is ℤ_p because `R` has degree 1;
- H1, H2, H5, H6 and Lemma 8's norms are read over `K`;
- the Hilbert 90 remark is for `K̄/K`.

But §2 neither states nor claims this.

*Suggested fix.* State Theorem PK′ over a number field `K` with a degree-one prime, as
`kprime5_ofR3` is, and list what changes. Alternatively, record explicitly that the K-form is
deferred, and to which stage.

### G3. The completeness link between H9 and `ℓ(dĀ) = 1` is not stated — **gap** (brief item 6; not a soundness gap)

*Location:* §2.8 item 4 mentions it in one clause. §2.9's harness checks it numerically ("the Taylor
rank equals `d` iff `ℓ(dĀ) = 1`"). No lemma states it.

How milestone 3 uses Theorem K′ for completeness, in outline:
1. Take `X` in the kernel of reduction.
2. Riemann–Roch gives `E ≥ 0` of degree `d ≤ g` over `K` with `X + d·A ~ E`.
3. `Ē ~ dĀ` and `ℓ(dĀ) = 1` force `Ē = dĀ`, which is check (i).
4. Check (ii) holds because `Ā` is not a Weierstrass point mod `p` (the `hL : ∀ d ≤ g` hypothesis of
   `torsion_iff_red_bK3`).

For class P, this needs three facts, none of them stated in §2:
- **(a)** For smooth plane `C̄` over `𝔽_p`, the `ω̄_h` (`deg h ≤ n − 3`) are a basis of `H⁰(C̄, Ω¹)`
  (adjunction; true in characteristic `p` for a smooth plane curve). Then H9's rank `d` is equivalent
  to `ℓ(dĀ) = 1` by Riemann–Roch. This is where H4's *projective* smoothness is genuinely needed.
- **(b)** A point of `E` that reduces to the affine point `Ā` is affine. `(0:1:0) ∉ C̃`, and a point
  `(1:β:0)` at infinity has `β` integral (`F_n` is monic in `y`), so it reduces to a point at
  infinity. So H7's "affine" is automatic for the constructed `E`.
- **(c)** The prime search's conditions on `(A, p)` are cofinite, given H6 and `A` non-Weierstrass
  over `K`. They are H4, H5, `p ∤ num(det M_g)`, and, if §2.11's restriction is adopted,
  `p ∤ num(F_y(A))`. So the search terminates. Where no `K`-point satisfies H6 and non-Weierstrass,
  completeness needs base points from an extension, as ADR 0038 §Completeness already says for
  superelliptic curves.

*Suggested fix.* Add a short §2.12, "What completeness consumes", with (a)–(c) as stated lemmas (or
as assigned to a named stage), and the completeness boundary in ADR 0038's form.

### E1. §2.11's claim that the y-chart rows "exercise the y-chart's two pieces end to end" is false — **error**

*Location:* §2.11, "How often", last sentence: "It does exercise the y-chart's two pieces (§2.5's
`V`-division and §2.6's change of uniformizer) end to end: 320 y-chart rows, with 0 FAILS." The
y-chart batch row of §2.9 is the same claim.

The `V`-division and the change of uniformizer live inside the proof by contradiction. They operate
on `φ` with `N·X = div φ`. Every y-chart row of §2.9 has `X_k = red_A(k(P − A))` with `P − A`
non-torsion, so no such `φ` exists, and neither piece is ever executed on those rows. What the rows
do test:
- Lemma L's congruence and `v(Λ) = μ`, computed in `s = y − y_A`;
- the y-chart integrality of `ω_h = −h·dy/F_x`;
- the y-chart Taylor matrix.

These are the reused pieces and the checker's computation, not the y-chart proof steps.

*Suggested fix.* Remove the claim. If the y-chart is kept, add a principal control in the y-chart:
`φ = 1 + p·h` with `h ∈ L(mA)`, `A` in the y-chart. On it, check:
- `ψ′ = ψ/(c·V^{Nd}) ∈ ℤ_p⟦s⟧`;
- (6);
- `res_s = res_{x − x_A}` for `ω_h·(φ/c − 1)ᵏ`.

Steps 1–6 do not use H9, so they can be checked on such controls whatever the rank.

### E2. §2.11's coordinate change: "for `p > n`, some `λ ∈ {1, …, p − 1}` always works" is false at `p = n + 1` — **error**

*Location:* §2.11, "Which primes are lost", third sub-bullet.

`F̄_n(λ, 1)` is a polynomial of degree at most `n` in `λ`, with value 1 at `λ = 0`, so it has at most
`n` nonzero roots. A good `λ ∈ 𝔽_p^×` is guaranteed only when `p − 1 > n`, that is `p ≥ n + 2`.

Counterexample at `p = n + 1`: take `F_n = yⁿ − xⁿ`, with `n = p − 1` (for example `n = 4`, `p = 5`).
- It is squarefree over ℚ and mod `p`.
- `F̄_n(λ, 1) = 1 − λ^{p−1} = 0` for every `λ ∈ 𝔽_p^×`.

Two further points in the same paragraph:
- **The direction of the change.** With `x = x′ + λy`, the new top coefficient is `F_n(λ, 1)` and
  `F′_y = λF_x + F_y`, as the text uses. With the literal `x ↦ x + λy`, the signs flip. State the
  direction.
- **"H6 must also hold again".** Do not restrict `λ` to `{1, …, p − 1}`. The unit condition and the
  chart condition depend only on `λ mod p`, while H6 fails for only finitely many `λ ∈ ℚ` (the
  tangent directions through `A`). So `λ = λ₀ + p·m` works for all but finitely many `m`.

*Suggested fix.* Write `p ≥ n + 2`, state the direction, and allow `λ ∈ ℤ_(p)`. See also the
recommendation under brief item 5: the change preserves H2, H4, H7, H8 and H9's rank.

### U1. The hypothesis table does not say what happens when a hypothesis fails, nor which are necessary — **unclear** (brief item 2)

*Location:* §2.1, the hypotheses table.

My assessment, row by row:

| # | used where | necessary for truth? | decidable on exact data? | on failure |
|---|---|---|---|---|
| H1 | setting; Lemma 2 (`(0:1:0) ∉ C̃`); Lemma 5 (monic) | setting | yes | refuse |
| H2 | Lemma 2 (`n` distinct transversal `β`), so (1) and step 6's bound | no (proof's); class P's definition | yes (gcd, or a Bézout witness, ADR 0003 §6) | refuse (outside class P) |
| H3 | TA and LL (`hp2`) | yes in general: the kernel of reduction can have torsion at `p = 2` | yes | refuse |
| H4 | `C̄` irreducible (`R̄` a domain; Lemma 6's injectivity); smoothness on `x̄_A`'s fibre and at `Ā`; `C` smooth over ℚ (Lemma 1); completeness, G3(a) | the classical proof needs good reduction | yes (Nullstellensatz certificate; it must cover the points at infinity) | refuse; another prime |
| H5 | setting | setting | yes | refuse; another prime |
| H6 | Lemma 4 only (with `ord_A(x − x_A) = 1`, and so `V(0) ≠ 0` over ℚ in the y-chart) | **no**: a proof convenience (§2.8 item 5) | yes (gcd or Bézout) | refuse; another base point, or the coordinate change |
| H7 | step 2 at `j = 0`; `μ ≥ 1` | yes (N5 and N7: the second coordinate is needed) | yes, given `E`'s witness (U2) | refuse |
| H8 | the contradiction | yes (`E = d·A` gives `X = 0`) | yes (U2) | refuse (the class is 0) |
| H9 | T6 (`kernel_core`'s `hrank`) | it is `ℓ(dĀ) = 1` in disguise (G3a), and with `ℓ(dĀ) ≥ 2` the theorem is silent | yes (exact Taylor coefficients in `ℤ_(p)`, rank mod `p`) | refuse; another prime or base point (completeness boundary) |

*Suggested fix.* Add the "necessary?" and "on failure" columns to §2.1's table.

### U2. H7 and H8's checkability presupposes a representation of `E` that §2 does not fix — **unclear**

*Location:* Lemma 8 and its remarks.

Lemma 8 assumes "`E` … with affine support", and that the checker can form `u_x` and `u_y`. Neither
how `E` is witnessed nor how `u_x` and `u_y` are computed from the witness is stated. Under rule 9c,
`u_x` and `u_y` must be computed from the witness, never supplied.

The remark on `u_y` via `Y = y + κx` should say that `F_n(1, −κ)` must be a **`p`-unit**, so that
the shifted `F` is monic in `x` over `ℤ_(p)`. Lemma 8's integrality step needs exactly that; being
nonzero in ℚ is not enough.

H8 is decidable with the same norms over ℚ: `E = d·A` iff `u_x = (T − x_A)^d` and
`u_y = (T − y_A)^d` in `ℚ[T]`. "Inspection" undersells it.

*Suggested fix.* One paragraph naming the witness format, or deferring it to a named stage with
these constraints.

### M1. When `A ∈ supp E`, steps 1 and 5 misdescribe `div φ` — **minor**

*Location:* §2.3 step 1, "`φ` has poles only at `A`, of order `Nd`. Its zeros are `N·E`"; §2.5,
"`ψ′`'s zeros are exactly `N·E`".

If `E(A) = m > 0` (allowed, since `m < d` by H8), then `φ`'s pole order at `A` is `N(d − m)`, and
its zeros are `N·(E − m·A)`. Nothing breaks:
- `ψ` is still regular at `A`;
- step 2's count uses only `deg(N·E) − Nd = 0`;
- `ψ′ = s^{Nd}·φ/c` has order `N·m` at `A`, which matches `W^N`.

*Suggested fix.* Write `div φ = N·E − Nd·A` throughout, and say "`ψ′`'s divisor on the disc is
`N·E`".

### M2. Step 5's `V`-division: correct, but phrase it with multiplicities; a simpler route exists — **minor** (brief item 4; §2.10 question 3)

*Location:* §2.5, "Dividing by `V^{Nd}`".

The order inequality is complete:
- the zeros of `V` in the disc are exactly the points `P ≠ A` of `T_0` with `x(P) = x_A`;
- `A` is not a zero, because `ord_A(x − x_A) = 1` by H6;
- each zero is simple, also by H6, since every point over `x_A` is unramified;
- `ord_P(x − x_A) = ord_P(V)` there, because `s(P) ≠ 0`.

But the remainder must vanish *to the multiplicity* `Nd·ord_P(V)` at each root, not merely "at all of
`V_0^{Nd}`'s roots".

A simpler route avoids the division and the remainder argument. On the disc,
`ord_P(ψ) = N·E(P) + Nd·ord_P(x − x_A)` holds with **equality** at every `P`, including `A`, since
`ψ = (x − x_A)^{Nd}·φ`. So one application of Lemma 7 to `ψ/c` gives `ψ/c = u₁·W^N·V_0^{Nd}`, and
`ψ′ = u₁·(V_0/V)^{Nd}·W^N`. This also replaces the next bullet ("`ψ′` as a unit times `W^N`").

Is the step needed? Yes, in the y-chart: TA needs a parameter of the disc, and `x − x_A` is not one
when `e_0 ≥ 2`.

*Suggested fix.* Say "with multiplicity", or switch to the one-step Weierstrass factorization.

### M3. The change of uniformizer is mostly in the library already — **minor** (brief item 4)

*Location:* §2.6, "Change of uniformizer"; §2.11, "y-chart only".

`Risch.JacK.res_change` (`Risch/JacK/ResChange.lean:94`, ADR 0027, listed in ADR 0038's reuse list)
proves residue invariance under `t = s·U` with `U(0) ≠ 0`, over any field of characteristic 0, for
a polynomial numerator. Step 6 needs it with `U = V`. Here `V(0) ≠ 0` **in ℚ**, by H6, although
`V(0) ≡ 0 (mod p)`; that is irrelevant, because the residue is taken over ℚ. The only new piece is
extending to a power-series numerator by truncating at degree `m − 1`, which is small.

The change is needed in the y-chart: TA reads residues in `s`, and Lemma 4 reads them in `x − x_A`.

*Suggested fix.* Cite `res_change`, and say that H6 enters there through `V(0) ≠ 0`.

### M4. Step 6 attributes `ω_h`'s regularity over `x_A` to H6; it holds at every affine point — **minor**

*Location:* §2.6, "Poles over `x_A`"; the "Compared with ADR 0038" paragraph.

`ω_h = h·dx/F_y = −h·dy/F_x` is regular at every affine point of the smooth curve `C`, with or
without H6. H6's only role in step 6 is Lemma 4, the trace–residue compatibility at an unramified
fibre. This matters for the "which hypothesis is for what" accounting (U1), and for any later attempt
to drop H6.

*Suggested fix.* Reword.

### M5. Lemma 6's proof skips Nakayama and locality; the answer to §2.10 question 2 is yes — **minor**

*Location:* Lemma 6, the "Completion" bullet.

The pairwise comaximality of the `R̄_j` follows from "coprime mod `t`" by Nakayama: each quotient is
finite over `𝔽_p⟦t⟧`. That each `Ā_j` is *the* completion at `Q̄_j` uses that `Ā_j` is local: its
reduction mod `t` is `𝔽_p[y]/(q_j^{e_j})`.

With those two lines, Lemma 6 is right also when `e_j > 1`:
- `Ā_j` is a complete DVR, free of rank `r_j = e_j·f_j` over `𝔽_p⟦t⟧`, with residue degree `f_j`;
- so `v(t) = e_j` by `e·f = r_j`;
- and `v_t(N_j a) = f_j·v(a)` is the standard formula, with `N_j` the field norm, since the module
  rank equals the field degree.

### M6. §2.10 question 4: H4's projective part is used, through irreducibility, and is needed for completeness — **minor** (an answer, with a suggested note)

Soundness uses smoothness at infinity mod `p` only to get the irreducibility of `C̄`. Affine
smoothness alone does not give irreducibility. For example, for `n = 3` and `p ≥ 5`, take
`F_n = (y − x)³ + p·x³`. It is squarefree over ℚ, so H2 holds, and it reduces to `(y − x)³`. Then
`F = F_n + …` can reduce to `(y − x)(y − x − 1)(y − x − 2)`: three parallel lines, smooth affinely,
meeting only at infinity, and reducible.

H4 is also what completeness needs (G3a: the genus of `C̄`, Riemann–Roch, the `ω̄_h` basis).

*Suggested fix.* Keep H4 as stated, add a note that its projective part is needed, and require
P1's Nullstellensatz certificate to cover the points at infinity. The degenerate-settings row "`F̄_n`
not squarefree … not needed" is correct for soundness, and H4 still guarantees a smooth projective
`C̄` for completeness.

### M7. Chart-dependent pieces missing from §2.11's list — **minor** (§2.11's second question)

*Location:* §2.11, "What it removes".

Beyond the `V`-division and the change of uniformizer, these are y-chart only:
1. the parametrization of the residue disc by `X(s)` (Hensel in `x`, step 5's "the tube is the disc");
2. the checker's Taylor-matrix computation in the y-chart: Newton's iteration for `X(s)`, and
   `ω_h/ds = −h/F_x`. This is checker code, so it belongs to the trust base, with its own soundness
   lemma;
3. "`V̄ ≠ 0`";
4. step 2 at `j = 0` with `e_0 ≥ 2`, which occurs only in the y-chart.

Item 4 saves no Lean, since ramified tubes `j ≠ 0` occur in both charts. Items 1–3 do save Lean.

## Brief item 3: Lemma L and both coordinate norms

- **Lemma L (LL) as used in step 7 matches the library.** `ell_congr` needs `p ≠ 2`, `μ ≥ 1`, and `W`
  and `V` distinguished in `ℤ_p[X]` with `W* ≡ V* (mod p^μ)`. Here `V = s^d`, and `μ ≥ 1` comes from
  `W ≡ s^d` (H7). `W ∈ ℤ_(p)[s]`: it is `u_x(x_A + s)` in the x-chart and `u_y(y_A + s)` in the
  y-chart, worth saying in step 5. `kernel_core`'s inputs are one disc (`κ = 1`), integral Taylor
  coefficients (step 7's integrality), and `hrank` from rank `d` mod `p` (H9). No hypothesis of the
  library's LL or TA refers to the curve's equation, so §2.7's "reused unchanged" claim is right.
  Column signs (ADR 0038's `(−1)^{k+1}`) do not affect H9.
- **Lemma 8 is correct.** Integrality of the roots of monic `ℤ_(p)`-polynomials, plus reduction of
  roots, gives both directions (the "other direction" remark is right). The two-coordinate necessity
  is real (N5, N7). See U2 for the `p`-unit condition on `κ` and for the witness format.

## Brief item 5: should milestone 4 restrict to the x-chart?

**Recommendation: yes. Restrict the checker to `F̄_y(Ā) ≠ 0` for milestone 4, and keep the y-chart
text in the ADR as an unbuilt appendix, corrected per E1, M1–M3.**

Reasons:
1. **No loss of reach in principle.** Given H6, `F_y(A) ≠ 0` in ℚ (or in `K`), so the x-chart fails
   only at the finitely many primes dividing its numerator. Every completeness argument (G3c) picks a
   prime from a cofinite set, so excluding finitely many more leaves completeness unchanged.
2. **It removes Lean on both sides of the trust boundary.** The proof loses the `V`-division, the
   change of uniformizer's extension, the `X(s)` disc parametrization and `V̄ ≠ 0`. The **checker**
   loses its y-chart Taylor computation (M7). Checker code is trust base and needs sign-off.
3. **The y-chart pieces are the least tested.** Per E1, no evidence so far executes them.
4. **The fallback is sound and can come later.** The linear change `x = x′ + λy`, with `λ ∈ ℤ_(p)`,
   `p ≥ n + 2`, `F̄_n(λ, 1) ≠ 0`, `λ·F̄_x(Ā) + F̄_y(Ā) ≠ 0`, and H6 in the new coordinates (E2), is
   a sound substitute:
   - it fixes the line at infinity, so H2 is preserved;
   - H4, H7 and H8 are coordinate-free;
   - H9's rank is intrinsic: rank `d` iff the `ω̄` in the span that vanish to order `≥ d` at `Ā` form
     a space of dimension `g − d`. The span of the `ω_h` is invariant under a linear change with
     Jacobian 1;
   - principality transfers along the isomorphism of coordinate rings.

   It is needed only if a measured corpus reach (checklist item 9: through the Lean entry points)
   shows primes forced into the y-chart. Add it then as an amendment.

The only cost is a producer that must sometimes skip a prime, or a base point. That is the producer's
business and untrusted.

## Brief item 6: is the conclusion what milestone 4's completeness needs?

The conclusion has the right *shape*: "no `N ≥ 1` has `N·X` principal" is `kprime5_ofR3`'s. It is
what the `torsion_iff_red_*` route consumes: torsion in the kernel of reduction implies zero.

It is not yet in the right *setting*, and the completeness side is not yet stated:
- **G2:** PK′ must hold over a number field with a degree-one prime;
- **G3:** H9's link to `ℓ(dĀ) = 1` through the `ω̄_h` basis, the automatic affineness of the
  constructed `E`, and the cofiniteness of the prime conditions.

With those, the plane analogue of `torsion_iff_red_bK3` should go through as milestone 3's did:
`exists_cert`-style internal certificate data, the checker's conjuncts as separate hypotheses, and
`hL : ∀ d ≤ g` replaced by "`det M_g ≢ 0 (mod p)`".

## §2.9: does the evidence test what matters?

Only partly.
- **Positive rows.** By the sanity anchor above, PK′ is classically true. So the 273 + 271 positive
  rows (`v(Λ) = μ` where H9 holds) can fail only through a harness bug or a mis-stated hypothesis.
  They cannot distinguish a correct proof from a flawed one.
- **What they actually test:**
  - the library's LL and T6 (proved in Lean);
  - the integrality of the `ω_h` on the disc in both charts;
  - check (i)'s and the Taylor matrix's computation;
  - Riemann–Roch's "rank `d` iff `ℓ(dĀ) = 1`" (useful for G3a; it should become a lemma).

  These are worth having as tests of the checker's *computations*, and as evidence that the
  hypotheses are not vacuous: H9 holds on many genuine rows.
- **The new steps are tested little or not at all.** Steps 1–6 live under the contradiction
  hypothesis, so they can be exercised only on **principal** divisors whose `E` reduces to `Ā`, and
  steps 1–6 do not use H9. Of the controls:
  - **N1** checks `Λ = 0`, which is TA, already proved.
  - **N4′** checks step 6's degree bound exactly, but over ℚ: it is chart-independent and never
    reaches the change of uniformizer.
  - **Nothing** checks:
    - step 2's per-tube Weierstrass degrees `wdeg N_j(ψ) = Nd·r_j`, the gap G1;
    - step 4's congruence (4), the new Lemma S′;
    - step 5's `ψ′ ∈ ℤ_p⟦s⟧` and (6) in the y-chart;
    - `res_s = res_t`.
- **E1:** the y-chart rows do not exercise the y-chart pieces, contrary to §2.11.
- **Unreported coverage.** The harness does not report the fibre types `(e_j, f_j)` over `x̄_A`.
  §2.10 question 2 asks exactly about `e_j > 1`, so it is unknown whether any row had a ramified tube
  `j ≠ 0` or a tube with `f_j > 1`. "A point of `E` over `x_A` other than `A`" (a degenerate-settings
  row) is likewise not exercised.
- **Controls N2 and N5** are well chosen and non-vacuous. N5's honest in-disc control on the same
  curve is the right pairing (checklist item 12).

*Suggested additions (cheap, in the existing harness):*
1. Principal controls `φ = 1 + p·h` (`h ∈ L(mA)`, `A` in each chart, with `m ≤ g` as well as
   `m > g`). On each, check:
   - (1);
   - per-tube `wdeg N_j(ψ) = Nd·r_j`;
   - (4);
   - in the y-chart, `ψ′`'s integrality and (6);
   - step 6's residues read in `s` and in `x − x_A`.
2. Report `(e_j, f_j)` per row, and force at least one curve with a ramified tube `j ≠ 0` mod `p`.
3. A forgery for step 4: a `ψ` whose `ψ̄` satisfies (3) but violates the degree bound (1), to show
   that (1) is what closes step 4 (rule 9b in spirit).

## Overall verdict

**The argument is correct in substance, and its two new steps work.** Lemma S′ by CRT plus the degree
count, and the residue step through Euler's formula, are sound and simpler than ADR 0038's. The
interfaces to TA and LL are exact. No issue requires a change of route.

**Before §2 is signed off:**
- close G1 (state and prove step 2's tube-norm lemma, and add it to §2.11);
- fix E1 and E2;
- add U1's columns.

**Before milestone 4's completeness statements are drafted:** close G2 (the K-form) and G3 (the
completeness link).

**Brief item 5:** restrict milestone 4 to the x-chart, with the coordinate change as a measured,
later amendment.

**§2.9:** add the principal controls above. As they stand, the numerics test the reused pieces and
the checker's computations, not the new proof steps.

---

## Resolutions (added by the ADR's author, 2026-12-08)

The report above is unchanged: the block between the two `---` separators, without the blank line before the
closing one, has sha256 `08eb9705c7085925c3c400a00fb67ed5434e226135ed4eff17cb454b09db2eee`, the same as
`~/scratch/review-adr62-s2/REPORT.md` (checked with `sha256sum` on 2026-12-08).

How each finding is resolved, with the lead's decisions of 2026-12-08: ADR 0062 §2.14 (one row per finding), in
`b60981f5` on `adr62-m4`. In short:
- milestone 4 is x-chart only (H10), and the y-chart and the coordinate change are a documented, unbuilt fallback
  (§2.13);
- G1 is Lemma 6′, G2 is §2.1a, and G3 is §2.12;
- E1 and E2 are corrected;
- U1, U2 and M1–M7 are addressed;
- the principal-divisor controls are run and recorded in §2.9.

The revisions await the reviewer's check.
