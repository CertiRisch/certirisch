# Review: ADR 0065 §10, Theorem CK′ (stage C0), paper argument

**Reviewer:** an independent session (did not write §10), 2026-12-13.
**Text reviewed:** `notes/decisions/0065-class-c.md` on `main` at `859ae816`: §0–§9 for context, §10.1–§10.8 in full,
then §10.9a–§10.9a.3 and §10.9. Compared step by step with ADR 0062 §2.1–§2.7 and §2.12 (PK′), and with the Lean
statement of `pkPrime` (`Risch/AlgC/M4/Top.lean:33`).
**Order of reading, as briefed:** my view of §10.1–§10.8 was written down (`~/scratch/review-adr65-c0/prelim-notes.md`)
before I opened §10.9a.
**What I ran:** two PARI/GP scripts in `~/scratch/review-adr65-c0/gp/` (`p5.gp`, `p5b.gp`), re-checking the nodal
quartic at `p = 5` (finding E3). I also read `hc4`/`hc4b` in the harness's `lib.gp`. I re-ran no other script of the
harness. No repository file was changed except this note.

Severities: **error** (a false step or claim the proof uses), **gap** (a missing argument or check, with the claim
believed true), **unclear** (correct, but stated so that it could be built wrongly), **minor**.

## Summary

I found **no error in the proof**. Steps 1–7 go through as written. I re-derived each replacement for PK′'s uses of
smoothness by hand: Lemmas C1, C2, C2′ (items 1–3), C3, C4, C5, C6, C8 and C9, and the step-6 degree count. The
dual-basis lemma (C9) is correct, and it is stronger than stated: it does not need HC6 (M4). The places where the text
is wrong are remarks that the proof does not use (M1, M3). The main open items are in the evidence: no test curve has
non-trivial structure at infinity (E1), and no instance passes all of HC1–HC10 with `E ≠ d·A` (E2). There are also
gaps in how the hypotheses and the completeness list are stated for C5 (U1, G1, G2).

## 1. The four replacements for PK′'s uses of smoothness (brief item 1)

**(1a) Normality by `checkMax` (Lemma C1). Correct.** Step 1 needs only "no affine pole ⇒ in `O`", and
`span_eq_integralClosure` gives `O = ⊕ ℚ[x]wᵢ`. The Dedekind argument is standard. Nothing about the plane model is
used.

**(1b) A basis normal at infinity, with exponents `δᵢ` (Lemma C2, step 1, step 4, step 6). Correct, and it does the
job.** I checked:
- the equivalence `ord_P(b) ≥ −M·e_P ∀P | ∞ ⟺ cdeg(b) ≤ M`: coordinates in the basis `z^{δᵢ}wᵢ` of `O_∞` are
  `bᵢ(1/z)·z^{M−δᵢ}`, a Laurent polynomial, regular at `z = 0` iff `deg bᵢ ≤ M − δᵢ`;
- the bound (1C);
- step 4's use of `δᵢ ≥ 1` (`i ≥ 1`): `deg b̄ᵢ ≤ Nd − δᵢ < Nd` together with `t^{Nd} ∣ b̄ᵢ(x̄_A + t)` forces `b̄ᵢ = 0`.
  This is the exact analogue of PK′'s `deg coef_k ≤ Nd − k`;
- step 6's bound `deg(xᵃβ) ≤ a + kNd − δᵢ ≤ kNd − 2`;
- Lemma C2′ item 1: the count `Σ_{δᵢ≤0}(1 − δᵢ) = 1` forces exactly one `δᵢ ≤ 0`, and it equals 0;
- item 2: `g = Σᵢδᵢ − n + 1 = Σ_{i≥1}(δᵢ − 1)`;
- item 3: the dual exponents at infinity give `deg hᵢ ≤ δᵢ − 2` (the dual basis of `z^{δᵢ}wᵢ` is `z^{−δᵢ}wᵢ*`, and
  `dx = −z⁻²dz`).

Soundness uses only the characteristic-0 `δᵢ`. The reduced certificate at infinity enters only through "`Ō` is a
domain" and through completeness (M9).

**(1c) The trace-dual basis in place of Euler (Lemma C3, step 6). Correct.** `Tr(ρ) = xᵃ·coefᵢ(Ψ_k)/(x − x_A)^{kNd}` by
`ℚ(x)`-linearity. With Lemma C4 and the pole analysis (`wᵢ* ∈ O_{(x−x_A)}` because `D(x_A) ≠ 0`, and the only pole of
`(φ/c − 1)ᵏ` is at `A`), this gives `res_A(η) = 0` exactly as in PK′.

**(1d) Idempotents of `O ⊗ ℤ_p⟦t⟧` in place of Hensel factors (Lemmas C5, C6, C6′, step 2). Correct.**
- HC10's witness does force a rank-one factor: `ε̄·(Ō/(x − x̄_A))` is spanned over `𝔽_p` by the `w̄ᵢε̄ = āᵢε̄`.
- The reduction of `Ô_j` is `Ā_j`, the completion of `Ō` at `Q̄_j`.
- The norm formula `v_t(N_j a) = f_j·v(a)` holds for any finite extension of complete discretely valued fields. It
  needs no separability, so wild tubes (`p ≤ e`) are fine (see M10).
- In the count, `Σ_{P∈T_j} ord_P(ψ) = Nd·r_j`. This uses `r_j = Σ_{P in tube j over x_A} e_P`, which is C6′'s
  structure at `t₀ = 0`.
- Tube membership is well defined. `Ô → 𝒪_{ℂ_p}` (`t ↦ t₀`, `wᵢ ↦ wᵢ(P)`) is a ring map, and its reduction factors
  through `Ô/(p, t) = Ō/(x − x̄_A)`, so the re-centred `e_j` takes the value 1 exactly on tube `j`.

## 2. The dual-basis lemma, C9 (brief item 2)

**Correct.** `Tr(wᵢ*·e_0) = Σ_k ε_k·Tr(wᵢ*w_k) = εᵢ`. In `Ô ⊗ Frac ℤ_p⟦t⟧`, the trace is the sum of the factors'
traces, so the same quantity is `Tr_{Ô_0}(π_0(wᵢ*)) = π_0(wᵢ*)`, since the rank is 1. So `ι_0(wᵢ*) = εᵢ ∈ ℤ_p⟦s⟧`. The
claim "integral with no discriminant condition" is right. On `A`'s tube every place is unramified, so the different
has no support there, and the trace computation gives the `p`-adic integrality for free.

- **M4 (minor; strengthens the lemma).** The proof cites HC6 for `D(x_A + t) ≠ 0` in `ℤ_p⟦t⟧`. That holds because
  `D ≠ 0` as a polynomial, so `D(x_A + t)` is a nonzero element of `ℤ_(p)[t]` (`D ∈ ℤ_(p)[x]` by HC2:
  `Tr(wᵢw_j) = Σ_k c_{ijk}Tr(w_k)` and `Tr(w_k) = Σ_l c_{kll}`). C9 needs only HC2, HC5 and HC10. *Fix:* drop HC6
  from C9's proof, and say it is used only in Lemma C4 and step 6's poles.

## 3. Check (i) with a supplied separator `θ` (brief item 3)

**Lemma C8 is correct.**
- An `x(P)` integral over `ℤ_(p)` puts `P` in the affine part over `x̄_A`, and so in exactly one tube.
- If `P` is in a tube `j ≠ 0`, then `θ̄ − θ̄(Ā)` is a unit on `L̄_j`, so `θ(P) − θ(A)` is a unit of `𝒪_{ℂ_p}`,
  against `ū_θ = (T − θ̄(Ā))^d`.
- `θ` is a witness in the sense of rule 9c: soundness holds for any `θ` that passes the check.
- The H8 reading is sound without separation (if a norm is not an exact `d`-th power, `E ≠ d·A`). Separation in
  characteristic 0 is needed only for the converse. It follows from HC10, not HC6: tube 0 holds only `A` over
  `t₀ = 0`, so every other place over `x_A` is in a tube `j ≠ 0`, where `θ(P) − θ(A)` is a `p`-adic unit.

**Cases.**
- *A singular point under `A`* (a node, or a tacnode whose branches are not vertical) is allowed. `A` is one place,
  unramified, and `θ` separates the branches. N2 confirms that `y` cannot be the separator.
- *A ramified `A`* is refused by HC6 (`D(x_A) = 0`), and independently by HC10.

**M2 (minor/unclear).** §10.2's remark says "Only HC6 and HC10 restrict `A`: `A` must be unramified over `x_A`", and
§10.6's row reads "`A` over a cusp, or any ramified `A`". HC6 restricts the **whole fibre**. An unramified `A` is also
refused when another place over `x_A` is ramified: a cusp, or a branch with a vertical tangent, elsewhere on the line
`x = x_A`, or through `A`'s own node. *Fix:* reword the remark, and add that §10.6 row with "refuse; another base
point".

## 4. Good reduction and the prime search (brief item 4)

**Trager is used correctly.**
- p. 66 defines good reduction: absolutely irreducible, with the genus unchanged.
- p. 68's test is "the integral basis stays an integral basis, and no non-constant functions without poles".
- HC4 is that test. It **implies** Trager's definition through Lemma C2′ over `𝔽_p` with the same `δᵢ`: genus
  `Σ(δᵢ − 1)`, and `H⁰ = 𝔽_p`.
- The proof needs more than the definition, namely that `Ō` *is* the normalization (Lemma C6). HC4 asserts exactly
  that.

The §10.2 remark "HC4 is Trager's good reduction" is accurate in this sense.

**Cofiniteness ((a)–(d)): yes, with two points to add.**

- **G1 (gap, for C5): why a reduced certificate checks for almost all `p`.**
  - What is needed: every condition of `checkMax`/`checkMaxAt` is either a polynomial identity among `p`-integral
    data, or the nonvanishing of one of finitely many fixed nonzero elements. §10.7 (c) lists the nonvanishing
    conditions (`w`, the denominators, `det`, `lc(c.p)`) from a reading of the checker, not from its code.
  - §10.9a.3 (3)(b) proposes the companion lemma for an **injective** map: the certificate mapped to `L` passes over
    `L`.
  - *Fix:* state both as one C5 lemma: "`checkMax` commutes with a ring map `ℤ_(p) → 𝔽_p` (or `ℚ → L`) that keeps
    `[the list]` nonzero". Derive the list from `Risch/GC/Defs.lean`'s `checkMaxAt`/`checkMax`, including every
    division and degree test.
  - `[CharZero]` (§10.9a.2) is a separate point. The compile probe settles it convincingly: only separability is
    needed, and `w ≠ 0` gives it. The open point at infinity (where `checkMaxAt` on `C.atInf` gets separability) is
    correctly flagged.
- **G2 (gap, small): the separator's existence.** §10.7 (c) lists "a separator `θ`" without a reason. *Fix:* take
  `θ ∈ O` lifting the idempotent of `A`'s factor of the étale `ℚ`-algebra `O/(x − x_A)` (HC6). It is `p`-integral, and
  it separates `Ā` mod `p` for every `p` outside a finite set: its coordinates' denominators, and the numerator of
  `D(x_A)`.
- **Domain.** §10.6's last row is right, and it should be the stated route. If both reduced certificates check, then
  `Ō ∩ Ō_∞` has `𝔽_p`-dimension 1 by the `δ`-count. So there is no non-trivial idempotent and `Ō` is a domain. Base
  change to `𝔽̄_p` (both certificates stay valid; smoothness) gives geometric irreducibility. No separate
  irreducibility certificate is needed, provided the reduced-`checkMax` soundness is stated for a reduced algebra
  that is not a field. Check this in C5: `span_eq_integralClosure` is stated for `FF C`, a field.
- (a), (b) and (d) are right.
  - For (a), the reduction of `wᵢ*` is the dual of `w̄`, because `T̄` is invertible over `𝔽_p(x)`. Lemma C9 mod `p`
    identifies the reduced Taylor matrix.
  - For (d), see M12.
- Degree-one primes come from `degOnePrimeNF`, as in PK′.

## 5. Lemma C6′ and §10.9a.3 (brief item 5)

**The norm argument for algebraic `t₀` is sound.**
- `Π_j N_j(b) = Norm_{K/ℚ(x)}(b)(x_A + t)`, because the norm commutes with base change.
- So at a transcendental `t₀`, every `N_j(b)(t₀)` is nonzero, and the left side of C6′ is 0 without any appeal to
  places of `K ⊗ ℂ_p`.
- Step 2 needs only the counts of `N_j(ψ)`'s zeros, and all of them are at algebraic `t₀` (`E`, `A`, and the fibre
  over `x_A`). Lemma C7's Weierstrass count in `𝔪_{ℂ_p}` therefore sees only algebraic zeros.
- **The proposed v2 restatement, over the places of `K ⊗ ℚ̄` (via `σ̄`) with "for `t₀ ∉ σ̄(ℚ̄)` the left side is 0",
  is sound, and I recommend it.**
  - It removes the transcendental base change entirely.
  - Tubes of `ℚ̄`-places are defined by the same reduction map.

**The unverified facts.**
- *`ℤ_p⟦t⟧` is `(p, t)`-adically complete.* True and standard, but C5 can avoid it (M6):
  - lift `ē` first over `Ô/(t)`, finite over the `p`-adically complete `ℤ_p`;
  - then lift `t`-adically in `Ô`, which is free over `ℤ_p⟦t⟧`;
  - or use the truncations §10.9a.3 (2) names.
  The **checker never needs `p`-adic idempotents** (it reads `ε̄`, and HC9's matrix over `k`: U1), so C5's lemma is
  an existence lemma only.
- *The completion of a Dedekind domain at a prime splits as the product over the places above it.* True and standard
  (a finite `A`-algebra tensored with `Â_𝔭`). This review did not check it against a source either. *Fix:* add a
  source to `~/sources-local/`, or plan it as a Lean lemma in C5.
- **M5 (minor; removes the last elementary unverified item).** The `e`-th-root normalization in (3)(c) is not
  needed. Over `L⟦u⟧` the minimal polynomial of a uniformizer `π` of a degree-one place is Eisenstein (`f = 1`,
  totally ramified). It stays Eisenstein over `ℂ_p⟦u⟧`, and an Eisenstein extension of a DVR is a DVR, free of rank
  `e`.
- (3)(b), normality over `L` from the certificate, is sound. `K_L` is a field, because `F` is absolutely
  irreducible. An alternative for the paper (not for Lean): a Dedekind `O` of finite type over `ℚ` is smooth over
  `ℚ`, so `O ⊗ ℂ_p` is smooth, hence regular and normal. That proves the v1 statement directly.

## 6. Degenerate settings, and what completeness needs (brief item 6)

**The table is right where it speaks.** Missing rows:
- **M10 (minor).**
  - *`p ≤ n`, or wild ramification in a tube `j ≠ 0`:* soundness is unaffected (`checkMax` is sound in any
    characteristic; C6's norm formula needs no separability). Only completeness may lose these finitely many primes.
  - *`A ∈ supp E`* (PK′'s review M1): covered by "verbatim", but the table should say so.
  - *The M2 row* above.
  - No machine-checked test backs the rows `g = 0`, `deg F > n` and `w_0 ≠ 1` (pre-sign-off checklist item 2). All
    three test curves have `deg F = n`.

**CK′'s conclusion is what class C's completeness needs.**
- It has `pkPrime`'s shape: `¬ ∃ a, PrincipalRel C (N • (E − d • A)) 0 a` over `K`, with `E` on the normalization's
  places (`pkPrime` already uses `HeightOneSpectrum (OC C)`).
- Its hypotheses map one to one onto `pkPrime`'s:
  - `normCoord C E θ` for `hiy`;
  - a rank-one witness for `hchart`;
  - `D(x_A) ≠ 0` for `hsep`;
  - the reduced certificates for `hgood`.
- The completeness outline (ADR 0062 §2.12 steps 1–4) uses exactly (a)–(d).

Two statement-level points:
- **U1 (unclear; matters for C5).**
  - *HC9's matrix.* §10.2 defines `M` from `εᵢ ∈ ℤ_p⟦s⟧` and calls it "exact computation". `pkPrime` reads H9 from
    `taylorP` over `K` with a left-inverse witness. *Fix:* define `M` over `k`, from the Taylor expansions at `A` of
    `wᵢ*`. These are well defined by HC6: Hensel over `k⟦t⟧` for the idempotent of `A`'s factor of the étale fibre.
    Then note that their image under `σ` equals C9's `εᵢ`: both are idempotents of `O ⊗ ℚ_p⟦t⟧` with the same
    reduction mod `t`, and such lifts are unique. HC9 is then "rank `d` mod `p` of a matrix over `𝒪_σ`", as in PK′,
    with its `p`-integrality a consequence of C9.
  - *`A` as data.* §10.1 says "`A` is a `ℚ`-rational affine place; `a_i := wᵢ(A)`". The checker receives
    `(x_A, a)`. *Fix:* state the check that makes this a place: `a_0 = 1` and `aᵢa_j = Σ_k c_{ijk}(x_A)·a_k`.
    Under HC6 such a homomorphism is exactly one place. C5 also has `Wᵢ(0) = a_i`, not only `≡`.
- **M8 (gap in §7's plan, not in C0).**
  - HC1 needs a basis **normal at infinity** and the `δᵢ`. C1's row in §7 lists "`OrderBasis` + `MaxCert` for finite
    and infinite parts", but not Trager's normalization at infinity (thesis §2.3) or the proof that such a basis
    exists. *Fix:* add both to C1's content and estimate.
  - Lemma C2′ item 1 (Trager p. 33) also *is* a decision procedure for decision 4's absolute irreducibility, read
    from the certificates. One `δᵢ ≤ 0` gives the scope side. More than one gives the refusal side: the constant
    field is then larger than `ℚ`. *Fix:* §5 should point to it.

## 7. Remarks with errors, and other minor points

- **M1 (minor; wrong direction, unused by the proof).** §10.2 remarks: "HC6 is stronger than H6 (all of the fibre
  unramified, not only `F(x_A, y)` squarefree)". It is the other way round. `disc_y F = D·(index)²`, so H6
  (`F(x_A, y)` squarefree) implies HC6 (`D(x_A) ≠ 0`). On a singular model HC6 is **weaker**: it allows `x_A` under a
  node, which is the point of class C. They coincide on class P. *Fix:* swap.
- **M3 (minor).** "On smooth plane curves CK′ is PK′ … `δᵢ = i`" needs H2 (`F_n` squarefree) as well as smoothness. A
  smooth plane curve tangent to the line at infinity has `e_P = 2` there, and its `δᵢ` differ. *Fix:* "on class P
  (H1, H2, H4)".
- **M6 (minor).** See §5: C5 is existence only, and `(p, t)`-completeness can be avoided.
- **M9 (minor).** Soundness uses from HC4 only: `Ō` normal at the maximal ideals over `x̄_A`, and `Ō` a domain, which
  the full reduced certificates give via the `δ`-count. Keep HC4 as stated (completeness needs all of it), but say
  which part soundness uses, so that C5's soundness proof does not depend on more than it needs.
- **M11 (minor).** HC2's "`y ∈ O_(p)`" is not used in §10.4, and C5 does not use `y`. Either say where it is needed
  (`E`'s witnesses or norms?) or drop it.
- **M12 (minor).** (d)'s model glues `O_(p)` with a `ℤ_(p)[z]`-lattice at infinity, but §10.1 defines `O_∞` over the
  local ring `ℚ[z]_{(z)}`. *Fix:* say that the chart at infinity is `⊕ ℤ_(p)[z]·z^{δᵢ}wᵢ`.
  - It is a ring by HC2's table at infinity.
  - It is integral at every finite `z ≠ 0`, because `wᵢ ∈ O`.
  - It agrees with `O_(p)` over `x ≠ 0, ∞`.
- **§10.6 wording (minor).** "`p` dividing the conductor" should read "`p` such that the reduced basis is not
  maximal". The conductor is an ideal of `ℚ[x]`, so "`p` divides it" needs a definition.

## 8. The evidence, §10.9a–§10.9a.3

**What it tests well.**
- Lemma C9 to high precision on three curves.
- The two residue routes agree (C3 + C4 against branch residues).
- The non-holomorphic forms have nonzero residues, a non-vacuity control. The misses (66/72, 63/72, 56/60) are
  plausibly coincidental zeros, but are not explained.
- **Lemma C6′ per tube against independently computed zeros**, 78/78. This includes a tube over the reduced node, a
  ramified rank-2 tube over the cusp, and ramified tubes `j ≠ 0`. This is the informative test, and it is well
  designed: the zeros come from number-field factorizations, and tubes are assigned through the reduced idempotent.
- The forgeries:
  - N1 shows that step 6's bound really depends on normality at infinity;
  - N2 shows that `θ` is needed;
  - (a) shows what normality buys (a rank-one tube);
  - (b) catches 68/68 permuted idempotents;
  - F1/F2 are near-honest forgeries, rejected only mod `p`, with F3 as the honest control.
  The (b′) row is honestly recorded as INFO. `N_j mod p` depends only on `ē_j`, so idempotent precision is not
  what C6′'s match tests. (b) is the real control.

**The HC4 caveat and the `p = 5` rows.**
- The caveat is accurate. The harness never runs the reduced `checkMax`.
- I read `hc4`/`hc4b` (`lib.gp:183–203`). For these three curves both forms are **sound sufficient tests**:
  - A squarefree `D̄` of full degree gives a unit index.
  - The second form refuses a repeated factor equal to the index denominator `x` (hard-coded: it is right for these
    curves only), and requires plane smoothness elsewhere.
  - Infinity *is* checked by the degree condition here. All three curves have `deg D = 2Σδᵢ`, so the discriminant of
    `z^{δᵢ}wᵢ` at `z = 0` is `lc(D)`, a unit exactly when `D̄` has full degree. The caveat's "does not check infinity
    beyond the degree" undersells this, but it would be true for a curve ramified at infinity.
- **I re-checked the nodal quartic at `p = 5` independently** (`gp/p5.gp`, `p5b.gp`):
  - `D = q`, of degree 10, with `lc(q) = 2021 ≡ 1` and `q(0) = −3888 ≡ 2 (mod 5)`;
  - `q mod 5 = (x + 4)·(x² + 4x + 2)²·(quintic)`, the same as the ADR's `(x² − x + 2)²`;
  - over both roots of `x² − x + 2` in `𝔽₂₅`, `F̄(x₀, Y)` has a triple root, and `gcd(F̄, F̄_Y, F̄_x) = 1`: smooth,
    tame `e = 3`.
  So HC4 holds at `p = 5`, and the `p = 5` rows are valid evidence. The ADR's account of them is correct.

**What the evidence does not test, and should, before C0 is signed off (the lead decides the timing).**
- **E1 (gap).** No test curve has non-trivial structure at infinity. All three have a unit discriminant at `∞`,
  `deg F = n`, and `δ` close to the plane `(0, 1, 2, …)`. So these are never exercised:
  - Lemma C2 with `e_P > 1`;
  - the certificate at infinity;
  - step 4 and step 6 with genuinely non-plane `δᵢ`;
  - the `deg F > n` row.

  §10.9's plan named "`y³ = x⁷ + …`-type non-cyclic models", and none was run. *Fix:* add one non-cyclic curve
  ramified at infinity, e.g. `Y³ + xY − x⁷ − 1` (`n = 3`, `deg F = 7`, totally ramified over `∞`; to be confirmed by
  the harness). Run C2/C2′ (genus by Riemann–Hurwitz against `Σ(δᵢ − 1)`), C9, the residue routes and N1 on it.
- **E2 (gap).** No row is an instance where **all of HC1–HC10 pass with `E ≠ d·A`**. HC7 with a real `θ` and `E`, and
  HC9's rank mod `p`, are never evaluated together. The principal controls have `E = d·A` in effect, and PK′'s §2.9
  had 123 positive cases. This is the joint non-vacuity of the hypotheses (pre-sign-off checklist item 10 in spirit).
  *Fix:* on the nodal quartic, with `A` on the node, produce at least one `(E, p)` passing HC1–HC10 (e.g. by ADR
  0062 §2.12's route: a divisor in the kernel of reduction, then Riemann–Roch), and record which checks it exercises.
- **E3 (done here).** The `p = 5` rows, above.
- Still open, and acknowledged by the ADR: a ramified tube holding ≥ 2 zeros at a prime where HC4 is certified.
- *Provenance.* The ADR says the §10.9a.1 scripts were written by a sub-agent, and that not every line was re-read. I
  read only `hc4`/`hc4b`, and they match the description.

## Verdict

**Theorem CK′'s paper proof is correct as written.** I found no error in §10.1–§10.8. Each of the four replacements
does the job smoothness did in PK′. The dual-basis lemma holds, with fewer hypotheses than stated (M4). Check (i)
with a supplied separator is sound, as are the allowed and refused cases at singular and ramified points. HC4 is the
right form of Trager's good reduction. Facts (a)–(d) give a cofinite set of good primes, once G1 and G2 are written
down. C6′'s proposed restatement over the places of `K ⊗ ℚ̄` is sound and removes the transcendental base change.

**Recommendation: accept C0 with minor revisions.**
- Before sign-off, fix the two wrong remarks (M1, M3) and state U1 (HC9 over `k`; `A`'s check).
- Add G1, G2, M2, M8 and M10 to the text.
- Adopt the v2 restatement of C6′, with M5's simplification.
- The two evidence gaps, E1 (a curve with structure at infinity) and E2 (one instance passing all of HC1–HC10), are
  the only items I would want done before the Lean stages rely on the theorem. Whether they come before or after
  sign-off is the lead's decision.

---

## Resolution (main session, 2026-12-13; added below the report, which is above unchanged)

**Provenance.** The report above is `~/scratch/review-adr65-c0/REPORT.md` verbatim: `diff` against this note's first
300 lines is empty. REPORT.md is identical to the reviewer's own single `Write` of it in the review session's transcript
(`~/.claude/projects/-home-claude-risch/80272d0e-….jsonl`: 1 write, 0 edits, 21,587 characters, equal), checked by
a script comparing the two.

**Resolutions.** The lead (2026-12-13) listed the revisions: fix M1, M3, M2; state U1; add G1, G2, M8, M10; adopt
C6′ v2 with M5; minor M4, M6, M9, M11, M12 and the conductor wording; evidence E1 and E2 before the re-check. All are
made in ADR 0065 draft v2 on branch `adr65-c0rev`. The finding-by-finding map is the ADR's §10.10; in brief:
- M1, M3, M2: §10.2 remarks corrected; M2's row added to §10.6.
- U1: HC9's matrix over `k` from the Taylor expansions at `A` (equal to C9's `εᵢ` by uniqueness of lifts); A's check
  in §10.1 and HC5; Lemma C5 now proves `Wᵢ(0) = aᵢ`.
- G1: one planned C5 lemma (`checkMax` commutes with ring maps keeping `den_j`, `det(num)`, `lc(c.p)`, `w` nonzero),
  the list read condition by condition from `checkMaxAt`/`checkMax`. G2: the separator lifting `A`'s idempotent.
- M8: §7's C1 row gains Trager's normalization at infinity (4,800–9,500; total 46,300–91,500, rounded range
  unchanged); §5 states the δ-count as the absolute-irreducibility decision.
- M10: the missing rows; `g = 0` machine-checked (`~/scratch/adr65/c0/m10/`); `deg F > n` by E1; the `w_0 ≠ 1` row
  corrected (`checkMax` does not require `w_0 = 1`; HC1's inspection does).
- C6′ v2 over the places of `K ⊗ ℚ̄`, with M5. Still unverified on paper: the completion of a Dedekind domain at a point
  splits over the places above it (planned as a C5 Lean lemma).
- M4, M6, M9, M11, M12, conductor wording: as proposed. Also corrected: Lemma C8's separation comes from HC10, not
  HC6 (review §3). The domain route of review §4 is the stated route, with the reduced-algebra soundness as a C5
  obligation (shared with C1's draft L2).
- E1: ADR §10.9a.4. E2: ADR §10.9a.5. E3: done by the reviewer.

The reviewer re-checks draft v2.
