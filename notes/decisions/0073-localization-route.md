# ADR 0073: the localization route for parametric answers

Status: **merged** (`da69428`, record `da694281`, 2026-12-19; gate 3, after main's `Adr70Tty` fix `ee617092c`;
gates 1 and 2 failed only on `Test/Adr70Tty.lean`, records `3f77fee0` and `ff884eec`). Signed off by the lead,
2026-12-19, on `41a3b634`: §4's definitions including `realFormAt` and the amended `DRegT`, §5's statements, the
checklist results, stop rule 3,600 lines in `Risch/Loc`. The `Tool/Param.lean` wiring of `claimText` is routed by the
lead to the main session. Every statement below is proved, no `sorry`, axioms `propext`, `Classical.choice`,
`Quot.sound`.
Owner: the analytic-model session. Number reserved on main (`2b00f49e`).

Context: ADR 0070 §8.2, "Assessment: specializing through the localized ring" and "Planned follow-up" (the lead,
2026-12-17: adopted; owner the analytic session or a small ADR of its own). Design history and the lead's decisions,
verbatim, are in `~/scratch/loc/design.md`; they are summarized in §2.

## 1. What it gives

A parametric `integral` answer over `K₀ = FQ k` (`ℚ(c₀, …, c_k)`) is a certificate `c` checked by
`checkTowerIntegralK T f c`. This ADR proves what it means at a parameter value `a₀ ∈ ℂ^{k+1}`:

- **(C)** at every `a₀` where the certificate's data are regular (the local ring at `a₀`), the certificate's identity
  holds between germs of meromorphic functions at every point `z₀` where generator germs realize the tower;
- **(T)** a computable, witness-checked exclusion list `D` (integer polynomials in the parameters) such that
  `D(a₀) ≠ 0` implies that regularity (`checkDAll`, sound by LOC-T4); the claim printed is "for every `a` with
  `d(a) ≠ 0` for each `d ∈ D`", and zeros of `D` are **not covered by this proof** (not failures: `a/(x² + 1)` has
  `a ∈ D` and its answer holds at `a = 0`);
- **(R)** at real `a₀` outside `D`'s zeros, on any open interval carrying realizing generators where the integrand is
  analytic, a real antiderivative on the whole interval that differs from the real form `realFormAt` by a locally
  constant function off a discrete set; and **non-vacuity**: such `a₀` and intervals exist (every nonempty open
  interval contains one).

## 2. Decisions taken (the lead, 2026-12-17/18/19)

1. Keep L1's structure (a derivation-closed subring mapping into meromorphic germs); the exclusion is a polynomial
   condition `D(a₀) ≠ 0`. Definitions and statements approved in principle (2026-12-18).
2. `DMon` includes nonzero integer constants (approved 2026-12-18): integer contents of denominators (`4a²`) are
   nonzero everywhere and need no exclusion.
3. Corpus measured through the Lean entry points before the proofs (27/27, 54/54; §9).
4. The class-3 exp clause of `DRegT`/`chkT` certifies `b₀` regular as well (`P0.1 b₀`), approved 2026-12-18. Record:
   `b₀ = x/a + 1/(a(a−1))` has `D b₀ = 1/a`, regular and nonzero at `a = 1`, with `b₀` not regular there; the clause
   without `P0.1 b₀` accepts it. **Correction (2026-12-18, noted by the lead):** the full checker's `chkTower` already
   certifies the exp argument regular, so no certificate passed the draft checker through this clause; the clause is
   what `dRegT_sound`'s proof uses (`b₀` regular at level 0, while `GensOK` gives `b` regular at level `n`).
   Permanent probe: `Test/LocReal.lean` (both facts).
5. Non-vacuity option (b): towers with exp/log generators, generators built near points where their arguments are
   analytic; worked examples `∫ 1/(x² + a²)` at `a₀ = 2` on `ℝ` and `∫ e^{ax}` at `a₀ = 1` (2026-12-18).
   `realFormAt` approved in principle, final sign-off with this draft.
6. The "a₀ real" gap closed: a real `a₀` with `D(a₀) ≠ 0` exists since `checkDAll` refuses zero factors (2026-12-19).
7. Printing `D`: an untrusted factoring pass re-checked by multiplying back (`4a² → a ≠ 0`), and the wording "not
   covered by this proof" (2026-12-18).

## 3. Layers and files

| layer | file | lines | content |
|---|---|---|---|
| E | `Risch/Loc/Eval.lean` | 188 | `evPoly`, `P a₀`, `LocRing`, `evLoc`, `ι`, `RegAt`, `evalAt` (total); ring laws on `RegAt` |
| L, C | `Risch/Loc/Spec.lean` | 872 | partial homs `IsPHom`, one `Frac` level (`fracReg`/`fracSp`), `specT`, `GensOK`, the chain rule on the subring (LOC-L3), partial Newton/Vieta, `contribK_soundP`, `AllReg`, `loc_sound`, `loc_germ` |
| T | `Risch/Loc/Excl.lean` | 920 | `DMon`, `DRegQ`, `DNZQ`, `DRegT` (classes 1–3), `DTower`, `DAll`, LOC-T1–T3; the checker `DWit`, `chkT`, `checkDAll` and LOC-T4 |
| R | `Risch/Loc/Real.lean` | 870 | local coherence (R2), AC-3c's real form over germ data (R1), `realFormAt` and LOC-R (R3), non-vacuity (R4, R4a) |
| print | `Risch/Loc/Print.lean` | 179 | untrusted: factoring pass, `checkFactored` (+ `checkFactored_sound`), `claimText` |
| tests | `Test/LocReal.lean` | 435 | worked examples `ex_exp`, `ex_atan`; run links; probes |
| check | `Test/Adr73Statements.lean`, `scripts/test_adr73_statements.py` | 574 + 173 | rule 14 |

`Coverage3c` (AC-3c) is unchanged: R1 restates its argument over data (`sp`, `rA`, `κ`, `roots`) because only
partial homs exist at `a₀`.

## 4. Definitions (for sign-off)

All are pinned by their equations in `Test/Adr73Statements.lean` (recursive ones case by case).

- **E:** LOC-D1 `evPoly`, D2 `P`, D3 `LocRing`, D4 `evLoc`, D5 `ι`, D6 `RegAt`, D7 `evalAt`.
- **L/C:** D8 `IsPHom` (a partial ring hom: `Reg` closed under the ring operations and inverses of nonzero values,
  `sp` additive and multiplicative on it), D9 `evalF`/`fracReg`/`fracSp`, D10 `specT`, D11 `GensOK`, `specPoly`,
  `rootsAt`, `rootArgAt`, D12 `AllReg`, D13 `antiGermAt`.
- **T:** D14 `DMon`/`DRegQ`, `DNZQ`, `fracD`/`fracDNZ`, D15 `DRegT0`/`DMono`/`DOne`/`DRegT` (as amended, §2 item 4),
  D16 `DTower`, D17 `DAll`; the checker D18–D20 `DWit` (table entries `(x, p, ns, ds, zd, zn)`: "regular" checks
  `zd·x·Π ds = p` with `zd ≠ 0`, "nonzero" checks `zd·x·Π ds = zn·Π ns` with `zd, zn ≠ 0`), `chkRegQ`, `chkNZQ`,
  `chkT0`/`chkMono`/`chkDown`/`chkOne`/`chkT`, `chkTower`, `checkDAll` (refusing a zero factor), `DWit.DR`.
- **R:** D-R `realFormG` (the real form over data) and **`realFormAt a₀ := realFormG (evalAt a₀) (rootsAt a₀)`**
  (AC-3c's `realFormK` with coefficients read at `a₀` and the root sums over the roots of `R` read at `a₀`).

Meaning-preserving refactors made while proving (no sign-off change): `DRegT0`/`chkT0` split out (a nested call on
`.base` made `DRegT` well-founded and opaque), and the named clauses `DMono`, `DOne`, `chkMono`, `chkOne`, `chkDown`.

## 5. Statements (for sign-off; proved)

Copied in `∀`-form in `Test/Adr73Statements.lean` (19 statements, each `type_of% copy = type_of% repo := rfl` and
`#same_binders`). The main ones:

```lean
theorem loc_sound :
    ∀ {k : ℕ} {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ} {n : ℕ} (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀)
      {f : LvlK (FQ k) n} (c : TowerIntegralCertK T f) (hc : checkTowerIntegralK T f c = true) (hg : GensOK a₀ z₀ T g)
      (hr : AllReg (a₀ := a₀) (z₀ := z₀) T g f c),
      (specT a₀ z₀ T g).2 f = ((specT a₀ z₀ T g).2 c.v)′ +
      (c.logs.map fun cu => algebraMap ℂ (M z₀) (evalAt a₀ cu.1) *
        Differential.logDeriv ((specT a₀ z₀ T g).2 cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsAt a₀ rs,
        algebraMap ℂ (M z₀) α * Differential.logDeriv (rootArgAt (a₀ := a₀) T g rs α)).sum
```

```lean
theorem loc_germ :
    ∀ {k : ℕ} {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ} {n : ℕ} (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀)
      {f : LvlK (FQ k) n} (c : TowerIntegralCertK T f) (hc : checkTowerIntegralK T f c = true) (hg : GensOK a₀ z₀ T g)
      (hr : AllReg (a₀ := a₀) (z₀ := z₀) T g f c) (ℓ : LvlK (FQ k) n → M z₀)
      (ρ : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → M z₀)
      (hℓ : ∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG z₀ ∧ expAn z₀ (ℓ cu.2) = (specT a₀ z₀ T g).2 cu.2)
      (hρ : ∀ rs ∈ c.roots, ∀ α ∈ rootsAt a₀ rs, ρ rs α ∈ AnG z₀ ∧ expAn z₀ (ρ rs α) = rootArgAt (a₀ := a₀) T g rs α),
      (antiGermAt (a₀ := a₀) T g c ℓ ρ)′ = (specT a₀ z₀ T g).2 f
```

```lean
theorem dAll_sound :
    ∀ {k : ℕ} {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ} {n : ℕ} {D : List (R k)} (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0)
      (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) (hg : GensOK a₀ z₀ T g) {f : LvlK (FQ k) n}
      (c : TowerIntegralCertK T f) (hc : DAll D T f c),
      AllReg (a₀ := a₀) (z₀ := z₀) T g f c
```

```lean
theorem checkDAll_sound :
    ∀ {k : ℕ} (w : DWit k) {n : ℕ} (T : TowerK (FQ k) n) {f : LvlK (FQ k) n} (c : TowerIntegralCertK T f)
      (h : checkDAll w T f c = true),
      DAll w.DR T f c ∧ ∀ d ∈ w.D, denK k d.val ≠ 0
```

```lean
theorem loc_germ_of_D :
    ∀ {k : ℕ} {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ} {n : ℕ} {D : List (R k)} (T : TowerK (FQ k) n) {f : LvlK (FQ k) n}
      (c : TowerIntegralCertK T f) (hc : checkTowerIntegralK T f c = true) (hDc : DAll D T f c)
      (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) (g : Fin (n + 1) → M z₀) (hg : GensOK a₀ z₀ T g) (ℓ : LvlK (FQ k) n → M z₀)
      (ρ : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → M z₀)
      (hℓ : ∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG z₀ ∧ expAn z₀ (ℓ cu.2) = (specT a₀ z₀ T g).2 cu.2)
      (hρ : ∀ rs ∈ c.roots, ∀ α ∈ rootsAt a₀ rs, ρ rs α ∈ AnG z₀ ∧ expAn z₀ (ρ rs α) = rootArgAt (a₀ := a₀) T g rs α),
      (antiGermAt (a₀ := a₀) T g c ℓ ρ)′ = (specT a₀ z₀ T g).2 f
```

```lean
theorem loc_real :
    ∀ {k n : ℕ} {a₀ : Fin (k + 1) → ℂ} {D : List (R k)} (T : TowerK (FQ k) n) {f : LvlK (FQ k) n}
      (c : TowerIntegralCertK T f) (hc : checkTowerIntegralK T f c = true) (hDc : DAll D T f c)
      (hreal : ∀ i, (a₀ i).im = 0) (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) (J : Set ℝ) (hJo : IsOpen J)
      (hJc : IsPreconnected J) (g : ∀ s : ℝ, s ∈ J → Fin (n + 1) → M (s : ℂ))
      (hg : ∀ (s : ℝ) (hs : s ∈ J), GensOK a₀ (s : ℂ) T (g s hs)) (hcoh : ∀ i, CohF J fun s hs => g s hs i)
      (Fc : ℂ → ℂ) (hF : ∀ s ∈ J, AnalyticAt ℂ Fc s)
      (htop : ∀ (s : ℝ) (hs : s ∈ J), (specT a₀ (s : ℂ) T (g s hs)).2 f = mk (s : ℂ) Fc (hF s hs).meromorphicAt),
      ∃ Z : Set ℝ, (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z) ∧
      ∃ (V : ℝ → ℂ) (U : LvlK (FQ k) n → ℝ → ℂ) (S : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → ℝ → ℂ)
        (θ : RootSumC (FQ k) (LvlK (FQ k) n) → ℂ → ℝ → ℝ),
        RealRep (J \ Z) (fun s hs => (specT a₀ (s : ℂ) T (g s hs.1)).2 c.v) V ∧
        (∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => (specT a₀ (s : ℂ) T (g s hs.1)).2 cu.2) (U cu.2)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsAt a₀ rs,
          RealRep (J \ Z) (fun s hs => rootArgAt (a₀ := a₀) T (g s hs.1) rs α) (S rs α)) ∧
        (∀ rs ∈ c.roots, ∀ α ∈ rootsAt a₀ rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α)) ∧
        ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (Fc t).re t) ∧
          ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - realFormAt a₀ c V U S θ y = F t - realFormAt a₀ c V U S θ t
```

```lean
theorem realization_dense :
    ∀ {k n : ℕ} {a₀ : Fin (k + 1) → ℂ} {D : List (R k)} (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0) (T : TowerK (FQ k) n)
      (hT : DTower D T) (a b : ℝ) (hab : a < b),
      ∃ l u, Set.Ioo l u ⊆ Set.Ioo a b ∧ l < u ∧ ∃ G : Fin (n + 1) → ℂ → ℂ,
      ∃ hG : ∀ s ∈ Set.Ioo l u, ∀ i, AnalyticAt ℂ (G i) (s : ℂ),
        ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u), GensOK a₀ (s : ℂ) T fun i => mk (s : ℂ) (G i) (hG s hs i).meromorphicAt
```

```lean
theorem exists_real_avoid :
    ∀ {k : ℕ} (D : List (R k)) (hD : ∀ d ∈ D, d ≠ 0),
      ∃ a₀ : Fin (k + 1) → ℂ, (∀ i, (a₀ i).im = 0) ∧ ∀ d ∈ D, evPoly a₀ d ≠ 0
```

```lean
theorem loc_real_nonvacuous :
    ∀ {k n : ℕ} {D : List (R k)} (hD0 : ∀ d ∈ D, d ≠ 0) (T : TowerK (FQ k) n) {f : LvlK (FQ k) n}
      (c : TowerIntegralCertK T f) (hDc : DAll D T f c),
      ∃ a₀ : Fin (k + 1) → ℂ, (∀ i, (a₀ i).im = 0) ∧ (∀ d ∈ D, evPoly a₀ d ≠ 0) ∧
      ∀ a b : ℝ, a < b → ∃ l u, Set.Ioo l u ⊆ Set.Ioo a b ∧ l < u ∧
        ∃ (g : ∀ s : ℝ, s ∈ Set.Ioo l u → Fin (n + 1) → M (s : ℂ))
          (_ : ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u), GensOK a₀ (s : ℂ) T (g s hs))
          (_ : ∀ i, CohF (Set.Ioo l u) fun s hs => g s hs i)
          (Fc : ℂ → ℂ) (hF : ∀ s ∈ Set.Ioo l u, AnalyticAt ℂ Fc s),
          ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u),
            (specT a₀ (s : ℂ) T (g s hs)).2 f = mk (s : ℂ) Fc (hF s hs).meromorphicAt
```

```lean
theorem loc_real_nonvacuous_of_check :
    ∀ {k n : ℕ} (w : DWit k) (T : TowerK (FQ k) n) {f : LvlK (FQ k) n} (c : TowerIntegralCertK T f)
      (h : checkDAll w T f c = true),
      ∃ a₀ : Fin (k + 1) → ℂ, (∀ i, (a₀ i).im = 0) ∧ (∀ d ∈ w.DR, evPoly a₀ d ≠ 0) ∧
      ∀ a b : ℝ, a < b → ∃ l u, Set.Ioo l u ⊆ Set.Ioo a b ∧ l < u ∧
        ∃ (g : ∀ s : ℝ, s ∈ Set.Ioo l u → Fin (n + 1) → M (s : ℂ))
          (_ : ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u), GensOK a₀ (s : ℂ) T (g s hs))
          (_ : ∀ i, CohF (Set.Ioo l u) fun s hs => g s hs i)
          (Fc : ℂ → ℂ) (hF : ∀ s ∈ Set.Ioo l u, AnalyticAt ℂ Fc s),
          ∀ (s : ℝ) (hs : s ∈ Set.Ioo l u),
            (specT a₀ (s : ℂ) T (g s hs)).2 f = mk (s : ℂ) Fc (hF s hs).meromorphicAt
```

```lean
theorem specT_isPHom :
    ∀ {k : ℕ} {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ} {n : ℕ} (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀),
      IsPHom (specT a₀ z₀ T g).1 (specT a₀ z₀ T g).2
```

```lean
theorem specT_D :
    ∀ {k : ℕ} {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ} {n : ℕ} (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀)
      (hg : GensOK a₀ z₀ T g) {z : LvlK (FQ k) n} (hz : (specT a₀ z₀ T g).1 z),
      (specT a₀ z₀ T g).1 (T.D z) ∧ (specT a₀ z₀ T g).2 (T.D z) = ((specT a₀ z₀ T g).2 z)′
```

```lean
theorem dRegT_sound :
    ∀ {k : ℕ} {a₀ : Fin (k + 1) → ℂ} {z₀ : ℂ} {n : ℕ} {D : List (R k)} (hD : ∀ d ∈ D, evPoly a₀ d ≠ 0)
      (T : TowerK (FQ k) n) (g : Fin (n + 1) → M z₀) (hg : GensOK a₀ z₀ T g),
      (∀ z, (DRegT D T).1 z → (specT a₀ z₀ T g).1 z) ∧
      (∀ z, (DRegT D T).2 z → (specT a₀ z₀ T g).1 z ∧ (specT a₀ z₀ T g).2 z ≠ 0)
```

```lean
theorem base_isPHomC :
    ∀ {k : ℕ} (a₀ : Fin (k + 1) → ℂ),
      IsPHom (RegAt a₀) (evalAt a₀)
```

```lean
theorem evalAt_real :
    ∀ {k : ℕ} {a₀ : Fin (k + 1) → ℂ} (ha : ∀ i, (a₀ i).im = 0) (x : FQ k),
      (evalAt a₀ x).im = 0
```

Also pinned: `evalAt_fvar`, `evalAt_ratCast`, `specT_cst`, `loc_real_nonvacuous_at` (the same at a given `a₀`).

## 6. Rule 9c table

| stage | input | kind |
|---|---|---|
| C (`loc_sound`) | `T`, `f`, `c` | problem data and the checked certificate (`checkTowerIntegralK`) |
| C | `g` (generator germs) | realization, a hypothesis (`GensOK`), not chosen by a producer |
| T (`checkDAll`) | `w : DWit` (`D`, table) | **witness**: any `w` passing the check is sound (LOC-T4); every sub-question (which coefficients need regularity or nonvanishing) is computed by `chkT`/`checkDAll` from `T`, `f`, `c` |
| T | `D` | part of the witness; the claim quantifies over `D`'s non-zeros, invariant under the choice of passing `w` |
| R (`loc_real`) | `J`, `g`, `Fc` | realization data, hypotheses; existence proved (R4) |
| print | factorization `(F, fs)` | untrusted, re-checked (`checkFactored`); fallback to `D` unfactored |

Completeness is not claimed: `D` is not tight (`a/(x² + 1)` gets `a ∈ D`), and the statements say so by their form
("`D(a₀) ≠ 0` implies"), never "iff".

## 7. Degenerate settings

| setting | outcome | test |
|---|---|---|
| characteristic `p`, zero derivation | not applicable: `FQ k` has characteristic 0; the derivation is the tower's | — |
| `a₀` a zero of `D` (`e^{ax}` at `a = 0`) | not covered (the answer `e^{ax}/a` is undefined there) | `Test/LocReal.lean`: `dOf eExp`, the `spEval … 0` guard |
| `a₀` a zero of `D` where the answer holds (`a/(x² + 1)` at `a = 0`) | not covered by this proof; wording says so, not "fails" | `claimOf eA21`, wording guard |
| `D = []` | every `a₀` covered (`e^x/(e^x + a)`, `x/(x² + a)`, `1/(x + a)²`, `log(x + a)`) | corpus (§9) |
| zero factor in `D` (vacuous claim) | refused | `withRun eExp (… pzero …) == some false` (two forms) |
| `zd = 0`, `zn = 0` witnesses | refused | `zd := 0` (eHalf), `zn := 0` (eAtan) guards |
| wrong integer content (`zd := 1` where `4`) | refused | eHalf guard |
| out-of-range index in a table entry | reads `1`: the identity must then hold as stated, so safe | mutant M5 |
| empty table | refused unless nothing needs certifying | dropFactor/forgery guards (honest tables needed) |
| `k = 0` | covered (all examples) | worked examples |
| root-sum discriminant vanishing at `a₀` | excluded: `lc R`, `e` certified nonzero (class 4); distinct roots from `u·R + v·R′ = 1` read at `a₀` | `contribK_soundP` (separability) |
| log argument specializing to `0` | excluded (`AllReg`: `sp u ≠ 0`, class certificate `DNZQ`/`DRegT.2`) | `dAll_sound` |
| generator degenerating (`e^{0·x}` at `a = 0`) | excluded: class 3 needs `D b₀` nonzero at `a₀` | `e^{ax}` at `a = 0` not covered |
| no realization / no real `a₀` | impossible for checked data | `realization_dense`, `exists_real_avoid` |

## 8. Honest-input controls

Every refusal has an honest counterpart accepted on the same input: `withRun eExp id`, `withRun eAtan id`,
`withRun eHalf id` (`== some true`), the honest factorization (`checkFactored … = true`), and `(chkT0 wB).2 (D b₀)`
for the `b₀` probe (`D b₀ = 1/a` certified nonzero).

## 9. Corpus reach through the Lean entry points (item 9)

Run: `runE (towerBuilderFQ k)` → `.viaP … (.integral c _)` → `checkDAll (produce …)` on U5's 32 entries
(`~/scratch/loc/run_probe2.sh`, against the proved module): **27 of 27 integral answers accepted** (5 `notElementary`
not applicable); **54 of 54** single-factor forgeries (`D[i] := 1`) refused. The printer's factorization re-checks on
all 27 (e.g. `1/(a x² + b x + c)`: "a ≠ 0 and 4*a*c - b^2 ≠ 0"; `1/(x² + a²)`: "a ≠ 0"; four answers need no
exclusion). The worked examples are tied to the run by `#guard`s (`linkOK`).

## 10. Non-vacuity (item 10)

`loc_real_nonvacuous_of_check`: from `checkDAll w T f c = true` alone, a real `a₀` with `D(a₀) ≠ 0`, and in every
nonempty open interval a nonempty open subinterval `J` with generators realizing the tower at `a₀` at each point
(coherently) and an analytic `Fc` with germs the specialized `f`: every hypothesis of `loc_real` holds.
`realization_dense` builds exp generators as `exp ∘ B` and log generators as a branch near a point where the argument
is analytic and nonzero. Worked examples with `J = ℝ`: `ex_exp`, `ex_atan` (`Test/LocReal.lean`). Failure-site row
F13 ("no realization exists").

## 11. Failure sites (item 7)

| # | failure site | excluded by |
|---|---|---|
| F1 | a datum of the certificate is not regular at `a₀` (a denominator vanishes) | `dAll_sound`, `dRegT_sound` |
| F2 | the checker accepts a witness whose `D` does not certify | `checkDAll_sound` |
| F3 | a zero factor in `D` (the claim is vacuous) | `checkDAll_sound`, `exists_real_avoid` |
| F4 | the specialization is not a homomorphism (division by a value vanishing at `a₀`) | `specT_isPHom`, `base_isPHomC` |
| F5 | the derivation does not commute with the specialization | `specT_D` |
| F6 | the identity fails at `a₀` though checked generically | `loc_sound` |
| F7 | roots of `R` collide or drop at `a₀` | `loc_sound`, `contribK_soundP` |
| F8 | a root-sum term `S(α)` vanishes at a root (no logarithm) | `rootArgAt_ne_zero` |
| F9 | a log argument specializes to `0` | `dAll_sound` |
| F10 | a class-3 denominator vanishes at the generator (transcendence lost at `a₀`) | `dRegT_sound` |
| F11 | the real form reads complex coefficients | `evalAt_real` |
| F12 | branch points accumulate in `J` | `exclSetG_discrete` |
| F13 | no realization exists (item 10) | `realization_dense`, `loc_real_nonvacuous` |
| F14 | no real `a₀` outside `D`'s zeros | `exists_real_avoid` |
| F15 | the germ identity holds but no real antiderivative on the interval | `realFormG_cross`, `loc_real` |
| F16 | the germs are not those of one function along `J` | `lc_specT`, `cohF_specT` |
| F17 | the printed condition differs from `D`'s | `checkFactored_sound` |

`python3 scripts/check_failure_sites.py notes/decisions/0073-localization-route.md --section "Failure sites" --draft
~/scratch/adr73/draft_all.lean` (the draft is `Risch/Loc/*.lean` concatenated):

```
ok   row F1: dAll_sound, dRegT_sound
ok   row F2: checkDAll_sound
ok   row F3: checkDAll_sound, exists_real_avoid
ok   row F4: specT_isPHom, base_isPHomC
ok   row F5: specT_D
ok   row F6: loc_sound
ok   row F7: loc_sound, contribK_soundP
ok   row F8: rootArgAt_ne_zero
ok   row F9: dAll_sound
ok   row F10: dRegT_sound
ok   row F11: evalAt_real
ok   row F12: exclSetG_discrete
ok   row F13: realization_dense, loc_real_nonvacuous
ok   row F14: exists_real_avoid
ok   row F15: realFormG_cross, loc_real
ok   row F16: lc_specT, cohF_specT
ok   row F17: checkFactored_sound
failure-site check passed (17 rows, draft /home/claude/scratch/adr73/draft_all.lean)
(exit 0)
```

## 12. Mutation table (item 8)

Spec `~/scratch/adr73/mutants.json` (draft: `Risch/Loc/{Eval,Spec,Excl,Real,Print}.lean`; tests: `Test/LocReal.lean`).
`python3 scripts/mutate_common.py ~/scratch/adr73/mutants.json --root ~/scratch/wt-loc --strict-listings`:

```
proofs sorried (rule 12): 154; kept: ['psListK_specP (equations)', 'downZ_spec (equations)']
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (13.2 s, peak 6074 MB)
M1 checkDAll without the zero-factor test: 1 #guard failures, 0 other errors -> caught
M2 chkRegQ without zd ≠ 0: 1 #guard failures, 0 other errors -> caught
M3 chkRegQ without the product identity: 4 #guard failures, 0 other errors -> caught
M4 chkNZQ without zn ≠ 0: 1 #guard failures, 0 other errors -> caught
M5 prodD reads an out-of-range index as 0: 1 #guard failures, 0 other errors -> caught
M6 chkT class 3 exp without P0.1 b₀ (the b₀ clause): 1 #guard failures, 0 other errors -> caught
M7 chkTower accepts every exp step: 1 #guard failures, 0 other errors -> caught
M8 checkDAll without f: 1 #guard failures, 0 other errors -> caught
M9 checkDAll without R's coefficients: 1 #guard failures, 0 other errors -> caught
M10 chkMono without the zero lower coefficients: 1 #guard failures, 0 other errors -> caught
M11 find matches any entry: 8 #guard failures, 0 other errors -> caught
M12 checkFactored without content ≠ 0: 1 #guard failures, 0 other errors -> caught
M13 checkFactored without the nonzero factors: 1 #guard failures, 0 other errors -> caught
M14 checkFactored without the product identity: 2 #guard failures, 0 other errors -> caught
summary: 14 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
BASE (proofs on): 0 #guard failures, 0 other errors (19.7 s, peak 6246 MB)
P1 DRegT class 3 exp without P0.1 b₀: 0 #guard failures, 5 other errors -> caught (proofs on)
P2 AllReg without R's leading coefficient nonzero: 0 #guard failures, 12 other errors -> caught (proofs on)
P3 GensOK exp without the generator nonzero: 0 #guard failures, 6 other errors -> caught (proofs on)
P4 DMon without the integer constants: 0 #guard failures, 7 other errors -> caught (proofs on)
P5 realFormG reads Im of the coefficients: 0 #guard failures, 1 other errors -> caught (proofs on)
P6 DTower without the exp argument: 0 #guard failures, 3 other errors -> caught (proofs on)
proofs-on summary: 6 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
EXIT 0
```

The first run (same spec) left 8 survivors (M2, M4, M5, M6, M8, M9, M10, M12): the run-level forgeries did not reach
those clauses. Each now has a checker-level forgery in `Test/LocReal.lean` ("Checker-level forgeries"), every one
paired with a near-honest input that is accepted: `zd = 0` with `p = 0`; `0` certified nonzero by `zn = 0`; an
out-of-range index; `1/(t + 1)` through `chkT` over `e^{a x}` (accepted) and over `e^{b₀}` (refused: M6, M10); a
certificate whose only uncertified datum is `f` (M8) or `R`'s coefficients (M9); a zero `d` with content `0` (M12).

## 13. Negative controls are non-vacuous (item 12)

Each forgery starts from the producer's honest witness for the same certificate, which is accepted (§8), and changes
one thing: one factor of `D` (to `1`, to `0`, or a zero appended), one witness constant (`zd`, `zn`), one clause of
the class-3 test (`b₀`), or one field of the factorization (content `×2`, content `0`, exponents `+1`, a zero factor).
The statement check's perturbations each remove or change one binder or one clause of a pinned definition (16 rows);
several are false statements, named in the script (`loc_real` without `hreal` or `hD`, `exists_real_avoid` and
`loc_real_nonvacuous` without nonzero factors).

## 14. Statement check (rule 14)

`Test/Adr73Statements.lean` + `scripts/test_adr73_statements.py` (2 positive, 16 negative controls; path check on
`Test/LocReal.lean`, 9 items, 2 controls; 60.6 s), added to `ci.yml`'s statement step and `fullsuite.sh` in the same
commit (`6dffb76c`). Rows in the established pattern; no script logic changed.

## 15. Size and stop rule

Built: `Risch/Loc` 3,029 lines (E 188, L/C 872, T 920, R 870, print 179); tests 435; statement check 574 + 173.
The ADR 0070 §8.2 estimate was 1,500–2,900 for E–T; E–T came to 1,980, R to 870 against 600–950.

Remaining to merge, estimated: lemma-map rows, the gate, and the tool's wiring of `claimText` (the main session's
`Tool/Param.lean`, by the lead's assignment). **Stop rule:** if the gate or review requires more than 600 further lines
in `Risch/Loc` (a stop at 3,600), stop and report before continuing.

## 16. Limits and follow-ups

- `D` is sufficient, not tight. Values outside the claim are "not covered by this proof".
- LOC-C holds at complex `a₀`; LOC-R needs real `a₀` (the real form).
- The printer is untrusted; only `checkFactored` decides its factorization, and the fallback prints `D` unfactored.
- The tool (`certirisch`) does not print the claim yet: wiring `claimText` into `Tool/Param.lean` belongs to the main
  session (via the lead).
- `ranGen` ledger symbols (ADR 0070 §8.2's side benefit) not in scope.
- Only `integral` answers are covered. Extending the route to `notElementary` answers is guarded by §18: `x^n·exp(x)`
  is its required negative control.

## 17. Sign-off

The lead, 2026-12-19 (verbatim): "Signed off: ADR 0073 (loc-route, 41a3b634): §4's definitions (including
realFormAt and the amended DRegT) and §5's statements, the checklist results, stop rule 3,600 lines in Risch/Loc.
Gate it, warm. I'm routing the Tool/Param.lean wiring to the main session."

Requested (before sign-off):

Sign-off of the definitions (§4) and statements (§5), including D-R `realFormAt` and the amended D15; then the gate.

## 18. Guardrail: `notElementary` answers (the lead, 2026-12-19)

The lead, 2026-12-19 (verbatim): "record the guardrail in ADR 0073: x^n·exp(x) as the required negative control for any
future extension of the localization route to notElementary answers".

**Why.** This ADR certifies antiderivatives only: `checkDAll` checks `F′ = f`, and §5's statements transfer that identity
to every `a₀` with `D(a₀) ≠ 0`. The form of the claim, "holds off the zeros of a finite list of polynomials", is sound
for identities. It is false for negative answers:

- `∫ x^n·e^x dx` with `x^n = exp(n·log x)` over `ℚ(n)`. At a generic `n`, the Risch differential equation
  `y′ + (1 + n/x)·y = 1` has no solution in `ℚ(n)(x)`, so the run's answer is `notElementary`.
  - Bronstein, *Symbolic Integration I*, 2nd ed., §6.1, Definition 6.1.1 and Theorem 6.1.1 (pp. 181–183): the coefficient
    `1 + n/x` has residue `n` at `x`, and weak normalization asks whether that residue is a positive integer.
- At every `n ∈ ℕ` the integral is elementary: `∫ x^n e^x dx = e^x·Σ_{k=0}^{n} (−1)^(n−k)·n!/k!·x^k`.
- So the exceptions to the generic `notElementary` answer are infinite (all of `ℕ`), and Zariski-dense in `ℂ`. No finite
  `D` excludes them: a printed claim "not elementary for every `n` with `d(n) ≠ 0` for each `d ∈ D`" is false for
  every finite `D`.

**Required negative control.** Any extension of this route (or of its printer) to `notElementary` answers includes a
permanent test, stated as a checker answer `= false` where it is a kernel test (CLAUDE.md, Lean conventions), showing:

1. **The control refuses.** For `x^n·e^x` with `n` a parameter, the extension certifies no claim of the form "not
   elementary for `n` outside the zeros of `D`" for any `D` its producer offers. A forgery near an honest certificate,
   such as `D = [n]` or `D = [n·(n−1)·(n−2)]`, is refused.
2. **The control is non-vacuous** (checklist item 12). For `n = 0, 1, 2, 3`, the specialized integrands are answered
   `integral` by the existing route, so the refusal in 1 is connected to the claim and not to a refused input.
3. **An honest-input control** (checklist item 3). A parametric `notElementary` answer whose exceptions really are
   finite still passes, if the extension claims any such class.

A negative answer over a parameter needs a condition outside this ADR's condition language (e.g. "`n ∉ ℕ`"): an
extension adds atoms for it and states them for sign-off. The positive direction for such families (the recurrence
route) is sketched in `notes/research/parametric-family-recurrence.md`. It awaits the lead's decision.
