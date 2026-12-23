# `DExpr.arccos`: the exact cases and pins (for main's combined change on `dexpr-y`; the lead, 2026-12-23)

From the analytic session. ADR 0076 §16 (signed 2026-12-23) asks for `DExpr.arccos` "read as `Real.arccos`, defined iff
`|a| < 1`, as `arcsin` was added (D-F1-E)". Main adds both constructors in one change; this file gives every case
`.arccos` needs, by file, modelled line for line on `.arcsin`'s (checked on main 21398d6f5). Cases in ADR 0072/0074's
files are main's to place; the cases in ADR 0076's files (marked **analytic**) are listed exactly so the combined change
is complete. I review main's diff to ADR 0076's files before the gate.

## 1. The meaning (ADR 0072, ADR 0074; copy verbatim)

`Risch/Printed/Semantics.lean`:
```lean
  | arccos (a : DExpr)                                            -- constructor, after `arcsin`
  | .arccos a => Real.arccos (val env t a)                         -- val
  | .arccos a => DefinedAt env t a ∧ |val env t a| < 1             -- DefinedAt (as arcsin: open interval (−1, 1))
```
and `.arccos a` beside `.arcsin a` in the list at line 117 (the cases that recurse into `a`).

`Risch/Display/Core.lean`:
```lean
  | .arccos a => .neg (.mul (derivD a) (.inv (.rpow (.add (.rat 1) (.neg (.zpow a 2))) (1 / 2))))   -- derivD
  | .arccos a => .absLt1 a :: defCond a                                                             -- defCond
  | .arccos a                                                       -- trigMults: beside .arcsin a (line 130)
```
and the proof cases beside `arcsin`'s:
- `derivD_hasDerivAt'` (line 365): `(Real.hasDerivAt_arccos hm hp).comp t (ih h.2)` with the `neg`, as arcsin's
  `Real.hasDerivAt_arcsin` (`Real.hasDerivAt_arccos` exists on the pin: `x ≠ -1 → x ≠ 1 → HasDerivAt arccos (-(1 / √(1 - x ^ 2))) x`, `InverseDeriv.lean:124`);
- the two inductions at lines 697 and 801: `arccos a ih` beside `arcsin a ih`.

## 2. ADR 0076's files (analytic; exact)

`Risch/Analytic/QI/Lower.lean`, `Adm.lean`: **no new case**. `InQI`, `lowerQ`, `val0`, `AdmQ` refuse `.arccos` through
their catch-alls (`_ => false` / `_ => none`), as for `.arcsin`; the inductions (`lowerQ_isSome`, `lowerQ_none`,
`lowerQ_real`, `val0_spec`, `lower_good`) end in catch-alls that cover it.

`Risch/Display/Tower.lean`: **no new case** (`admQ_inQI`, `val_env`, `defAt_env` are `induction … <;> simp_all`, which
handles a new constructor whose `AdmQ`/`InQI` are `false`).

`Test/Adr76Statements.lean` (the "every constructor" pins; beside `.arcsin`'s at lines 96, 145, 349, 380):
```lean
example (a : DExpr) : InQI (.arccos a) = false := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.arccos a) = none := rfl
example (a : DExpr) : val0 (.arccos a) = none := rfl
example (a : DExpr) : AdmQ (.arccos a) = false := rfl
```

## 3. Catch-alls that would read `.arccos` (and today `.arcsin`) wrongly (analytic's Tool files)

- `Tool/RealForm.lean` `key` (line 133; `| _ => "?"`): give both their own keys, or two different inverse functions
  would compare equal in Q3a's normal form:
  ```lean
    | .arcsin a => s!"arcsin({key a})"
    | .arccos a => s!"arccos({key a})"
  ```
- `Tool/QIRoute.lean` `noX` (line 184; `| _ => true`): both depend on `x` through `a`:
  ```lean
    | .arcsin a | .arccos a => noX a
  ```
- `Tool/RealForm.lean` `evalF` (`| _ => none`): optional, `| .arccos a => do pure (Float.acos (← evalF t a))` (as
  `arctan`'s); without it DispCheck simply does not sample `arccos`.

## 4. The tool's reading and printing (main's files)

- `Tool/ToDExpr.lean`: `| "arccos" | "acos" => pure (.arccos a)` (beside line 56) and
  `| .arccos a => (s!"arccos({(go v a).1})", 4)` (beside line 95).
- `Tool/Print.lean` (display step 0): `arccos(…)`, as `arcsin(…)`.
- `Tool/Syntax.lean`: `arccos`/`acos` stay in `notYetInputNames` until §16's route lands (my §16 build moves them,
  with `arcsin`/`asin`, as arctan's were moved).
