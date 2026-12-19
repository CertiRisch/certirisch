# Changelog

Public previews of CertiRisch, newest first. Each preview is one push to the public repository; the tool shows its
version (`certirisch --version`, the REPL banner, `--json`'s `tool` field and the web page's footer). Versions follow
[SemVer](https://semver.org/): `3.0.0-preview.N` comes before the `3.0.0` release.

## 3.0.0-preview.1 (2026-12-19)

The first numbered preview; the first public commit (2026-12-18) showed `3.0.0-dev`.

- **In your browser:** a preview web page, <https://certirisch.github.io/>, and a REPL-style page,
  <https://certirisch.github.io/repl/>. The same tool compiled to WebAssembly, running on your machine; before each
  publication its answers are checked identical to the command-line tool's on the textbook benchmark and the tutorial.
- **Square roots and other radicals in the tool.** Integrands such as `√(1 − x²)`, `1/√(x² + 1)` or `√(x⁸ + 1)/x`
  are answered through the routed run, printed in textbook form, for example
  `∫ √(1 − x²) dx = (1/2)·x·√(1 − x²) + (1/2)·arcsin(x) + C`, with the printed formula checked numerically and the
  existence of the antiderivative proved. Square roots of polynomials of degree 3 or more are answered where a log
  certificate is found (`∫ 1/√(x³ + 1) dx` is proved not elementary). Where no printed form passes the checks, the
  tool says the antiderivative is proved to exist but is not printed.
- **Printed formulas as real functions:** a single real semantics for printed formulas
  (`Risch/Printed/Semantics.lean`), the ground for proving them end to end.
- Clearer refusals for inputs that need the algebraic milestones or the general-curve routes.
