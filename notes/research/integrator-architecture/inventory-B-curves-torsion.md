# Inventory: the curve routes (Hyp → HypB → HypK → Tor → Jac → JacK, plus Sqrt and Super)

This was read-only: I changed no files and ran no builds, only grep/sed/Read. Every name below was found by grep, with its file and line. Two layout facts first: there is no `Risch/Sq/` directory (several square roots live in `Risch/Sqrt/`), and ADR 0027's code is in `Risch/JacK/` (111 files).

## 0. The shared base that is hard-wired everywhere

- **The base field is fixed to ℚ(x).**
  - `Lvl n := LvlK ℚ n` (`Risch/Tower/Level.lean:63`), and level 0 is `Frac K`, i.e. K(x) (`levelDataK`, :38–45).
  - Every curve input stores its curve as `Lvl 0`:
    - `HypInput.P : Lvl 0` (`Risch/Hyp/Defs.lean:79`);
    - `SupInput.T : Lvl 0` (`Super/Defs.lean:76`);
    - `SqInput.P : List (Lvl 0)` (`Sqrt/Defs.lean:54`).
  - The derivation is `D0 g := Tower.base.D g`, i.e. d/dx (`Hyp/Defs.lean:29`).
- **There are no generators.** `toH` returns `none` on `.gen _` (`Hyp/Defs.lean:64–75`). Every non-refusal `Holds` includes `inp.src.hasGen = false`.
- **What a realization is.** `HypRealization` (`Hyp/Defs.lean:216`) has these fields:
  - `ev : Lvl 0 →+* L`, `y`;
  - `x_deriv : (ev (Lvl.x 0))′ = 1`, `rad : y^2 = ev P`;
  - `const : ∀ c : C, (algebraMap C L c)′ = 0`;
  - `constants : ∀ z, z′ = 0 → z ∈ range C`;
  - `gen : adjoin C (range ev ∪ {y}) = ⊤`.

  So L = C(x, y), with C algebraically closed and constant. `SupRealization` (`Super/Defs.lean:216`) and `SqRealization` (`Sqrt/Defs.lean:239`) have the same shape.
- **Places are hard-wired to constants + x.**
  - `Place inp C` (`Hyp/Places.lean:68`) consists of `s : C⸨X⸩` (transcendental), `yp` and `hy : yp^2 = expand s hs (Pc inp)`.
  - It expands `RatFunc C` (`expand`, :34). The constructors are `place1 (α : C)` (`Hyp/Explicit.lean:240`) and `Place.neg` (:218).
  - The derivation compatibility `Place.ld_phi` (:104), `ld (φ z) = φ(z′)·ld s`, rests on `HypRealization.psi_deriv` (`Hyp/Field.lean:116`). That proof uses `R.const` and `R.x_deriv`, so the coefficient field must have the zero derivation and x′ = 1.
  - `Place.res_deriv` (:135), res(v′ dx) = 0, depends on this.
- **The generic tool.** `liouville_anyConstants` (`Monomial/AnyConstants.lean:45`) needs only `[Field F] [CharZero F] [Differential F] (hC : ConstantsAlgClosed F)`. Any differential field qualifies.

## 1. ADR 0011 (stage 2a): `rischHyp`, residue-free on y² = P

- **Base:** ℚ(x); P ∈ ℚ[x] squarefree, deg ≥ 3 (`checkCurve`, `Hyp/Defs.lean:104`).
- **Witnesses** (`HypCert`, :94): a Bézout pair `s, t`, the Hermite part `h`, and `LinWit.sol b | incons lam`.
- **Computed by the run (problem data):**
  - `crOf` (:116);
  - the residue at infinity, `resInfQ`/`checkInf` (:137, :148; computed only for even degree);
  - the system `Lop P b = 2P b′ + P′ b` (:152), with degree bound `degBound` (:155).
- **From below it needs:** only ℚ(x) arithmetic and d/dx. There is no root finding.
- **Provides:**
  - `rischHyp` (:194), with answers `integral | notElementary | refused HypRefuse` (:175–190).
  - `rischHyp_sound` (`Sound.lean:140`). The F3 printed form is `srcVal = ev A + ((ev h + ev b)·y)′` (`HypResult.Holds`, Defs:245).
  - `rischHyp_hasElementaryIntegral` (:172).
  - `rischHyp_refused_iff` (`Checks.lean:360`).
  - `exists_hypRealization` (`Exists.lean:184`), over every alg. closed C of char 0.
  - `checkInf_indep` (`Indep.lean:31`), `checkLin_consistent` (:69).
- **Core theorems:**
  - `residueFree_algebraic` (`Liouville.lean:145`): `(hc : checkCurve inp c = true) (R : HypRealization inp C L) {cp : Lvl 0} (hp : isPoly cp) (hinf : pdeg P % 2 = 1 ∨ resInfQ P cp = 0) (he : HasElementaryIntegralAnyConstants L (R.ev cp / R.y)) : ∃ v, v′ = R.ev cp / R.y`. It is proved by `liouville_anyConstants` plus residues at `Place`s.
  - `antideriv_poly_bound` (`Bound.lean:238`): concludes `v = a + b(x)·y` with `b : Polynomial C` and the ODE `2P b′ + P′ b = 2cp` in C[X].
  - `hasElementaryIntegral_odd_iff` (`Split.lean:183`): σ : y ↦ −y is a differential automorphism.
  - All of them are stated on `HypRealization`, so constants + x only. None takes a general differential base.

## 2. ADR 0013 (stage 2b-1): `rischHypB`, log parts over ℚ

- **Defined at:** `Hyp/LogCert.lean:101`.
- **Witness** `HypLogCert` (:39): `s, t, w : Lvl 0` and `logs : List LogTerm`, where `LogTerm.c : ℚ` and `a, b : Lvl 0`.
- **Computed by the run:** `logOdd` (:51), the identity `checkLog` (:56), and the remainder `remInput` (:63), which is refuted by stage 2a's checks (`checkRem`, :69).
- **Answers:** `stage2a | integralLog | notElementaryLog | refused` (:86).
- **Theorems:**
  - `rischHypB_sound` (`LogSound.lean:113`);
  - `rischHypB_integralLog_elementary` (:139);
  - `rischHypB_stage2a` (:146; stage 2a's answers kept);
  - `rischHypB_refused_iff` (:158);
  - `checkRem_sound` (:71);
  - `checkLog_consistent` (:197), `checkRem_consistent` (:212);
  - `checkLog_srcVal` (`LogCert.lean:273`).
- **No new core theorem.** notElementaryLog is "log part plus a residue-free remainder refuted by stage 2a". So it only decides residue divisors that are torsion and whose log part the producer found. Residues must be in ℚ.

## 3. ADR 0015 (stage 2b-2): `rischHypK`, log parts over K = ℚ(√d)

- **Defined at:** `HypK/LogCert.lean:80`. It is generic in `{K} [Field K] [DecidableEq K] [CharZero K]`.
- **The curve and integrand stay rational.** `checkLogK` (:52) checks the identity in `LvlK K 0` through `ofQ` (`G0K/Defs.lean:42`).
- **Witness** `HypLogCertK K` (:40): `w : LvlK K 0` and `LogTermK` with `c : K`.
- **Realization:** `HypRealizationK` (:100) extends `HypRealization` with `evK : LvlK K 0 →+* L` and `agree`.
- **Theorems:**
  - `rischHypK_sound [Algebra.IsAlgebraic ℚ K]` (`HypK/Run.lean:24`);
  - `rischHypK_base` (:44), `rischHypK_refused_iff` (:54);
  - `checkLogK_srcVal` (`HypK/Sound.lean:145`), `checkLogK_sound` (:169);
  - `checkLogK_of_liouville` (:132): the converse;
  - `exists_hypRealizationK` (`HypK/Exists.lean:47`): `(σ : K →+* C)`, for every embedding;
  - `checkLogK_consistent` (:66).
- **The hypothesis that pins K to constants.** `Algebra.IsAlgebraic ℚ K` is there because coefficients in K must be constants, via `deriv_eq_zero_of_isAlgebraic` (`Const/Quadratic.lean:42`). The ADR's failure-site row is at 0015:515. K is a constant field by design: a non-constant K is excluded by this hypothesis.
- **No `notElementary` over K.** This is follow-up F3 (README).

## 4. ADR 0020 (stage 2b-3): `rischTor`, genus 1 by reduction

- **Defined at:** `Tor/Defs.lean:213`. It runs `rischHypK`, then `prodT`.
- **Class:** deg P = 3 (`checkTorCurve`, :140); residues `nᵢ·e` (rank 1, nᵢ ∈ ℤ, e ∈ ℚ(√d)).
- **Witnesses** `TorCert` (:121):
  - `base : HypCert`, a Bézout pair `sD, tD` for the squarefree denominator `Dn`;
  - `d : ℚ`;
  - `places : List (TorPlace d)` (α, β ∈ `QF d`, n ∈ ℤ);
  - `e`;
  - `pr : TorPrime` (p, s with s² ≡ d, m).
- **Computed by the run:** `cr`, `Dn`, `model`, `pointS`, and `m·S` exactly.
- **Checks:**
  - `checkDivisor` (:146): all poles listed, βᵢ² = P(αᵢ), the residue equation;
  - `checkPrime` (:183): p an odd prime, p ∤ d, the model p-integral, `inE1`.
- **Needs from below:**
  - `QF d` arithmetic;
  - `modP`/`pInt` on ℚ;
  - square roots mod p;
  - a computable chord-and-tangent group law (`addPt`, `nsmulPt`).
- **Answer:** `notElementaryTor` (:206). `TorResult.Holds` (:235) says the source names no generator and has no elementary integral with any constants.
- **Theorems:**
  - `rischTor_sound` (`Tor/Run.lean:115`), `rischTor_base` (:131), `rischTor_refused_iff` (:144);
  - `checkTor_consistent` (:166), `exists_realization_tor` (:178);
  - `checkTor_not_elementary` (:38).
- **Core theorems:**
  - `kernel_torsion_free` (`Tor/Kernel.lean:597`): `{p} [Fact p.Prime] (hp : p ≠ 2) (W : WeierstrassCurve ℚ_[p]) (hW : a₁ = a₃ = 0, ‖a₂‖,‖a₄‖,‖a₆‖ ≤ 1) (h : Nonsingular x y) (hx : 1 < ‖x‖) (hn : 1 ≤ n) (htor : n • P = 0) : False`. Pure p-adic.
  - `checkTor_infinite_order` (`Tor/Embed.lean:146`): infinite order over `QF d`, via `toZp`/`sqrt_d`/`iota` into ℤ_[p].
  - `abel_jacobi` (`Tor/AbelJacobi.lean:242`): `(hc : checkCurve) (h3 : pdeg P = 3) (R : HypRealization inp C L) (pts : List (C × C × ℤ)) … (hord …) (hrest …) : m • Σ (2n)•mkPt(...) = 0`.
  - `trager_step` (`Tor/Trager.lean:280`): `(h : checkTor inp c) (R : HypRealization inp C L) (σ : QF c.d →+* C) (he : HasElementaryIntegralAnyConstants L R.srcVal) : ∃ m w, … ordAt … = m*n …`.

  Both `abel_jacobi` and `trager_step` take a `HypRealization`, so constants + x.
- **Milestone 2 (the quartics):** drafted, reviewed, then shelved by the lead (ADR 0020 lines 26–29). No code.

## 5. ADR 0023 (stage 2b-4): `rischJac`, genus g ≥ 2, odd degree

- **Defined at:** `Jac/Defs.lean:270`. It runs `rischTor`, then the residue witnesses `prodR : HypInput → Option TorCert` (reusing ADR 0020's `TorCert`).
- **`checkRes`** (:124): curve, deg P odd and ≥ 5, `checkDivisor`, d a non-square, `canonRes` (d a squarefree integer, gcd nᵢ = 1).
- **Computed by the run:**
  - `resDiv` (:34), a Mumford pair by Cantor over `QF d`;
  - `shiftMenu` (:44), from the rational roots of P;
  - `torsionOrder` (:232);
  - the bounded `searchJac` (:248): primes ≤ maxP, `sqrtsFor`, `ordMod` with Weil-bound fuel `ordFuel`, shifts, k ≤ maxK.
- **Witness** `JacCert` (:65): `res` and `JacPrime` (p, s, k, m, shift).
- **Checks:** `checkJacPrime` (:145), with `admissible` (:85) and `congNe` (:95) over `ZMod p`.
- **Bounds and refusals:** `SearchBounds` (:169) is caller data. `JacRefuse` (:177) is `noResidue | badResidue | torsion n | noCertificate b | checkFails`.
- **Theorems:**
  - `rischJac_sound` (`Jac/Sound.lean:57`), `rischJac_base` (:83);
  - `checkJac_consistent` (:98), `exists_realization_jac` (:109);
  - `checkJac_not_elementary` (:43);
  - `checkJac_infinite_order` (:26): `¬ ∃ w, HasDivG … (N • mpDiv σ (resDiv P c.res))`;
  - `torsionOrder_spec` (`Jac/RunSpec.lean:74`), `searchJac_none_iff` (:268);
  - `rischJac_torsion_iff` (:204), `rischJac_noCertificate_iff` (:233).
- **Core theorems:**
  - `kernel_padic` (`Jac/Kernel.lean:25`): stated purely over `Polynomial ℤ_[p]` and `PowerSeries ℤ_[p]` (odd degree 2g+1, d ≤ g discs with distinct reductions, τ ≡ 0 mod p).
  - `trager_step_odd` (`Jac/Trager.lean:465`) and `trager_core` (:314): over `HypRealization` and `σ : QF d →+* C`.
- **No totality claim.** README:593.

## 6. ADR 0027 (K0–K6): `rischK`, the complete torsion test for genus 2–3

- **Defined at:** `JacK/Defs.lean:336`. It acts only on `rischJac`'s `.refused r (.noCertificate b')`. It calls `prodR` again, then `checkRes && inScopeK` (`inScopeK` = deg P ∈ {5, 7}, :204), then `searchK` (:305 → `stepK` :285).
- **What `stepK` does at a prime p:**
  - m = `ordMod` of D mod 𝔭, with fuel `ordFuelK`;
  - X = `cnsmul … resDiv … m`;
  - if `X.u.natDegree = 0`, a torsion certificate;
  - otherwise, for precisions k ≤ maxK, it builds the `KWit` with the untrusted `kprod`, at `PEmb` (`henselSqrt`), and checks `checkK`.
- **Answers:** `KResult` (:328) is `jac | notElementaryK | refused r (torsionK m | noPrime b bK | outOfScope b)`. `torsionK m` is a refusal.
- **Checker:** `kcheck` (:150) checks:
  - `validRed`, and g < p;
  - P̄ squarefree (witness);
  - `finPart` centres;
  - even multiplicities at Weierstrass centres;
  - a Bézout inverse of (x−a)^M mod u;
  - traces ≡ 0 mod 𝔭.
- **Soundness:**
  - `checkK_not_elementary` (`JacK/SoundK.lean:54`);
  - `rischK_sound [Algebra.IsAlgebraic ℚ K]` (:81);
  - `rischK_jac` (:105);
  - `searchK_none_iff` (`RunK.lean:148`), `rischK_src` (:171).
- **Totality, precisely:**
  - **T19 `stepK_complete`** (`CompleteK.lean:367`). Given `checkRes inp res = true`, `inScopeK inp = true` and `Eligible inp res p`, there is a `k0` such that for every `bK` with `k0 ≤ bK.maxK`, `(stepK bK inp res p).isSome`. Every eligible prime yields a certificate (torsion or kernel) at enough precision. `Eligible` (`Defs.lean:418`) means:
    - p is prime and odd;
    - `genus P < p`;
    - `GoodRed p P` (p-integral, lc a unit, deg odd, P̄ squarefree);
    - some `s ∈ sqrtsFor p inp res` with `redMP … isSome` (split in ℚ(√d), or rational data).
  - **T20 `exists_eligible`** (`EligibleK.lean:119`): `checkRes inp res = true → ∃ p, Eligible inp res p`. It avoids the primes dividing a finite list of denominators, the leading coefficient, d, and g! (:136).
  - **T21 `rischK_total`** (`EligibleK.lean:266`). Given `prodR inp = some res`, `checkRes`, and `inScopeK`, `∃ B : KBounds, ∀ bK, B.maxP ≤ bK.maxP → B.maxK ≤ bK.maxK → ∀ r b' b'', rischK … ≠ .refused r (.noPrime b' b'')`.

    So, given a residue witness that passes and genus 2–3, large enough bounds always give `torsionK m` or `notElementaryK`. The torsion of D is decided.
- **What T21 does not cover:**
  - It is relative to the producer giving `res`.
  - The residue class is limited to rank 1 in ℚ(√d).
  - `torsionK m` is not turned into an integral. Calling ADR 0013/0015's checkers with m is the end-to-end follow-up (ADR 0027:966–968).
  - Genus ≥ 4, even degree, superelliptic and general curves are out of scope (ADR 0027 "Scope", :240–256).
  - Inert primes are skipped.
- **Number-field dependence, structurally:**
  - reduction ℚ(√d) → F_p (`redQF`, `redEmb`, `PEmb`), with a degree-1 𝔭 above a split p;
  - finiteness of J(F_p): the ordMod fuel is the Weil bound, and termination is pigeonhole (`MumOrder.lean`);
  - Theorem K: Coleman 1985 Lemma 3.2, the kernel of reduction over the unramified ℚ_p is torsion-free;
  - the proof works over `PadicAlgCl p` (`K1Pattern`, `EmbAgrees`, :387, :400);
  - `exists_eligible` needs infinitely many primes avoiding finitely many bad ones.

## 7. ADR 0016 (several square roots): `rischSq`

- **Defined at:** `Sqrt/Defs.lean:221`.
- **Witnesses:** `IndepCert` (:126; Bézout pairs: squarefree, pairwise coprime, non-constant), per-component `CompCert` (:148: `zero | rat | log | g0`), and an optional refutation `(n, HypCert)`.
- **Components** are computed as `compHyp` (:162) on y_S² = R_S.
- **Answers:** `integral | notElementary | refused SqRefuse`.
- **Theorems:**
  - `rischSq_integral_holds` (`Sqrt/Sound.lean:33`), `rischSq_hasElementaryIntegral` (:83), `rischSq_refused_iff` (:93);
  - `rischSq_sound` (`Sqrt/Refute.lean:101`);
  - `exists_sqRealization` (`Sqrt/Exists.lean:314`), `sq_consistent` (:333).
- **Core theorems:**
  - `split_iff` (`Sqrt/Split.lean:210`): `HasElementaryIntegralAnyConstants L (Σ_n ev(c_n)·y_S n) ↔ ∀ n, HasElementaryIntegralAnyConstants L (ev c_n · y_S n)`.
  - `descend` (`Sqrt/Descend.lean:228`): from L down to any `HypRealization (compHyp inp n) C L'`, via norms and traces.

  Both are over `SqRealization` (x′ = 1, C constant).
- **Refutation is limited** to stage 2a's residue-free check on one component.

## 8. ADR 0019 (superelliptic yⁿ = T): `rischSup`

- **Defined at:** `Super/Defs.lean:196`.
- **Class:** n ≥ 3, T ∈ ℚ[x] squarefree, deg ≥ 2.
- **Witness** `SupCert` (:92): s, t, and one `CompWit` (h, LinWit) per k.
- **Computed by the run:** `crK` (:119); `LopK n k T b = n T b′ + k T′ b` (:124); `infFree` (n ∤ k·deg T, :147).
- **Answers:** `integral | notElementary c k | refused SupRefuse` (:185).
- **Theorems:**
  - `rischSup_sound` (`Super/Sound.lean:186`), `rischSup_hasElementaryIntegral` (:228);
  - `rischSup_refused_iff` (`Super/Checks.lean:467`);
  - `rischSup_consistent` (`Super/Exists.lean:230`), `exists_supRealization` (:179).
- **Core theorems:**
  - `residueFree_algebraic` (`Super/Liouville.lean:44`), with `infFree inp k = true`;
  - `antideriv_poly_bound` (`Super/Bound.lean:140`);
  - `hasElementaryIntegral_comp_iff` (`Super/Split.lean:140`; y ↦ ζy);
  - `irreducible_X_pow_sub_of_squarefree` (`Super/Checks.lean:33`). This one is fully generic: `{K} [Field K] {n} (hn : 1 ≤ n) {T : K[X]} (hT : Squarefree T) (hd : 1 ≤ natDegree T)`, giving irreducibility over `RatFunc K`.
- **No residues and no torsion here.** Nonzero residues (133 entries) are a follow-up over ℚ(ζ_n).

## 9. How the entry points chain

The chain is `rischHyp` → `rischHypB` → `rischHypK` → `rischTor` → `rischJac` → `rischK`. Each stage calls the previous one and acts only on its refusals.

| From | To | Keeps-answers lemma |
|---|---|---|
| `rischHyp` | `rischHypB` (`.stage2a r` unless refused) | `rischHypB_stage2a` |
| `rischHypB` | `rischHypK` (`.base`) | `rischHypK_base` |
| `rischHypK` | `rischTor` (`.base`) | `rischTor_base` |
| `rischTor` | `rischJac` (`.base`) | `rischJac_base` |
| `rischJac` | `rischK` (`.jac`; acts on `noCertificate` only) | `rischK_jac` |

- Producers accumulate as arguments: `prodA prodL prodK prodT prodR b bK`.
- `HypInput` is the same throughout. Only the realization grows, to `HypRealizationK` from HypK on.
- `rischSq` and `rischSup` are separate entry points. `rischSq` reuses stage 2a's checks and `checkLog` per component.
- The router reaches these through `routeExpr2`/`routeExpr3` (`hyp_bridge`, `hypK_bridge`, `sq_bridge` at `Route/BridgeSq.lean:49`).
- From README:74–79 I found no bridge that routes into `rischTor`, `rischJac` or `rischK` (unverified beyond that grep).

## 10. What would carry over to a curve over a non-constant base K (e.g. y² = P(eᵡ) over ℚ(x)(eᵡ)), and what would not

**Would carry over, as statements or ideas:**
- `liouville_anyConstants` (any `F` with `ConstantsAlgClosed F`).
- `irreducible_X_pow_sub_of_squarefree` (any field).
- The splitting arguments: σ : y ↦ −y in `hasElementaryIntegral_odd_iff`, ζ in `hasElementaryIntegral_comp_iff`, and the sign automorphisms in `split_iff`. They only need σ to be a differential automorphism fixing the base. Re-proving that over a non-constant base is our reading, not done.
- The certificate pattern: witnesses (Hermite part, log terms, Bézout pairs, inconsistency vectors), checked identities in the base, and "every realization" semantics.
- The run-chaining and `_base`/`_refused_iff`/`_consistent`/`exists_*Realization` statement shapes.
- The generic tower types `LvlK K n` (`Tower/Level.lean`) already give an executable K(x)(t…); no curve code uses them above level 0.
- `kernel_padic` and `kernel_torsion_free` are pure ℤ_p/ℚ_p statements. They would apply only when the residue divisor lives on a curve over a number field.
  - y² = P(eᵡ) with P ∈ ℚ[t] is such a curve over ℚ in t, so they might apply.
  - Whether the residue divisor is then defined over ℚ̄ (residues are constants, but its points may depend on x) is our reading, unverified.

**Would not carry over without rework:**
- **Everything is stated on `HypRealization`/`SupRealization`/`SqRealization`,** with `x_deriv : x′ = 1`, `const` (C has derivative 0), and `gen : L = C(x, y)`. This covers `residueFree_algebraic`, `antideriv_poly_bound`, `abel_jacobi`, `trager_step`, `trager_core`/`trager_step_odd`, `checkJac_infinite_order`, `descend` and `split_iff`. A base t with t′ = t and x present breaks:
  - `HypRealization.psi_deriv`;
  - `Place.ld_phi`;
  - `Place.res_deriv` (residues of exact forms vanish only with a zero coefficient derivation);
  - the d/dx-based `Lop` and degree bound. Over K(t), `Lop`/`LopK` would become a Risch DE over the base K, which needs a recursive RDE solver. In the current design it is linear algebra over ℚ.
- **The input language:** `HypInput.P : Lvl 0`, `D0 = d/dx`, `toH` refusing `.gen`, and the `hasGen = false` conjunct.
- **Constant fields are pinned to number fields:**
  - `Algebra.IsAlgebraic ℚ K` in `rischHypK_sound` and onward, via `deriv_eq_zero_of_isAlgebraic`;
  - `QF d` (quadratic only) throughout Tor/Jac/JacK;
  - rank-1 residues (`checkDivisor`).
- **Torsion decision (Tor, Jac, JacK):** it needs reduction of constants mod a prime of a number field, plus everything listed under "Number-field dependence" in §6.
  - The pieces: `modP`, `redQF`, `PEmb`, `henselSqrt`, embeddings into `ℤ_[p]`/`PadicAlgCl p`; finiteness of J(F_p) (Weil fuel, pigeonhole termination); Coleman's Theorem K; `exists_eligible`'s choice of a prime avoiding finitely many bad primes.
  - For a curve whose divisor is defined over a function field such as ℚ(x), this needs a specialization step (choosing x ↦ a rational number) or a function-field torsion theory. Neither exists in the repo.
- **Divisor arithmetic is specific:** Cantor/Mumford over `QF d`, odd degree, one point at ∞. ADR 0023 "Toward general curves" (0023:624–660) names places/divisors for general function fields as "the main gap" and estimates 2,000–4,000 lines for divisors with infinite places, with 10,000+ for general curves overall (our reading of their table).
- **The one mixed instance in the repo is not a curve route.** It is ADR 0028's G0X (`Risch.NLM.runG0X`, README:98–108): a nonlinear monomial t = A^{−1/n} over ℚ(x) with eᵡ terms, genus 0. It is the only existing code that integrates an algebraic object over a non-constant base, and it may be the closest model for a generic step.
