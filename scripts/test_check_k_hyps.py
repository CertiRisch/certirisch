#!/usr/bin/env python3
"""Negative controls for scripts/check_k_hyps.py (CLAUDE.md rules 9, 9b): a ℚ original and K texts that
keep, drop, rename, or allow-list a hypothesis; ADR 0060's `M3-` labels read milestone 2's sources as originals."""
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
Q = """namespace Risch.G5
theorem foo (C : Curve) (f : PQ) (hpn : ‖((C.n : ℕ) : 𝕂)‖ = 1) {x : ℚ} (hx : pInt p x = true) :
    True := trivial
end Risch.G5
"""
K_OK = """```lean
/-- **K0-T1 (G5 `foo`).** -/
theorem fooK (C : Curve K) (f : Poly K) (hpn : ‖((C.n : ℕ) : 𝕂)‖ = 1) {x : K} (hx : ‖σ₀ x‖ ≤ 1) :
    True := by
  sorry
```
"""
K_DROP = K_OK.replace("(hpn : ‖((C.n : ℕ) : 𝕂)‖ = 1) ", "")
K_RENAME = K_OK.replace("(hx : ", "(hxA : ")
# M2-labelled K texts (ADR 0058's amendments; lead, 2026-11-29): the label is read, not only `K0-`
K_M2_DROP = K_DROP.replace("**K0-T1 (G5 `foo`).**", "**M2-T1 (G5 `foo`).**")
K_M2_NOTICK = K_DROP.replace("**K0-T1 (G5 `foo`).**", "**M1-S12ᵇK (new; the K text of the lemma).**")

# Implied facts (lead, 2026-11-30; ADR 0058 part B review 2's M-1): a ℚ original takes `hs : chk C s = true`,
# `chk`'s body begins with `superM1 C &&`, and the proof uses it (`have h : superM1 C = true`)
Q_IMP = """namespace Risch.AlgC.M1
def chk (C : Curve) (s : WSupp) : Bool :=
  superM1 C && checkC01 C (powB C.n) && s.fins.all (fun _ => true)
theorem bar_sound (C : Curve) (s : WSupp) (hs : chk C s = true) : True := by
  have h : superM1 C = true := by sorry
  trivial
theorem baz_sound (C : Curve) (s : WSupp) (hs : chk C s = true) : True := by
  trivial
end Risch.AlgC.M1
"""
K_IMP = """```lean
/-- **M2-S9X (new; the K text).** -/
theorem barK_sound (C : Curve K) (s : WSuppK K W) (hs : SuppFacts S C s) : True := by
  sorry
```
"""
K_IMP_OK = K_IMP.replace("(hs : SuppFacts S C s)", "(C₀ : Curve) (hS : superM1 C₀ = true) (hC : C = C₀.baseChange K) (hs : SuppFacts S C s)")
K_IMP_CHK = K_IMP.replace("(hs : SuppFacts S C s)", "(hs : chkK C s = true)")
K_IMP_NOUSE = K_IMP.replace("barK_sound", "bazK_sound")

# ADR 0060 (lead, 2026-12-02): an `M3-` label's original may be a milestone 2 statement (Risch/AlgC/M2/)
Q_M2 = """namespace Risch.AlgC.M2
theorem qux_spec (C : Curve) (hs : SuppFacts C) (hp : precPK C = true) : True := trivial
end Risch.AlgC.M2
"""
K_M3_OK = """```lean
/-- **M3-K1-qux_spec (`qux_spec`; source: M2-S99).** -/
theorem qux_spec3 (C : Curve) (hs : SuppFacts C) (hp : precPK C = true) : True := by
  sorry
```
"""
K_M3_DROP = K_M3_OK.replace(" (hp : precPK C = true)", "")
# the same drop under a non-M3 label: M2 sources are not originals there (unchanged behaviour)
K_M2L_DROP = K_M3_DROP.replace("**M3-K1-qux_spec (`qux_spec`; source: M2-S99).**", "**M2-S99K (`qux_spec`).**")
# a built copy under Risch/AlgC/M3/ is not an original (it is the text itself)
Q_M3 = """namespace Risch.AlgC.M3
theorem qux_spec (C : Curve) : True := trivial
end Risch.AlgC.M3
"""


# The generic move (lead, 2026-12-24): paths under Risch/Algebraic/Generic/ read as their original form, and two
# safeguards: no original found fails (NO-ORIGINAL), an "original" that is the K text itself fails (SELF-ORIGINAL).
# A K text's copy under Risch/Algebraic/Generic/G5/K/ (it sorts before Risch/G5/), with hpn already dropped:
K_COPY = """namespace Risch.G5
theorem foo (C : Curve K) (f : Poly K) {x : K} (hx : ‖σ₀ x‖ ≤ 1) :
    True := trivial
end Risch.G5
"""
# a K text named like its original, with a verbatim copy outside every excluded folder (Risch/A/ sorts first)
K_SELF = """```lean
/-- **K0-T7 (G5 `zap`).** -/
theorem zap (C : Curve K) (hz : C.n = 2) : True := by
  sorry
```
"""
Q_SELF = """namespace Risch.G5
theorem zap (C : Curve K) (hz : C.n = 2) : True := trivial
end Risch.G5
"""
K_NONE = K_DROP.replace("**K0-T1 (G5 `foo`).**", "**K0-T8 (G5 `nope`).**").replace("theorem fooK", "theorem nopeK")


def run(adr, allow=None, m3copy=False, extra=()):
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / 'Risch' / 'G5').mkdir(parents=True)
        (root / 'Risch' / 'G5' / 'Foo.lean').write_text(Q)
        (root / 'Risch' / 'AlgC' / 'M1').mkdir(parents=True)
        (root / 'Risch' / 'AlgC' / 'M1' / 'Bar.lean').write_text(Q_IMP)
        (root / 'Risch' / 'AlgC' / 'M2').mkdir(parents=True)
        (root / 'Risch' / 'AlgC' / 'M2' / 'Qux.lean').write_text(Q_M2)
        if m3copy:
            (root / 'Risch' / 'AlgC' / 'M3').mkdir(parents=True)
            (root / 'Risch' / 'AlgC' / 'M3' / 'Aaa.lean').write_text(Q_M3)
        for rel, text in extra:
            (root / rel).parent.mkdir(parents=True, exist_ok=True)
            (root / rel).write_text(text)
        (root / 'adr_fixture.txt').write_text(adr)
        args = [sys.executable, str(HERE / 'check_k_hyps.py'), str(root / 'adr_fixture.txt'), '--root', str(root)]
        if allow is not None:
            (root / 'a.allow').write_text(allow)
            args += ['--allow', str(root / 'a.allow')]
        r = subprocess.run(args, capture_output=True, text=True)
        return r.returncode, r.stdout


cases = [
    ('honest K text keeps every hypothesis', run(K_OK), lambda rc, out: rc == 0 and 'MISSING' not in out),
    ('a dropped hypothesis (H15\'s hpn) is reported', run(K_DROP),
     lambda rc, out: rc == 1 and 'hpn' in out and 'K0-T1' in out),
    ('a renamed hypothesis is reported for review', run(K_RENAME), lambda rc, out: rc == 1 and 'hx ' in out),
    ('an allow-listed absence passes', run(K_DROP, 'K0-T1 hpn  recorded in the ADR\n'),
     lambda rc, out: rc == 0),
    ('an allow entry for another label does not', run(K_DROP, 'K0-T2 hpn  other\n'),
     lambda rc, out: rc == 1 and 'hpn' in out),
    ('an M2-labelled K text with a dropped hypothesis is reported', run(K_M2_DROP),
     lambda rc, out: rc == 1 and 'hpn' in out and 'M2-T1' in out),
    ('a label naming no ℚ declaration: the original is found by the K name (fooK → foo)', run(K_M2_NOTICK),
     lambda rc, out: rc == 1 and 'hpn' in out and 'M1-S12ᵇK' in out),
    ('the honest M2-labelled text passes', run(K_OK.replace("**K0-T1 (G5 `foo`).**", "**M2-T1 (G5 `foo`).**")),
     lambda rc, out: rc == 0 and 'MISSING' not in out),
]
cases += [
    ('implied fact: a K text short of the check\'s superM1 (found via barK_sound → bar_sound) is reported',
     run(K_IMP), lambda rc, out: rc == 1 and 'IMPLIED' in out and 'superM1' in out and 'M2-S9X' in out),
    ('implied fact: a K text carrying superM1 passes', run(K_IMP_OK),
     lambda rc, out: rc == 0 and 'IMPLIED' not in out),
    ('implied fact: a K text with the check\'s K version passes', run(K_IMP_CHK),
     lambda rc, out: rc == 0 and 'IMPLIED' not in out),
    ('implied fact: an allow entry implied:superM1 passes', run(K_IMP, 'M2-S9X implied:superM1  recorded\n'),
     lambda rc, out: rc == 0),
    ('implied fact: a conjunct the ℚ proof does not use is not reported', run(K_IMP_NOUSE),
     lambda rc, out: rc == 0 and 'IMPLIED' not in out),
]
cases += [
    ('M3 label: an honest K1 text of a milestone 2 statement passes', run(K_M3_OK),
     lambda rc, out: rc == 0 and 'MISSING' not in out and 'unchecked |' not in out),
    ('M3 label: a K1 text dropping a milestone 2 binder is reported (Risch/AlgC/M2/ read as original)',
     run(K_M3_DROP), lambda rc, out: rc == 1 and 'hp ' in out and 'M3-K1-qux_spec' in out),
    ('non-M3 label: milestone 2 sources are still not originals, so no original is found: fails (NO-ORIGINAL)',
     run(K_M2L_DROP), lambda rc, out: rc == 1 and 'MISSING' not in out and 'NO-ORIGINAL | M2-S99K' in out),
    ('M3 label: a built copy under Risch/AlgC/M3/ is not taken as the original', run(K_M3_DROP, m3copy=True),
     lambda rc, out: rc == 1 and 'hp ' in out and 'Risch/AlgC/M2/' in out),
]
cases += [
    ('generic move: a K text\'s copy under Risch/Algebraic/Generic/G5/K/ is not taken as the original',
     run(K_DROP, extra=[('Risch/Algebraic/Generic/G5/K/Foo.lean', K_COPY)]),
     lambda rc, out: rc == 1 and 'hpn' in out and 'Risch/G5/Foo.lean' in out),
    ('generic move: milestone 2 sources moved under Risch/Algebraic/Generic/AlgC/M2/ are still not originals',
     run(K_M2L_DROP, extra=[('Risch/Algebraic/Generic/AlgC/M2/Qux2.lean', Q_M2.replace('qux_spec', 'qux_spec'))]),
     lambda rc, out: rc == 1 and 'MISSING' not in out and 'NO-ORIGINAL | M2-S99K' in out),
    ('generic move: for an M3 label they are read as originals, like Risch/AlgC/M2/',
     run(K_M3_DROP, extra=[('Risch/Algebraic/Generic/AlgC/M2/Qux.lean', Q_M2)]),
     lambda rc, out: rc == 1 and 'hp ' in out and 'M3-K1-qux_spec' in out),
    ('safeguard: no ℚ original found fails with a message', run(K_NONE),
     lambda rc, out: rc == 1 and 'NO-ORIGINAL | K0-T8 nopeK' in out),
    ('safeguard: an "original" that is the K text itself fails with a message',
     run(K_SELF, extra=[('Risch/A/Copy.lean', Q_SELF)]),
     lambda rc, out: rc == 1 and 'SELF-ORIGINAL | K0-T7 zap' in out and 'Risch/A/Copy.lean' in out),
    ('safeguard honest control: the same name with the ℚ binders is a real original and passes',
     run(K_SELF, extra=[('Risch/A/Copy.lean', Q_SELF.replace('(C : Curve K)', '(C : Curve)'))]),
     lambda rc, out: rc == 0 and 'SELF-ORIGINAL' not in out and 'MISSING' not in out),
]
# `--elab` (ADR 0060 §11i): elaborated signatures, on a built tree (`KHYPS_ELAB_ROOT`: a checkout whose
# `lake build` contains ADR 0060's K1 texts). Skipped, and said so, when the variable is unset.
import os
ELAB_ROOT = os.environ.get('KHYPS_ELAB_ROOT')


def run_elab(adr, allow=None, elab=True):
    with tempfile.TemporaryDirectory(dir=Path.home() / 'scratch') as d:
        (Path(d) / 'adr_fixture.txt').write_text(adr)
        args = [sys.executable, str(HERE / 'check_k_hyps.py'), str(Path(d) / 'adr_fixture.txt'), '--root', ELAB_ROOT]
        if elab:
            args.append('--elab')
        if allow is not None:
            (Path(d) / 'a.allow').write_text(allow)
            args += ['--allow', str(Path(d) / 'a.allow')]
        r = subprocess.run(args, capture_output=True, text=True)
        return r.returncode, r.stdout


# §11i's gap: milestone 2's `red_principalσ` gets `hR : R.Realizes σ₀` through `include`; a built declaration
# without it (`redPt3_onCurveσ`, a helper standing in for a K text that lost it)
E_INCL = """```lean
/-- **M3-TEST-incl (`red_principalσ`).** -/
theorem redPt3_onCurveσ (x : Nat) : True := by
  sorry
```
"""
# an `omit [IsAlgClosed Ck] in`: `exists_theta_eq3` (built) lacks the original's instance binder
E_INST = """```lean
/-- **M3-K1-exists_theta_eq (`exists_theta_eq`).** -/
theorem exists_theta_eq3 (x : Nat) : True := by
  sorry
```
"""
# an honest built pair
E_OK = """```lean
/-- **M3-K1-red_principalσ (`red_principalσ`).** -/
theorem red_principalσ3 (x : Nat) : True := by
  sorry
```
"""
E_UNBUILT = E_OK.replace('red_principalσ3', 'red_principalσ3_not_built')
if ELAB_ROOT:
    cases += [
        ('elab: a binder the original gets through include (hR) is reported', run_elab(E_INCL),
         lambda rc, out: rc == 1 and any(l.startswith('ELAB-MISSING') and l.endswith(': hR') for l in out.splitlines())),
        ('elab: without --elab the include binder is not seen (the gap it closes)', run_elab(E_INCL, elab=False),
         lambda rc, out: not any(l.strip().startswith('hR ') for l in out.splitlines()) and 'ELAB' not in out),
        ('elab: a missing instance binder (IsAlgClosed) is reported', run_elab(E_INST),
         lambda rc, out: rc == 1 and 'ELAB-INST' in out and out.count('IsAlgClosed') >= 1),
        ('elab: an allow entry inst:IsAlgClosed passes it', run_elab(E_INST, 'M3-K1-exists_theta_eq inst:IsAlgClosed  r\n'),
         lambda rc, out: 'ELAB-INST' not in out),
        ('elab: an honest built pair (its deliberate hgcd drop allow-listed) reports nothing',
         run_elab(E_OK, 'M3-K1-red_principalσ hgcd  r\n'),
         lambda rc, out: 'ELAB' not in out and 'elab: 1 built pair' in out),
        ('elab: an unbuilt K text is listed, not compared', run_elab(E_UNBUILT),
         lambda rc, out: 'elab-unbuilt' in out and 'ELAB' not in out),
    ]
else:
    print('note: KHYPS_ELAB_ROOT unset; the --elab cases are skipped')

ok = True
for name, (rc, out), good in cases:
    g = good(rc, out)
    ok &= g
    print(f"{'ok  ' if g else 'FAIL'} {name} (exit {rc})")
print('test_check_k_hyps: all cases ok' if ok else 'test_check_k_hyps: FAILURE')
sys.exit(0 if ok else 1)
