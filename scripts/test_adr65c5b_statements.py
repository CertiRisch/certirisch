"""Negative control for Test/Adr65C5bStatements.lean (run: python3 scripts/test_adr65c5b_statements.py).

`Test/Adr65C5bStatements.lean` restates ADR 0065 C5b's T1 and D1–D7 bodies (2026-12-15), C5c-1's L0, instances and
bodies, C5c-4's headline `torsion_iff_red_C`, and C6-7b's sections `C6b` and `C6c` (`ckPrime_K`, the K-definitions'
bodies, P1–P3; 2026-12-17): sections `C5b`, `C5c1`, `C5c4`, `C6b`, `C6c`. One piece because C6-7b's P2 and P3 compare
against the pinned copies `ckPrime` (section `C5b`) and `torsion_iff_red_C` (section `C5c4`).

Split from `scripts/test_adr65_statements.py` and `Test/Adr65Statements.lean` by stage (the lead, 2026-12-20: that
script's 306 sequential compiles of the whole file, about an hour, were in no gate). Each piece is the old file's
header, a consecutive run of its sections and its closing line, verbatim; the rows whose `old` lies in this piece
moved here unchanged. Each statement is restated verbatim, proved by the repository lemma of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons; definitions are pinned by their bodies.

Each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass
(CLAUDE.md rules 9, 9b). The driver is the old script's (logic unchanged). Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr65c5b_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept
for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr65C5bStatements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    # ADR 0065 C5b (T1 and the bodies of D1–D7, pinned before C5b-3's gate)
    ("ckPrime without HC6 (D(x_A) ≠ 0)",
     "    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD : (discB C.n mc).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)\n    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η hsep hix hiθ hDA L hL N hN",
     "    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)\n    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha sorry vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η hsep hix hiθ hDA L hL N hN",
     "a stronger statement than signed off"),
    ("ckPrime without HC10 (checkTube)",
     "    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)\n    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η hsep hix hiθ hDA L hL N hN",
     "    (ε : List (ZMod R.p))\n    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε sorry E hE0 hEaff d hd θ θO\n    hθO η hsep hix hiθ hDA L hL N hN",
     "a stronger statement than signed off"),
    ("ckPrime without the separator (checkSep)",
     "    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η hsep hix hiθ hDA L hL N hN",
     "    (η : List (ZMod R.p))\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η sorry hix hiθ hDA L hL N hN",
     "a stronger statement than signed off"),
    ("ckPrime without HC8 (E ≠ d·A)",
     "(thetaA C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η hsep hix hiθ hDA L hL N hN",
     "(thetaA C.n xA θ a) d)\n    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η hsep hix hiθ sorry L hL N hN",
     "a stronger, false statement (E = d·A: X_E = 0 is principal)"),
    ("ckPrime without HC9 (the left inverse)",
     "    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η hsep hix hiθ hDA L hL N hN",
     "    (L : List (List ℚ))\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η hsep hix hiθ hDA L sorry N hN",
     "a stronger statement than signed off"),
    ("ckPrime without HC3 (p ≠ 2)",
     "(hR : R.Realizes σ) (hp2 : R.p ≠ 2)\n    (hgood : Risch.GC.C5.goodRedC R.p C B mc Bi mci δ = true)\n    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : pIntK R xA = true)\n    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD : (discB C.n mc).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)\n    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η hsep hix hiθ hDA L hL N hN",
     "(hR : R.Realizes σ)\n    (hgood : Risch.GC.C5.goodRedC R.p C B mc Bi mci δ = true)\n    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : pIntK R xA = true)\n    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD : (discB C.n mc).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)\n    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR sorry hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η hsep hix hiθ hDA L hL N hN",
     "a stronger statement than signed off"),
    ("ckPrime without good reduction",
     "    (hgood : Risch.GC.C5.goodRedC R.p C B mc Bi mci δ = true)\n    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : pIntK R xA = true)\n    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD : (discB C.n mc).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)\n    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η hsep hix hiθ hDA L hL N hN",
     "    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : pIntK R xA = true)\n    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD : (discB C.n mc).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)\n    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 sorry xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η hsep hix hiθ hDA L hL N hN",
     "a stronger statement than signed off"),
    ("ckPrime with N = 0 allowed",
     "    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η hsep hix hiθ hDA L hL N hN",
     "    (N : ℕ) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η hsep hix hiθ hDA L hL N sorry",
     "a stronger, false statement (0·X_E is principal)"),
    ("ckPrime without check (i) for θ",
     "(hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η hsep hix hiθ hDA L hL N hN",
     "(hix : CheckI R (normCoord C E (xOC C)) xA d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η hsep hix sorry hDA L hL N hN",
     "a stronger statement than signed off"),
    ("ckPrime without E affine",
     "(hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO\n    hθO η hsep hix hiθ hDA L hL N hN",
     "(hE0 : 0 ≤ E) (d : ℕ) (hd : 1 ≤ d)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 sorry d hd θ θO\n    hθO η hsep hix hiθ hDA L hL N hN",
     "a stronger statement than signed off"),
    ("ckPrime with a weaker conclusion (φ = 1 only)",
     "    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime",
     "    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ ∧ φ = 1 := by\n  exact _root_.Risch.GC.C5b.ckPrime",
     "a weaker statement than signed off"),
    ("ckPrime with C implicit",
     "theorem ckPrime (C : Curve ℚ)",
     "theorem ckPrime {C : Curve ℚ}",
     "a binder kind (only #same_binders catches it)"),
    ("checkTube without ε̄ ≠ 0",
     "    ε.length == n && ε.any (· != 0) && fibMul R n mc xA ε ε == ε &&",
     "    ε.length == n && fibMul R n mc xA ε ε == ε &&",
     "a weaker check (ε̄ = 0 passes: HC10 vacuous)"),
    ("checkSep without θ's p-integrality",
     "    θ.length == n && θ.all (fun t => (List.range (t.natDegree + 1)).all fun j => pIntK R (t.coeff j)) &&\n",
     "    θ.length == n &&\n",
     "a weaker check than signed off"),
    ("checkPtA without a₀ = 1",
     "    a.length == n && a.getD 0 0 == 1 &&",
     "    a.length == n &&",
     "a weaker check (a = 0 passes)"),
    ("IsPlaceA without x − x_A ∈ v",
     "    algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ v.asIdeal ∧\n      ∀ (i : Fin C.n) (z : Risch.GC.K.OC C), (z : FF C) = B.elemR C i - algebraMap ℚ (FF C) (a.getD i 0) →\n        z ∈ v.asIdeal := rfl",
     "      ∀ (i : Fin C.n) (z : Risch.GC.K.OC C), (z : FF C) = B.elemR C i - algebraMap ℚ (FF C) (a.getD i 0) →\n        z ∈ v.asIdeal := rfl",
     "a different definition"),
    ("holoIdxC with a ≤ δᵢ − 1",
     "(List.range (δ.getD i 0 - 1).toNat).map fun a => (i, a) := rfl",
     "(List.range (δ.getD i 0).toNat).map fun a => (i, a) := rfl",
     "a different definition (one differential too many: not holomorphic)"),
    ("taylorC without D⁻¹",
     "          branchC n mc xA a j else 0) * (atA xA (tp (discB n mc)))⁻¹) := rfl",
     "          branchC n mc xA a j else 0)) := rfl",
     "a different definition (not the dual basis)"),
    ("fibMul with the table transposed",
     "      u.getD i 0 * v.getD j 0 * R.res ((m3 mc i j k).eval xA)).sum := rfl",
     "      u.getD i 0 * v.getD j 0 * R.res ((m3 mc j i k).eval xA)).sum := rfl",
     "a different body (equal only under the table's symmetry)"),
    # ADR 0065 C5c-1 (§19; D-C5c-1/-2/-3): L0, the reduced curve's instances, and the C5c definitions' bodies
    ("isSeparable_of_checkMax from checkMaxAt (no w ≠ 0)",
     "(B : OrderBasis K) (c : MaxCert K) (h : checkMax C B c = true) : Algebra.IsSeparable",
     "(B : OrderBasis K) (c : MaxCert K) (h : checkMaxAt C B c = true) : Algebra.IsSeparable",
     "w ≠ 0 is what forces separability (§19.3)"),
    ("fact_redCurve without goodRedC",
     "    (h : goodRedC p C B mc Bi mci δ = true) : Irreducible (redCurve p C).toPolyK := by\n  exact _root_.Risch.GC.C5c.fact_redCurve p C h",
     "    : Irreducible (redCurve p C).toPolyK := by\n  exact _root_.Risch.GC.C5c.fact_redCurve p C sorry",
     "irreducibility of the reduction needs good reduction"),
    ("sep_redCurve without goodRedC",
     "    (h : goodRedC p C B mc Bi mci δ = true) [Fact (Irreducible (redCurve p C).toPolyK)] :\n    Algebra.IsSeparable (RatFunc (Kbar p)) (FF (redCurve p C)) := by\n  exact _root_.Risch.GC.C5c.sep_redCurve p C h",
     "    [Fact (Irreducible (redCurve p C).toPolyK)] :\n    Algebra.IsSeparable (RatFunc (Kbar p)) (FF (redCurve p C)) := by\n  exact _root_.Risch.GC.C5c.sep_redCurve p C sorry",
     "y^p = x: separability needs the reduced certificate"),
    ("Kbar as ZMod p",
     "example : @Kbar = fun (p : ℕ) (_ : Fact p.Prime) => AlgebraicClosure (ZMod p) := rfl",
     "example : @Kbar = fun (p : ℕ) (_ : Fact p.Prime) => ZMod p := rfl",
     "the reduced curve lives over the algebraic closure"),
    ("redCurve at the prime 2",
     "    match C5.redC p C with",
     "    match C5.redC 2 C with",
     "the reduction is at p"),
    ("redBasis with its denominators dropped",
     "    | some B' => CM.mapB (algebraMap (ZMod p) (Kbar p)) B'\n",
     "    | some B' => CM.mapB (algebraMap (ZMod p) (Kbar p)) ⟨B'.num, B'.num.map fun _ => 1⟩\n",
     "the reduced basis keeps its denominators"),
    ("placeDeg 1 at finite places",
     "      | .inl v => Module.finrank F (K.OC C ⧸ v.asIdeal)",
     "      | .inl v => 1",
     "a place's degree is its residue degree"),
    ("Divisor.deg without the residue degrees",
     "    Divisor.deg C D = D.sum fun P m => m * (placeDeg C P : ℤ) := rfl",
     "    Divisor.deg C D = D.sum fun P m => m := rfl",
     "deg counts residue degrees"),
    ("genusC without the −1",
     "example : @genusC = fun (δ : List ℤ) => ((δ.drop 1).map fun d => (d - 1).toNat).sum := rfl",
     "example : @genusC = fun (δ : List ℤ) => ((δ.drop 1).map fun d => d.toNat).sum := rfl",
     "g = Σ (δᵢ − 1)"),
    ("factorsFin with multiplicity 2",
     "Sum.inl (⟨Q, h.1, h.2⟩ : HeightOneSpectrum (K.OC D))) (1 : ℤ)",
     "Sum.inl (⟨Q, h.1, h.2⟩ : HeightOneSpectrum (K.OC D))) (2 : ℤ)",
     "each prime factor counts once per occurrence"),
    ("factorsInf with multiplicity 2",
     "Sum.inr (⟨⟨Q, h.1, h.2.1⟩, h.2.2⟩ : K.InfPlace D)) (1 : ℤ)",
     "Sum.inr (⟨⟨Q, h.1, h.2.1⟩, h.2.2⟩ : K.InfPlace D)) (2 : ℤ)",
     "each prime factor counts once per occurrence"),
    ("latK with the basis at infinity",
     "        (redBasis p B).elemR (redCurve p C) ⟨i, h⟩ else 0 := rfl",
     "        (redBasis p Bi).elemR (redCurve p C) ⟨i, h⟩ else 0 := rfl",
     "the affine lattice reduces with B's reduction"),
    ("redIdeal with ≤ 1 (all integral elements)",
     "∃ c, K.Place.val C P (latQ C B c) < 1 ∧\n",
     "∃ c, K.Place.val C P (latQ C B c) ≤ 1 ∧\n",
     "only elements vanishing at P"),
    ("redIdealInf with ≤ 1",
     "((K.phiInf C).symm (latQi C Bi c)) < 1 ∧",
     "((K.phiInf C).symm (latQi C Bi c)) ≤ 1 ∧",
     "only elements vanishing at P"),
    ("redPlace without the chart at infinity at finite places",
     "      else factorsInf (redCurve p C) (redIdealInf p C Bi (.inl v)) := rfl",
     "      else 0 := rfl",
     "finite places reducing to infinity are counted"),
    ("redPlace reading x = 0 places in the chart at infinity",
     "      if algebraMap (Polynomial ℚ) (K.OC C) Polynomial.X ∈ v.asIdeal then 0\n",
     "      if False then 0\n",
     "places at x = 0 are read in the affine chart only (§19.21)"),
    ("redPlace reading places at infinity in the affine chart",
     "redPlace p C B Bi (.inr w) = factorsInf (redCurve p C) (redIdealInf p C Bi (.inr w)) := rfl",
     "redPlace p C B Bi (.inr w) = factorsFin (redCurve p C) (redIdeal p C B (.inr w)) +\n"
     "    factorsInf (redCurve p C) (redIdealInf p C Bi (.inr w)) := rfl",
     "places at infinity are read in the chart at infinity only (§19.21)"),
    ("redDiv without the multiplicities",
     "redDiv p C B Bi E = E.sum fun P m => m • redPlace p C B Bi P := rfl",
     "redDiv p C B Bi E = E.sum fun P m => redPlace p C B Bi P := rfl",
     "redDiv is linear"),
    # ADR 0065 C5c-4 (§19.26–§19.28): the headline torsion_iff_red_C, checked against the library's proved statement
    ("torsion_iff_red_C with N = 0",
     "(taylorC C.n mc xA a δ (genusC δ)) (genusC δ) = true)\n    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)\n",
     "(taylorC C.n mc xA a δ (genusC δ)) (genusC δ) = true)\n    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 0 ≤ N)\n",
     "0·D ∼ 0 always: N ≥ 1 is what makes hred say anything"),
    ("torsion_iff_red_C with k = 0 in the conclusion",
     "(N • redDiv R.p C B Bi D) 0 φ) :\n    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔\n      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ",
     "(N • redDiv R.p C B Bi D) 0 φ) :\n    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔\n      ∃ k : ℕ, 0 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ",
     "the right side must say D is torsion, not k = 0"),
    ("torsion_iff_red_C with hred for D̄ instead of N·D̄",
     "Risch.GC.K.PrincipalRel (redCurve R.p C) (N • redDiv R.p C B Bi D) 0 φ) :",
     "Risch.GC.K.PrincipalRel (redCurve R.p C) (redDiv R.p C B Bi D) 0 φ) :",
     "the reduction hypothesis is at the same N"),
    ("torsion_iff_red_C without goodRedC",
     "    (hgood : goodRedC R.p C B mc Bi mci δ = true)\n    [Fact (Irreducible (redCurve R.p C).toPolyK)]\n    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurve R.p C))]\n    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : Risch.GC.K.pIntK R xA = true)\n    (ha : ∀ i, Risch.GC.K.pIntK R (a.getD i 0) = true)\n    (hD : (discB C.n mc).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (Lg : List (List ℚ)) (hLg : Risch.GC.K.leftInvPK R Lg (taylorC C.n mc xA a δ (genusC δ)) (genusC δ) = true)\n    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)\n    (hred : ∃ φ : FF (redCurve R.p C),\n      Risch.GC.K.PrincipalRel (redCurve R.p C) (N • redDiv R.p C B Bi D) 0 φ) :\n    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔\n      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by\n  exact _root_.Risch.GC.C5c.torsion_iff_red_C C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO hθO η hsep\n    Lg hLg D hdeg N hN hred",
     "    [Fact (Irreducible (redCurve R.p C).toPolyK)]\n    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurve R.p C))]\n    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : Risch.GC.K.pIntK R xA = true)\n    (ha : ∀ i, Risch.GC.K.pIntK R (a.getD i 0) = true)\n    (hD : (discB C.n mc).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (Lg : List (List ℚ)) (hLg : Risch.GC.K.leftInvPK R Lg (taylorC C.n mc xA a δ (genusC δ)) (genusC δ) = true)\n    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)\n    (hred : ∃ φ : FF (redCurve R.p C),\n      Risch.GC.K.PrincipalRel (redCurve R.p C) (N • redDiv R.p C B Bi D) 0 φ) :\n    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔\n      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by\n  exact _root_.Risch.GC.C5c.torsion_iff_red_C C hn hl hA R σ hR hp2 sorry xA a hPA hxA ha hD vA hvA ε hε θ θO hθO η hsep\n    Lg hLg D hdeg N hN hred",
     "the reduction must be good at p"),
    ("torsion_iff_red_C without the left inverse at the genus",
     "    (Lg : List (List ℚ)) (hLg : Risch.GC.K.leftInvPK R Lg (taylorC C.n mc xA a δ (genusC δ)) (genusC δ) = true)\n    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)\n    (hred : ∃ φ : FF (redCurve R.p C),\n      Risch.GC.K.PrincipalRel (redCurve R.p C) (N • redDiv R.p C B Bi D) 0 φ) :\n    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔\n      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by\n  exact _root_.Risch.GC.C5c.torsion_iff_red_C C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO hθO η hsep\n    Lg hLg D hdeg N hN hred",
     "    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)\n    (hred : ∃ φ : FF (redCurve R.p C),\n      Risch.GC.K.PrincipalRel (redCurve R.p C) (N • redDiv R.p C B Bi D) 0 φ) :\n    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔\n      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by\n  exact _root_.Risch.GC.C5c.torsion_iff_red_C C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO hθO η hsep\n    sorry sorry D hdeg N hN hred",
     "F-S1 at p needs the rank condition at d = g"),
    ("torsion_iff_red_C with the left inverse at g + 1",
     "(taylorC C.n mc xA a δ (genusC δ)) (genusC δ) = true)\n    (D : Risch.GC.K.Divisor C)",
     "(taylorC C.n mc xA a δ (genusC δ + 1)) (genusC δ + 1) = true)\n    (D : Risch.GC.K.Divisor C)",
     "the rank condition is at d = g"),
    ("torsion_iff_red_C without the discriminant condition",
     "    (ha : ∀ i, Risch.GC.K.pIntK R (a.getD i 0) = true)\n    (hD : (discB C.n mc).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (Lg : List (List ℚ)) (hLg : Risch.GC.K.leftInvPK R Lg (taylorC C.n mc xA a δ (genusC δ)) (genusC δ) = true)\n    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)\n    (hred : ∃ φ : FF (redCurve R.p C),\n      Risch.GC.K.PrincipalRel (redCurve R.p C) (N • redDiv R.p C B Bi D) 0 φ) :\n    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔\n      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by\n  exact _root_.Risch.GC.C5c.torsion_iff_red_C C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO hθO η hsep\n    Lg hLg D hdeg N hN hred",
     "    (ha : ∀ i, Risch.GC.K.pIntK R (a.getD i 0) = true)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (Lg : List (List ℚ)) (hLg : Risch.GC.K.leftInvPK R Lg (taylorC C.n mc xA a δ (genusC δ)) (genusC δ) = true)\n    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)\n    (hred : ∃ φ : FF (redCurve R.p C),\n      Risch.GC.K.PrincipalRel (redCurve R.p C) (N • redDiv R.p C B Bi D) 0 φ) :\n    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔\n      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by\n  exact _root_.Risch.GC.C5c.torsion_iff_red_C C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha sorry vA hvA ε hε θ θO hθO η hsep\n    Lg hLg D hdeg N hN hred",
     "A must be off the discriminant"),
    ("torsion_iff_red_C without p ≠ 2",
     "(hR : R.Realizes σ) (hp2 : R.p ≠ 2)\n    (hgood : goodRedC R.p C B mc Bi mci δ = true)\n    [Fact (Irreducible (redCurve R.p C).toPolyK)]\n    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurve R.p C))]\n    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : Risch.GC.K.pIntK R xA = true)\n    (ha : ∀ i, Risch.GC.K.pIntK R (a.getD i 0) = true)\n    (hD : (discB C.n mc).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (Lg : List (List ℚ)) (hLg : Risch.GC.K.leftInvPK R Lg (taylorC C.n mc xA a δ (genusC δ)) (genusC δ) = true)\n    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)\n    (hred : ∃ φ : FF (redCurve R.p C),\n      Risch.GC.K.PrincipalRel (redCurve R.p C) (N • redDiv R.p C B Bi D) 0 φ) :\n    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔\n      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by\n  exact _root_.Risch.GC.C5c.torsion_iff_red_C C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO hθO η hsep\n    Lg hLg D hdeg N hN hred",
     "(hR : R.Realizes σ)\n    (hgood : goodRedC R.p C B mc Bi mci δ = true)\n    [Fact (Irreducible (redCurve R.p C).toPolyK)]\n    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurve R.p C))]\n    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : Risch.GC.K.pIntK R xA = true)\n    (ha : ∀ i, Risch.GC.K.pIntK R (a.getD i 0) = true)\n    (hD : (discB C.n mc).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (Lg : List (List ℚ)) (hLg : Risch.GC.K.leftInvPK R Lg (taylorC C.n mc xA a δ (genusC δ)) (genusC δ) = true)\n    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)\n    (hred : ∃ φ : FF (redCurve R.p C),\n      Risch.GC.K.PrincipalRel (redCurve R.p C) (N • redDiv R.p C B Bi D) 0 φ) :\n    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔\n      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by\n  exact _root_.Risch.GC.C5c.torsion_iff_red_C C hn hl hA R σ hR sorry hgood xA a hPA hxA ha hD vA hvA ε hε θ θO hθO η hsep\n    Lg hLg D hdeg N hN hred",
     "the pinned statement keeps p ≠ 2"),
    # ADR 0065 C6-7b (§23.4, §23.7–§23.9): ckPrime_K, the K-definitions' bodies, P2 ckPrime_ofK, P1 descent_nsmul(_deg)
    ("ckPrime_K without p ≠ 2",
     "(hR : R.Realizes σ) (hp2 : R.p ≠ 2)\n    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)\n    (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true)\n    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD : (discBK C.n mc).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)\n    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)\n    (θ : List (Poly K)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSepK R C.n mc xA a ε θ η = true)\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaAK C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List K)) (hL : leftInvPK R L (taylorCK C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.OverK.ckPrime_K C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d\n    hd θ θO hθO η hsep hix hiθ hDA L hL N hN",
     "(hR : R.Realizes σ)\n    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)\n    (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true)\n    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD : (discBK C.n mc).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)\n    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)\n    (θ : List (Poly K)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSepK R C.n mc xA a ε θ η = true)\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaAK C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List K)) (hL : leftInvPK R L (taylorCK C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.OverK.ckPrime_K C hn hl hA R σ hR sorry hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d\n    hd θ θO hθO η hsep hix hiθ hDA L hL N hN",
     "the pinned statement keeps p ≠ 2"),
    ("ckPrime_K without goodRedCK",
     "    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)\n    (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true)\n    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD : (discBK C.n mc).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)\n    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)\n    (θ : List (Poly K)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSepK R C.n mc xA a ε θ η = true)\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaAK C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List K)) (hL : leftInvPK R L (taylorCK C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.OverK.ckPrime_K C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d\n    hd θ θO hθO η hsep hix hiθ hDA L hL N hN",
     "    (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true)\n    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD : (discBK C.n mc).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)\n    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)\n    (θ : List (Poly K)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSepK R C.n mc xA a ε θ η = true)\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaAK C.n xA θ a) d)\n    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n    (L : List (List K)) (hL : leftInvPK R L (taylorCK C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.OverK.ckPrime_K C hn hl hA R σ hR hp2 sorry xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d\n    hd θ θO hθO η hsep hix hiθ hDA L hL N hN",
     "the reduction must be good at R"),
    ("ckPrime_K with d = 0 allowed",
     "(hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)\n    (θ : List (Poly K))",
     "(hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 0 ≤ d)\n    (θ : List (Poly K))",
     "d = 0 makes the conclusion false (0·(E − 0) = 0 is principal)"),
    ("ckPrime_K with the left inverse at d + 1",
     "(hL : leftInvPK R L (taylorCK C.n mc xA a δ d) d = true)",
     "(hL : leftInvPK R L (taylorCK C.n mc xA a δ (d + 1)) (d + 1) = true)",
     "the rank condition is at d"),
    ("ckPrime_K with xA implicit",
     "goodRedCK R C B mc Bi mci δ = true)\n    (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true)",
     "goodRedCK R C B mc Bi mci δ = true)\n    {xA : K} (a : List K) (hPA : checkPtAK C.n mc xA a = true)",
     "a binder kind (only #same_binders catches it)"),
    ("checkTubeK without the nonzero clause",
     "ε.length == n && ε.any (· != 0) && fibMulK",
     "ε.length == n && fibMulK",
     "the zero tube would pass (§23.8 probe 7)"),
    ("checkPtAK with a₀ = 0",
     "(checkPtAK (K := K)) = fun (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) =>\n    ((a.length == n && a.getD 0 0 == 1",
     "(checkPtAK (K := K)) = fun (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) =>\n    ((a.length == n && a.getD 0 0 == 0",
     "the body pin must see a changed body"),
    ("ckPrime_ofK compared with ckPrime_K at ℚ",
     "example : type_of% @_root_.Risch.GC.C5b.OverK.ckPrime_ofK = type_of% @ckPrime := rfl",
     "example : type_of% @_root_.Risch.GC.C5b.OverK.ckPrime_ofK = type_of% @(_root_.Risch.GC.C5b.OverK.ckPrime_K (K := ℚ)) := rfl",
     "the P2 comparison is not vacuous (goodRedCK R vs goodRedC R.p)"),
    ("descent_nsmul concluding D principal",
     "    ∃ a, Risch.GC.K.PrincipalRel C (n • D) 0 a := by\n  exact _root_.Risch.GC.C6.descent_nsmul ",
     "    ∃ a, Risch.GC.K.PrincipalRel C D 0 a := by\n  exact _root_.Risch.GC.C6.descent_nsmul ",
     "a stronger, false statement (D of order n)"),
    ("redIdealK without IntK (C5c's lattice condition dropped)",
     "((Ideal.span {u | ∃ c, IntK R c ∧ Risch.GC.K.Place.val C P (latQK C B c) < 1 ∧",
     "((Ideal.span {u | ∃ c, Risch.GC.K.Place.val C P (latQK C B c) < 1 ∧",
     "the ideal of all vanishing K[x]-vectors, not the S[x]-lattice (D-C67c-1)"),
    ("redPlaceK with the chart condition dropped",
     "          if algebraMap (Polynomial K) (Risch.GC.K.OC C) Polynomial.X ∈ v.asIdeal then 0\n          else factorsInf (redCurveK R C) (redIdealInfK R C Bi (.inl v))",
     "          factorsInf (redCurveK R C) (redIdealInfK R C Bi (.inl v))",
     "a place with x = 0 would be read in the chart at infinity too (§19.21)"),
    ("torsion_iff_red_C_K with hred at N = 1",
     "Risch.GC.K.PrincipalRel (redCurveK R C) (N • redDivK R C B Bi D) 0 φ)",
     "Risch.GC.K.PrincipalRel (redCurveK R C) (redDivK R C B Bi D) 0 φ)",
     "a stronger hypothesis than signed off"),
    ("torsion_iff_red_C_K without goodRedCK",
     "    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)\n    [Fact (Irreducible (redCurveK R C).toPolyK)]\n    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]\n    (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true)\n    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD : (discBK C.n mc).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)\n    (θ : List (Poly K)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSepK R C.n mc xA a ε θ η = true)\n    (Lg : List (List K)) (hLg : leftInvPK R Lg (taylorCK C.n mc xA a δ (genusC δ)) (genusC δ) = true)\n    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)\n    (hred : ∃ φ : FF (redCurveK R C),\n      Risch.GC.K.PrincipalRel (redCurveK R C) (N • redDivK R C B Bi D) 0 φ) :\n    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔\n      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by\n  exact _root_.Risch.GC.C5c.OverK.torsion_iff_red_C_K C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO\n    hθO η hsep Lg hLg D hdeg N hN hred",
     "    [Fact (Irreducible (redCurveK R C).toPolyK)]\n    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]\n    (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true)\n    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD : (discBK C.n mc).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)\n    (θ : List (Poly K)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSepK R C.n mc xA a ε θ η = true)\n    (Lg : List (List K)) (hLg : leftInvPK R Lg (taylorCK C.n mc xA a δ (genusC δ)) (genusC δ) = true)\n    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)\n    (hred : ∃ φ : FF (redCurveK R C),\n      Risch.GC.K.PrincipalRel (redCurveK R C) (N • redDivK R C B Bi D) 0 φ) :\n    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔\n      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by\n  exact _root_.Risch.GC.C5c.OverK.torsion_iff_red_C_K C hn hl hA R σ hR hp2 sorry xA a hPA hxA ha hD vA hvA ε hε θ θO\n    hθO η hsep Lg hLg D hdeg N hN hred",
     "a stronger, false statement (bad reduction)"),
    ("torsion_iff_red_C_K with D's degree unrestricted",
     "(taylorCK C.n mc xA a δ (genusC δ)) (genusC δ) = true)\n    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)\n    (hred : ∃ φ : FF (redCurveK R C),\n      Risch.GC.K.PrincipalRel (redCurveK R C) (N • redDivK R C B Bi D) 0 φ) :\n    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔\n      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by\n  exact _root_.Risch.GC.C5c.OverK.torsion_iff_red_C_K C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO\n    hθO η hsep Lg hLg D hdeg N hN hred",
     "(taylorCK C.n mc xA a δ (genusC δ)) (genusC δ) = true)\n    (D : Risch.GC.K.Divisor C) (N : ℕ) (hN : 1 ≤ N)\n    (hred : ∃ φ : FF (redCurveK R C),\n      Risch.GC.K.PrincipalRel (redCurveK R C) (N • redDivK R C B Bi D) 0 φ) :\n    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔\n      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by\n  exact _root_.Risch.GC.C5c.OverK.torsion_iff_red_C_K C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO\n    hθO η hsep Lg hLg D sorry N hN hred",
     "a stronger statement than signed off"),
    ("torsion_iff_red_C_ofK compared with torsion_iff_red_C_K at ℚ",
     "example : type_of% @_root_.Risch.GC.C5c.torsion_iff_red_C_ofK = type_of% @torsion_iff_red_C := rfl",
     "example : type_of% @_root_.Risch.GC.C5c.torsion_iff_red_C_ofK = type_of% @(_root_.Risch.GC.C5c.OverK.torsion_iff_red_C_K (K := ℚ)) := rfl",
     "the P3 comparison is not vacuous (redDivK R vs redDiv R.p)"),
    ("descent_nsmul_deg without [K′:K]",
     "∃ a, Risch.GC.K.PrincipalRel C ((Module.finrank K K' * n) • D) 0 a := by",
     "∃ a, Risch.GC.K.PrincipalRel C (n • D) 0 a := by",
     "a different statement (the pin is the lead's literal form)"),
]

HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem ckPrime ', 'theorem  ckPrime ')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr65C5bStatements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr65c5b_statements-", dir=SCRATCH))
    src = SRC.read_text(encoding="utf-8")
    fails = []
    for name, old, new in HONEST:
        text = src if old is None else src.replace(old, new)
        if old is not None and src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times")
            continue
        rc, out = compile_copy(work, name, text)
        if rc != 0 or "error" in out:
            fails.append(f"{name}: expected to compile, got rc={rc}: {out[:300]}")
    for name, old, new, why in PERTURB:
        if src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times (the file changed?)")
            continue
        rc, out = compile_copy(work, name, src.replace(old, new))
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    if fails:
        print("Adr65C5bStatements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr65C5bStatements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
