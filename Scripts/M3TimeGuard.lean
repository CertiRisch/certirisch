import Risch.AlgC.M3.RunK1

/-!
# ADR 0060's compiled timing guard (milestone 3, K1 curves; PROPOSED for the lead's sign-off, 2026-12-07)

`m3timeguard` runs `integrateM3`, compiled, on the seven corpus entries whose compiled time was above
150 s in ADR 0060 S6b's sweep (`notes/decisions/0060-m3-k1.md` § "11ba", 752 entries, 8 at a time):
1.1.3.4:1496 (216 s), 1.1.3.3:255 (215 s), 1.1.2.4:1638 (187 s), 1.1.2.4:1692 (178 s), 1.1.2.4:1637 (158 s),
1.1.2.4:1691 (154 s), 1.1.3.8:1229 (153 s). They are too slow for `Test/` under `#eval`. Each check
computes the answer, renders it (`render`: `V`, then each `BLOCK` with its `TERM`s, or the result's kind),
and passes iff the rendering equals the recorded one (S6b's sweep output, byte for byte) **and** the
computation took at most the entry's `limitMs`. It is evaluated code, like `#guard`, compiled to native
code: the same definitions, not a kernel proof. Local CI runs it (`scripts/ci_local/m3timeguard.sh`) in
the timing-sensitive stage whenever the Lean lanes run.

Usage:
- `m3timeguard [--jobs N]`: the seven checks, `N` at a time (default 7), slowest first; exit 0 iff all
  seven run and pass.
- `m3timeguard --only ID`: one check (then the count is not checked).
- `m3timeguard --control`: the controls (project rule 9), on one cheap entry (1.1.3.2:2098, about 1 s):
  the honest check must PASS; the same check against a wrong expectation, and the same check with a
  0 ms limit, must each FAIL. Exit 0 iff all three do.
- `m3timeguard --print ID`: print the entry's rendering (to re-record an expectation after a signed-off
  change; the old and new renderings then go to the ADR, CLAUDE.md rule 14).

Output: one line per check, `PASS|FAIL <id>: answer <same|DIFFERS>, <ms> ms (limit <limitMs> ms)`,
then `m3timeguard: N checks, P pass, F fail, J jobs, T ms`.
-/

set_option compiler.extract_closed false

open Risch CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M3

namespace M3TimeGuard

def qL (cs : List ℚ) : PQ := ((List.range cs.length).map fun i => pC (cs.getD i 0) * pX ^ i).sum
def spq (p : PQ) : String := toString ((List.range (p.natDegree + 1)).map fun i => p.coeff i)
def sAE (a : AElt) : String := s!"{a.num.map (·.map spq)}|{a.den.map spq}"

/-- The answer's rendering, as S6b's sweep printed it (one line per item, without the entry id). -/
def render (inp : AlgInput) : String :=
  match integrateM3 inp with
  | .integral a =>
    "\n".intercalate (s!"V\t{sAE a.v}" :: a.blocks.flatMap fun b =>
      s!"BLOCK\t{spq b.1}" :: b.2.map fun cu => s!"TERM\t{spq cu.1}\t{sAE cu.2}")
  | .notElementary => "RESULT\tnotElementary"
  | .refused _ => "RESULT\trefused"

structure Check where
  id : String
  /-- S6b's sweep time (ms), 8 entries at a time (orders the run, slowest first). -/
  ms : Nat
  /-- The limit (ms): twice the entry's time in `m3timeguard --jobs 7` on 2026-12-07 (host, 32 CPUs, under
  the gate lock; 171-242 s), rounded up to 10 s, as `scripts/run_tests.py`'s sizing rule (about 2x the
  time under parallel load). -/
  limitMs : Nat
  input : AlgInput
  expected : String

/-- The number of timed checks. -/
def expectedTotal : Nat := 7

set_option maxHeartbeats 0 in
def checks : List Check := [
  { id := "1.1.3.4:1496", ms := 216107, limitMs := 490000,
    input := ⟨⟨2, [qL [((-(1)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(1)) : ℚ)], 0]⟩, [qL [((0) : ℚ)], qL [((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((-1) : ℚ)]], qL [((-1) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((1) : ℚ)]⟩,
    expected := "V\t[[[0]], [[-1/24], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [-5/96], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [-1/96]]]|[[1/4], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [1/4]]\nBLOCK\t[0, 1]\nBLOCK\t[0, 1]\nBLOCK\t[-1/128, 0, 1]\nTERM\t[0]\t[[[1]], [[0]]]|[[1]]\nTERM\t[0, 1/2]\t[[[0, 12], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0, 4]], [[1]]]|[[-1], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [1]]" },
  { id := "1.1.3.3:255", ms := 214579, limitMs := 490000,
    input := ⟨⟨4, [qL [((-(1)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(1)) : ℚ)], 0, 0, 0]⟩, [qL [((0) : ℚ)], qL [((0) : ℚ)], qL [((0) : ℚ)], qL [((1) : ℚ)]], qL [((2) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((3) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((1) : ℚ)]⟩,
    expected := "V\t[[[0]], [[0]], [[0]], [[0]]]|[[1/4096]]\nBLOCK\t[0, 1]\nBLOCK\t[0, 1]\nBLOCK\t[-1/2048, 0, 0, 0, 1]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0, 1/2]\t[[[0, 4], [0], [0], [0], [0, 6]], [[0], [0], [0], [0, 0, 32]], [[0], [0], [0, 0, 0, 256]], [[0], [1]]]|[[2], [0], [0], [0], [1]]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]" },
  { id := "1.1.2.4:1638", ms := 186835, limitMs := 420000,
    input := ⟨⟨4, [qL [((-(2)) : ℚ), ((-(0)) : ℚ), ((-(-3)) : ℚ)], 0, 0, 0]⟩, [qL [((0) : ℚ)], qL [((0) : ℚ)], qL [((0) : ℚ)], qL [((1) : ℚ)]], qL [((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((8) : ℚ), ((0) : ℚ), ((-18) : ℚ), ((0) : ℚ), ((9) : ℚ)]⟩,
    expected := "V\t[[[0]], [[0]], [[0]], [[0], [67585198634817523235520443624317923/36028797018963968], [0], [-202755595904452569706561330872953769/72057594037927936]]]|[[0], [0], [0], [-67585198634817523235520443624317923/2251799813685248], [0], [202755595904452569706561330872953769/4503599627370496]]\nBLOCK\t[0, 1]\nBLOCK\t[0, 1]\nBLOCK\t[-6561/2097152, 0, 0, 0, 1]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0, 1/4]\t[[[0, -64/9], [0], [0, 16/3]], [[0, 0, 2048/81]], [[0, 0, 0, -65536/729]], [[1]]]|[[0], [0], [1]]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0, 0, 0, 256/243]\t[[[0, 0, 0, -131072/243], [0], [0, 0, 0, 65536/81], [0], [0, 0, 0, -8192/243]], [[0, 0, -8192/81], [0], [0, 0, 10240/81]], [[0, -512/27], [0], [0, 128/9]], [[-4], [0], [1]]]|[[16/9], [0], [-8/3], [0], [1]]\nBLOCK\t[81/2097152, 0, 0, 0, 1]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0]\t[[[0], [0], [0, -16]], [[0, 0, -2048/9]], [[0, 0, 0, -65536/27]], [[1]]]|[[-4/3], [0], [1]]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0]\t[[[0, 0, 2048/9]], [[0, 64/3]], [[1]], [[0]]]|[[0], [1]]" },
  { id := "1.1.2.4:1692", ms := 178336, limitMs := 400000,
    input := ⟨⟨4, [qL [((-(2)) : ℚ), ((-(0)) : ℚ), ((-(-3)) : ℚ)], 0, 0, 0]⟩, [qL [((0) : ℚ)], qL [((1) : ℚ)], qL [((0) : ℚ)], qL [((0) : ℚ)]], qL [((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((8) : ℚ), ((0) : ℚ), ((-18) : ℚ), ((0) : ℚ), ((9) : ℚ)]⟩,
    expected := "V\t[[[0]], [[0], [67585198634817523235520443624317923/36028797018963968], [0], [-202755595904452569706561330872953769/72057594037927936]], [[0]], [[0]]]|[[0], [0], [0], [-67585198634817523235520443624317923/2251799813685248], [0], [202755595904452569706561330872953769/4503599627370496]]\nBLOCK\t[0, 1]\nBLOCK\t[0, 1]\nBLOCK\t[-50625/8388608, 0, 0, 0, 1]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0, 1/4]\t[[[0, 0, 0, -262144/3375], [0], [0, 0, 0, 65536/1125]], [[0, 0, 4096/225]], [[0, -64/15]], [[1]]]|[[0], [0], [1]]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0, 0, 0, 512/1125]\t[[[0, 128/5], [0], [0, -192/5], [0], [0, 8/5]], [[0, 0, -16384/225], [0], [0, 0, 4096/45]], [[0, 0, 0, 2097152/10125], [0], [0, 0, 0, -524288/3375]], [[-4], [0], [1]]]|[[16/9], [0], [-8/3], [0], [1]]\nBLOCK\t[81/8388608, 0, 0, 0, 1]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0]\t[[[0], [0], [0, 0, 0, -65536/9]], [[0, 0, 4096/9]], [[0, -64/3]], [[1]]]|[[-4/3], [0], [1]]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0]\t[[[0, 0, -4096/9]], [[0, 0, 0, -262144/27]], [[1]], [[0]]]|[[0], [1]]" },
  { id := "1.1.2.4:1637", ms := 157915, limitMs := 360000,
    input := ⟨⟨4, [qL [((-(2)) : ℚ), ((-(0)) : ℚ), ((-(-3)) : ℚ)], 0, 0, 0]⟩, [qL [((0) : ℚ)], qL [((0) : ℚ)], qL [((0) : ℚ)], qL [((1) : ℚ)]], qL [((0) : ℚ), ((8) : ℚ), ((0) : ℚ), ((-18) : ℚ), ((0) : ℚ), ((9) : ℚ)]⟩,
    expected := "V\t[[[0]], [[0]], [[0]], [[0]]]|[[202755595904452569706561330872953769/4503599627370496]]\nBLOCK\t[0, 1]\nBLOCK\t[0, 1]\nBLOCK\t[-1/512, 0, 0, 0, 1]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0, 1/4]\t[[[0, -8], [0], [0, 6]], [[0, 0, 32]], [[0, 0, 0, -128]], [[1]]]|[[0], [0], [1]]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0, 0, 0, 2]\t[[[0, 0, 0, -768], [0], [0, 0, 0, 1152], [0], [0, 0, 0, -48]], [[0, 0, -128], [0], [0, 0, 160]], [[0, -64/3], [0], [0, 16]], [[-4], [0], [1]]]|[[16/9], [0], [-8/3], [0], [1]]\nBLOCK\t[1/8192, 0, 0, 0, 1]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0]\t[[[0], [0], [0, -12]], [[0, 0, -128]], [[0, 0, 0, -1024]], [[1]]]|[[-4/3], [0], [1]]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0]\t[[[0, 0, 128]], [[0, 16]], [[1]], [[0]]]|[[0], [1]]" },
  { id := "1.1.2.4:1691", ms := 154020, limitMs := 350000,
    input := ⟨⟨4, [qL [((-(2)) : ℚ), ((-(0)) : ℚ), ((-(-3)) : ℚ)], 0, 0, 0]⟩, [qL [((0) : ℚ)], qL [((1) : ℚ)], qL [((0) : ℚ)], qL [((0) : ℚ)]], qL [((0) : ℚ), ((8) : ℚ), ((0) : ℚ), ((-18) : ℚ), ((0) : ℚ), ((9) : ℚ)]⟩,
    expected := "V\t[[[0]], [[0]], [[0]], [[0]]]|[[202755595904452569706561330872953769/4503599627370496]]\nBLOCK\t[0, 1]\nBLOCK\t[0, 1]\nBLOCK\t[-1/2048, 0, 0, 0, 1]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0, 1/4]\t[[[0, 0, 0, -512], [0], [0, 0, 0, 384]], [[0, 0, 64]], [[0, -8]], [[1]]]|[[0], [0], [1]]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0, 0, 0, 4]\t[[[0, 48], [0], [0, -72], [0], [0, 3]], [[0, 0, -256], [0], [0, 0, 320]], [[0, 0, 0, 4096/3], [0], [0, 0, 0, -1024]], [[-4], [0], [1]]]|[[16/9], [0], [-8/3], [0], [1]]\nBLOCK\t[1/32768, 0, 0, 0, 1]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0]\t[[[0], [0], [0, 0, 0, -3072]], [[0, 0, 256]], [[0, -16]], [[1]]]|[[-4/3], [0], [1]]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0]\t[[[0, 0, -256]], [[0, 0, 0, -4096]], [[1]], [[0]]]|[[0], [1]]" },
  { id := "1.1.3.8:1229", ms := 153335, limitMs := 360000,
    input := ⟨⟨4, [qL [((-(1)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(1)) : ℚ)], 0, 0, 0]⟩, [qL [((0) : ℚ)], qL [((0) : ℚ)], qL [((0) : ℚ)], qL [((-1) : ℚ), ((1) : ℚ), ((-1) : ℚ)]], qL [((-1) : ℚ), ((1) : ℚ), ((-1) : ℚ), ((1) : ℚ), ((-1) : ℚ), ((1) : ℚ), ((-1) : ℚ), ((1) : ℚ)]⟩,
    expected := "V\t[[[0]], [[0]], [[0]], [[0]]]|[[1]]\nBLOCK\t[0, 1]\nBLOCK\t[0, 1]\nBLOCK\t[-1/32, 0, 0, 0, 1]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0, 1/4]\t[[[0, 3], [0, 2], [0, -2], [0, 2], [0, 3]], [[0, 0, 8], [0], [0], [0, 0, 8]], [[0, 0, 0, 16], [0], [0, 0, 0, 16]], [[1], [1]]]|[[1], [-2], [2], [-2], [1]]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nBLOCK\t[1/128, 0, 0, 0, 1]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0]\t[[[0, 2], [0, -2], [0, -2], [0, 2]], [[0], [0, 0, -16]], [[0, 0, 0, -32], [0, 0, 0, -32]], [[1]]]|[[-1], [1], [-1], [1]]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]\nTERM\t[0]\t[[[1]], [[0]], [[0]], [[0]]]|[[1]]" }
]

set_option maxHeartbeats 0 in
/-- The controls' entry (not timed by the guard itself). -/
def control : Check :=
  { id := "1.1.3.2:2098", ms := 1006, limitMs := 60000,
    input := ⟨⟨2, [qL [((-(2)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(1)) : ℚ)], 0]⟩, [qL [((0) : ℚ)], qL [((1) : ℚ)]], qL [((0) : ℚ), ((2) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((0) : ℚ), ((1) : ℚ)]⟩,
    expected := "V\t[[[0]], [[0]]]|[[16]]\nBLOCK\t[0, 1]\nBLOCK\t[0, 1]\nBLOCK\t[-1/2, 0, 1]\nTERM\t[0]\t[[[1]], [[0]]]|[[1]]\nTERM\t[0, 1/6]\t[[[0, -2]], [[1]]]|[[0], [0], [0], [1]]" }

/-- One check: compute, compare, time, print a line. -/
def runOne (c : Check) : IO Bool := do
  let t0 : Nat ← IO.monoMsNow
  let got : String := render c.input
  let same : Bool := got == c.expected
  let t : Nat := (← IO.monoMsNow) - t0
  let ok : Bool := same && t ≤ c.limitMs
  IO.println s!"{if ok then "PASS" else "FAIL"} {c.id}: answer {if same then "same" else "DIFFERS"}, {t} ms (limit {c.limitMs} ms)"
  if !same then IO.println s!"  got:\n{got}\n  expected:\n{c.expected}"
  (← IO.getStdout).flush
  return ok

def argVal (args : List String) (flag : String) : Option String :=
  match args.dropWhile (fun (a : String) => a != flag) with | _ :: v :: _ => some v | _ => none

end M3TimeGuard

open M3TimeGuard in
def main (args : List String) : IO UInt32 := do
  if let some (i : String) := argVal args "--print" then
    match (control :: checks).find? (fun (c : Check) => c.id == i) with
    | some (c : Check) => IO.println (render c.input); return 0
    | none => IO.eprintln s!"m3timeguard: no entry {i}"; return 2
  if args.contains "--control" then
    let honest : Bool ← runOne control
    let cWrong : Check := { control with id := control.id ++ " (wrong expectation)" }
    let cWrong : Check := { cWrong with expected := control.expected ++ "\nWRONG" }
    let cSlow : Check := { control with id := control.id ++ " (0 ms limit)" }
    let cSlow : Check := { cSlow with limitMs := 0 }
    let wrong : Bool ← runOne cWrong
    let slow : Bool ← runOne cSlow
    let ok : Bool := honest && !wrong && !slow
    IO.println s!"m3timeguard --control: honest {if honest then "PASS" else "FAIL"} (must PASS), wrong expectation {if wrong then "PASS" else "FAIL"} (must FAIL), 0 ms limit {if slow then "PASS" else "FAIL"} (must FAIL): {if ok then "ok" else "CONTROL FAILED"}"
    return if ok then 0 else 1
  let only : Option String := argVal args "--only"
  let jobs : Nat := max 1 (((argVal args "--jobs").bind String.toNat?).getD 7)
  if checks.length != expectedTotal then
    IO.eprintln s!"m3timeguard: the data holds {checks.length} checks, expected {expectedTotal}"
    return 2
  let sel : Array Check := (checks.filter fun (c : Check) => only.all (· == c.id)).toArray
  if sel.isEmpty then
    IO.eprintln "m3timeguard: no check selected"
    return 2
  let t0 : Nat ← IO.monoMsNow
  let order : Array Check := sel.qsort fun (a b : Check) => a.ms > b.ms
  let next : IO.Ref Nat ← IO.mkRef (0 : Nat)
  let tasks : List (Task (Except IO.Error (Array Bool))) ←
      (List.range jobs).mapM fun (_ : Nat) => IO.asTask (prio := .dedicated) do
    let mut res : Array Bool := #[]
    repeat
      let i : Nat ← next.modifyGet fun (n : Nat) => (n, n + 1)
      if h : i < order.size then
        res := res.push (← runOne order[i])
      else
        break
    return res
  let mut pass : Nat := 0
  let mut fail : Nat := 0
  let mut done : Nat := 0
  for (t : Task (Except IO.Error (Array Bool))) in tasks do
    match (← IO.wait t : Except IO.Error (Array Bool)) with
    | .ok (rs : Array Bool) =>
      done := done + rs.size
      for (r : Bool) in rs do if r then pass := pass + 1 else fail := fail + 1
    | .error (e : IO.Error) => IO.eprintln s!"m3timeguard: a worker failed: {e}"
  let ran : Bool := done == sel.size
  IO.println s!"m3timeguard: {sel.size} checks, {pass} pass, {fail} fail, {jobs} jobs, {(← IO.monoMsNow) - t0} ms{if ran then "" else s!"; only {done} ran"}"
  return if ran && fail == 0 && pass == sel.size then 0 else 1
