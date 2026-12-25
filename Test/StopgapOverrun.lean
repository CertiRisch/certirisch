/-!
# ADR 0077 B2: the stopgap pass never costs an answer (the overrun guard)

The lead (2026-12-23): the trig stopgap's proof pass runs after the answer is found; if the time limit cuts it off,
the finished answer must still be shown. The child prints its plain result first and the pass's result after it; the
parent keeps the last complete result it read, also after killing the child at the limit (`Tool/Main.lean`,
`budgetedRun`, `childRun`, `lastResult`).

Runs the built `certirisch` (a default Lake target, so the gate's build has it) on `tan(x)`, whose interval answer the
pass upgrades to "Proved in Lean, exactly as shown":
1. **a hang:** `--internal-stopgap-delay 30000` makes the child wait 30 s before the pass, under a 5 s limit: the
   plain answer is shown (the formula, and the existence sentence), never "not answered within 5 s";
2. **negative control:** the same hang with `--internal-no-early` (the plain result not printed first) loses the
   answer: "not answered within 5 s" (so case 1 tests the guard, not a fast pass);
3. **no hang:** the pass finishes, and its result (the last line) is the one shown: "exactly as shown".
-/

def bin : String := ".lake/build/bin/certirisch"

def runCli (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := bin, args := args }
  return out.stdout

def has (s t : String) : Bool := (s.splitOn t).length > 1

#eval show IO Unit from do
  let formula := "∫ tan(x) dx = −log|cos(x)| + C"
  -- 1. a hang past the limit: the plain answer survives
  let hang ← runCli #["--time-limit", "5", "--internal-stopgap-delay", "30000", "tan(x)"]
  -- (rule 14, the lead's decision for Preview.4, 2026-12-24: the plain answer, before the checks, claims nothing; was
  -- "proved in Lean to exist", the trig route's own sentence)
  unless has hang formula && has hang "This formula is not proved." && !has hang "not answered" do
    throw (IO.userError s!"case 1 (hang): the finished answer was not shown:\n{hang}")
  -- 2. negative control: without the early line the same hang loses the answer
  let lost ← runCli #["--time-limit", "5", "--internal-stopgap-delay", "30000", "--internal-no-early", "tan(x)"]
  unless has lost "not answered within 5 s" && !has lost formula do
    throw (IO.userError s!"case 2 (negative control): expected the time-limit answer:\n{lost}")
  -- 3. no hang: the pass's own result is shown
  let full ← runCli #["--time-limit", "60", "tan(x)"]
  unless has full formula && has full "exactly as shown" do
    throw (IO.userError s!"case 3 (no hang): expected the pass's result:\n{full}")
  IO.println "stopgap overrun guard: 3 cases passed"
