import Risch.S2b.Conservative
import Risch.S2b.E2.DynOrcSound
import Risch.Roots.FQ.Roots

/-!
# ADR 0051 S2b-C2: C-S3b's permanent guard (the lead's option (B), 2026-12-03)

C-S3b (`integrateE_conservative_builder`) is proved under `hlog`: ADR 0044's producer, where it
succeeds, gives a log tower. Where it succeeds with an **exp step** in `o.T`, `integrateE` answers
`viaP` while `integrateC` goes on to ADR 0055's builder; the C-S3b spike (`spike/s2bc3b`,
`notes/decisions/0051-draft/s2bc3b-spike/`) found the builder never answers `ranAbs`/`ranGen` there
(326 such corpus inputs, 304 run: all `toS2b`). The simulation lemma that would prove it (and drop
`hlog`) is known debt (`notes/known-debt.md`). This file guards the observation on inputs from the
spike's families (the Rubi sections 2.1, 2.2, 2.3, 3.5, exp, log; the project corpus `B`, `H`, `S`,
`X`; the spike's constructed `C`), each with `buildS`/`repOfS` succeeding on a tower with an exp
step:
* `s1`: ADR 0044's producer succeeds with an exp step (so the input is one `hlog` excludes);
* `agree`: `integrateC` (over `⟨cfFQ repT k (nEL e)⟩`) never answers `ranAbs`/`ranGen` with a kind
  different from `integrateE`'s (real `dyn`, `towerBuilderFQ`);
* `toS2b`: the stronger observed fact, `integrateC` answers `toS2b`.
-/

namespace Risch.S2b.TestsC3b

open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b Risch.Roots

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x

/-- The spike's constants: `q a b = a/b`, `p k i = cᵢ` (`i mod (k+1)`). -/
def q {k : ℕ} (a : ℤ) (b : ℕ) : ExprK (FQ k) := .cst (((a : ℚ) / b : ℚ) : FQ k)
def p (k : ℕ) (i : ℕ) : ExprK (FQ k) :=
  .cst (FQ.fvar k ⟨i % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

/-- The real run parameters: `dyn` with ADR 0059's finder over `FQ m`. -/
def DY (m : ℕ) : RunParamsE (FQ m) := Risch.S2b.E1b.RunParamsE.dyn (rootFinderFQ (k := m) repT)

/-- ADR 0044's producer succeeds with an exp step. -/
def s1 {k : ℕ} (e : ExprK (FQ k)) : Bool :=
  match buildS e with
  | none => false
  | some c => match repOfS e c with
    | .error _ => false
    | .ok o => !logTowerB o.T

/-- `integrateC` answers `toS2b`. -/
def toS2b {k : ℕ} (e : ExprK (FQ k)) : Bool :=
  match integrateC (⟨cfFQ repT k (nEL e)⟩ : RunC (FQ k) (FQ (k + nEL e))) e with
  | .toS2b .. => true
  | _ => false

/-- C-S3b's conclusion without `hlog`: where `integrateC` answers `ranAbs`/`ranGen`, `integrateE`
answers with the same kind. -/
def agree {k : ℕ} (e : ExprK (FQ k)) : Bool :=
  match kindC (integrateC (⟨cfFQ repT k (nEL e)⟩ : RunC (FQ k) (FQ (k + nEL e))) e) with
  | none => true
  | some n => (integrateE DY (fun _ _ _ => []) zrNone ptNone true (towerBuilderFQ k) repT e).kind == some n

-- C-expx (k = 0): spike s1 S:exp[e], viaP integral, integrateC toS2b [e] descent=true
def e_C_expx : ExprK (FQ 0) := (.exp .x)
#guard s1 e_C_expx && toS2b e_C_expx && agree e_C_expx

-- C-exp_1_over_x (k = 0): spike s1 S:exp[e], viaP notElementary, integrateC toS2b [e] descent=true
def e_C_exp_1_over_x : ExprK (FQ 0) := (.exp (.inv .x))
#guard s1 e_C_exp_1_over_x && toS2b e_C_exp_1_over_x && agree e_C_exp_1_over_x

-- C-exp_expx (k = 0): spike s1 S:exp[ee], viaP notElementary, integrateC toS2b [ee] descent=true
def e_C_exp_expx : ExprK (FQ 0) := (.exp (.exp .x))
#guard s1 e_C_exp_expx && toS2b e_C_exp_expx && agree e_C_exp_expx

-- C-exp_c0x (k = 0): spike s1 S:exp[e], viaP integral, integrateC toS2b [e] descent=true
def e_C_exp_c0x : ExprK (FQ 0) := (.exp (.mul (p 0 0) .x))
#guard s1 e_C_exp_c0x && toS2b e_C_exp_c0x && agree e_C_exp_c0x

-- C-exp_c0x_exp_c1x (k = 1): spike s1 S:exp[ee], viaP integral, integrateC toS2b [ee] descent=true
def e_C_exp_c0x_exp_c1x : ExprK (FQ 1) := (.mul (.exp (.mul (p 1 0) .x)) (.exp (.mul (p 1 1) .x)))
#guard s1 e_C_exp_c0x_exp_c1x && toS2b e_C_exp_c0x_exp_c1x && agree e_C_exp_c0x_exp_c1x

-- B-6.1.1 (k = 0): spike s1 S:exp[e], viaP notElementary, integrateC toS2b [e] descent=true
def e_B_6_1_1 : ExprK (FQ 0) := (.mul (.exp .x) (.inv .x))
#guard s1 e_B_6_1_1 && toS2b e_B_6_1_1 && agree e_B_6_1_1

-- H-exp-x-plus-logx (k = 0): spike s1 S:exp[le], viaP integral, integrateC toS2b [le] descent=true
def e_H_exp_x_plus_logx : ExprK (FQ 0) := (.exp (.add .x (.log .x)))
#guard s1 e_H_exp_x_plus_logx && toS2b e_H_exp_x_plus_logx && agree e_H_exp_x_plus_logx

-- H-log-over-exp-ne (k = 0): spike s1 S:exp[el], viaP notElementary, integrateC toS2b [el] descent=true
def e_H_log_over_exp_ne : ExprK (FQ 0) := (.log (.add (.exp .x) (q (1) 1)))
#guard s1 e_H_log_over_exp_ne && toS2b e_H_log_over_exp_ne && agree e_H_log_over_exp_ne

-- R-2.1-116 (k = 1): spike s1 S:exp[e], viaP integral, integrateC toS2b [e] descent=true
def e_R_2_1_116 : ExprK (FQ 1) := (.mul (.zpow (.add (p 1 0) (.mul (p 1 1) .x)) (3)) (.exp (.add (.mul (q (-1) 1) (p 1 0)) (.mul (.mul (q (-1) 1) (p 1 1)) .x))))
#guard s1 e_R_2_1_116 && toS2b e_R_2_1_116 && agree e_R_2_1_116

-- R-2.2-22 (k = 3): spike s1 S:exp[e], viaP integral, integrateC toS2b [e] descent=true
def e_R_2_2_22 : ExprK (FQ 3) := (.inv (.add (p 3 0) (.mul (p 3 1) (.exp (.add (p 3 2) (.mul (p 3 3) .x))))))
#guard s1 e_R_2_2_22 && toS2b e_R_2_2_22 && agree e_R_2_2_22

-- R-2.3-1197 (k = 0): spike s1 S:exp[ee], viaP integral, integrateC toS2b [ee] descent=true
def e_R_2_3_1197 : ExprK (FQ 0) := (.exp (.add .x (.exp .x)))
#guard s1 e_R_2_3_1197 && toS2b e_R_2_3_1197 && agree e_R_2_3_1197

-- R-2.3-1265 (k = 0): spike s1 S:exp[e], viaP notElementary, integrateC toS2b [e] descent=true
def e_R_2_3_1265 : ExprK (FQ 0) := (.mul .x (.inv (.add .x (.exp .x))))
#guard s1 e_R_2_3_1265 && toS2b e_R_2_3_1265 && agree e_R_2_3_1265

-- R-3.5-299 (k = 0): spike s1 S:exp[e], viaP integral, integrateC toS2b [e] descent=true
def e_R_3_5_299 : ExprK (FQ 0) := (.mul (.inv .x) (.inv (.log (.exp .x))))
#guard s1 e_R_3_5_299 && toS2b e_R_3_5_299 && agree e_R_3_5_299

-- R-3.5-244 (k = 1): spike s1 S:exp[el], viaP notElementary, integrateC toS2b [el] descent=true
def e_R_3_5_244 : ExprK (FQ 1) := (.log (.add (p 1 0) (.mul (p 1 1) (.exp .x))))
#guard s1 e_R_3_5_244 && toS2b e_R_3_5_244 && agree e_R_3_5_244

-- R-3.5-549 (k = 1): spike s1 S:exp[e], viaP integral, integrateC toS2b [e] descent=true
def e_R_3_5_549 : ExprK (FQ 1) := (.log (.exp (.add (p 1 0) (.mul (p 1 1) .x))))
#guard s1 e_R_3_5_549 && toS2b e_R_3_5_549 && agree e_R_3_5_549

-- R-exp-302 (k = 0): spike s1 S:exp[e], viaP integral, integrateC toS2b [e] descent=true
def e_R_exp_302 : ExprK (FQ 0) := (.mul .x (.exp (.mul (q (-1) 10) .x)))
#guard s1 e_R_exp_302 && toS2b e_R_exp_302 && agree e_R_exp_302

-- R-exp-1109 (k = 0): spike s1 S:exp[e], viaP integral, integrateC toS2b [e] descent=true
def e_R_exp_1109 : ExprK (FQ 0) := (.zpow (.add .x (.exp .x)) (2))
#guard s1 e_R_exp_1109 && toS2b e_R_exp_1109 && agree e_R_exp_1109

-- R-log-299 (k = 0): spike s1 S:exp[e], viaP integral, integrateC toS2b [e] descent=true
def e_R_log_299 : ExprK (FQ 0) := (.mul (q (1) 1) (.inv (.mul .x (.log (.exp .x)))))
#guard s1 e_R_log_299 && toS2b e_R_log_299 && agree e_R_log_299

-- R-log-403 (k = 0): spike s1 S:exp[el], viaP notElementary, integrateC toS2b [el] descent=true
def e_R_log_403 : ExprK (FQ 0) := (.log (.mul (.add (.exp .x) (.neg (.exp (.neg .x)))) (.inv (.add (.exp .x) (.exp (.neg .x))))))
#guard s1 e_R_log_403 && toS2b e_R_log_403 && agree e_R_log_403

-- S-hexp-x2 (k = 0): spike s1 S:exp[e], viaP notElementary, integrateC toS2b [e] descent=true
def e_S_hexp_x2 : ExprK (FQ 0) := (.exp (.zpow .x (2)))
#guard s1 e_S_hexp_x2 && toS2b e_S_hexp_x2 && agree e_S_hexp_x2

-- S-ne-xx (k = 0): spike s1 S:exp[le], viaP notElementary, integrateC toS2b [le] descent=true
def e_S_ne_xx : ExprK (FQ 0) := (.exp (.mul .x (.log .x)))
#guard s1 e_S_ne_xx && toS2b e_S_ne_xx && agree e_S_ne_xx

-- X-gaussian (k = 0): spike s1 S:exp[e], viaP notElementary, integrateC toS2b [e] descent=true
def e_X_gaussian : ExprK (FQ 0) := (.exp (.mul (q (-1) 1) (.zpow .x (2))))
#guard s1 e_X_gaussian && toS2b e_X_gaussian && agree e_X_gaussian

-- X-expx-1x (k = 0): spike s1 S:exp[e], viaP integral, integrateC toS2b [e] descent=true
def e_X_expx_1x : ExprK (FQ 0) := (.mul (.add .x (q (1) 1)) (.exp .x))
#guard s1 e_X_expx_1x && toS2b e_X_expx_1x && agree e_X_expx_1x

end Risch.S2b.TestsC3b
