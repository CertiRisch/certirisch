import Risch.TB.Interface
/-! Machine check (ADR 0055 stage 2b-i): argument (i)'s step 1 on `exp(½·log((x − 1)/log x))`.
The log argument involves the log generator `log x`; if the split pushes witness generators for
the pieces `x − 1` and `log x`, both vanish at `r = 1`, where the argument tends to `1`. -/
namespace Risch.TB.Probe9
open Risch Risch.TB Risch.FF Risch.M2I Risch.S2 Risch.PF
instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x
abbrev E := ExprK (FQ 0)
def q (r : ℚ) : E := .cst (r : FQ 0)
def A : E := .mul (.add .x (q (-1))) (.inv (.log .x))
def e₀ : E := .exp (.mul (q (1/2)) (.log A))
def res (e : E) : String := match buildFQ repT 0 e with
  | .ok _ => "ok" | .error .undefined => "undefined" | .error .rootOverLog => "rootOverLog"
  | .error (.outOfScope m) => s!"outOfScope {m}" | .error (.internal m) => s!"internal {m}"
def ts {K : Type} : LW K → List ℕ
  | .x => [] | .t i => [i] | .cst _ => []
  | .add a b => ts a ++ ts b | .mul a b => ts a ++ ts b | .inv a => ts a
def info (e : E) : String :=
  let cf := cfFQ repT 0 (nEL e)
  let b := traceC cf e
  let gws := b.anns.filterMap fun pa => match pa.2 with
    | .genW u _ => some s!"genW at {pa.1}: piece mentions generators {(ts u).eraseDups}"
    | _ => none
  s!"sfIn={sfIn e} res={res e} n={b.s.n} kinds={stepKinds b.s.T} {gws}"
#eval info e₀
end Risch.TB.Probe9
