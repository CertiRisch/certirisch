import Risch.AlgC.M1.Real
import Risch.AlgC.M1.Lin
import Risch.AlgC.M1.OrdInf

/-!
# ADR 0054 stage P4 (M1⁰): the run's GI certificate (M1-D24)

`gcertOf inp`, computed from `upper inp` (rule 9c): the closed-form bases (`powB`, `mcPow`, `biInf`,
`mcInf`), the support `⟨[], fibreInfOf C⟩` (amendment A), `derivOf`, `hermOf` of the `y^{≥1}` part
`gOf inp` (reduced mod `yⁿ − T`), `lcOf` for the run-computed `D∞` (`dInf`, existing), and `linOf`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt Risch.G5

/-- The `y^{≥1}` part in the power basis: `upper inp`'s numerator reduced mod `yⁿ − T`, over `den`. -/
def gOf (inp : AlgInput) : BElt := ⟨yreduce inp.C.n inp.C.low (upper inp).num, inp.den⟩

/-- The certificate before `L(D∞)` and the linear system. -/
def gcert0 (inp : AlgInput) : GCert :=
  { (default : GCert) with
    B := powB inp.C.n
    mc := mcPow inp.C
    Bi := biInf inp.C
    mci := mcInf inp.C
    s := (⟨[], fibreInfOf inp.C⟩ : WSupp)
    dw := derivOf inp.C
    g := gOf inp
    hw := hermOf inp.C (gOf inp) }

/-- With `L(D∞)` for the run-computed `D∞`. -/
def gcertL (inp : AlgInput) : GCert :=
  { gcert0 inp with lc := match dInf inp.C (gcert0 inp) with
    | some mD => lcOf inp.C ⟨[], fibreInfOf inp.C⟩ mD
    | none => default }

/-- **M1-D24. The run's GI certificate on the closed-form bases** (`B = powB`, `mc = mcPow`,
`Bi = biInf`, `mci = mcInf`, `s = ⟨[], fibreInfOf⟩` on `S₁⁰`, `dw = derivOf`, `hw = hermOf`,
`lc = lcOf` for the run-computed `D∞`, `lin = linOf`), computed from `upper inp` (rule 9c). -/
def gcertOf (inp : AlgInput) : GCert := { gcertL inp with lin := linOf inp.C.n (gcertL inp) }

/-- The run's support (amendment A item 3). -/
lemma gcertOf_s (inp : AlgInput) : (gcertOf inp).s = ⟨[], fibreInfOf inp.C⟩ := rfl

lemma gcertOf_B (inp : AlgInput) : (gcertOf inp).B = powB inp.C.n := rfl
lemma gcertOf_mc (inp : AlgInput) : (gcertOf inp).mc = mcPow inp.C := rfl
lemma gcertOf_dw (inp : AlgInput) : (gcertOf inp).dw = derivOf inp.C := rfl
lemma gcertOf_g (inp : AlgInput) : (gcertOf inp).g = gOf inp := rfl
lemma gcertOf_hw (inp : AlgInput) : (gcertOf inp).hw = hermOf inp.C (gOf inp) := rfl
lemma gcertOf_lin (inp : AlgInput) : (gcertOf inp).lin = linOf inp.C.n (gcertL inp) := rfl
lemma dInf_gcertOf (inp : AlgInput) : dInf inp.C (gcertOf inp) = dInf inp.C (gcert0 inp) := rfl
lemma gcertOf_lc (inp : AlgInput) : (gcertOf inp).lc = (gcertL inp).lc := rfl

/-- The certificate's checks that hold on every input in scope (M1-S7, M1-S15). -/
theorem gcertOf_checks (inp : AlgInput) (hS : superM1 inp.C = true) (hd : inp.den ≠ 0) :
    checkDeriv inp.C (gcertOf inp).B (gcertOf inp).dw = true ∧
    checkHerm inp.C (gcertOf inp).B (gcertOf inp).dw (gcertOf inp).g (gcertOf inp).hw = true ∧
    checkLinG inp.C.n (gcertOf inp) = true :=
  ⟨checkDeriv_derivOf inp.C hS, checkHerm_hermOf inp.C hS (gOf inp) hd, checkLinG_linOf _ _⟩

end Risch.AlgC.M1
