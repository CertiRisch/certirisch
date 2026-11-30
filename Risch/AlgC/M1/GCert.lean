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

lemma length_hermOf_r (C : Curve) (g : BElt) : (hermOf C g).r.c.length = C.n := by
  simp [hermOf]

/-- **`D∞` is computed** on the scope: `dInf` returns `⟨[], [m]⟩` with `m ≥ 0` and, when `r ≠ 0`,
`m ≥ n − ord∞ r` for the exact order (`ordInf_powB`). -/
theorem dInf_gcert0 (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] (hS : superM1 inp.C = true)
    (hd : inp.den ≠ 0) [Fact (Irreducible (CPolynomial.toPoly (infWOf (infData inp.C)).μ))] :
    ∃ m : ℤ, dInf inp.C (gcert0 inp) = some ⟨[], [m]⟩ ∧ 0 ≤ m ∧
      ((∃ k < inp.C.n, lget (gcert0 inp).hw.r.c k ≠ 0) →
        ∀ (ε : FF inp.C.atInf →+* LaurentSeries (Kμ (infWOf (infData inp.C)).μ)),
          IsExpansion inp.C.atInf (infWOf (infData inp.C)) (RingEquiv.refl _) ε →
          ∃ o : ℤ, (ε (phiInf inp.C (vecL (powB inp.C.n) inp.C (gcert0 inp).hw.r.c /
            algebraMap (Polynomial ℚ) (FF inp.C) (CPolynomial.toPoly (gcert0 inp).hw.r.d)))).orderTop = o ∧
            (inp.C.n : ℤ) - o ≤ m) := by
  obtain ⟨T, hT, hn2, hd2, hgcd, hdk, hdat⟩ := infData_facts hS
  have hWe : (infWOf (infData inp.C)).e = inp.C.n := by simp only [hdat]
  by_cases hz : (gcert0 inp).hw.r.c.all (· == 0) = true
  · refine ⟨0, ?_, le_rfl, fun ⟨k, hk, hk0⟩ => absurd ?_ hk0⟩
    · simp only [dInf, hz, if_true]; rfl
    · have hk' : k < (gcert0 inp).hw.r.c.length := by
        rw [show (gcert0 inp).hw.r.c = (hermOf inp.C (gOf inp)).r.c from rfl, length_hermOf_r]; exact hk
      have := List.all_eq_true.1 hz _ (List.getElem_mem hk')
      rw [beq_iff_eq] at this
      rw [lget, List.getD_eq_getElem _ _ hk', this]
  · have hu : ∃ k < inp.C.n, lget (gcert0 inp).hw.r.c k ≠ 0 := by
      rw [Bool.not_eq_true, List.all_eq_false] at hz
      obtain ⟨x, hx, hx0⟩ := hz
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hlen : (gcert0 inp).hw.r.c.length = inp.C.n := length_hermOf_r _ _
      refine ⟨k, hlen ▸ hk, ?_⟩
      rw [lget, List.getD_eq_getElem _ _ hk]
      simpa using hx0
    have hh := checkHerm_hermOf inp.C hS (gOf inp) hd
    have hrd : CPolynomial.toPoly (gcert0 inp).hw.r.d ≠ 0 := by
      simp only [checkHerm, Bool.and_eq_true, bne_iff_ne, ne_eq] at hh
      intro h0; exact hh.1.1.2 (CPolynomial.toPoly_injective (h0.trans CPolynomial.toPoly_zero.symm))
    have sf := checkSuppP_facts (checkSuppP_fibreInfOf inp.C hS)
    obtain ⟨-, ε₀, hε₀, -⟩ := fibre_place (biInf inp.C) (mcInf inp.C) sf.inf (fibreInfOf inp.C) sf.fibInf
      ⟨0, by simp [fibreInfOf]⟩
    obtain ⟨o, hO, -⟩ := ordInf_powB inp.C hS _ hrd _ hu ε₀ hε₀
    refine ⟨max 0 ((inp.C.n : ℤ) - o), ?_, le_max_left _ _, fun _ ε hε => ?_⟩
    · simp only [dInf, hz, Bool.false_eq_true, if_false]
      have hos : ((fibreInfOf inp.C).places.map fun w => (ordInf inp.C (gcert0 inp).B (gcert0 inp).hw.r.d w
          (gcert0 inp).hw.r.c).map fun o => max 0 ((w.e : ℤ) - o)) = [some (max 0 ((inp.C.n : ℤ) - o))] := by
        simp only [fibreInfOf, List.map_cons, List.map_nil]
        rw [show (gcert0 inp).B = powB inp.C.n from rfl, hO]
        simp only [Option.map_some, hdat]
      simp only [show (gcert0 inp).s = ⟨[], fibreInfOf inp.C⟩ from rfl] at *
      rw [hos]; rfl
    · obtain ⟨o', hO', hord⟩ := ordInf_powB inp.C hS _ hrd _ hu ε hε
      rw [hO] at hO'
      cases hO'
      exact ⟨o, hord, le_max_right _ _⟩

end Risch.AlgC.M1
