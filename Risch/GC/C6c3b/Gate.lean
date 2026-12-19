import Risch.GC.C6c3b.PullOf

/-!
# ADR 0065 C6c-3b A2, A3: the gate's facts for S10

From the amended gate `redGateC … Bs mcs … = true` and `redAll … = some (C₀, B₀, mc₀, Bi₀, mci₀, Bs₀, mcs₀)`,
every hypothesis of `redSuppC_pullback_of'` (with `mcx := mcs₀`) except the run's own (`hA`, `hs`, `hm`, `hD`):

* `int_of_intSuppC`: `intSuppC` unpacked (`hint`, `hintI`);
* `redSuppC_pis`: the reduced finite fibres' `π`s are the factors `facZp π̄` of the `K`-fibres' `π̄`, in order
  (`checkMults` gives `|m.fin| = |s.fins|`, so `redSuppC`'s `zip` drops nothing);
* A3 `redSuppC_irr` (`hirr`): every factor `πj` is irreducible (its reduced fibre is checked by `checkFibreK irrZp`
  and, `n > 0`, has a place, whose `checkPlaceK` certifies `πj`);
* A3 `redSuppC_cop` (`hcop`): the concatenated factors are pairwise coprime (distinct by `checkSuppK`'s
  distinctness, monic and irreducible by their fibres' place checks);
* `gate_facts`: all of them at once, with `SuppFacts` on `Bs₀, mcs₀` (`checkSupp_facts` on the gate's
  `checkSuppK`) and the reduced `checkMults`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Risch.GC.C5c Polynomial
open Risch.GC.C6c.Ord (redP0 redSuppC redFibre facZp intPlace intP intSuppC irrZp RabW redAll redGateC)
open Risch.AlgC (IrrCertSystem)

namespace Risch.GC.C6c3b

local notation "tp" => CPolynomial.toPoly

/-- A checked fibre over any field, on a curve of positive degree: its `π` is monic irreducible (C6c-4b's
`GateD.fibre_pi`, without `CharZero`). -/
theorem fibre_pi' {F : Type} [Field F] [DecidableEq F] {V : Type} [Inhabited V] {S : IrrCertSystem F V}
    {Cc : Curve F} {Bc : OrderBasis F} {fw : Risch.GC.K.FibreWK F V}
    (h : Risch.GC.K.checkFibreK S Cc Bc fw = true) (hn : 0 < Cc.n) :
    fw.π.leadingCoeff = 1 ∧ Irreducible (tp fw.π) := by
  rw [Risch.GC.C6c.Gate.checkFibreK_eq] at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := h
  cases hp : fw.places with
  | nil => rw [hp] at h2; simp at h2; omega
  | cons w l =>
    have hw := (h1 w (by rw [hp]; exact List.mem_cons_self ..)).1
    unfold Risch.GC.K.checkPlaceK at hw
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hw
    obtain ⟨hπ, -, hπc, -⟩ := hw
    exact ⟨hπ, S.sound _ _ hπc⟩

/-- Distinct monic irreducibles are coprime. -/
theorem isCoprime_of_ne {F : Type} [Field F] [DecidableEq F] {a b : Poly F} (ha : a.leadingCoeff = 1)
    (hb : b.leadingCoeff = 1) (hia : Irreducible (tp a)) (hib : Irreducible (tp b)) (hne : a ≠ b) :
    IsCoprime (tp a) (tp b) := by
  refine (Irreducible.coprime_iff_not_dvd hia).2 fun hd => hne ?_
  have hma : (tp a).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, ha]
  have hmb : (tp b).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hb]
  exact CPolynomial.toPoly_inj.1
    (Polynomial.eq_of_monic_of_associated hma hmb (Irreducible.associated_of_dvd hia hib hd))

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]

/-- `intSuppC` unpacked: the finite fibres' `π` and places, and the places at infinity, are `R`-integral. -/
theorem int_of_intSuppC {s : Risch.GC.K.WSuppK K W} (h : intSuppC R s = true) :
    (∀ fw ∈ s.fins, intP R fw.π = true ∧ ∀ w ∈ fw.places, intPlace R w = true) ∧
      ∀ w ∈ s.inf.places, intPlace R w = true := by
  unfold intSuppC at h
  simp only [List.all_eq_true, List.mem_append, List.mem_singleton, Bool.and_eq_true] at h
  exact ⟨fun fw hfw => ⟨(h fw (Or.inl hfw)).1.1, (h fw (Or.inl hfw)).1.2⟩, (h s.inf (Or.inr rfl)).1.2⟩

/-- **The reduced finite fibres' `π`s** are the concatenated factors `facZp π̄` of the `K`-fibres, when `m` has one
entry per finite fibre. -/
theorem redSuppC_pis (n : ℕ) (mc0 mcx : MaxCert (ZMod R.p)) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (hlen : m.fin.length = s.fins.length) :
    (redSuppC R n mc0 mcx s m).1.fins.map (·.π) = s.fins.flatMap fun fw => facZp R.p (redP0 R fw.π) := by
  show (((s.fins.zip m.fin).flatMap fun fm =>
    (facZp R.p (redP0 R fm.1.π)).map fun πj => redFibre R n mc0 fm.1 fm.2 πj).map Prod.fst).map (·.π) = _
  rw [List.map_map, List.map_flatMap]
  have e : ∀ fm : Risch.GC.K.FibreWK K W × List ℤ,
      ((facZp R.p (redP0 R fm.1.π)).map fun πj => redFibre R n mc0 fm.1 fm.2 πj).map ((·.π) ∘ Prod.fst) =
        facZp R.p (redP0 R fm.1.π) := fun fm => by
    rw [List.map_map]
    exact (List.map_congr_left fun πj _ => rfl).trans (List.map_id _)
  simp only [e]
  conv_rhs => rw [← List.map_fst_zip (l₂ := m.fin) (by omega : s.fins.length ≤ m.fin.length)]
  rw [List.flatMap_map]

section Fibres

variable {C0 : Curve (ZMod R.p)} {B0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mcs0 mcx : MaxCert (ZMod R.p)}
  [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]

/-- Every concatenated factor is the `π` of a checked reduced fibre: monic and irreducible. -/
theorem redSuppC_pi_facts {s : Risch.GC.K.WSuppK K W} {m : Mults} (hlen : m.fin.length = s.fins.length)
    (hs0 : Risch.GC.K.SuppFacts (irrZp R.p) C0 B0 mc0 Bs0 mcs0 (redSuppC R C0.n mc0 mcx s m).1) (hn : 0 < C0.n)
    {πj : Poly (ZMod R.p)} (h : πj ∈ s.fins.flatMap fun fw => facZp R.p (redP0 R fw.π)) :
    πj.leadingCoeff = 1 ∧ Irreducible (tp πj) := by
  rw [← redSuppC_pis R C0.n mc0 mcx s m hlen, List.mem_map] at h
  obtain ⟨fw0, hfw0, rfl⟩ := h
  exact fibre_pi' (hs0.fibs fw0 hfw0) hn

/-- **A3 `hirr`.** Every factor `πj` of every finite fibre's `π̄` is irreducible. -/
theorem redSuppC_irr {s : Risch.GC.K.WSuppK K W} {m : Mults} (hlen : m.fin.length = s.fins.length)
    (hs0 : Risch.GC.K.SuppFacts (irrZp R.p) C0 B0 mc0 Bs0 mcs0 (redSuppC R C0.n mc0 mcx s m).1) (hn : 0 < C0.n) :
    ∀ fw ∈ s.fins, ∀ πj ∈ facZp R.p (redP0 R fw.π), Irreducible (tp πj) := fun fw hfw _ hπj =>
  (redSuppC_pi_facts R hlen hs0 hn (List.mem_flatMap.2 ⟨fw, hfw, hπj⟩)).2

/-- **A3 `hcop`.** The concatenated factors are pairwise coprime: distinct (`checkSuppK`'s distinctness on the
reduced fibres' `π`s), monic and irreducible. -/
theorem redSuppC_cop {s : Risch.GC.K.WSuppK K W} {m : Mults} (hlen : m.fin.length = s.fins.length)
    (hs0 : Risch.GC.K.SuppFacts (irrZp R.p) C0 B0 mc0 Bs0 mcs0 (redSuppC R C0.n mc0 mcx s m).1) (hn : 0 < C0.n) :
    (s.fins.flatMap fun fw => facZp R.p (redP0 R fw.π)).Pairwise fun a b => IsCoprime (tp a) (tp b) := by
  have hnd : (s.fins.flatMap fun fw => facZp R.p (redP0 R fw.π)).Nodup := by
    rw [← redSuppC_pis R C0.n mc0 mcx s m hlen, List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_map] at hi hj
    have := hs0.dist i j hi hj (by omega)
    simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using this
  refine List.Pairwise.imp_of_mem (fun ha hb hne => ?_) hnd
  obtain ⟨ha1, ha2⟩ := redSuppC_pi_facts R hlen hs0 hn ha
  obtain ⟨hb1, hb2⟩ := redSuppC_pi_facts R hlen hs0 hn hb
  exact isCoprime_of_ne ha1 hb1 ha2 hb2 hne

end Fibres

end Risch.GC.C6c3b
