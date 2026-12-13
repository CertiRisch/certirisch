import Risch.AlgC.M4.P8.ResDivPK
import Risch.AlgC.M4.P7.ResDivPG

/-!
# ADR 0062 §2.29.26: `supportPK` and `resDivPK` with shared work (`@[csimp]`, compiled code only)

`supportPK` (P8-D2) and `resDivPK` (P8-D3) are signed. Their compiled code factors the same `mapP μ` over `Kᵢ` in
`b2_H`, in `sepFK` (through `plK`) and in `avgInfK`, once per `Kᵢ`-fibre each, and `resDivPK` evaluates `hermP` once
per place. The versions here:
- evaluate `supportP`'s ℚ support once (`hermP` once), and `a(x, y)`, `ρ(Y)` once;
- run with `(F P).cached gs`, `gs` every fibre's `π` and every place's `μ` mapped to `Kᵢ`, so each is factored once
  (B3's `FactorSystem.cached`, as M3's `resDivNFC3`).
`FactorSystem.cached_eq` makes them equal to the signed bodies, so `@[csimp]` changes compiled code only.
-/

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P7
  Risch.NumField Risch.GCInt

variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]

/-- `supportPK`'s body, with the factor system and the ℚ support given. -/
def supportPKCore (Fs : FactorSystem (NF P)) {W₀ : Type} [Inhabited W₀] (C : Curve ℚ) (s' : Risch.GC.K.WSuppK ℚ W₀) :
    Risch.GC.K.WSuppK (NF P) Unit :=
  let S : IrrCertSystem (NF P) Unit := Fs.toIrrCert
  let n := C.n
  let m0 := zeroOnK s'
  let mc : MaxCert (NF P) := MaxCert.bc (mcPowP C)
  let mci : MaxCert (NF P) := MaxCert.bc (mcPowP C.atInf)
  let πI := (b2_facs Fs (mapP s'.inf.π)).headD pXK
  ⟨(b2_G S Fs (sepFK Fs n mc) (s'.fins.zip m0.fin)).map Prod.fst,
    ⟨πI, (b2_H S Fs (s'.inf, m0.inf) πI).map Prod.fst, sepFK Fs n mci (s'.inf, m0.inf) πI⟩⟩

/-- The polynomials to factor once: every fibre's `π` and every place's `μ`, mapped to `Kᵢ`. -/
def cacheList {W₀ : Type} (s' : Risch.GC.K.WSuppK ℚ W₀) : List (Poly (NF P)) :=
  mapP s'.inf.π :: (s'.fins.map fun fw => mapP fw.π) ++
    (s'.fins ++ [s'.inf]).flatMap fun fw => fw.places.map fun w => mapP w.μ

/-- **`supportPK` with the ℚ support computed once and the factorizations cached.** -/
def supportPKC (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput) (N : ℕ) :
    Risch.GC.K.WSuppK (NF P) Unit :=
  let s' := supportP F S₀ inp N
  supportPKCore P ((F P).cached (cacheList P s')) inp.C s'

@[csimp] theorem supportPK_eq_C : @supportPK = @supportPKC := by
  funext F P _ W₀ _ S₀ inp N
  simp only [supportPKC, supportPK, supportPKCore, Risch.AlgC.FactorSystem.cached_eq]

/-- **`resDivPK` with `hermP`, the ℚ support and the factorizations shared.** -/
def resDivPKC (F : FactorDeliverable) {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput) (i N : ℕ)
    [Fact (Irreducible (resFieldP inp i).poly)] :
    ℕ × Risch.GC.K.WSuppK (NF (resFieldP inp i)) Unit × List Mults :=
  let P := resFieldP inp i
  let h := P3.hermP inp.C (P4.gP inp)
  let aL := aListOf inp.C h
  let rL := rhoListOf inp.C h
  let s' := supportPV F S₀ inp.C h.r.d N
  let Fs := (F P).cached (cacheList P s')
  let dR := ((resFactorsP inp).getD i 0).natDegree
  let s := supportPKCore P Fs inp.C s'
  let πI := (b2_facs Fs (mapP s'.inf.π)).headD pXK
  let avg : List (List (NF P)) := s'.fins.flatMap fun z =>
    (b2_facs Fs (mapP z.π)).map fun πj => M3.avgInfK Fs z (z.places.map fun w =>
      pC (w.e : ℚ) * (evalPtK aL w.α (lget w.ys 0)).modByMonic w.μ) πj
  let avgI : List (NF P) := M3.avgInfK Fs s'.inf (s'.inf.places.map fun w =>
    (evalPtK rL w.α (lget w.ys 0)).modByMonic w.μ) πI
  let m := M1.denLcmL (((avg.flatten ++ avgI).flatMap fun a => (List.range dR).map (crdK P a)))
  (m, s, (List.range dR).map fun k =>
    ⟨avg.map (·.map fun a => ((m : ℚ) * crdK P a k).num), avgI.map fun a => ((m : ℚ) * crdK P a k).num⟩)

@[csimp] theorem resDivPK_eq_C : @resDivPK = @resDivPKC := by
  funext F W₀ _ S₀ inp i N _
  simp only [resDivPKC, supportPKCore, Risch.AlgC.FactorSystem.cached_eq]
  rfl

end Risch.AlgC.M4.P8
