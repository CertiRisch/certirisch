import Risch.AlgC.M2.RB.SupportNKBasic
import Risch.AlgC.M2.RB.ResDivKSuppOk
import Risch.AlgC.M2.RB.PrinKBasis
import Risch.AlgC.M1.Transfer

/-!
# ADR 0058 part B, B3: the rebuilt fibre does not depend on the precision (M2-S11Kb, first part)

Milestone 1's `fibreOfN F C π N` lists the same places' `μ`, `α`, `e`, `resgen` at every precision
(`fibreOfN_shape`) with the same `π` and separators, so part A's grouping `plK` and the separators
`sepFK` read the same data from it at any precision (`plK_shape`, `sepFK_shape`). Hence `supportNK`'s
rebuilt fibre over a fibre of `resDivNF` is part A's base-changed fibre of `fibreOfN … N′`
(`rebuildK_eq`), with the old `π` and separators.
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField

namespace Risch.AlgC.M2

/-- The places of `fibreOfN` (`μ`, `α`, `e`, `resgen`) do not depend on the precision. -/
lemma fibreOfN_shape (F : FactorDeliverable) (C : Curve) (π : PQ) (N N' : ℕ) :
    (M1.fibreOfN F C π N).places.map (fun w => (w.μ, w.α, w.e, w.resgen)) =
      (M1.fibreOfN F C π N').places.map (fun w => (w.μ, w.α, w.e, w.resgen)) := by
  unfold M1.fibreOfN
  split
  · split_ifs
    · simp [M1.ramW]
    · simp only [M1.fibreQ, List.map_map]; refine List.map_congr_left fun g _ => ?_
      simp only [Function.comp_apply]; split_ifs <;> simp
    · simp only [M1.fibreNF]; split_ifs
      · simp only [List.map_map]; refine List.map_congr_left fun g _ => ?_; simp
      · rfl
  · rfl

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W₀ : Type} [Inhabited W₀]

/-- `plK` reads the multiplicities only through the zip's length. -/
lemma plK_eq_zipIdx (Fs : FactorSystem K) (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (πj : Poly K)
    (hlen : z.1.places.length ≤ z.2.length) :
    plK Fs z πj = z.1.places.zipIdx.flatMap fun pr =>
      ((b2_facs Fs (mapP pr.1.μ)).filter fun μk => decide (b2_piOf Fs z.1.π pr.1.α μk = πj)).map
        fun μk => (pr.2, μk) := by
  unfold plK
  conv_rhs => rw [← List.map_fst_zip hlen, List.zipIdx_map, List.flatMap_map]
  rfl

/-- `plK` reads a fibre's `π` and its places' `μ`, `α` only. -/
lemma plK_shape (Fs : FactorSystem K) (z z' : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (πj : Poly K)
    (hlen : z.1.places.length ≤ z.2.length) (hlen' : z'.1.places.length ≤ z'.2.length)
    (hπ : z.1.π = z'.1.π)
    (hpl : z.1.places.map (fun w => (w.μ, w.α)) = z'.1.places.map (fun w => (w.μ, w.α))) :
    plK Fs z πj = plK Fs z' πj := by
  rw [plK_eq_zipIdx Fs z πj hlen, plK_eq_zipIdx Fs z' πj hlen', ← hπ]
  have e : ∀ (l : List (Risch.GC.K.PlaceWK ℚ W₀)), (l.zipIdx.flatMap fun pr =>
      ((b2_facs Fs (mapP pr.1.μ)).filter fun μk => decide (b2_piOf Fs z.1.π pr.1.α μk = πj)).map
        fun μk => (pr.2, μk)) = ((l.map fun w => (w.μ, w.α)).zipIdx.flatMap fun pr =>
      ((b2_facs Fs (mapP pr.1.1)).filter fun μk => decide (b2_piOf Fs z.1.π pr.1.2 μk = πj)).map
        fun μk => (pr.2, μk)) := fun l => by
    rw [List.zipIdx_map, List.flatMap_map]; rfl
  rw [e, e, hpl]

/-- `sepFK` reads a fibre's separators, its places' `resgen` and `plK`. -/
lemma sepFK_shape (Fs : FactorSystem K) (n : ℕ) (mc : MaxCert K)
    (z z' : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (πj : Poly K)
    (hpl : plK Fs z πj = plK Fs z' πj) (hsep : z.1.sep = z'.1.sep)
    (hlen : z.1.places.length = z'.1.places.length)
    (hrg : z.1.places.map (fun w => w.resgen) = z'.1.places.map (fun w => w.resgen)) :
    sepFK Fs n mc z πj = sepFK Fs n mc z' πj := by
  have hg : ∀ k, (z.1.places.getD k default).resgen = (z'.1.places.getD k default).resgen := by
    intro k
    rw [← List.getD_map z.1.places default (fun w => w.resgen), hrg, List.getD_map]
  unfold sepFK
  simp only [hpl, hsep, hlen, hg]

section Rebuild

variable (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]

/-- The shape of `fibreOfN` through `FibreW.toK`. -/
lemma toK_fibreOfN_shape (C : Curve) (π : PQ) (N N' : ℕ) :
    (Risch.GC.K.FibreW.toK (M1.fibreOfN F C π N)).places.map (fun w => (w.μ, w.α, w.e, w.resgen)) =
      (Risch.GC.K.FibreW.toK (M1.fibreOfN F C π N')).places.map (fun w => (w.μ, w.α, w.e, w.resgen)) := by
  simp only [Risch.GC.K.FibreW.toK, List.map_map]
  exact fibreOfN_shape F C π N N'

lemma toK_fibreOfN_shape' (C : Curve) (π : PQ) (N N' : ℕ) {β : Type}
    (g : Risch.GC.K.PlaceWK ℚ (GC.IrrCert × Option NumField.ZCert) → β)
    (hg : ∀ w w' : Risch.GC.K.PlaceWK ℚ (GC.IrrCert × Option NumField.ZCert),
      (w.μ, w.α, w.e, w.resgen) = (w'.μ, w'.α, w'.e, w'.resgen) → g w = g w') :
    (Risch.GC.K.FibreW.toK (M1.fibreOfN F C π N)).places.map g =
      (Risch.GC.K.FibreW.toK (M1.fibreOfN F C π N')).places.map g := by
  have h := toK_fibreOfN_shape F C π N N'
  apply List.ext_getElem
  · simpa using congrArg List.length h
  · intro i h1 h2
    simp only [List.getElem_map]
    apply hg
    have := List.getElem_of_eq h (by simpa using h1)
    simpa only [List.getElem_map] using this

/-- `plK` over `fibreOfN … N′` (zero multiplicities) is `plK` over `fibreOf` (any long enough
multiplicities). -/
lemma plK_fibreOfN {K : Type} [Field K] [DecidableEq K] [CharZero K] (Fs : FactorSystem K)
    (C : Curve) (π₀ : PQ) (l : List ℤ) (hl : (M1.fibreOf F C π₀).places.length ≤ l.length)
    (πj : Poly K) (N' : ℕ) :
    plK Fs (Risch.GC.K.FibreW.toK (M1.fibreOfN F C π₀ N'),
        (Risch.GC.K.FibreW.toK (M1.fibreOfN F C π₀ N')).places.map fun _ => (0 : ℤ)) πj =
      plK Fs (Risch.GC.K.FibreW.toK (M1.fibreOf F C π₀), l) πj := by
  symm
  apply plK_shape
  · simpa [Risch.GC.K.FibreW.toK] using hl
  · simp
  · simp [Risch.GC.K.FibreW.toK, M1.fibreOf_eq, M1.fibreOfN_π]
  · rw [M1.fibreOf_eq]
    exact toK_fibreOfN_shape' F C π₀ 2 N' _ fun w w' e => by
      simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.1, e.2.1⟩

/-- `sepFK` over `fibreOfN … N′` is `sepFK` over `fibreOf`. -/
lemma sepFK_fibreOfN {K : Type} [Field K] [DecidableEq K] [CharZero K] (Fs : FactorSystem K)
    (n : ℕ) (mc : MaxCert K) (C : Curve) (π₀ : PQ) (l : List ℤ)
    (hl : (M1.fibreOf F C π₀).places.length ≤ l.length) (πj : Poly K) (N' : ℕ) :
    sepFK Fs n mc (Risch.GC.K.FibreW.toK (M1.fibreOfN F C π₀ N'),
        (Risch.GC.K.FibreW.toK (M1.fibreOfN F C π₀ N')).places.map fun _ => (0 : ℤ)) πj =
      sepFK Fs n mc (Risch.GC.K.FibreW.toK (M1.fibreOf F C π₀), l) πj := by
  apply sepFK_shape
  · exact plK_fibreOfN F Fs C π₀ l hl πj N'
  · simp [Risch.GC.K.FibreW.toK, M1.fibreOf_eq, M1.fibreOfN_sep F C π₀ 2 N']
  · rw [M1.fibreOf_eq]
    simpa using congrArg List.length (toK_fibreOfN_shape F C π₀ N' 2)
  · rw [M1.fibreOf_eq]
    exact toK_fibreOfN_shape' F C π₀ N' 2 _ fun w w' e => by
        simp only [Prod.mk.injEq] at e ⊢; exact e.2.2.2

/-- `rebuildK_eq` from `superF` alone (for ADR 0060's K1 curves). -/
theorem rebuildK_eq_of (C : Curve) {f : PQ} (hf : superF C = some f) (π₀ : PQ) (hπ₀ : π₀.leadingCoeff = 1)
    (hirr : Irreducible (CPolynomial.toPoly π₀)) (l : List ℤ)
    (hl : (M1.fibreOf F C π₀).places.length ≤ l.length) (πj : Poly (NF P))
    (hπj : πj ∈ b2_facs (F P) (mapP π₀)) (S : IrrCertSystem (NF P) Unit) (N' : ℕ) :
    rebuildK P F (C.baseChange (NF P))
        ⟨πj, (b2_H S (F P) (Risch.GC.K.FibreW.toK (M1.fibreOf F C π₀), l) πj).map Prod.fst,
          sepFK (F P) C.n (MaxCert.bc (mcPow C)) (Risch.GC.K.FibreW.toK (M1.fibreOf F C π₀), l) πj⟩ N' =
      ⟨πj, (b2_H S (F P) (Risch.GC.K.FibreW.toK (M1.fibreOfN F C π₀ N'),
          (Risch.GC.K.FibreW.toK (M1.fibreOfN F C π₀ N')).places.map fun _ => (0 : ℤ)) πj).map Prod.fst,
        sepFK (F P) C.n (MaxCert.bc (mcPow C)) (Risch.GC.K.FibreW.toK (M1.fibreOf F C π₀), l) πj⟩ := by
  have hne : mapP (K := NF P) π₀ ≠ 0 := b2_mapP_ne_zero hπ₀
  have hmp : minPolyQ P πj = π₀ := by
    refine minPolyQ_eq P ?_ ?_ hirr (b2_facs_irr (F P) hne hπj) (b2_facs_dvd (F P) hne hπj)
    · have := b2_facs_lc (F P) hne hπj
      rw [CPolynomial.leadingCoeff_toPoly] at this; exact this
    · rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hπ₀
  unfold rebuildK
  simp only [descendC_bc, hmp, mcPowK_bc C hf, Risch.AlgC.FactorSystem.cached_eq]
  have hpl := plK_ws S (F P) (Risch.GC.K.FibreW.toK (M1.fibreOfN F C π₀ N'),
    (Risch.GC.K.FibreW.toK (M1.fibreOfN F C π₀ N')).places.map fun _ => (0 : ℤ)) πj
  congr 1
  · rw [hpl]; rfl
  · exact sepFK_fibreOfN F (F P) _ _ C π₀ l hl πj N'

/-- **The rebuilt fibre** over a base-changed fibre of `fibreOf F C π₀` is part A's base-changed
fibre of `fibreOfN F C π₀ N′`, with the old separators. -/
theorem rebuildK_eq (C : Curve) (h : superM1 C = true) (π₀ : PQ) (hπ₀ : π₀.leadingCoeff = 1)
    (hirr : Irreducible (CPolynomial.toPoly π₀)) (l : List ℤ)
    (hl : (M1.fibreOf F C π₀).places.length ≤ l.length) (πj : Poly (NF P))
    (hπj : πj ∈ b2_facs (F P) (mapP π₀)) (S : IrrCertSystem (NF P) Unit) (N' : ℕ) :
    rebuildK P F (C.baseChange (NF P))
        ⟨πj, (b2_H S (F P) (Risch.GC.K.FibreW.toK (M1.fibreOf F C π₀), l) πj).map Prod.fst,
          sepFK (F P) C.n (MaxCert.bc (mcPow C)) (Risch.GC.K.FibreW.toK (M1.fibreOf F C π₀), l) πj⟩ N' =
      ⟨πj, (b2_H S (F P) (Risch.GC.K.FibreW.toK (M1.fibreOfN F C π₀ N'),
          (Risch.GC.K.FibreW.toK (M1.fibreOfN F C π₀ N')).places.map fun _ => (0 : ℤ)) πj).map Prod.fst,
        sepFK (F P) C.n (MaxCert.bc (mcPow C)) (Risch.GC.K.FibreW.toK (M1.fibreOf F C π₀), l) πj⟩ := by
  obtain ⟨f, hf, -⟩ := M1.squarefree_of_superM1 h
  exact rebuildK_eq_of F P C hf π₀ hπ₀ hirr l hl πj hπj S N'

end Rebuild

end Risch.AlgC.M2
