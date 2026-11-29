import Risch.G5.S5Disc
import Risch.G5.K.LemmaS5
import Risch.K0.G5Compat
import Risch.K0.DivToK

/-!
# ADR 0038 P4: Lemma S′ (`lemmaS5`)

The signed-off statement (Appendix A), proved verbatim. Route (proof-internal; no statement
change): `ψ = (x − x_A)^{Nd}·φ ∈ R` (`psi_inR`), Gauss-normalized (`Risch.G5.K.gauss_normσ`); on sheet `0` its
first `Nd` coefficients are small (`sheet0_vanish`), on the sheets `r ≠ 0` they vanish
(`sheet_vanish`, the sister places by `Risch.G5.K.psi_val_sisterK`); separating the sheets
(`shift_small`) every `b_j(x_A + t)` is small below `t^{Nd}`; at infinity
`n·deg b_j + j·deg f ≤ nNd` (`inf_wdeg`, `psi_val_inf` (deleted in debt 21 S6)); so `b_j ≡ 0` for `j ≥ 1` and
`b₀ ≡ u·(x − x_A)^{Nd}` with `u` a `p`-unit (`Risch.G5.K.coords_finalσ`).
-/

namespace Risch.G5

open Risch.GC Risch.GCInt CompPoly IsDedekindDomain Polynomial

-- `hDA` and `hN` are part of the signed-off statement but not needed by this proof.
set_option linter.unusedVariables false in
/-- **P4 (Lemma S′).** Under the disc checks (check (i), good reduction, the base point, the gcd;
**not** the rank check), if `N·X` is principal with `div φ = N·X`, then `φ` reduces to a nonzero
constant mod `p`: for some `c₀ ∈ ℚˣ`, `ψ = (x − x_A)^{Nd}·φ/c₀` lies in `R` with `p`-integral
coordinates `b`, `b₀ ≡ (x − x_A)^{Nd}` and `b_k ≡ 0 (mod p)` for `k ≥ 1`. -/
theorem lemmaS5_of (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)] (c : KCert5) (f : PQ)
    (hf : superF inp.C = some f)
    (hsupp : SuppFacts inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext))
    (hgcd : Nat.gcd inp.C.n f.natDegree = 1) (hp : goodRed5 c.p inp.C.n f c.gw = true)
    (hA : baseOK c.p (extS (repS inp.s c.rep) c.ext) c.A = true)
    (hE : checkMults (extS (repS inp.s c.rep) c.ext) c.E = true)
    (hdisc : discAll c.p (ratPt (baseW inp c)).1 (ratPt (baseW inp c)).2 (extS (repS inp.s c.rep) c.ext) c.E = true)
    (hd : 1 ≤ degE (extS (repS inp.s c.rep) c.ext) c.E) (hDA : notDA c.E c.A = true)
    (N : ℕ) (hN : 1 ≤ N) (Y : Divisor inp.C) (φ : FF inp.C)
    (hY : ⇑Y = fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
      (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P)
    (hφ : PrincipalRel inp.C Y 0 φ) :
    ∃ (c₀ : ℚ) (b : Fin inp.C.n → Polynomial ℚ), c₀ ≠ 0 ∧
      InR inp.C ((xF inp.C - algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C (ratPt (baseW inp c)).1)) ^
        (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat) * φ * algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C c₀⁻¹)) b ∧
      (∀ j i, pInt c.p ((b j).coeff i) = true) ∧
      (∀ j : Fin inp.C.n, (j : ℕ) = 0 → ∀ i, pZero c.p ((b j -
        (Polynomial.X - Polynomial.C (ratPt (baseW inp c)).1) ^
          (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat)).coeff i) = true) ∧
      (∀ j : Fin inp.C.n, (j : ℕ) ≠ 0 → ∀ i, pZero c.p ((b j).coeff i) = true) := by
  classical
  have hp' := hp
  simp only [goodRed5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hp'
  obtain ⟨⟨⟨⟨⟨⟨⟨hpr, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hp'
  have : Fact c.p.Prime := ⟨hpr⟩
  have : Fact (Irreducible (Risch.K0.G5C.TorInput5.toK inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  have hS : Risch.GC.K.extSK (Risch.GC.K.repS (Risch.K0.G5C.TorInput5.toK inp).s (Risch.K0.G5C.KCert5.toK c).rep) (Risch.K0.G5C.KCert5.toK c).ext =
      Risch.GC.K.WSupp.toK (extS (repS inp.s c.rep) c.ext) := by
    show Risch.GC.K.extSK (Risch.GC.K.repS (Risch.GC.K.WSupp.toK inp.s) (Risch.GC.K.SRep.toK c.rep))
      (c.ext.map Risch.GC.K.FibreW.toK) = _
    rw [Risch.GC.K.repS_toK, Risch.K0.G5C.extSK_toK]
  have hB : Risch.GC.K.ratPtK (Risch.G5.K.baseWK (Risch.K0.G5C.TorInput5.toK inp) (Risch.K0.G5C.KCert5.toK c)) = ratPt (baseW inp c) := by
    unfold Risch.G5.K.baseWK; rw [hS, Risch.K0.G5C.getD_toK]; rfl
  have hdeg : Risch.GC.K.degEK (Risch.GC.K.extSK (Risch.GC.K.repS (Risch.K0.G5C.TorInput5.toK inp).s (Risch.K0.G5C.KCert5.toK c).rep) (Risch.K0.G5C.KCert5.toK c).ext)
      (Risch.K0.G5C.KCert5.toK c).E = degE (extS (repS inp.s c.rep) c.ext) c.E := by rw [hS, Risch.K0.G5C.degEK_toK]; rfl
  have hY' : ⇑Y = fun P => (N : ℤ) * Risch.GC.K.wdivFun inp.C
      (Risch.GC.K.WSupp.toK (extS (repS inp.s c.rep) c.ext))
      (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P := by
    rw [Risch.K0.Wrap.wdivFun_eq]; exact hY
  obtain ⟨c₀, b, hc₀, hb, h1, h2, h3⟩ := Risch.G5.K.lemmaS5_ofσ (S := Risch.GC.K.irrQZ)
    (Risch.K0.G5C.TorInput5.toK inp) (Risch.K0.G5C.KCert5.toK c) f hf (by rw [hS]; exact suppFacts_toK inp.C hsupp) hgcd
    (Risch.K0.G5C.Rp c.p) (Risch.K0.G5C.realizes_alg (p := c.p)) ((Risch.K0.G5C.goodRed5K_eq (p := c.p) _ _ _).trans hp)
    (by rw [hS, Risch.K0.G5C.baseOKK_toK]; exact hA) (by rw [hS, Risch.GC.K.checkMults_toK]; exact hE)
    (by rw [hB, hS, Risch.K0.G5C.discAllK_toK]; exact hdisc) (by rw [hdeg]; exact hd) hDA N hN Y φ
    (by rw [hdeg, hS]; exact hY')
    ((Risch.K0.Wrap.PrincipalRel_iff inp.C Y 0 φ).2 hφ)
  refine ⟨c₀, b, hc₀, ?_, fun j i => (Risch.K0.G5C.pIntK_eq _).symm.trans (h1 j i), fun j hj i => ?_,
    fun j hj i => (Risch.K0.G5C.pZeroK_eq _).symm.trans (h3 j hj i)⟩
  · rw [hB, hdeg] at hb; exact hb
  · have := h2 j hj i; rw [hB, hdeg, Risch.K0.G5C.pZeroK_eq] at this; exact this

theorem lemmaS5 (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)] (c : KCert5) (f : PQ)
    (hf : superF inp.C = some f)
    (hsupp : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext) = true)
    (hgcd : Nat.gcd inp.C.n f.natDegree = 1) (hp : goodRed5 c.p inp.C.n f c.gw = true)
    (hA : baseOK c.p (extS (repS inp.s c.rep) c.ext) c.A = true)
    (hE : checkMults (extS (repS inp.s c.rep) c.ext) c.E = true)
    (hdisc : discAll c.p (ratPt (baseW inp c)).1 (ratPt (baseW inp c)).2 (extS (repS inp.s c.rep) c.ext) c.E = true)
    (hd : 1 ≤ degE (extS (repS inp.s c.rep) c.ext) c.E) (hDA : notDA c.E c.A = true)
    (N : ℕ) (hN : 1 ≤ N) (Y : Divisor inp.C) (φ : FF inp.C)
    (hY : ⇑Y = fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
      (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P)
    (hφ : PrincipalRel inp.C Y 0 φ) :
    ∃ (c₀ : ℚ) (b : Fin inp.C.n → Polynomial ℚ), c₀ ≠ 0 ∧
      InR inp.C ((xF inp.C - algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C (ratPt (baseW inp c)).1)) ^
        (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat) * φ * algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C c₀⁻¹)) b ∧
      (∀ j i, pInt c.p ((b j).coeff i) = true) ∧
      (∀ j : Fin inp.C.n, (j : ℕ) = 0 → ∀ i, pZero c.p ((b j -
        (Polynomial.X - Polynomial.C (ratPt (baseW inp c)).1) ^
          (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat)).coeff i) = true) ∧
      (∀ j : Fin inp.C.n, (j : ℕ) ≠ 0 → ∀ i, pZero c.p ((b j).coeff i) = true) := by
  classical
  exact lemmaS5_of (hsupp := checkSupp_facts _ hsupp) (inp := inp) (c := c) (f := f) (hf := hf) (hgcd := hgcd) (hp := hp) (hA := hA) (hE := hE) (hdisc := hdisc) (hd := hd) (hDA := hDA) (N := N) (hN := hN) (Y := Y) (φ := φ) (hY := hY) (hφ := hφ)

end Risch.G5
