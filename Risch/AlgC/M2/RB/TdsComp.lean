import Risch.AlgC.M2.Bridges
import Risch.AlgC.M2.Hensel
import Risch.AlgC.M2.Prime
import Risch.AlgC.M2.RB.Compositum
import Risch.G5.Base.Sheets

/-!
# ADR 0058 part B, B5: TD-S over the compositum (D1, proof only)

* `zetaBeta_of_primeOKA` (the confirmation's nit: M2-S20's hypothesis): at a route (a) prime,
  `ℚ_p` has a primitive `n`-th root of unity (`p ≡ 1 mod n`) and an `n`-th root of `a = T(x₀)`
  (M2-S14's Hensel lift).
* **M2-D26 `degOneOfσ`** (signed text verbatim) and **M2-S20b `tdsHyps_compositum`**: the
  degree-1 prime that `σ'` gives is realized by `σ'` (by definition), and part A's bridges
  (`goodRed5K_of_goodRed5`, `pIntK_ratCast`, `leftInvPK_route_a`) give TD-S's hypotheses at
  `(x₀, αK)`; `αK` is a unit since `αKⁿ = a` is.
-/

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.AlgC.M1 Risch.NumField

/-- **(the confirmation's nit; M2-S20's hypothesis).** At a prime passing `primeOKA`, `Yⁿ − a`
splits in `ℚ_p`: a primitive `n`-th root of unity and an `n`-th root of `a = T(x₀)`. -/
theorem zetaBeta_of_primeOKA (n : ℕ) (f : PQ) (gw : GoodW) (x₀ : ℤ) (p : ℕ) [hp : Fact p.Prime]
    (h : primeOKA n f gw x₀ p = true) :
    ∃ ζ β : ℚ_[p], IsPrimitiveRoot ζ n ∧ β ^ n = ((f.eval (x₀ : ℚ) : ℚ) : ℚ_[p]) := by
  unfold primeOKA at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h5, hu⟩, hpow⟩, -⟩ := h
  have hmod : p % n = 1 := by
    unfold goodRed5 at h5
    simp only [Bool.and_eq_true, beq_iff_eq] at h5
    exact h5.1.1.1.1.1.2
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mod_zero] at hmod; have := hp.out.two_le; omega
    · exact h0
  have hpn : ¬ p ∣ n := fun hd => by
    have hle := Nat.le_of_dvd hn hd
    rcases Nat.lt_or_ge p n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; have := hp.out.two_le; omega
    · have : p = n := le_antisymm hle hge
      rw [this, Nat.mod_self] at hmod; omega
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨y, hy⟩ := (powResMod_iff p n _).1 hpow
  obtain ⟨F, -, -, hFd, β, -, hβ⟩ := exists_hensel_factor p n hn hpn _ hu y hy
  obtain ⟨ζ, hζ⟩ := Risch.G5.exists_primitiveRoot_padic (p := p) n hn hmod
  refine ⟨algebraMap ℤ_[p] ℚ_[p] ζ, (β : ℚ_[p]),
    hζ.map_of_injective (FaithfulSMul.algebraMap_injective _ _), ?_⟩
  obtain ⟨q, hq⟩ := hFd
  have := congrArg (Polynomial.aeval (β : ℚ_[p])) hq
  rw [map_mul, hβ, zero_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    sub_eq_zero] at this
  exact this

/-- **M2-D26 (new; D1, proof only).** The degree-1 prime of `K` given by an embedding
`σ : K → ℚ_p` (integrality and residue read through `σ`): the compositum's prime, which the run never
computes (L-6). -/
noncomputable def degOneOfσ {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (σ : K →+* ℚ_[p]) :
    Risch.GC.K.DegOnePrime K := by
  classical
  exact ⟨p, fun a => decide (‖σ a‖ ≤ 1), fun a => if h : ‖σ a‖ ≤ 1 then PadicInt.toZMod ⟨σ a, h⟩ else 0⟩

/-- `degOneOfσ p σ` is realized by `σ`. -/
lemma degOneOfσ_realizes {K : Type} [Field K] (p : ℕ) [hpr : Fact p.Prime] (σ : K →+* ℚ_[p]) :
    letI : Fact (degOneOfσ p σ).p.Prime := hpr
    (degOneOfσ p σ).Realizes σ := by
  letI : Fact (degOneOfσ p σ).p.Prime := hpr
  refine ⟨fun a => ?_, fun a h => ?_⟩
  · exact decide_eq_true_iff
  · simp only [degOneOfσ]
    split
    · rfl
    · contradiction

/-- **M2-S20b (new; D1; review 2's H-2: TD-S over the compositum at `(x₀, ι₂ α)`).** At a prime
passing part A's `primeOKA` (`x₀ = x0A`), for any `σ' : K' → ℚ_p` (M2-S20) and `αK ∈ K'` with
`αKⁿ = a = f(x₀)` (`αK = ι₂ α`), the prime `degOneOfσ p σ'` is realized by `σ'` and meets
`torsion_iff_red_bK`'s hypotheses over `K' = NF P'` at the point `(x₀, αK)`: `goodRed5K` for the cast
data (`goodRed5K_of_goodRed5`), `pIntK x₀`, `pUnitK αK` (`αKⁿ = a`, a `p`-unit), `leftInvPK` (part A's
unit scaling: the Taylor matrix at `(x₀, αK)` is `primeOKA`'s at `(x₀, 1)` with rows and columns
scaled by powers of the unit `αK`). `hA` is `hα` cast. -/
theorem tdsHyps_compositum (P' : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P'.poly)]
    (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ) (hx : nonWeierA C.n f x₀ = true)
    (p : ℕ) [hpr : Fact p.Prime] (hp : primeOKA C.n f gw x₀ p = true)
    (αK : NF P') (hα : αK ^ C.n = ((f.eval (x₀ : ℚ) : ℚ) : NF P')) (σ' : NF P' →+* ℚ_[p]) :
    letI : Fact (degOneOfσ p σ').p.Prime := hpr
    (degOneOfσ p σ').Realizes σ' ∧
    Risch.GC.K.goodRed5K (degOneOfσ p σ') C.n (CPolynomial.mapRingHom (Rat.castHom (NF P')) f)
      ⟨(CPolynomial.mapRingHom (Rat.castHom (NF P')) gw.s), (CPolynomial.mapRingHom (Rat.castHom (NF P')) gw.t)⟩ = true ∧
    Risch.GC.K.pIntK (degOneOfσ p σ') ((x₀ : ℚ) : NF P') = true ∧
    Risch.GC.K.pUnitK (degOneOfσ p σ') αK = true ∧
    ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
      ∃ L, Risch.GC.K.leftInvPK (degOneOfσ p σ') L
        (Risch.GC.K.taylorMK C.n (CPolynomial.mapRingHom (Rat.castHom (NF P')) f) ((x₀ : ℚ) : NF P') αK d) d = true := by
  letI : Fact (degOneOfσ p σ').p.Prime := hpr
  have hR := degOneOfσ_realizes p σ'
  have hok := hp
  unfold primeOKA at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨h5, hu⟩, -⟩, hL⟩ := hok
  have hn2 := two_le_n_of_superF hf
  -- `αK` is a unit: `‖σ' αK‖ⁿ = ‖a‖ = 1`
  have hnorm : ‖σ' αK‖ = 1 := by
    have h1 : ‖σ' αK‖ ^ C.n = 1 := by
      rw [← norm_pow, ← map_pow, hα, map_ratCast]
      exact norm_rat_eq_one_of_pUnit _ hu
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h1
  have hαu : Risch.GC.K.pUnitK (degOneOfσ p σ') αK = true :=
    Risch.G5.K.pUnitK_of_normσ (degOneOfσ p σ') hR αK hnorm
  refine ⟨hR, goodRed5K_of_goodRed5 (degOneOfσ p σ') σ' hR C.n f gw h5,
    pIntK_ratCast (degOneOfσ p σ') hR _ (by simp [pInt]; exact hpr.out.one_lt.ne'), hαu, fun d hd1 hdg => ?_⟩
  refine leftInvPK_route_a (degOneOfσ p σ') σ' hR C.n f x₀ αK hαu d
    ⟨(taylorInv C.n f x₀ 1).take d, ?_⟩
  have := hL (d - 1) (by omega)
  rwa [Nat.sub_add_cancel hd1] at this

end Risch.AlgC.M2
