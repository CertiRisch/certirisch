import Risch.JacK.KcheckComplete
import Risch.JacK.F8Core
import Risch.JacK.RunK
import Risch.Jac.RatCantor

/-!
# ADR 0027 K6: completeness (T19–T21)

* T19 `stepK_complete`: at an eligible prime, the step finds a certificate once `maxK` is large;
* T20 `exists_eligible`: eligible primes exist;
* T21 `rischK_total`: for large bounds the run never answers `noPrime`.
-/

open Polynomial Valued

namespace Risch.JacK

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Jac CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

section Hensel

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma norm_le_of_pow_dvd {x : ℤ_[p]} {n : ℕ} (h : (p : ℤ_[p]) ^ n ∣ x) :
    ‖x‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow]; exact Ideal.mem_span_singleton.2 h

/-- **`henselSqrt` passes `pembOK`.** -/
lemma pembOK_hensel (hp2 : p ≠ 2) {d : ℚ} (hdi : pInt p d = true) (hd0 : modP p d ≠ 0) {s : ℕ}
    {ρ : ℤ_[p]} (hρ : (ρ : ℚ_[p]) ^ 2 = d) (hρs : red ρ = s) {k : ℕ} (hk : 1 ≤ k) :
    pembOK d false ⟨p, s, k, henselSqrt p d s k⟩ = true := by
  have hdv := henselSqrt_spec hp2 hdi hd0 hρ hρs hk
  set sk := henselSqrt p d s k
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hres : ((sk : ℤ) : ZMod p) = (s : ZMod p) := by
    have h1 : (p : ℤ_[p]) ∣ (sk : ℤ_[p]) - ρ := (dvd_pow_self _ (by omega)).trans hdv
    have h2 : red ((sk : ℤ_[p]) - ρ) = 0 := by
      obtain ⟨c, hc⟩ := h1; rw [hc, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [map_sub, sub_eq_zero, map_intCast, hρs] at h2
    exact h2
  have hv : ((sk : ℚ) ^ 2 - d) = 0 ∨ (k : ℤ) ≤ vq p ((sk : ℚ) ^ 2 - d) := by
    by_cases hq : (sk : ℚ) ^ 2 - d = 0
    · exact Or.inl hq
    right
    have hdv2 : (p : ℤ_[p]) ^ k ∣ (sk : ℤ_[p]) ^ 2 - ρ ^ 2 := by
      rw [sq_sub_sq]; exact dvd_mul_of_dvd_right hdv _
    have hn := norm_le_of_pow_dvd hdv2
    have hcast : (((sk : ℤ_[p]) ^ 2 - ρ ^ 2 : ℤ_[p]) : ℚ_[p]) = (((sk : ℚ) ^ 2 - d : ℚ) : ℚ_[p]) := by
      push_cast; rw [hρ]
    rw [PadicInt.norm_def, hcast, Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hq] at hn
    push_cast at hn
    rw [vq_eq]
    have := (zpow_le_zpow_iff_right₀ hp1).1 hn
    omega
  simp only [pembOK, Bool.and_eq_true, decide_eq_true_eq, Bool.false_or, Bool.or_eq_true,
    beq_iff_eq]
  exact ⟨⟨⟨hp.out, hp2⟩, hk⟩, ⟨⟨hdi, hd0⟩, hres⟩, hv⟩

local notation "ιz" => (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])
local notation "𝕂" => PadicAlgCl p

/-- **A `ℤ_p`-model** of a polynomial over `K` (through `τ`) with prescribed reductions. -/
lemma exists_model {K : Type} [Field K] [DecidableEq K] (τ : K →+* ℚ_[p]) (f : Poly K)
    (r : ℕ → ZMod p) (h : ∀ i, ∃ w : ℤ_[p], (w : ℚ_[p]) = τ ((tp f).coeff i) ∧ red w = r i) :
    ∃ fz : ℤ_[p][X], fz.map ιz = (tp f).map τ ∧ ∀ i, (fz.map red).coeff i = r i := by
  choose w hw hwr using h
  set N := (tp f).natDegree + 1
  have hz : ∀ i, N ≤ i → r i = 0 := by
    intro i hi
    have h0 : (w i : ℚ_[p]) = 0 := by
      rw [hw, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    rw [← hwr, show w i = 0 from PadicInt.coe_inj.1 (by rw [h0]; rfl), map_zero]
  set l := (List.range N).map r
  have hl : ∀ i, l.getD i 0 = r i := by
    intro i
    by_cases hi : i < N
    · simp [l, hi]
    · rw [List.getD_eq_default _ _ (by simp [l]; omega), hz i (by omega)]
  obtain ⟨fz, h1, h2⟩ := model_poly ((tp f).map τ) l fun i =>
    ⟨w i, by rw [coeff_map]; exact hw i, by rw [hl]; exact hwr i⟩
  exact ⟨fz, h1, fun i => by rw [h2, coeff_polyOfList, hl]⟩

/-- **The reduction of a valid pair with `ℤ_p`-models is valid** (L-2). -/
lemma red_valid {K : Type} [Field K] [DecidableEq K] (τ : K →+* ℚ_[p]) {P : Poly K} {D : MP K}
    (hD : D.Valid P) {f Du Dv : ℤ_[p][X]} (hf : f.map ιz = (tp P).map τ)
    (hDu : Du.map ιz = (tp D.u).map τ) (hDv : Dv.map ιz = (tp D.v).map τ)
    {Pb : Poly (ZMod p)} {Db : MP (ZMod p)} (hPb : tp Pb = f.map red)
    (hDbu : tp Db.u = Du.map red) (hDbv : tp Db.v = Dv.map red) : Db.Valid Pb ∧ Du.Monic := by
  have hinj : Function.Injective ιz := fun a b h => PadicInt.coe_inj.1 h
  have hDvalid := (valid_iff P D).1 hD
  have hDuM : Du.Monic := monic_of_map_monic (by rw [hDu]; exact hDvalid.1.map τ)
  refine ⟨?_, hDuM⟩
  rw [valid_iff, hDbu, hDbv, hPb]
  obtain ⟨-, hm2, hm3⟩ := hDvalid
  refine ⟨hDuM.map red, ?_, ?_⟩
  · rcases hm2 with h0 | hlt
    · left
      have : Dv = 0 := by
        apply Polynomial.map_injective ιz hinj
        rw [hDv, h0, Polynomial.map_zero, Polynomial.map_zero]
      rw [this, Polynomial.map_zero]
    · right
      calc (Dv.map red).natDegree ≤ Dv.natDegree := natDegree_map_le
        _ = (tp D.v).natDegree := by
            rw [← natDegree_map_eq_of_injective hinj, hDv, natDegree_map_eq_of_injective τ.injective]
        _ < (tp D.u).natDegree := hlt
        _ = (Du.map red).natDegree := by
            rw [hDuM.natDegree_map, ← natDegree_map_eq_of_injective hinj Du, hDu,
              natDegree_map_eq_of_injective τ.injective]
  · have hdz : Du ∣ f - Dv ^ 2 := dvd_of_map_dvd hDuM (by
      rw [Polynomial.map_sub, Polynomial.map_pow, hDu, hf, hDv, ← Polynomial.map_pow,
        ← Polynomial.map_sub]
      exact Polynomial.map_dvd τ hm3)
    have := Polynomial.map_dvd red hdz
    rwa [Polynomial.map_sub, Polynomial.map_pow] at this

/-- `P̄` has degree `deg P` when `lc(P)` is a unit. -/
lemma natDegree_pbar {P : Lvl 0} (hlc : modP p (pcoeff P (pdeg P)) ≠ 0) :
    (tp (pbarPoly p P)).natDegree = pdeg P := by
  have hc := fun k => tp_pbarPoly (e := (⟨p, 0, 0, 0⟩ : PEmb)) P k
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
    rw [hc, pcoeff_eq_zero P (by exact_mod_cast hk), modP_zero]
  · exact le_natDegree_of_ne_zero (by rw [hc]; exact hlc)

end Hensel

section Patterns

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ιz" => (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])
local notation "𝕂" => PadicAlgCl p

/-- **The model of `P`.** -/
lemma model_P {K : Type} [Field K] [DecidableEq K] (τ : K →+* ℚ_[p]) {P : Lvl 0} {PK : Poly K}
    (hPK : ∀ i, (tp PK).coeff i = ((pcoeff P i : ℚ) : K))
    (hpint : ∀ i, pInt p (pcoeff P i) = true) :
    ∃ f : ℤ_[p][X], f.map ιz = (tp PK).map τ ∧ f.map red = tp (pbarPoly p P) := by
  obtain ⟨f, h1, h2⟩ := exists_model τ PK (fun i => modP p (pcoeff P i)) fun i => by
    obtain ⟨w, hw, hwr⟩ := exists_ratInt' (p := p) (hpint i)
    exact ⟨w, by rw [hPK, map_ratCast, hw], hwr⟩
  refine ⟨f, h1, Polynomial.ext fun i => ?_⟩
  rw [h2, tp_pbarPoly (e := (⟨p, 0, 0, 0⟩ : PEmb))]

/-- **The models of a reduced pair** (`redCoeffs` through any `τ` that `redQF` reads). -/
lemma model_redCoeffs {K : Type} [Field K] [DecidableEq K] {d : ℚ} (τ : K →+* ℚ_[p]) {s : ℕ}
    {f : Poly K} {g : Poly (QF d)} (hfg : ∀ i, ∀ r, redQF p s (g.coeff i) = some r →
      ∃ w : ℤ_[p], (w : ℚ_[p]) = τ ((tp f).coeff i) ∧ red w = r)
    (hdeg : ∀ i, g.natDegree < i → (tp f).coeff i = 0)
    {l : List (ZMod p)} (h : redCoeffs p s g = some l) :
    ∃ fz : ℤ_[p][X], fz.map ιz = (tp f).map τ ∧ fz.map red = tp (ofList l) := by
  obtain ⟨hlen, hcoef⟩ := redCoeffs_spec h
  obtain ⟨fz, h1, h2⟩ := exists_model τ f (fun i => l.getD i 0) fun i => by
    by_cases hi : i ≤ g.natDegree
    · exact hfg i _ (hcoef i hi)
    · refine ⟨0, by rw [hdeg i (by omega), map_zero]; rfl, ?_⟩
      rw [map_zero, List.getD_eq_default _ _ (by omega)]
  exact ⟨fz, h1, Polynomial.ext fun i => by rw [h2, tp_ofList]⟩

/-- `redMP`'s output, unpacked. -/
lemma redMP_spec {d : ℚ} [Fact (¬ IsSquare d)] {s : ℕ} {D : MP (QF d)} {Dbar : MP (ZMod p)}
    (h : redMP p s D = some Dbar) : ∃ cu cv, redCoeffs p s D.u = some cu ∧
      redCoeffs p s D.v = some cv ∧ Dbar = ⟨ofList cu, ofList cv⟩ := by
  unfold redMP at h
  split at h
  · next cu cv hcu hcv =>
    simp only [Option.some.injEq] at h
    exact ⟨cu, cv, hcu, hcv, h.symm⟩
  · simp at h

/-- **T19's pattern at a split prime.** -/
lemma pattern_split {d : ℚ} [Fact (¬ IsSquare d)] (hp2 : p ≠ 2) {P : Lvl 0}
    (hpint : ∀ i, pInt p (pcoeff P i) = true) (hlc : modP p (pcoeff P (pdeg P)) ≠ 0)
    (hodd : Odd (pdeg P)) (hsq : Squarefree (tp (pbarPoly p P))) {D : MP (QF d)}
    (hD : D.Valid (polyQF d P)) {s : ℕ} (hs : s ∈ sqrtsMod p d) {Dbar : MP (ZMod p)}
    (hDbar : redMP p s D = some Dbar) :
    Dbar.Valid (pbarPoly p P) ∧ ∃ σ : QF d →+* 𝕂,
      (∀ k, 1 ≤ k → pembOK d false ⟨p, s, k, henselSqrt p d s k⟩ = true ∧
        ‖σ (QF.ω d) - (((henselSqrt p d s k : ℤ) : ℚ) : 𝕂)‖ ≤ (p : ℝ) ^ (-(k : ℤ))) ∧
      ∀ m, (citer (genus P) (pbarPoly p P) Dbar m).u = 1 →
        K1Pattern (polyCl σ (polyQF d P)) (polyCl σ (cnsmul (genus P) (polyQF d P) D m).u)
          (polyCl σ (cnsmul (genus P) (polyQF d P) D m).v) := by
  -- the square root
  unfold sqrtsMod at hs
  split_ifs at hs with hc
  swap; · simp at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨-, hdi⟩, hd0⟩ := hc
  obtain ⟨-, hs2⟩ := List.mem_filter.1 hs
  simp only [decide_eq_true_eq] at hs2
  obtain ⟨ρ, hρ, hρs⟩ := exists_sqrt_d hp2 hdi hd0 hs2
  set τ := embQF ρ hρ
  have hτ : ∀ (z : QF d) r, redQF p s z = some r → ∃ w : ℤ_[p], (w : ℚ_[p]) = τ z ∧ red w = r :=
    fun z r h => redQF_embQF hρ hρs h
  -- the models
  obtain ⟨cu, cv, hcu, hcv, rfl⟩ := redMP_spec hDbar
  have hdeg0 : ∀ (g : Poly (QF d)) i, g.natDegree < i → (tp g).coeff i = 0 := fun g i hi =>
    coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; exact hi)
  obtain ⟨Du, hDu, hDur⟩ := model_redCoeffs τ (f := D.u)
    (fun i r h => by rw [← CPolynomial.coeff_toPoly]; exact hτ _ r h) (hdeg0 D.u) hcu
  obtain ⟨Dv, hDv, hDvr⟩ := model_redCoeffs τ (f := D.v)
    (fun i r h => by rw [← CPolynomial.coeff_toPoly]; exact hτ _ r h) (hdeg0 D.v) hcv
  obtain ⟨f, hf, hfr⟩ := model_P τ (PK := polyQF d P) (fun i => by
    rw [tp_polyQF, coeff_map, pcoeff_eq, eq_ratCast]) hpint
  have hPdeg : (tp (polyQF d P)).natDegree = 2 * genus P + 1 := by
    rw [natDegree_tp_polyQF]; obtain ⟨j, hj⟩ := hodd; rw [genus, hj]; omega
  have hfdeg : (f.map red).natDegree = 2 * genus P + 1 := by
    rw [hfr, natDegree_pbar hlc]; obtain ⟨j, hj⟩ := hodd; rw [genus, hj]; omega
  have hfsep : (f.map red).Separable := by
    rw [hfr]; exact PerfectField.separable_iff_squarefree.2 hsq
  obtain ⟨hDbV, -⟩ := red_valid τ hD hf hDu hDv (Db := ⟨ofList cu, ofList cv⟩) hfr.symm hDur.symm hDvr.symm
  refine ⟨hDbV, (algebraMap ℚ_[p] 𝕂).comp τ, fun k hk => ⟨pembOK_hensel hp2 hdi hd0 hρ hρs hk, ?_⟩,
    fun m hm => f8_core τ hp2 hPdeg hD hf hDu hDv hfsep hfdeg (Db := ⟨ofList cu, ofList cv⟩) hfr.symm hDur.symm hDvr.symm hm⟩
  -- the embedding's precision
  have hdv := henselSqrt_spec hp2 hdi hd0 hρ hρs hk
  have hω : ((algebraMap ℚ_[p] 𝕂).comp τ) (QF.ω d) = algebraMap ℤ_[p] 𝕂 ρ := by
    rw [RingHom.comp_apply, embQF_apply, psi_eq_comp, RingHom.comp_apply]
    simp [QF.ω]
  have hsk : ((((henselSqrt p d s k : ℤ) : ℚ)) : 𝕂) = algebraMap ℤ_[p] 𝕂 (henselSqrt p d s k : ℤ) := by
    rw [map_intCast, Rat.cast_intCast]
  rw [hω, hsk, ← map_sub, norm_algebraMap_zp, norm_sub_rev]
  exact norm_le_of_pow_dvd hdv

lemma tp_symm {K : Type} [Field K] [DecidableEq K] (q : K[X]) :
    tp (CPolynomial.ringEquiv.symm q) = q := by
  rw [← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]

/-- **T19's pattern for rational residue data** (any odd `p`; the char-0 function over `ℚ`). -/
lemma pattern_rat {d : ℚ} [Fact (¬ IsSquare d)] (hp2 : p ≠ 2) {P : Lvl 0}
    (hpint : ∀ i, pInt p (pcoeff P i) = true) (hlc : modP p (pcoeff P (pdeg P)) ≠ 0)
    (hodd : Odd (pdeg P)) (hsq : Squarefree (tp (pbarPoly p P))) {D : MP (QF d)}
    (hD : D.Valid (polyQF d P)) (hrat : IsRatMP D) {Dbar : MP (ZMod p)}
    (hDbar : redMP p 0 D = some Dbar) :
    Dbar.Valid (pbarPoly p P) ∧ ∃ σ : QF d →+* 𝕂, ∀ m,
      ratMP (cnsmul (genus P) (polyQF d P) D m) = true ∧
      ((citer (genus P) (pbarPoly p P) Dbar m).u = 1 →
        K1Pattern (polyCl σ (polyQF d P)) (polyCl σ (cnsmul (genus P) (polyQF d P) D m).u)
          (polyCl σ (cnsmul (genus P) (polyQF d P) D m).v)) := by
  set α := algebraMap ℚ (QF d)
  obtain ⟨pu, hpu⟩ := hrat.1
  obtain ⟨pv, hpv⟩ := hrat.2
  set Pq : Poly ℚ := CPolynomial.ringEquiv.symm (numQ P)
  set Dq : MP ℚ := ⟨CPolynomial.ringEquiv.symm pu, CPolynomial.ringEquiv.symm pv⟩
  have hPmap : PMap α Pq (polyQF d P) := by
    rw [PMap, tp_polyQF, tp_symm]
  have hDmap : MMap α Dq D := ⟨by rw [PMap, hpu, tp_symm], by rw [PMap, hpv, tp_symm]⟩
  -- `Dq` is valid
  have hDq : Dq.Valid Pq := by
    have hv := (valid_iff _ _).1 hD
    rw [valid_iff]
    simp only [Dq, Pq, tp_symm]
    rw [hpu, hpv, tp_polyQF] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    refine ⟨?_, ?_, ?_⟩
    · rw [Monic, ← (map_eq_one_iff α α.injective), ← leadingCoeff_map_of_injective α.injective]
      exact h1
    · rcases h2 with h | h
      · left; exact (Polynomial.map_eq_zero_iff α.injective).1 h
      · right; rwa [natDegree_map_eq_of_injective α.injective,
          natDegree_map_eq_of_injective α.injective] at h
    · rw [← Polynomial.map_pow, ← Polynomial.map_sub] at h3
      exact (Polynomial.map_dvd_map' α).1 h3
  have hPq : (tp Pq).natDegree = 2 * genus P + 1 := by
    rw [tp_symm, ← pdeg_eq]; obtain ⟨j, hj⟩ := hodd; rw [genus, hj]; omega
  -- the models over `ℚ`
  set τ := Rat.castHom ℚ_[p]
  obtain ⟨cu, cv, hcu, hcv, rfl⟩ := redMP_spec hDbar
  have hcoef : ∀ (q : ℚ[X]) (g : Poly (QF d)), tp g = q.map α → ∀ i r,
      redQF p 0 (g.coeff i) = some r →
        ∃ w : ℤ_[p], (w : ℚ_[p]) = τ ((tp (CPolynomial.ringEquiv.symm q)).coeff i) ∧ red w = r := by
    intro q g hg i r h
    have hgi : g.coeff i = α (q.coeff i) := by rw [CPolynomial.coeff_toPoly, hg, coeff_map]
    obtain ⟨w, hw, hwr⟩ := redQF_rat (by rw [hgi]; rfl) h
    refine ⟨w, ?_, hwr⟩
    rw [hw, tp_symm, hgi]; rfl
  have hdeg : ∀ (q : ℚ[X]) (g : Poly (QF d)), tp g = q.map α → ∀ i, g.natDegree < i →
      (tp (CPolynomial.ringEquiv.symm q)).coeff i = 0 := by
    intro q g hg i hi
    rw [tp_symm]
    refine coeff_eq_zero_of_natDegree_lt ?_
    rw [← natDegree_map_eq_of_injective α.injective, ← hg, ← CPolynomial.natDegree_toPoly]; exact hi
  obtain ⟨Du, hDu, hDur⟩ := model_redCoeffs τ (f := Dq.u) (hcoef pu D.u hpu) (hdeg pu D.u hpu) hcu
  obtain ⟨Dv, hDv, hDvr⟩ := model_redCoeffs τ (f := Dq.v) (hcoef pv D.v hpv) (hdeg pv D.v hpv) hcv
  obtain ⟨f, hf, hfr⟩ := model_P τ (PK := Pq) (fun i => by rw [tp_symm, ← pcoeff_eq]; rfl) hpint
  have hfdeg : (f.map red).natDegree = 2 * genus P + 1 := by
    rw [hfr, natDegree_pbar hlc]; obtain ⟨j, hj⟩ := hodd; rw [genus, hj]; omega
  have hfsep : (f.map red).Separable := by
    rw [hfr]; exact PerfectField.separable_iff_squarefree.2 hsq
  obtain ⟨hDbV, -⟩ := red_valid τ hDq hf hDu hDv (Db := ⟨ofList cu, ofList cv⟩) hfr.symm
    hDur.symm hDvr.symm
  -- an embedding
  obtain ⟨r, hr2⟩ := IsAlgClosed.exists_pow_nat_eq ((d : ℚ) : 𝕂) two_pos
  let σ : QF d →+* 𝕂 := (QuadraticAlgebra.lift ⟨r, by rw [← sq, hr2, zero_smul, add_zero,
    Algebra.smul_def, mul_one, eq_ratCast]⟩).toRingHom
  have hσα : σ.comp α = (algebraMap ℚ_[p] 𝕂).comp τ := Subsingleton.elim _ _
  refine ⟨hDbV, σ, fun m => ⟨?_, fun hm => ?_⟩⟩
  · have hX := mmap_cnsmul (genus P) hPmap hDmap m
    have hu : ∀ i, ((cnsmul (genus P) (polyQF d P) D m).u.coeff i).im = 0 := fun i => by
      rw [CPolynomial.coeff_toPoly, hX.1, coeff_map]; rfl
    have hv : ∀ i, ((cnsmul (genus P) (polyQF d P) D m).v.coeff i).im = 0 := fun i => by
      rw [CPolynomial.coeff_toPoly, hX.2, coeff_map]; rfl
    simp only [ratMP, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    exact ⟨fun i _ => hu i, fun i _ => hv i⟩
  · have hpat := f8_core τ hp2 hPq hDq hf hDu hDv hfsep hfdeg (Db := ⟨ofList cu, ofList cv⟩)
      hfr.symm hDur.symm hDvr.symm hm
    have hX := mmap_cnsmul (genus P) hPmap hDmap m
    have e : ∀ (a : Poly ℚ) (b : Poly (QF d)), PMap α a b →
        polyCl σ b = (tp a).map ((algebraMap ℚ_[p] 𝕂).comp τ) := by
      intro a b h
      rw [polyCl, h, Polynomial.map_map, hσα]
    rw [e _ _ hPmap, e _ _ hX.1, e _ _ hX.2]
    exact hpat

end Patterns

section Step

/-- **What makes the step succeed**: for some `s` the reduction and `ordMod` succeed, and either the
multiple is `0` or some precision `k < maxK` gives a passing certificate. -/
lemma stepK_isSome_of {bK : KBounds} {inp : HypInput} {res : TorCert} [Fact (¬ IsSquare res.d)]
    {p : ℕ} [hp : Fact (Nat.Prime p)] {s : ℕ} (hs : s ∈ sqrtsFor p inp res) {Dbar : MP (ZMod p)}
    (hD : redMP p s (resDiv inp.P res) = some Dbar) {m : ℕ}
    (hm : ordMod p (genus inp.P) (pbarPoly p inp.P) Dbar (ordFuelK p (genus inp.P)) = some m)
    (hk : (cnsmul (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) m).u.natDegree = 0 ∨
      ∃ k < bK.maxK, checkK inp ⟨res, ⟨p, s, k + 1, henselSqrt p res.d s (k + 1)⟩, m,
        @kprod inp.P res.d _ ⟨p, s, k + 1, henselSqrt p res.d s (k + 1)⟩ hp
          (cnsmul (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) m)⟩ = true) :
    (stepK bK inp res p).isSome := by
  unfold stepK
  rw [List.findSome?_isSome_iff]
  refine ⟨s, hs, ?_⟩
  simp only [hD, hm]
  split_ifs with h0
  · rfl
  · obtain ⟨k, hk, hc⟩ := hk.resolve_left h0
    rw [List.findSome?_isSome_iff]
    refine ⟨k, List.mem_range.2 hk, ?_⟩
    rw [if_pos hc]; rfl

/-- **What makes `checkK` pass.** -/
lemma checkK_of {inp : HypInput} {res : TorCert} [Fact (¬ IsSquare res.d)]
    (hres : checkRes inp res = true) {e : PEmb} (hpe : Nat.Prime e.p) {m : ℕ} {w : KWit}
    (hpemb : pembOK res.d (ratRes inp res) e = true) (hm : 1 ≤ m)
    (hk : @kcheck inp.P res.d _ e ⟨hpe⟩
      (cnsmul (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) m) w = true) :
    checkK inp ⟨res, e, m, w⟩ = true := by
  have hd := not_sq_num_den (Fact.out : ¬ IsSquare res.d)
  simp only [checkK, hres, Bool.true_and, hd, not_false_eq_true, ↓reduceDIte, checkKPrime, hpe,
    hpemb, Bool.and_eq_true, decide_eq_true_eq, hm, true_and]
  exact hk

end Step

section Statements

open Classical

/-- **T19 (completeness at an eligible prime; review L-5).** In genus 2–3, with checked residue
witnesses, the step at an eligible prime finds a certificate once the precision bound is large
enough (the reduction homomorphism; all centres are `F_p`-rational in genus `≤ 3`). -/
theorem stepK_complete {inp : HypInput} {res : TorCert} (hres : checkRes inp res = true)
    (hscope : inScopeK inp = true) [Fact (¬ IsSquare res.d)] {p : ℕ} (hel : Eligible inp res p) :
    ∃ k0, ∀ bK : KBounds, k0 ≤ bK.maxK →
      haveI : Fact (Nat.Prime p) := ⟨hel.1⟩
      (stepK bK inp res p).isSome := by
  obtain ⟨hpr, hp2, hgp, hgood, s, hs, hred⟩ := hel
  haveI hp : Fact (Nat.Prime p) := ⟨hpr⟩
  have hr := hres
  simp only [checkRes, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hodd : Odd (pdeg inp.P) := hr.1.1.1.1.1.2
  have hD := resDiv_valid (inp := inp) (res := res) hodd hr.1.1.2
  have hg3 : genus inp.P ≤ 3 := by
    simp only [inScopeK, decide_eq_true_eq] at hscope
    rcases hscope with h | h <;> simp [genus, h]
  obtain ⟨hpint, hlc, -, hsq⟩ := hgood
  have hpint' : ∀ i, pInt p (pcoeff inp.P i) = true := hpint
  obtain ⟨Dbar, hDbar⟩ := Option.isSome_iff_exists.1 hred
  set g := genus inp.P
  set PQ := polyQF res.d inp.P
  set D := resDiv inp.P res
  -- the pattern and the embeddings, by case
  obtain ⟨hDbV, σ, hprec, hpat⟩ : Dbar.Valid (pbarPoly p inp.P) ∧ ∃ σ : QF res.d →+* PadicAlgCl p,
      (∀ m k, 1 ≤ k → pembOK res.d (ratRes inp res) ⟨p, s, k, henselSqrt p res.d s k⟩ = true ∧
        EmbAgrees σ ⟨p, s, k, henselSqrt p res.d s k⟩ (ratMP (cnsmul g PQ D m))) ∧
      ∀ m, (citer g (pbarPoly p inp.P) Dbar m).u = 1 →
        K1Pattern (polyCl σ PQ) (polyCl σ (cnsmul g PQ D m).u) (polyCl σ (cnsmul g PQ D m).v) := by
    by_cases hrat : ratRes inp res = true
    · have hs0 : s = 0 := by
        simp only [sqrtsFor, hrat, if_true, hp2, ne_eq, not_false_eq_true, if_true,
          List.mem_singleton] at hs
        exact hs
      subst hs0
      obtain ⟨hDbV, σ, h⟩ := pattern_rat hp2 hpint' hlc hodd hsq hD (isRatMP_of_ratRes hD hrat) hDbar
      refine ⟨hDbV, σ, fun m k hk => ⟨?_, Or.inl (h m).1⟩, fun m hm => (h m).2 hm⟩
      simp only [pembOK, hrat, Bool.true_or, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hpr, hp2⟩, hk⟩
    · have hs' : s ∈ sqrtsMod p res.d := by
        simpa only [sqrtsFor, hrat, Bool.false_eq_true, if_false] using hs
      obtain ⟨hDbV, σ, h1, h2⟩ := pattern_split hp2 hpint' hlc hodd hsq hD hs' hDbar
      refine ⟨hDbV, σ, fun m k hk => ?_, h2⟩
      rw [Bool.not_eq_true] at hrat
      rw [hrat]
      exact ⟨(h1 k hk).1, Or.inr (h1 k hk).2⟩
  -- `ordMod` succeeds
  have hPb : (tp (pbarPoly p inp.P)).natDegree = 2 * g + 1 := by
    rw [natDegree_pbar hlc]; obtain ⟨j, hj⟩ := hodd; simp only [g, genus, hj]; omega
  have h2k : (2 : 𝓀[PadicAlgCl p]) ≠ 0 := Unram.two_ne_zero_res hp2
  have hmapPb : Mum.mapP zmodK (pbarPoly p inp.P) = (tp (pbarPoly p inp.P)).map zmodK := rfl
  have hsepk : (Mum.mapP (zmodK (p := p)) (pbarPoly p inp.P)).Separable := by
    rw [hmapPb]; exact (PerfectField.separable_iff_squarefree.2 hsq).map
  have hoddk : Odd (Mum.mapP (zmodK (p := p)) (pbarPoly p inp.P)).natDegree := by
    rw [hmapPb, natDegree_map_eq_of_injective (zmodK (p := p)).injective, hPb]
    exact odd_two_mul_add_one g
  have hsome := Mum.firstZero_isSome (ι := zmodK (p := p)) h2k hPb hsepk hoddk hDbV
  rw [ZMod.card] at hsome
  obtain ⟨m, hmo⟩ := Option.isSome_iff_exists.1 hsome
  have hmo' : ordMod p g (pbarPoly p inp.P) Dbar (ordFuelK p g) = some m := hmo
  have hm1 : (citer g (pbarPoly p inp.P) Dbar m).u = 1 :=
    ((firstZero_spec g _ Dbar _ 0 m).1 hmo).2.2.1
  -- the multiple
  have hPQ : (tp PQ).natDegree = 2 * g + 1 := deg_PQ (d := res.d) hodd
  obtain ⟨hXv, hXg⟩ := cnsmul_valid hPQ hD m
  by_cases hX0 : (cnsmul g PQ D m).u.natDegree = 0
  · exact ⟨0, fun bK _ => stepK_isSome_of hs hDbar hmo' (Or.inl hX0)⟩
  obtain ⟨k1, hk1⟩ := kcheck_kprod hp2 σ hXv hXg (by omega) hodd hg3 hgp ⟨hpint, hlc, hodd, hsq⟩
    (hpat m hm1)
  refine ⟨k1 + 1, fun bK hb => stepK_isSome_of hs hDbar hmo' (Or.inr ⟨k1, by omega, ?_⟩)⟩
  have hpe := hprec m (k1 + 1) (by omega)
  exact checkK_of hres hpr hpe.1 (ordMod_pos hmo') (hk1 s (k1 + 1) _ (by omega) hpe.2)

end Statements

end Risch.JacK
