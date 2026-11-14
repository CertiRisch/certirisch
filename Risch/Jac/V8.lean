import Risch.Jac.V8Model

/-!
# V8, `divisor_facts` (ADR 0023 J5b–J5h)

For a checked certificate, `N·(E − B)` principal (`N ≥ 1`) is impossible: V6 gives `A`, `B₁` over
`ℚ(√d)` (or `ℚ`) working in every realization; read in a realization over `𝕂 = ℚ̄_p` through the
embedding data, scaled to a primitive pair over `ℤ_p`, the run's data satisfy `divisor_core`'s
hypotheses (Hensel, the discs, the degree bound), which ends in V7.

This file: the checker's conditions read as facts (`admissible_spec`, `congNe_spec`), and V8.
-/

open Polynomial

namespace Risch.Jac

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor CompPoly Risch.Jac.Padic

local notation "tp" => CompPoly.CPolynomial.toPoly

section Checks

variable {d : ℚ} [Fact (¬ IsSquare d)]

lemma admissible_spec {p s g : ℕ} {Pbar : List (ZMod p)} {B : MP (QF d)}
    (h : admissible p s g Pbar B = true) :
    ∃ ub bv : List (ZMod p), redCoeffs p s B.u = some ub ∧ redCoeffs p s B.v = some bv ∧
      1 ≤ B.u.natDegree ∧ B.u.natDegree ≤ g ∧
      ∃ xb : Fin B.u.natDegree → ZMod p, Function.Injective xb ∧
        (∀ i, evalList ub (xb i) = 0) ∧ (∀ i, evalList Pbar (xb i) ≠ 0) := by
  unfold admissible at h
  split at h
  · rename_i ub bv hub hbv
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, hlen⟩, hP⟩ := h
    have hL : (do let a ← List.range p; pure (a : ZMod p) : List (ZMod p)) =
        (List.range p).map (fun a : ℕ => (a : ZMod p)) := by simp [List.map_eq_flatMap]
    rw [hL] at hlen hP
    set rts := ((List.range p).map (fun a : ℕ => (a : ZMod p))).filter
      (fun a => evalList ub a == 0) with hrts
    have hinj : ∀ a ∈ List.range p, ∀ b ∈ List.range p, (a : ZMod p) = b → a = b := by
      intro a ha b hb h
      have := (ZMod.natCast_eq_natCast_iff' a b p).1 h
      rwa [Nat.mod_eq_of_lt (List.mem_range.1 ha), Nat.mod_eq_of_lt (List.mem_range.1 hb)] at this
    have hnd : rts.Nodup := (List.Nodup.map_on hinj List.nodup_range).filter _
    refine ⟨ub, bv, hub, hbv, h1, h2, fun i => rts.get (i.cast hlen.symm), ?_, ?_, ?_⟩
    · intro i j hij
      have := (List.Nodup.get_inj_iff hnd).1 hij
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · intro i
      have := List.get_mem rts (i.cast hlen.symm)
      simp only [rts, List.mem_filter, beq_iff_eq] at this
      exact this.2
    · intro i
      exact hP _ (List.get_mem _ _)
  · simp at h

lemma congNe_spec {p s : ℕ} {E B : MP (QF d)} (h : congNe p s E B = true) :
    E.u.natDegree = B.u.natDegree ∧
      ∃ eu bu ev bv : List (ZMod p), redCoeffs p s E.u = some eu ∧ redCoeffs p s B.u = some bu ∧
        redCoeffs p s E.v = some ev ∧ redCoeffs p s B.v = some bv ∧ eu = bu ∧
        (∀ i, ev.getD i 0 = bv.getD i 0) ∧ ¬(E.u = B.u ∧ E.v = B.v) := by
  unfold congNe at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hdeg, hm⟩, hne'⟩ := h
  have hne : ¬(E.u = B.u ∧ E.v = B.v) := by
    rintro ⟨h1, h2⟩; simp [h1, h2] at hne'
  refine ⟨hdeg, ?_⟩
  split at hm
  · rename_i eu bu ev bv heu hbu hev hbv
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      beq_iff_eq] at hm
    refine ⟨eu, bu, ev, bv, heu, hbu, hev, hbv, hm.1, fun i => ?_, hne⟩
    by_cases hi : i < max ev.length bv.length
    · exact hm.2 i hi
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  · simp at hm

end Checks


section V8

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **V8 (the divisor facts; J5b–J5h).** For a checked certificate: if `N·(E − B)` is principal over
`C`, the p-adic data of `V7` exist (`A`, `B` primitive integral from the descended function, the
centres from `ū_B`'s roots lifted by Hensel, the `τᵢ` from `E`'s points, the branches, `M = N`).
Stated as: principal ⇒ `False` via `V7`, i.e. the conclusion of the composition. -/
theorem divisor_facts {inp : HypInput} {c : JacCert} (h : checkJac inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) (N : ℕ)
    (hN : 1 ≤ N)
    (hprin : ∃ w : L, HasDivG (checkCurve_of_checkJac h) R w
      ((N : ℤ) • (mpDiv σ (baseE inp c) - mpDiv σ (baseB inp c)))) : False := by
  set hcc := checkCurve_of_checkJac h
  have hres : checkRes inp c.res = true := by
    simp only [checkJac, Bool.and_eq_true] at h; exact h.1
  have hpr : checkJacPrime inp c = true := by
    simp only [checkJac, Bool.and_eq_true] at h
    obtain ⟨-, h2⟩ := h
    split at h2
    · exact h2
    · simp at h2
  simp only [checkRes, Bool.and_eq_true, decide_eq_true_eq] at hres
  simp only [checkJacPrime, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.all_eq_true, List.mem_range] at hpr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hprime, hp2⟩, hcase⟩, hint⟩, hlc⟩, -⟩, -⟩, hadm⟩, hcong⟩ := hpr
  have hodd : Odd (pdeg inp.P) := hres.1.1.1.1.1.2
  have hdv : checkDivisor inp c.res = true := hres.1.1.2
  set p := c.jp.p with hpdef
  set s := c.jp.s
  have : Fact p.Prime := ⟨hprime⟩
  set E := baseE inp c with hEdef
  set B := baseB inp c with hBdef
  set g := genus inp.P with hg
  -- validity of `E`, `B`
  have hP := deg_PQ (d := c.res.d) hodd
  have hD := resDiv_valid (inp := inp) (res := c.res) hodd hdv
  have hT := shift_valid (d := c.res.d) (inp := inp) c.jp.shift
  have hBv : B.Valid (polyQF c.res.d inp.P) := (cadd_valid hP (cnsmul_valid hP hD c.jp.k) hT).1
  have hEv : E.Valid (polyQF c.res.d inp.P) :=
    (cadd_valid hP (cnsmul_valid hP hD (c.jp.k + c.jp.m)) hT).1
  -- V6
  obtain ⟨A, B₁, hAB, hrat, hall⟩ := principal_descent hcc hodd E B hEv hBv N R σ hprin
  -- rationality, when `ratRes`
  have hratEB : ratRes inp c.res = true → IsRatMP E ∧ IsRatMP B := fun hr => isRatMP_base hD hr
  have hratAB : ratRes inp c.res = true → IsRatP A ∧ IsRatP B₁ := fun hr => by
    obtain ⟨hE', hB'⟩ := hratEB hr
    have h' := hrat fun i => ⟨(isRatP_iff _).1 hE'.1 i, (isRatP_iff _).1 hE'.2 i,
      (isRatP_iff _).1 hB'.1 i, (isRatP_iff _).1 hB'.2 i⟩
    exact ⟨(isRatP_iff _).2 fun i => (h' i).1, (isRatP_iff _).2 fun i => (h' i).2⟩
  -- the field `𝕂 = ℚ̄_p`, the realization, `ψ : ℤ_p → 𝕂`
  let 𝕂 := AlgebraicClosure ℚ_[p]
  have : CharZero 𝕂 := charZero_of_injective_algebraMap (algebraMap ℚ_[p] 𝕂).injective
  obtain ⟨L', _, _, _, ⟨R'⟩⟩ := exists_hypRealization hcc 𝕂
  set ψ : ℤ_[p] →+* 𝕂 := (algebraMap ℚ_[p] 𝕂).comp PadicInt.Coe.ringHom with hψdef
  have hψ : Function.Injective ψ := (algebraMap ℚ_[p] 𝕂).injective.comp coe_injective
  have hψι : ∀ Q : ℤ_[p][X], Q.map ψ = (Q.map PadicInt.Coe.ringHom).map (algebraMap ℚ_[p] 𝕂) :=
    fun Q => by rw [Polynomial.map_map]
  -- the embedding data
  obtain ⟨σ', emb, hgood⟩ := embedding_data (𝕂 := 𝕂) hp2 (ratRes inp c.res) (s := s)
    (by rcases hcase with h | ⟨⟨h1, h2⟩, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, h3⟩)
  have gEu := hgood E.u fun hr => (hratEB hr).1.1
  have gEv := hgood E.v fun hr => (hratEB hr).1.2
  have gBu := hgood B.u fun hr => (hratEB hr).2.1
  have gBv := hgood B.v fun hr => (hratEB hr).2.2
  have gA := hgood A fun hr => (hratAB hr).1
  have gB₁ := hgood B₁ fun hr => (hratAB hr).2
  -- the checks, read
  obtain ⟨ub, bvl, hub, hbvl, hd1, hdg, xb, hxb, hxbr, hxbP⟩ := admissible_spec hadm
  obtain ⟨hdeg, eu, bu, ev, bv, heu, hbu, hev, hbv, hebu, hevbv, hne⟩ := congNe_spec hcong
  have hubu : ub = bu := Option.some_injective _ (hub.symm.trans hbu)
  -- the models over `ℤ_p`
  obtain ⟨uEz, huEz, huEr⟩ := model_poly _ eu (gEu.2 eu heu)
  obtain ⟨vEz, hvEz, hvEr⟩ := model_poly _ ev (gEv.2 ev hev)
  obtain ⟨uBz, huBz, huBr⟩ := model_poly _ bu (gBu.2 bu hbu)
  obtain ⟨vBz, hvBz, hvBr⟩ := model_poly _ bv (gBv.2 bv hbv)
  set Pbar := (List.range (pdeg inp.P + 1)).map fun i => modP p (pcoeff inp.P i)
  obtain ⟨fz, hfz, hfr⟩ := model_poly ((numQ inp.P).map (Rat.castHom ℚ_[p])) Pbar fun i => by
    by_cases hi : i < pdeg inp.P + 1
    · obtain ⟨w, hw, hwr⟩ := exists_ratInt' (hint i hi)
      refine ⟨w, by rw [hw, Polynomial.coeff_map, ← pcoeff_eq]; rfl, ?_⟩
      rw [hwr, List.getD_eq_getElem _ _ (by simpa [Pbar] using hi)]
      simp [Pbar]
    · refine ⟨0, ?_, ?_⟩
      · have hc : (numQ inp.P).coeff i = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← pdeg_eq]; omega)
        rw [Polynomial.coeff_map, hc, map_zero]; rfl
      · rw [map_zero, getD_eq_zero_of_len (by simp [Pbar]; omega)]
  -- `A`, `B₁` in `ℚ_p`, scaled to a primitive pair over `ℤ_p`
  have hAp : emb A ≠ 0 ∨ emb B₁ ≠ 0 := by
    have key : ∀ (X : Poly (QF c.res.d)), (tp X).map σ' = (emb X).map (algebraMap ℚ_[p] 𝕂) →
        X ≠ 0 → emb X ≠ 0 := by
      intro X hX hX0 h0
      rw [h0, Polynomial.map_zero] at hX
      apply hX0
      apply CPolynomial.toPoly_injective
      rw [(Polynomial.map_eq_zero_iff σ'.injective).1 hX, CPolynomial.toPoly_zero]
    rcases hAB with h | h
    · exact Or.inl (key A gA.1 h)
    · exact Or.inr (key B₁ gB₁.1 h)
  obtain ⟨cc, Az, Bz, hcc0, hAz, hBz, hprim⟩ := exists_primitive (emb A) (emb B₁) hAp
  -- the images in `𝕂`
  have euψ : (tp E.u).map σ' = uEz.map ψ := by rw [hψι, huEz]; exact gEu.1
  have evψ : (tp E.v).map σ' = vEz.map ψ := by rw [hψι, hvEz]; exact gEv.1
  have buψ : (tp B.u).map σ' = uBz.map ψ := by rw [hψι, huBz]; exact gBu.1
  have bvψ : (tp B.v).map σ' = vBz.map ψ := by rw [hψι, hvBz]; exact gBv.1
  have fψ : fz.map ψ = Pk (C := 𝕂) inp := by
    rw [hψι, hfz, Polynomial.map_map, Pk]; congr 1
  have Aψ : Az.map ψ = Polynomial.C (algebraMap ℚ_[p] 𝕂 cc) * (tp A).map σ' := by
    rw [hψι, hAz, Polynomial.map_mul, Polynomial.map_C, gA.1]
  have Bψ : Bz.map ψ = Polynomial.C (algebraMap ℚ_[p] 𝕂 cc) * (tp B₁).map σ' := by
    rw [hψι, hBz, Polynomial.map_mul, Polynomial.map_C, gB₁.1]
  -- the function, for the core
  have hk : algebraMap ℚ_[p] 𝕂 cc ≠ 0 := (_root_.map_ne_zero _).2 hcc0
  have hdiv : HasDivG hcc R' ((xr R' (Az.map ψ) + xr R' (Bz.map ψ) * R'.y) /
      xr R' (uBz.map ψ) ^ N)
      ((N : ℤ) • (mpDivC (uEz.map ψ) (vEz.map ψ) - mpDivC (uBz.map ψ) (vBz.map ψ))) := by
    have h2 := hasDivG_mul hcc R' (hasDivG_xrC hcc R' hk) (hall 𝕂 L' R' σ')
    refine hasDivG_congr hcc R' ?_ ?_ h2
    · rw [Aψ, Bψ, ← buψ]
      simp only [xr, RingHom.comp_apply, R'.psi_algebraMap, map_mul, Polynomial.aeval_C]
      ring
    · rw [zero_add, mpDiv_eq_mpDivC, mpDiv_eq_mpDivC, euψ, evψ, buψ, bvψ]
  -- degrees, monicity, divisibility
  have hdeqB : uBz.natDegree = B.u.natDegree := by
    rw [← natDegree_map_eq_of_injective hψ, ← buψ, natDegree_map_eq_of_injective σ'.injective,
      ← CPolynomial.natDegree_toPoly]
  have hdeqE : uEz.natDegree = E.u.natDegree := by
    rw [← natDegree_map_eq_of_injective hψ, ← euψ, natDegree_map_eq_of_injective σ'.injective,
      ← CPolynomial.natDegree_toPoly]
  rw [valid_iff] at hBv hEv
  have huB : uBz.Monic := monic_of_injective hψ (by rw [← buψ]; exact hBv.1.map σ')
  have huE : uEz.Monic := monic_of_injective hψ (by rw [← euψ]; exact hEv.1.map σ')
  have hdE : uEz.natDegree = uBz.natDegree := by rw [hdeqE, hdeqB, hdeg]
  have hvdeg : ∀ {X : MP (QF c.res.d)} {uz vz : ℤ_[p][X]}, (tp X.u).map σ' = uz.map ψ →
      (tp X.v).map σ' = vz.map ψ → (tp X.v = 0 ∨ (tp X.v).natDegree < (tp X.u).natDegree) →
      vz = 0 ∨ vz.natDegree < uz.natDegree := by
    intro X uz vz hu hv h
    rcases h with h0 | hlt
    · left; apply Polynomial.map_injective ψ hψ; rw [← hv, h0, Polynomial.map_zero, Polynomial.map_zero]
    · right
      rw [← natDegree_map_eq_of_injective hψ vz, ← natDegree_map_eq_of_injective hψ uz, ← hu, ← hv,
        natDegree_map_eq_of_injective σ'.injective, natDegree_map_eq_of_injective σ'.injective]
      exact hlt
  have hvB := hvdeg buψ bvψ hBv.2.1
  have hvE := hvdeg euψ evψ hEv.2.1
  have hPQ : (tp (polyQF c.res.d inp.P)).map σ' = fz.map ψ := by rw [tp_polyQF_map, fψ]
  have hdvd : ∀ {X : MP (QF c.res.d)} {uz vz : ℤ_[p][X]}, uz.Monic → (tp X.u).map σ' = uz.map ψ →
      (tp X.v).map σ' = vz.map ψ → tp X.u ∣ tp (polyQF c.res.d inp.P) - tp X.v ^ 2 →
      uz ∣ fz - vz ^ 2 := by
    intro X uz vz hm hu hv h
    rw [← Polynomial.map_dvd_map ψ hψ hm, Polynomial.map_sub, Polynomial.map_pow, ← hu, ← hv, ← hPQ,
      ← Polynomial.map_pow, ← Polynomial.map_sub]
    exact Polynomial.map_dvd σ' h
  have hBd := hdvd huB buψ bvψ hBv.2.2
  have hEd := hdvd huE euψ evψ hEv.2.2
  -- the roots of `ū_B`
  let xb' : Fin uBz.natDegree → ZMod p := fun i => xb (i.cast hdeqB)
  have hxb' : Function.Injective xb' := fun i j hij => by
    have := hxb hij; exact Fin.ext (by simpa using congrArg Fin.val this)
  have hrt : ∀ i, (uBz.map PadicInt.toZMod).eval (xb' i) = 0 := fun i => by
    rw [huBr, ← hubu, ← evalList_eq]; exact hxbr _
  have hfx : ∀ i, (fz.map PadicInt.toZMod).eval (xb' i) ≠ 0 := fun i => by
    rw [hfr, ← evalList_eq]; exact hxbP _
  have hEB : uEz.map PadicInt.toZMod = uBz.map PadicInt.toZMod := by rw [huEr, huBr, hebu]
  have hvEB : vEz.map PadicInt.toZMod = vBz.map PadicInt.toZMod := by
    rw [hvEr, hvBr]; ext i; rw [coeff_polyOfList, coeff_polyOfList, hevbv]
  have hne' : ¬(uEz = uBz ∧ vEz = vBz) := by
    rintro ⟨h1, h2⟩
    apply hne
    refine ⟨CPolynomial.toPoly_injective (Polynomial.map_injective σ' σ'.injective ?_),
      CPolynomial.toPoly_injective (Polynomial.map_injective σ' σ'.injective ?_)⟩
    · rw [euψ, buψ, h1]
    · rw [evψ, bvψ, h2]
  -- `f`
  have hf : fz.natDegree = 2 * g + 1 := by
    rw [← natDegree_map_eq_of_injective coe_injective, hfz,
      natDegree_map_eq_of_injective (Rat.castHom ℚ_[p]).injective, ← pdeg_eq]
    obtain ⟨k, hk⟩ := hodd; simp only [g, genus, hk]; omega
  have hfo : Odd (fz.map PadicInt.toZMod).natDegree := by
    rw [hfr]
    have : (polyOfList Pbar).natDegree = pdeg inp.P := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro i hi
        rw [coeff_polyOfList, getD_eq_zero_of_len (by simp [Pbar]; exact_mod_cast hi)]
      · rw [coeff_polyOfList, List.getD_eq_getElem _ _ (by simp [Pbar])]
        simpa [Pbar] using hlc
    rw [this]; exact hodd
  exact divisor_core hcc R' hp2 ψ hψ hN hf hfo fψ huB huE hdE (by rw [hdeqB]; exact hdg) hvB hvE
    hBd hEd xb' hxb' hrt hfx hEB hvEB hne' hprim hdiv

end V8

end Risch.Jac
