import Risch.AlgC.M1.RunNE

/-!
# ADR 0054 stage M1g-b: the remainder's `notElementary` (case (c))

* `toFF_eq_embR`: GCInt's `GReal.toFF` of `R.toG` is `embR R`.
* `resFree_rem`: the residue branch's remainder `g − a·u′/u − Σ cᵢ vᵢ′/vᵢ` is residue-free.
  `res(g₀)` is cancelled by the rational part's logs (`g0Val_ratCert`), and `res(g − g₀) = a·ord u`
  at every place: M1-S19 (`resDiv_spec`) with M1-S16 (`prinP_sound`) and `DOver` (M1-S18) where
  the place sees `FF C`, and M1-S25a (`res_unseen`) where it does not.
* `notElem_rem`: then `resZero_iff` gives `resPoly`'s root condition on the remainder, and
  `notElem_upper` applies; the subtracted log terms do not change elementary integrability.
-/

namespace Risch.AlgC.M1

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.G5
open scoped Differential

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

lemma toFF_eq_embR_E (hS : checkEis inp.C (eisOf inp.C) = true) [Fact (Irreducible inp.C.toPolyK)]
    [Fact (Irreducible (gin inp).C.toPolyK)] (R : AlgReal inp Ck L) (z : FF inp.C) :
    (R.toGE hS).toFF z = embR R z := by
  have h : (R.toGE hS).Φ₀ = algΦ₀ R := by
    refine RingHom.ext fun r => ?_
    rw [← RatFunc.num_div_denom r, map_div₀, map_div₀, GReal.Φ₀_algebraMap, GReal.Φ₀_algebraMap,
      algΦ₀_algebraMap, algΦ₀_algebraMap]
    rfl
  induction z using AdjoinRoot.induction_on with
  | ih q =>
    show AdjoinRoot.lift _ _ _ (AdjoinRoot.mk _ q) = AdjoinRoot.lift _ _ _ (AdjoinRoot.mk _ q)
    rw [AdjoinRoot.lift_mk, AdjoinRoot.lift_mk, h]
    rfl

lemma toFF_eq_embR (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    [Fact (Irreducible (gin inp).C.toPolyK)] (R : AlgReal inp Ck L) (z : FF inp.C) :
    (R.toG hS).toFF z = embR R z :=
  toFF_eq_embR_E (checkEis_eisOf _ hS) R z

lemma wdivFun_zeroOn (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp) (P : Place C) :
    wdivFun C s (Mults.zeroOn s) P = 0 := by
  have h : Mults.zeroOn s = scaleM 0 (Mults.zeroOn s) := by
    simp [scaleM, Mults.zeroOn, List.map_map, Function.comp_def]
  rw [h, wdivFun_scaleM, zero_mul]

/-- The rational certificate's log arguments are nonzero. -/
lemma ratCert_logs_ne {J : AlgInput} {rc : IntegralCert ℚ} (hrc : ratCert J = some rc) :
    ∀ cv ∈ rc.logs, cv.2 ≠ 0 := by
  have hd : J.den ≠ 0 := by intro h0; simp [ratCert, h0] at hrc
  have hres : integrateRational (g0Fn J hd) = .integral rc := by
    unfold ratCert at hrc; rw [dif_neg hd] at hrc
    split at hrc
    · rename_i c' hc'; cases hrc; exact hc'
    · cases hrc
  have hsound := integrateRational_sound (g0Fn J hd)
  rw [hres] at hsound
  exact hsound.2

/-- **M1g-b. The remainder is residue-free** (the residue branch, after the lead's 2026-11-23
change): `res(g₀)` is cancelled by the rational part's logs, and `res(g − g₀) = a·ord u` at every
place (M1-S19 with M1-S16 and `DOver` where the place sees `FF C`, M1-S25a elsewhere). -/
theorem resFree_rem (F : FactorDeliverable) {inp : AlgInput} (hS : superM1 inp.C = true)
    (hd : inp.den ≠ 0) (hrr : RationalResidues inp) (N : ℕ) (hN : 1 ≤ N) (pc : PCert)
    (hpc : prinOf (red inp).C (supportN F (red inp).C (resDivOf F (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F (red inp)).2.2)))
      (Mults.smul (N : ℤ) (resDivOf F (red inp)).2.2) = some pc)
    (rc : IntegralCert ℚ) (hrc : ratCert (red inp) = some rc) :
    ResidueFree (remIn (red inp) (remB2 (red inp) (supportN F (red inp).C (resDivOf F (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F (red inp)).2.2))) pc
      (1 / (((resDivOf F (red inp)).1 : ℚ) * N)) rc.logs)) := by
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  haveI hirr : Fact (Irreducible (red inp).C.toPolyK) :=
    ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS')⟩
  have : Fact (Irreducible (gin (red inp)).C.toPolyK) := hirr
  set rd := resDivOf F (red inp) with hrd
  have hs := checkSuppP_resDivOf F hS' hd'
  have hm := checkMults_resDivOf F (red inp)
  have hS1r : S1 (red inp) := ⟨hS', hd', (RationalResidues_red_iff hS).2 hrr⟩
  obtain ⟨hm1, -, -, -, hres⟩ := resDiv_spec F hS1r (length_red inp)
  set mN := Mults.smul (N : ℤ) rd.2.2 with hmN
  set s' := supportN F (red inp).C rd.2.1 (precN (red inp).C.n mN) with hs'def
  set a : ℚ := 1 / ((rd.1 : ℚ) * N) with ha
  obtain ⟨hs', hm', hw'⟩ := wdivFun_fibreOfN F (red inp).C hS' rd.2.1 hs (resDivOf_fib _ _)
    (precN (red inp).C.n mN) (by unfold precN; nlinarith) mN
  have hmN' : checkMults s' mN = true := by
    rw [hs'def, supportN, hm']; exact checkMults_smul _ hm
  have hpcP := (prinOf_spec (red inp).C hS' s' hs' mN hmN'
    (precP_supportN F (red inp).C hS' rd.2.1 (resDivOf_inf _ _) mN)).1 pc hpc
  obtain ⟨D, E, hD, hE, hprin⟩ := prinP_sound _ s' mN (Mults.zeroOn s') pc hpcP
  have hl := ratCert_logs_ne hrc
  intro Ck L _ _ _ _ _ _ _ R' p
  set R : AlgReal (red inp) Ck L := R'.ofRem with hRdef
  obtain ⟨hu0, -, hrem⟩ := gVal_rem2 hS' hd' (length_red inp) R s' hs' mN _ pc hpcP a rc.logs hl
  obtain ⟨-, -, hg0⟩ := g0Val_ratCert hS' R rc hrc 0
  have hcomp : (algebraMap Ck L).comp (algebraMap ℚ Ck) = algebraMap ℚ L := RingHom.ext_rat _ _
  have hrat : ((ratLogs rc).map fun cu => algebraMap Ck L (cval 0 cu.1) * (R.eval 0 cu.2)′ /
      R.eval 0 cu.2).sum =
      (rc.logs.map fun cv => algebraMap ℚ L cv.1 * ((R.vx cv.2)′ / R.vx cv.2)).sum := by
    rw [ratLogs, List.map_map]
    congr 1
    refine List.map_congr_left fun cv _ => ?_
    simp only [Function.comp_apply]
    rw [eval_single, vx_one, div_one, cval_pC, ← RingHom.comp_apply, hcomp, mul_div_assoc]
  set aEl := aElem (red inp).C (powB (red inp).C.n) s' pc with haEl
  have hU : (R.toG hS').eVal (powB (red inp).C.n) ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩ =
      embR R aEl := by
    rw [← toFF_eq_embR hS' R]
    exact GReal.uVal_eq (R.toG hS') (powB (red inp).C.n) s' pc
  have hEP : ∀ P, E P = 0 := fun P => by rw [hE, wdivFun_zeroOn]
  have hDP : ∀ P, D P = (N : ℤ) * wdivFun (red inp).C rd.2.1 rd.2.2 P := fun P => by
    rw [hD, hs'def, supportN, hw', hmN, wdivFun_smul]; rfl
  -- the key: `res(g − g₀) = a·ord u`
  have key : p.res (R.gVal - g0Val R) = algebraMap ℚ Ck a * ((p.φ (embR R aEl)).order : Ck) := by
    by_cases hseen : ∃ b : FF (red inp).C, b ≠ 0 ∧ (p.φ (embR R b)).order ≠ 0
    · obtain ⟨P, k, hk⟩ := dplace_over hS' Ck L R p hseen
      have h1 := hres Ck L R p P k hk
      have h2 : (p.φ (embR R aEl)).order = (k : ℤ) * D P :=
        hk.2 aEl (D P) hprin.1 (by rw [hprin.2 P, hEP, zero_sub])
      rw [h2, hDP, ha]
      rw [← hrd] at h1 hm1
      have hm0 : ((rd.1 : ℕ) : Ck) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hN0 : ((N : ℕ) : Ck) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      push_cast
      field_simp
      linear_combination h1
    · push Not at hseen
      have hq : ∀ b : FF (red inp).C, b ≠ 0 → (p.φ (embR R b)).order = 0 := hseen
      rw [res_unseen₀ R p hq, hq aEl hprin.1, Int.cast_zero, mul_zero]
  have hR : R'.gVal = (R.toRem (remB2 (red inp) s' pc a rc.logs)).gVal := rfl
  rw [hrat] at hg0
  have hexp : R.gVal - algebraMap ℚ L a * Differential.logDeriv (embR R aEl) -
      (rc.logs.map fun cv => algebraMap ℚ L cv.1 * ((R.vx cv.2)′ / R.vx cv.2)).sum =
      (R.eval 0 (ratV rc))′ + ((R.gVal - g0Val R) +
        algebraMap Ck L (-(algebraMap ℚ Ck a)) * ((embR R aEl)′ / embR R aEl)) := by
    rw [map_neg, ← RingHom.comp_apply, hcomp, Differential.logDeriv]
    linear_combination hg0
  rw [hR, hrem, hU, hexp]
  have hU0 : embR R aEl ≠ 0 := by rw [← hU]; exact hu0
  rw [DPlace.res_add, DPlace.res_deriv, DPlace.res_add, DPlace.res_const_mul,
    p.res_logDeriv hU0, key]
  ring

/-- **M1g-b, case (c): the remainder's `notElementary`.** The remainder is residue-free
(`resFree_rem`), so `resZero_iff` gives `resPoly`'s root condition on it, and `notElem_upper`
applies; the log terms subtracted from `g` do not change elementary integrability. -/
theorem notElem_rem (F : FactorDeliverable) {inp : AlgInput} (hS : superM1 inp.C = true)
    (hd : inp.den ≠ 0) (hrr : RationalResidues inp) (N : ℕ) (hN : 1 ≤ N) (pc : PCert)
    (hpc : prinOf (red inp).C (supportN F (red inp).C (resDivOf F (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F (red inp)).2.2)))
      (Mults.smul (N : ℤ) (resDivOf F (red inp)).2.2) = some pc)
    (rc : IntegralCert ℚ) (hrc : ratCert (red inp) = some rc) (lam : List (List ℚ))
    (hl : (gcertOf (remIn (red inp) (remB2 (red inp) (supportN F (red inp).C (resDivOf F (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F (red inp)).2.2))) pc
      (1 / (((resDivOf F (red inp)).1 : ℚ) * N)) rc.logs))).lin = .incons lam)
    (R : AlgReal inp Ck L) : ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  haveI hirr : Fact (Irreducible (red inp).C.toPolyK) :=
    ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS')⟩
  set rd := resDivOf F (red inp) with hrd
  have hs := checkSuppP_resDivOf F hS' hd'
  have hm := checkMults_resDivOf F (red inp)
  set mN := Mults.smul (N : ℤ) rd.2.2 with hmN
  set s' := supportN F (red inp).C rd.2.1 (precN (red inp).C.n mN) with hs'def
  set a : ℚ := 1 / ((rd.1 : ℚ) * N) with ha
  obtain ⟨hs', hm', -⟩ := wdivFun_fibreOfN F (red inp).C hS' rd.2.1 hs (resDivOf_fib _ _)
    (precN (red inp).C.n mN) (by unfold precN; nlinarith) mN
  have hmN' : checkMults s' mN = true := by
    rw [hs'def, supportN, hm']; exact checkMults_smul _ hm
  have hpcP := (prinOf_spec (red inp).C hS' s' hs' mN hmN'
    (precP_supportN F (red inp).C hS' rd.2.1 (resDivOf_inf _ _) mN)).1 pc hpc
  have hlg := ratCert_logs_ne hrc
  set e := remB2 (red inp) s' pc a rc.logs with he
  obtain ⟨hu0, hed, hrem⟩ := gVal_rem2 hS' hd' (length_red inp) R.toRed s' hs' mN _ pc hpcP a rc.logs hlg
  have hJS : superM1 (remIn (red inp) e).C = true := hS
  have hJd : (remIn (red inp) e).den ≠ 0 := hed
  have hrf := resFree_rem F hS hd hrr N hN pc hpc rc hrc
  have hz := (resZero_iff _ hJS hJd).2 hrf
  simp only [resZero, Bool.and_eq_true, red_remIn] at hz
  have hlen : (remIn (red inp) e).num.length ≤ (remIn (red inp) e).C.n := by
    simp [remIn]
  have hne := notElem_upper hJS hJd hlen hz.2 lam hl (R.toRed.toRem e)
  intro hel
  apply hne
  have hc : ∀ c : ℚ, (algebraMap ℚ L c)′ = 0 := fun c => by
    rw [eq_ratCast (algebraMap ℚ L) c]; exact Risch.Run.deriv_ratCast' c
  have h1 := (Risch.Run.hasElemAny_sub_logDeriv' R.gVal (algebraMap ℚ L a)
    ((R.toRed.toG hS').eVal (powB (red inp).C.n) ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩) (hc a)).2 hel
  have h2 := (Risch.Run.hasElemAny_sub_list _ (rc.logs.map fun cv => (algebraMap ℚ L cv.1, R.toRed.vx cv.2))
    (fun q hq => by obtain ⟨cv, -, rfl⟩ := List.mem_map.1 hq; exact hc cv.1)).2 h1
  rw [hrem, gVal_red hS R]
  rw [List.map_map] at h2
  exact h2
end Risch.AlgC.M1
