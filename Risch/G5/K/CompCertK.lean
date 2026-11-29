import Risch.G5.K.CompCert
import Risch.G5.K.CompExtRep
import Risch.GC.K.PrinCompleteG5
import Risch.G5.K.CompMath
import Risch.G5.K.RedDeg
import Risch.G5.K.CompleteBasic
import Risch.G5.K.RouteBDefs

/-!
# G5c milestone 4 (C5a-3, ADR 0038 amendment F): the certificate on `s′` (F-S2, steps 5–6)

`exists_checkK5_of`: given F-S2's mathematics (`nontorsion_redσ`: `E`, `d`, `a`, `v_A`) and W's
witnesses on `s′ = Risch.GC.K.extS (Risch.GC.K.repS inp.s r₁) ext` (`WitnessExt`'s three conjuncts), a non-torsion
certificate passes `checkK5K`: `E`'s multiplicities on `s′` (`exists_mults_of_div`), C4-S1 on `s′`
for `N·D = (E − d·A) + (a)`, the precision from `extRep_spec`, and the composite replacement
(`repS_extS_comp`). Every conjunct of `checkK5K` is read off on the replaced support, which keeps
`μ`, `α`, `e` and `ys₀` (`extRep_witness`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] (S : IrrCertSystem K W) (D : DegOnePrimeSystem K)

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued


/-- `compExt` after `Risch.GC.K.extRep` keeps the new fibres' place counts. -/
lemma compExt_extRep_places {C : Curve K} (B Bi : OrderBasis K) (s : (WSuppK K W)) (r₁ : (SRepK K W))
    (ext : List (FibreWK K W)) (k j : ℕ) (hj : j < ext.length) :
    ((compExt s.fins.length (Risch.GC.K.extRep S C B Bi (Risch.GC.K.extS (Risch.GC.K.repS s r₁) ext) k) ext)[j]'(by
      simpa [compExt] using hj)).places.length = (ext[j]).places.length := by
  have hlen : (Risch.GC.K.repS s r₁).fins.length = s.fins.length := by simp [Risch.GC.K.repS]
  have hidx : s.fins.length + j < (Risch.GC.K.extS (Risch.GC.K.repS s r₁) ext).fins.length := by
    simp [Risch.GC.K.extS, hlen]; exact hj
  have hget : (Risch.GC.K.extS (Risch.GC.K.repS s r₁) ext).fins[s.fins.length + j] = ext[j] := by
    simp only [Risch.GC.K.extS]
    rw [List.getElem_append_right (by rw [hlen]; omega)]
    congr 1; rw [hlen]; omega
  have hr : (Risch.GC.K.extRep S C B Bi (Risch.GC.K.extS (Risch.GC.K.repS s r₁) ext) k).fin.getD (s.fins.length + j) none =
      some ((ext[j]).places.map fun w => Risch.GC.K.extend S C B (ext[j]).π w k) := by
    simp only [Risch.GC.K.extRep]
    rw [List.getD_eq_getElem _ _ (by simpa using hidx), List.getElem_map, hget]
  simp only [compExt, List.getElem_mapIdx, hr, Risch.GC.K.repFibre, List.length_map]

theorem exists_checkK5Rest (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ₀) (inp : (TorInput5K K W)) (hDR : D.atPrime R.p inp.C.n = some R) [Fact (Irreducible inp.C.toPolyK)] (f : (Poly K))
    (hf : Risch.GC.K.superF inp.C = some f) (gw : (GoodWK K)) (hp5 : goodRed5K R inp.C.n f gw = true)
    (hgcd : Nat.gcd inp.C.n f.natDegree = 1)
    (hs : Risch.GC.K.SuppFacts S inp.C inp.B inp.mc inp.Bi inp.mci inp.s)
    (hone : inp.mc.one.length ≤ inp.C.n) (hD : Risch.GC.K.checkMults inp.s inp.D = true)
    (xA yA : K) (hyA : yA ≠ 0) (hx : pIntK R xA = true) (hy : pUnitK R yA = true)
    (d : ℕ) (hd1 : 1 ≤ d) (L : List (List K)) (hL : leftInvPK R L (taylorMK inp.C.n f xA yA d) d = true)
    (N : ℕ) (hN1 : 1 ≤ N) (D₀ : Risch.GC.K.Divisor inp.C) (hD₀ : ⇑D₀ = Risch.GC.K.wdivFun inp.C inp.s inp.D)
    (vA : HeightOneSpectrum (Risch.GC.K.OC inp.C)) (E : Risch.GC.K.Divisor inp.C) (a : FF inp.C)
    (hE0 : 0 ≤ E) (hEA : E (.inl vA) = 0) (hEinf : ∀ w, E (.inr w) = 0)
    (hprin : Risch.GC.K.PrincipalRel inp.C (N • D₀) (E - (d : ℤ) • Finsupp.single (.inl vA : Risch.GC.K.Place inp.C) 1) a)
    (hredE : redDivσ σ₀ inp.C f E = (d : ℤ) • Finsupp.single (ptBarσ σ₀ xA yA) 1)
    (r₁ : (SRepK K W)) (ext : List (FibreWK K W))
    (hS : Risch.GC.K.SuppFacts S inp.C inp.B inp.mc inp.Bi inp.mci (Risch.GC.K.extS (Risch.GC.K.repS inp.s r₁) ext))
    (hlist : ∀ v : HeightOneSpectrum (Risch.GC.K.OC inp.C), E (.inl v) ≠ 0 → ∃ i j,
      Risch.GC.K.PlaceIs inp.C (((Risch.GC.K.extS (Risch.GC.K.repS inp.s r₁) ext).fins.getD i default).places.getD j default) v.asIdeal ∧
      inDiscK R xA yA (((Risch.GC.K.extS (Risch.GC.K.repS inp.s r₁) ext).fins.getD i default).places.getD j default) = true)
    (iA jA : ℕ) (hiA : iA < (Risch.GC.K.extS (Risch.GC.K.repS inp.s r₁) ext).fins.length)
    (hjA : jA < (((Risch.GC.K.extS (Risch.GC.K.repS inp.s r₁) ext).fins.getD iA default).places).length)
    (hPlA : Risch.GC.K.PlaceIs inp.C (((Risch.GC.K.extS (Risch.GC.K.repS inp.s r₁) ext).fins.getD iA default).places.getD jA default)
      vA.asIdeal)
    (hμA : (((Risch.GC.K.extS (Risch.GC.K.repS inp.s r₁) ext).fins.getD iA default).places.getD jA default).μ.natDegree = 1)
    (heA : (((Risch.GC.K.extS (Risch.GC.K.repS inp.s r₁) ext).fins.getD iA default).places.getD jA default).e = 1)
    (hratA : ratPtK (((Risch.GC.K.extS (Risch.GC.K.repS inp.s r₁) ext).fins.getD iA default).places.getD jA default) =
      (xA, yA)) :
    ∃ c : (KCert5K K W), checkK5RestK S D inp c = true ∧
      Risch.GC.K.SuppFacts S inp.C inp.B inp.mc inp.Bi inp.mci (Risch.GC.K.extS (Risch.GC.K.repS inp.s c.rep) c.ext) := by
  classical
  set s' := Risch.GC.K.extS (Risch.GC.K.repS inp.s r₁) ext with hs'def
  have hB := hS.fin
  have hfib := hS.fibs
  have hmax := hB
  -- positions in range
  have hlist' : ∀ v : HeightOneSpectrum (Risch.GC.K.OC inp.C), E (.inl v) ≠ 0 →
      ∃ (k : ℕ) (hk : k < s'.fins.length) (i : ℕ) (hi : i < s'.fins[k].places.length),
        Risch.GC.K.PlaceIs inp.C s'.fins[k].places[i] v.asIdeal ∧ inDiscK R xA yA s'.fins[k].places[i] = true := by
    intro v hv
    obtain ⟨i, j, hP, hdi⟩ := hlist v hv
    have hi : i < s'.fins.length := by
      by_contra h
      rw [List.getD_eq_default s'.fins default (by omega)] at hdi
      have h0 : ((default : (FibreWK K W)).places.getD j default) = (default : (PlaceWK K W)) := rfl
      rw [h0, inDisc_defaultK] at hdi; exact absurd hdi (by simp)
    rw [List.getD_eq_getElem _ _ hi] at hP hdi
    have hj : j < s'.fins[i].places.length := by
      by_contra h
      rw [List.getD_eq_default s'.fins[i].places default (by omega), inDisc_defaultK] at hdi
      exact absurd hdi (by simp)
    rw [List.getD_eq_getElem _ _ hj] at hP hdi
    exact ⟨i, hi, j, hj, hP, hdi⟩
  -- `E`'s multiplicities on `s′`
  obtain ⟨E', hE'm, hE'eq, hE'inf, hE'pos⟩ := exists_mults_of_div_of hS E hEinf
    (fun v hv => by obtain ⟨k, hk, i, hi, hP, -⟩ := hlist' v hv; exact ⟨k, hk, i, hi, hP⟩)
  -- `A`'s position
  rw [List.getD_eq_getElem _ _ hiA] at hjA hPlA hμA heA hratA
  rw [List.getD_eq_getElem _ _ hjA] at hPlA hμA heA hratA
  -- the two divisors on `s′`
  set mD := Risch.GC.K.scaleM N (Risch.GC.K.extD inp.D ext)
  set mE := xMults E' (iA, jA) d
  have hDr : Risch.GC.K.checkMults (Risch.GC.K.repS inp.s r₁) inp.D = true :=
    Risch.GC.K.checkMults_repS_of hs (Risch.GC.K.checkSupp_of_extS_of inp.C _ _ _ _ _ ext hS) hD
  have hmD : Risch.GC.K.checkMults s' mD = true := Risch.GC.K.checkMults_scaleM _ (checkMults_extD ext hDr)
  have hmE : Risch.GC.K.checkMults s' mE = true := checkMults_xMultsK hE'm _ _
  have hDm : ⇑(N • D₀) = Risch.GC.K.wdivFun inp.C s' mD := by
    funext P
    rw [Risch.GC.K.wdivFun_scaleM, oldDiv_of_checkSupp_of hs r₁ ext hS inp.D hD, ← hD₀, Finsupp.smul_apply,
      nsmul_eq_mul]
  have hEm : (⇑(E - (d : ℤ) • Finsupp.single (Sum.inl vA : Risch.GC.K.Place inp.C) (1 : ℤ)) : Risch.GC.K.Place inp.C → ℤ) =
      Risch.GC.K.wdivFun inp.C s' mE := by
    funext q
    rw [wdivFun_xMults_ofK inp.C hS hE'm (iA, jA) hiA hjA d vA hPlA q, ← hE'eq, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.smul_apply, smul_eq_mul]
  obtain ⟨N₀, hN₀⟩ := Risch.GC.K.checkPrin_complete_of inp.B inp.mc inp.Bi inp.mci s' hS hone mD mE hmD hmE _ _
    hDm hEm a hprin
  -- the precision replacement
  set r₂ := Risch.GC.K.extRep S inp.C inp.B inp.Bi s' (N₀ + 1)
  obtain ⟨hS'', hprec⟩ := extRep_spec_of inp.B inp.mc inp.Bi inp.mci s' hS N₀
  obtain ⟨pc, hpc⟩ := hN₀ r₂ hS'' hprec
  set s'' := Risch.GC.K.repS s' r₂ with hs''def
  set r'' := compRep inp.s.fins.length r₁ r₂
  set ext'' := compExt inp.s.fins.length r₂ ext
  have hs''eq : Risch.GC.K.extS (Risch.GC.K.repS inp.s r'') ext'' = s'' := (repS_extS_comp inp.s r₁ r₂ ext).symm
  -- what the replacement keeps
  have hlen'' : s''.fins.length = s'.fins.length := by simp [hs''def, Risch.GC.K.repS]
  have hwit : ∀ (k : ℕ) (hk : k < s'.fins.length) (i : ℕ) (hi : i < s'.fins[k].places.length),
      ∃ Z : PowerSeries (Risch.GC.K.Kμ (s'.fins[k].places[i]).μ),
        (s''.fins.getD k default).places.getD i default = Risch.GC.K.extW (s'.fins[k].places[i]) Z (N₀ + 1) :=
    fun k hk i hi => extRep_witness_of inp.B inp.mc inp.Bi inp.mci s' hS (N₀ + 1) (by omega) k hk i hi
  have hpl'' : ∀ k (hk : k < s'.fins.length),
      (s''.fins[k]'(by omega)).places.length = s'.fins[k].places.length := by
    intro k hk
    have := extRep_places_length (S := S) (C := inp.C) inp.B inp.Bi s' (N₀ + 1) k hk
    rwa [List.getD_eq_getElem _ _ (by simp [Risch.GC.K.repS]; omega)] at this
  have hget'' : ∀ (k : ℕ) (hk : k < s'.fins.length) (i : ℕ) (hi : i < s'.fins[k].places.length),
      ∃ Z : PowerSeries (Risch.GC.K.Kμ (s'.fins[k].places[i]).μ),
        (s''.fins[k]'(by omega)).places[i]'(by rw [hpl'' k hk]; exact hi) =
        Risch.GC.K.extW (s'.fins[k].places[i]) Z (N₀ + 1) := by
    intro k hk i hi
    obtain ⟨Z, hZ⟩ := hwit k hk i hi
    refine ⟨Z, ?_⟩
    rw [List.getD_eq_getElem s''.fins default (by omega)] at hZ
    rw [List.getD_eq_getElem _ default (by rw [hpl'' k hk]; exact hi)] at hZ
    exact hZ
  -- `A`'s witness on `s″`
  have hysA : (s'.fins[iA].places[jA]).ys ≠ [] := by
    intro h0
    have := congrArg Prod.snd hratA
    simp only [ratPtK, h0, show lget ([] : List (Poly K)) 0 = 0 from rfl] at this
    exact hyA (by rw [← this]; simp)
  obtain ⟨ZA, hZA⟩ := hget'' iA hiA jA hjA
  have hwA'' : (s''.fins.getD iA default).places.getD jA default =
      Risch.GC.K.extW (s'.fins[iA].places[jA]) ZA (N₀ + 1) := by
    rw [List.getD_eq_getElem s''.fins default (by omega)]
    rw [List.getD_eq_getElem _ default (by rw [hpl'' iA hiA]; exact hjA)]
    exact hZA
  have hratA'' : ratPtK ((s''.fins.getD iA default).places.getD jA default) = (xA, yA) := by
    rw [hwA'', ratPt_extW _ _ hysA, hratA]
  -- `degEK s″ E′ = d`
  have hdegE' : degEK s' E' = d := by
    have h := redDiv_deg_of σ₀ inp.C f hf gw (bezout_of_goodRed5K hp5) hgcd inp.B inp.mc inp.Bi inp.mci
      s' E' hS hE'm E (fun v => congrFun hE'eq v)
    rw [hredE, degK_zsmul, degK_single, mul_one] at h
    have hinf0 : ((s'.inf.places.zip E'.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨wk, hwk, rfl⟩ := List.mem_map.1 hx
      rw [hE'inf _ (List.of_mem_zip hwk).2, zero_mul]
    rw [hinf0, add_zero] at h
    exact h.symm
  have hdegE'' : degEK s'' E' = d := by
    rw [← hdegE']
    refine degE_congr E' ?_
    apply List.ext_getElem (by simp [hlen''])
    intro k h1 h2
    simp only [List.getElem_map, List.length_map] at h1 h2 ⊢
    apply List.ext_getElem (by simp [hpl'' k h2])
    intro i h3 h4
    simp only [List.getElem_map, List.length_map] at h3 h4 ⊢
    obtain ⟨Z, hZ⟩ := hget'' k h2 i h4
    rw [hZ]
  -- shapes
  have hE'm'' : Risch.GC.K.checkMults s'' E' = true :=
    checkMults_of_shape hE'm hlen'' (fun k hk => hpl'' k hk) (by simp [hs''def, Risch.GC.K.repS, Risch.GC.K.repFibre, r₂, Risch.GC.K.extRep])
  have hext'' : Risch.GC.K.extD inp.D ext'' = Risch.GC.K.extD inp.D ext := by
    exact extD_congr inp.D (by simp [ext'', compExt]) fun j hj =>
      compExt_extRep_places S inp.B inp.Bi inp.s r₁ ext (N₀ + 1) j (by simpa [ext'', compExt] using hj)
  -- non-zero entries are in `A`'s disc
  have hdisc'' : discAllK R xA yA s'' E' = true := by
    refine discAll_of R xA yA hE'm'' ?_ (fun x hx => hE'inf x hx) ?_
    · intro l hl x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨hl1, hl2, -⟩ := Risch.GC.K.checkMults_spec hE'm
      have hks : k < s'.fins.length := by omega
      have hlen := hl2 k hks
      rw [List.getD_eq_getElem _ _ hk] at hlen
      obtain ⟨v, -, hv⟩ := hE'pos k hks i (by omega)
      rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hi] at hv
      rw [hv]; exact hE0 _
    · intro k hk i hi hne
      have hks : k < s'.fins.length := by omega
      have his : i < s'.fins[k].places.length := by rw [← hpl'' k hks]; exact hi
      obtain ⟨v, hv, hval⟩ := hE'pos k hks i his
      rw [hval] at hne
      obtain ⟨k', hk', i', hi', hP', hdi'⟩ := hlist' v hne
      have : v.asIdeal.IsPrime := v.isPrime
      obtain ⟨rfl, rfl⟩ := pos_unique_of hS hks hk' his hi' hv hP'
      obtain ⟨Z, hZ⟩ := hget'' k hks i his
      rw [hZ, inDisc_extW _ _ _ _ _ (ys_ne_nil_of_inDiscσ R hR xA yA _ ?_ hy hdi'), hdi']
      have pc := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec (hfib _ (List.getElem_mem hks))).1 _
        (List.getElem_mem his))
      have hirr := S.sound _ _ pc.μIrr
      exact fun h0 => hirr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.2 h0)
  -- `E ≠ d·A`
  have hnotDA : notDA E' (iA, jA) = true := by
    have hE0' : E ≠ 0 := by
      have hz : redDivσ σ₀ inp.C f (0 : Risch.GC.K.Divisor inp.C) = 0 := by
        unfold redDivσ; exact Finsupp.sum_zero_index
      have hRne : redDivσ σ₀ inp.C f E ≠ 0 := by
        intro h
        have h1 := congrArg degK (hredE.symm.trans h)
        rw [degK_zsmul, degK_single, mul_one] at h1
        have h00 : degK (0 : PtK 𝓀[PadicAlgCl R.p] →₀ ℤ) = 0 := Finsupp.sum_zero_index
        rw [h00] at h1
        omega
      exact fun h0 => hRne ((congrArg (redDivσ σ₀ inp.C f) h0).trans hz)
    obtain ⟨q, hq0⟩ := Finsupp.ne_iff.1 hE0'
    have hq : E q ≠ 0 := by simpa using hq0
    rcases q with v | w
    · obtain ⟨k, hk, i, hi, hP, -⟩ := hlist' v hq
      have hvA : v ≠ vA := fun h => hq (by rw [h, hEA])
      refine notDA_of (iA, jA) k i ?_ ?_
      · intro hki
        simp only [Prod.mk.injEq] at hki
        obtain ⟨rfl, rfl⟩ := hki
        apply hvA
        exact HeightOneSpectrum.ext (placeIs_unique hmax s'.fins[k] (hfib _ (List.getElem_mem _))
          ⟨i, hi⟩ hP hPlA)
      · obtain ⟨v', hv', hval⟩ := hE'pos k hk i hi
        have : v' = v := HeightOneSpectrum.ext (placeIs_unique hmax s'.fins[k]
          (hfib _ (List.getElem_mem _)) ⟨i, hi⟩ hv' hP)
        rw [hval, this]
        have := hE0 (.inl v)
        simp only [Finsupp.coe_zero, Pi.zero_apply] at this
        omega
    · exact absurd (hEinf w) hq
  -- the certificate
  refine ⟨⟨R.p, N, ext'', (iA, jA), E', pc, gw, L, r''⟩, ?_, by simpa only [hs''eq] using hS''⟩
  have hsK : extSK (Risch.GC.K.repS inp.s r'') ext'' = s'' := hs''eq
  have hDK : G5.scaleM (N : ℤ) (extDK inp.D ext'') = mD := by
    show Risch.GC.K.scaleM (N : ℤ) (Risch.GC.K.extD inp.D ext'') = _
    rw [hext'']
  simp only [checkK5RestK, hDR, hf, hsK, hratA'', hdegE'', hDK, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Risch.GC.K.checkRepOld_of_checkSupp_of hs r'', hN1⟩, hgcd⟩, hp5⟩, ?_⟩, hE'm''⟩, hdisc''⟩,
    by exact_mod_cast hd1⟩, hnotDA⟩, hpc⟩, ?_⟩
  · -- `baseOKK`
    simp only [baseOKK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hratA'']
    refine ⟨⟨by omega, ?_⟩, ⟨⟨?_, ?_⟩, hx⟩, hy⟩
    · rw [List.getD_eq_getElem _ _ (by omega), hpl'' iA hiA]; exact hjA
    · rw [hwA'']; exact hμA
    · rw [hwA'']; exact heA
  · simpa using hL

end Risch.G5.K
