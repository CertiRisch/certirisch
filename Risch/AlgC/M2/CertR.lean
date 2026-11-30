import Risch.G5.K.Sound
import Risch.G5.K.CompCertK

/-!
# ADR 0058 part A, S3: the route-(b) certificate lemmas at a given degree-1 prime

S2's `checkK5RestK`, `discRank5RestK`, `exists_checkK5Rest`, `kprime5_ofK`, `checkK5_sound_ofK` read
their prime from a `DegOnePrimeSystem K` (`D.atPrime c.p n`), and use it only to recover the realized
prime `R` and `σ`. Step a3 (`torsion_iff_red_bK`) has `R`, `σ` but no service over a general `K`, so
these are the same texts and proofs with the lookup replaced by the given `R` (ADR 0058 part A §9g;
proof-internal helpers, no signed statement uses them).
-/

namespace Risch.G5.K

open Risch.GC Risch.GC.K Risch.GCInt CompPoly IsDedekindDomain Polynomial Valued
open Risch.AlgC (IrrCertSystem)
open Risch.G5 (IntPS liftZ map_liftZ mem_max_iff norm_ι holoIdx mem_holoIdx)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] (S : IrrCertSystem K W)

/-- `checkK5K` without the extended support's `checkSuppK` (route (b)): `checkPrinK` replaced by
`checkPrinRest`; every other conjunct verbatim. -/
def checkK5RestR (R : DegOnePrime K) (inp : TorInput5K K W) (c : KCert5K K W) : Bool :=
  match Risch.GC.K.superF inp.C, (some R : Option (DegOnePrime K)) with
  | none, _ => false
  | _, none => false
  | some f, some R =>
    let s' := extSK (Risch.GC.K.repS inp.s c.rep) c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let xA := (ratPtK w).1
    let yA := (ratPtK w).2
    let d := degEK s' c.E
    checkRepOldK S inp.C inp.B inp.Bi inp.s c.rep &&
    1 ≤ c.m && Nat.gcd inp.C.n f.natDegree == 1 &&
    goodRed5K R inp.C.n f c.gw && baseOKK R s' c.A &&
    Risch.GC.K.checkMults s' c.E && discAllK R xA yA s' c.E &&
    1 ≤ d && G5.notDA c.E c.A &&
    Risch.GC.K.checkPrinRest inp.C inp.B inp.mc s' (G5.scaleM c.m (extDK inp.D c.ext))
      (G5.xMults c.E c.A d) c.pc &&
    leftInvPK R c.L (taylorMK inp.C.n f xA yA d.toNat) d.toNat

/-- `discRank5K` without its `checkSuppK` conjunct (route (b)); every other conjunct verbatim. -/
def discRank5RestR (R : DegOnePrime K) (inp : TorInput5K K W) (c : KCert5K K W) : Bool :=
  match Risch.GC.K.superF inp.C, (some R : Option (DegOnePrime K)) with
  | none, _ => false
  | _, none => false
  | some f, some R =>
    let s' := extSK (Risch.GC.K.repS inp.s c.rep) c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let d := degEK s' c.E
    Nat.gcd inp.C.n f.natDegree == 1 && goodRed5K R inp.C.n f c.gw && baseOKK R s' c.A &&
    Risch.GC.K.checkMults s' c.E && discAllK R (ratPtK w).1 (ratPtK w).2 s' c.E && 1 ≤ d &&
    G5.notDA c.E c.A &&
    leftInvPK R c.L (taylorMK inp.C.n f (ratPtK w).1 (ratPtK w).2 d.toNat) d.toNat

variable {S} in
/-- `checkK5RestR` implies `discRank5RestR`. -/
theorem checkK5RestR_discRankR (R : DegOnePrime K) (inp : TorInput5K K W) (c : KCert5K K W)
    (h : checkK5RestR S R inp c = true) : discRank5RestR R inp c = true := by
  unfold checkK5RestR at h
  unfold discRank5RestR
  cases hf : Risch.GC.K.superF inp.C with
  | none => simp [hf] at h
  | some f =>
    simp only [hf, Risch.GC.K.checkPrinRest, Bool.and_eq_true] at h ⊢
    tauto

theorem exists_checkK5RestR (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ₀) (inp : (TorInput5K K W)) [Fact (Irreducible inp.C.toPolyK)] (f : (Poly K))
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
    ∃ c : (KCert5K K W), checkK5RestR S R inp c = true ∧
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
  simp only [checkK5RestR, hf, hsK, hratA'', hdegE'', hDK, Bool.and_eq_true, decide_eq_true_eq,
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

variable {S}

/-- **G5-S1 (Theorem K′) over `K`, route (b).** If the disc and rank checks pass, no positive
multiple of `X = E − d·A` is principal. -/
theorem kprime5_ofR (R : DegOnePrime K) [hRpr : Fact R.p.Prime] (σ₀ : K →+* ℚ_[R.p]) (hR : R.Realizes σ₀) (inp : TorInput5K K W) [Fact (Irreducible inp.C.toPolyK)]
    (c : KCert5K K W)
    (hs' : Risch.GC.K.SuppFacts S inp.C inp.B inp.mc inp.Bi inp.mci
      (extSK (Risch.GC.K.repS inp.s c.rep) c.ext))
    (h : discRank5RestR R inp c = true) (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ (Y : Risch.GC.K.Divisor inp.C) (a : FF inp.C),
      ⇑Y = (fun P => (N : ℤ) * Risch.GC.K.wdivFun inp.C (extSK (Risch.GC.K.repS inp.s c.rep) c.ext)
        (G5.xMults c.E c.A (degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E)) P) ∧
        Risch.GC.K.PrincipalRel inp.C Y 0 a := by
  classical
  rintro ⟨Y, φ, hY, hφ⟩
  unfold discRank5RestR at h
  rcases hfC : Risch.GC.K.superF inp.C with _ | f
  · rw [hfC] at h; exact absurd h (by simp)
  rw [hfC] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hgcd, hp⟩, hA⟩, hE⟩, hdisc⟩, hd⟩, hDA⟩, hL⟩ := h
  -- the service prime and its embedding (proof-internal)
  have hsupp := hs'
  -- Lemma S′
  obtain ⟨c₀, b, hc₀, hb, hbint, hb0, hb1⟩ :=
    lemmaS5_ofσ inp c f hfC hsupp hgcd R hR hp hA hE hdisc hd hDA N hN Y φ hY hφ
  -- the prime
  have hp' := hp
  simp only [goodRed5K, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp'
  obtain ⟨⟨⟨⟨⟨⟨hp2, hmod⟩, -⟩, -⟩, -⟩, -⟩, hgw⟩ := hp'
  have hpr : R.p.Prime := Fact.out
  have hn : 2 ≤ inp.C.n := two_le_n_of_superFK hfC
  have hdf : 1 ≤ f.natDegree := by
    by_contra h0
    rw [show f.natDegree = 0 by omega, Nat.gcd_zero_right] at hgcd
    omega
  -- `E`'s checks
  obtain ⟨hE0l, hEinf, hE0, hdiscE⟩ := discAll_specK hE hdisc
  have hEi : ∀ x ∈ c.E.inf, 0 ≤ x := fun x hx => (hEinf x hx).ge
  -- the base point
  obtain ⟨hA1, hA2, hμ1, he1, hpi, hpu⟩ := baseOK_boundsK inp R hA
  have hw' := baseW_eqK inp c hA1 hA2
  set xA := (ratPtK (baseWK inp c)).1 with hxAdef
  set yA := (ratPtK (baseWK inp c)).2 with hyAdef
  set s' := extSK (Risch.GC.K.repS inp.s c.rep) c.ext with hs'
  have hB := hsupp.fin
  have hfib := hsupp.fibs
  have hdist := hsupp.dist
  have hmax := hB
  have hfwA : checkFibreK S inp.C inp.B s'.fins[c.A.1] = true := hfib _ (List.getElem_mem hA1)
  obtain ⟨vA, εA, hεA, -, huniq, -, -⟩ :=
    Risch.GC.K.fibre_place inp.B inp.mc hmax s'.fins[c.A.1] hfwA ⟨c.A.2, hA2⟩
  have hvA : Risch.GC.K.PlaceIs inp.C s'.fins[c.A.1].places[c.A.2] vA.asIdeal := (huniq vA).2 rfl
  have pcA : Risch.GC.K.PlaceCheck S inp.C inp.B s'.fins[c.A.1].π s'.fins[c.A.1].places[c.A.2] :=
    (placeCheck_of_supp_ofK inp.C inp.B inp.mc inp.Bi inp.mci s' hsupp _ (List.getElem_mem hA1) _
      (List.getElem_mem hA2)).2.2
  have : Fact (Irreducible (CPolynomial.toPoly s'.fins[c.A.1].places[c.A.2].μ)) :=
    ⟨S.sound _ _ pcA.μIrr⟩
  have hfy : yA ^ inp.C.n = (CPolynomial.toPoly f).eval xA := by
    rw [hxAdef, hyAdef, hw']; exact ratPt_eqK hεA f hfC pcA hμ1
  have hπA : CPolynomial.toPoly s'.fins[c.A.1].π = X - Polynomial.C xA := by
    rw [pi_baseK pcA hμ1, hxAdef, hw']
  have hratA : ratPtK (s'.fins[c.A.1].places.get ⟨c.A.2, hA2⟩) = (xA, yA) := by
    rw [hxAdef, hyAdef, hw']; rfl
  have hyA1 : ‖σ₀ yA‖ = 1 := by
    rw [← norm_embσ]; exact norm_eq_one_of_pUnitσ R hR _ hpu
  have hy0 : yA ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at hyA1; exact zero_ne_one hyA1
  have hxA1 : ‖σ₀ xA‖ ≤ 1 := norm_rat_le_one_of_pIntσ R hR _ hpi
  obtain ⟨Y₀, hY₀, hY₀0⟩ := exists_Y0σ σ₀ inp.C f xA yA hy0 (by omega) hfy
  have hY₀c : PowerSeries.constantCoeff Y₀ ≠ 0 := by rw [hY₀0]; exact (map_ne_zero σ₀).2 hy0
  set Yinv := Y₀⁻¹ with hYinvdef
  have hYi : Y₀ * Yinv = 1 := PowerSeries.mul_inv_cancel _ hY₀c
  obtain ⟨ζ, hζ⟩ := G5.exists_primitiveRoot_padic (p := R.p) inp.C.n (by omega) hmod
  have hζq : IsPrimitiveRoot (algebraMap ℤ_[R.p] ℚ_[R.p] ζ) inp.C.n :=
    hζ.map_of_injective (FaithfulSMul.algebraMap_injective _ _)
  -- `ψ`, `z = ψ/c₀`
  set Kc := N * (degEK s' c.E).toNat with hKdef
  set t := xF inp.C - algebraMap (RatFunc K) (FF inp.C) (RatFunc.C xA) with htdef
  set ψ := t ^ Kc * φ with hψdef
  set z := ψ * algebraMap (RatFunc K) (FF inp.C) (RatFunc.C c₀⁻¹) with hzdef
  have hvz : ∀ v, Risch.GC.K.Place.val inp.C (.inl v) z = Risch.GC.K.Place.val inp.C (.inl v) ψ := by
    intro v
    change v.valuation (FF inp.C) (ψ * _) = v.valuation (FF inp.C) ψ
    rw [map_mul]
    change _ * Risch.GC.K.Place.val inp.C (.inl v) _ = _
    rw [val_inl_ratCastK inp.C v _ (inv_ne_zero hc₀), mul_one]
  have hvzw : ∀ w, Risch.GC.K.Place.val inp.C (.inr w) z = Risch.GC.K.Place.val inp.C (.inr w) ψ := by
    intro w
    rw [← vInf_applyK, ← vInf_applyK, hzdef, map_mul, vInf_applyK inp.C w (algebraMap _ _ _),
      val_inr_ratCastK inp.C w _ (inv_ne_zero hc₀), mul_one]
  -- `Q` with `toFFK Q = z`
  set Q : K[X][X] := ∑ j : Fin inp.C.n, Polynomial.C (b j) * X ^ (j : ℕ) with hQdef
  have hcoords : coordsK inp.C Q = b := coords_ofFnK inp.C f hfC b
  have hQz : toFFK inp.C (AdjoinRoot.mk inp.C.toPoly Q) = z := by
    have h1 := inR_coordsK inp.C f hfC Q
    rw [hcoords] at h1
    rw [InRK] at h1 hb
    rw [h1, ← hb]
  -- sheet expansions
  have hS0 : sheetHomσ inp.C σ₀ f hfC xA Y₀ hY₀ (AdjoinRoot.mk inp.C.toPoly Q) =
      sheetExpσ σ₀ xA Y₀ b := by
    rw [← sheetExp_coordsσ, hcoords]
  obtain ⟨-, hY₀int, hSint⟩ := intPS_sheetExpσ R hR inp.C f hfC c.gw hp xA yA hpu Y₀ hY₀ hY₀0 b hbint
  have hval0 : ∀ v : HeightOneSpectrum (Risch.GC.K.OC inp.C), Risch.GC.K.Place.val inp.C (.inl v) z ≤
      WithZero.exp (-((N : ℤ) * Risch.GC.K.wdivFun inp.C s' c.E (.inl v))) := fun v => by
    rw [hvz]; exact psi_val_le_ofK inp c hsupp R hA hE hE0l hEi hd N Y φ hY hφ v
  -- sheet `0`: `W`
  obtain ⟨W', hWd, hWdeg, hWdiv, hWX⟩ := sheet0_div_ofσ R hR inp.C f hfC c.gw hp inp.B inp.mc inp.Bi
    inp.mci s' hsupp c.E hE hE0 xA yA hpu hdiscE Y₀ hY₀ hY₀0 b hbint z hb N hval0 hSint
  have hWnat : W'.natDegree = (degEK s' c.E).toNat := by
    have : ((W'.natDegree : ℕ) : ℤ) = ((degEK s' c.E).toNat : ℤ) := by
      rw [hWdeg, Int.toNat_of_nonneg (by omega)]
    exact_mod_cast this
  have hKW : N * W'.natDegree = Kc := by rw [hWnat]
  have hsmall0 : ∀ k, PowerSeries.coeff k (liftZ _ hSint - PowerSeries.X ^ (N * W'.natDegree)) ∈
      IsLocalRing.maximalIdeal ℤ_[R.p] := by
    intro k
    rw [mem_max_iff, ← norm_ι, ← PowerSeries.coeff_map, map_sub, map_liftZ, map_pow,
      PowerSeries.map_X, hKW]
    exact sheet_sub_smallσ R hR xA hxA1 Y₀ hY₀int b Kc hb0 hb1 (by omega) k
  obtain ⟨hU, hUinv, G₁, hUU, hSU, hG₁⟩ := G5.unit_split (liftZ _ hSint) W' hWd N hWdiv hsmall0
  -- `Y⁻¹` is integral
  have hYinvint : IntPS Yinv := G5.intPS_inv_of_unit Y₀ Yinv hY₀int (by rw [hY₀0]; exact hyA1) hYi
  -- the discs, one per row of the holomorphic basis
  set rows := holoIdx inp.C.n f.natDegree with hrows
  set ω : Fin rows.length → PowerSeries ℚ_[R.p] := fun j =>
    shHomσ σ₀ xA ((X : K[X]) ^ rows[j].1) * Yinv ^ rows[j].2 with hωdef
  have hωint : ∀ j, IntPS (ω j) := by
    intro j
    refine G5.IntPS.mul (shHom_intσ σ₀ _ (fun i => ?_) _ hxA1) (hYinvint.pow _)
    rw [coeff_X_pow]; split_ifs <;> simp
  let δ : Fin rows.length → Risch.Jac.Padic.Disc R.p := fun j => G5.disc5 (ω j) W' N hU hUinv G₁
  have hδ : ∀ j, (δ j).Hyp := fun j =>
    G5.disc5_hyp (ω j) (hωint j) W' hWd N (liftZ _ hSint) hU hUinv G₁ hUU hSU hG₁
  -- the residue hypotheses
  have hsheet : ∀ r, 0 < r → r < inp.C.n → ∀ i < Kc, PowerSeries.coeff i
      (sheetHomσ inp.C σ₀ f hfC xA (PowerSeries.C (algebraMap ℤ_[R.p] ℚ_[R.p] ζ ^ r) * Y₀)
        (branch_powσ inp.C σ₀ f xA Y₀ hY₀ _
          (by rw [← pow_mul, mul_comm, pow_mul, hζq.pow_eq_one, one_pow]))
        (AdjoinRoot.mk inp.C.toPoly Q)) = 0 := by
    intro r hr0 hr i hi
    rw [← sheetExp_coordsσ, hcoords]
    have hun : (algebraMap ℤ_[R.p] ℚ_[R.p] ζ ^ r) ^ inp.C.n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζq.pow_eq_one, one_pow]
    have hu1 : algebraMap ℤ_[R.p] ℚ_[R.p] ζ ^ r ≠ 1 := by
      intro h1
      have := Nat.le_of_dvd hr0 ((hζq.pow_eq_one_iff_dvd r).1 h1)
      omega
    refine sheet_vanish_ofσ inp.C f hfC c.gw hgw inp.B inp.mc hB s'.fins[c.A.1] hfwA xA yA hπA
      ⟨c.A.2, hA2⟩ hμ1 hratA vA hvA σ₀ hyA1 Y₀ hY₀ hY₀0 _ hun hu1 b z hb Kc ?_ i hi
    intro v hv hx
    rw [hvz]
    exact psi_val_sisterK inp xA Kc φ v
      (phi_val_le_one_ofK inp c hsupp hE hE0l hEi hA1 hA2 vA hvA N Y φ hY hφ v hv) hx
  obtain ⟨w⟩ := exists_infPlace_ofK hsupp (by omega)
  have hzv : Risch.GC.K.Place.val inp.C (.inr w) (toFFK inp.C (AdjoinRoot.mk inp.C.toPoly Q)) ≤
      Risch.GC.K.Place.val inp.C (.inr w) (xF inp.C) ^ Kc := by
    rw [hQz, hvzw, psi_val_inf_ofK inp c hsupp hE hEinf N Y φ hY hφ xA Kc w]
  have hW1 : 1 ≤ W'.natDegree := by rw [hWnat]; omega
  have hKpos : 1 ≤ Kc := by rw [← hKW]; exact Nat.mul_pos hN hW1
  have hres : ∀ j k, 1 ≤ k →
      Risch.Jac.Padic.res ((δ j).D ^ k) ((δ j).ω * (δ j).B ^ k) = 0 := by
    intro j k hk
    have hmem : (rows[j].1, rows[j].2) ∈ holoIdx inp.C.n f.natDegree := List.getElem_mem j.2
    obtain ⟨hj1, hjn, hij⟩ := mem_holoIdx hmem
    exact G5.res5 (ω j) W' N Kc hKW hKpos hU hUinv G₁ _ hSint hG₁ k hk
      (res_sheetσ σ₀ inp.C f hfC hgcd _ hζq xA Y₀ Yinv hY₀ hYi Q Kc hKpos hsheet w hzv rows[j].1
        rows[j].2 hjn hij k hk b hS0)
  -- the rank
  have hrank : ∀ x : Fin W'.natDegree → ℚ_[R.p], (∀ k, ‖x k‖ ≤ 1) → (∃ k, ‖x k‖ = 1) →
      ∃ j, ‖∑ k : Fin W'.natDegree, PowerSeries.coeff (k : ℕ) (δ j).ω * x k‖ = 1 :=
    rank5σ R hR inp.C.n (by omega) f xA yA hy0 Y₀ Yinv hY₀ hY₀0 hYi c.L W'.natDegree
      (by rw [hWnat]; exact hL)
  -- `W = t^d`
  have hWX' := G5.disc_kernel5 (p := R.p) (by exact hp2) δ hδ (fun j => rfl)
    (G5.dist_of_isDist hWd) rfl hN (fun j => rfl) (fun j => rfl) hres hrank
  have hπall := hWX hWX'
  -- so every place of `E` is `A`
  exact all_at_base_ofσ R hR inp.C f hfC c.gw hp inp.B inp.mc hB s' c.E hE c.A hA1 hA2 hfwA xA yA
    hpu hπA hμ1 hratA hdist hdiscE hπall hDA

/-- **G5-S3 (soundness of the non-torsion certificate)**, route (b). -/
theorem checkK5_sound_ofR {S : IrrCertSystem K W} (R : DegOnePrime K) [Fact R.p.Prime] (σ₀ : K →+* ℚ_[R.p]) (hR : R.Realizes σ₀) (inp : TorInput5K K W)
    [Fact (Irreducible inp.C.toPolyK)] (c : KCert5K K W)
    (hs' : Risch.GC.K.SuppFacts S inp.C inp.B inp.mc inp.Bi inp.mci
      (extSK (Risch.GC.K.repS inp.s c.rep) c.ext))
    (h : checkK5RestR S R inp c = true) : PessTorsionK inp.C inp.s inp.D := by
  classical
  have hdr := checkK5RestR_discRankR R inp c h
  unfold checkK5RestR at h
  rcases hfC : Risch.GC.K.superF inp.C with _ | f
  · rw [hfC] at h; exact absurd h (by simp)
  rw [hfC] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hold, hm⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hprin⟩, -⟩ := h
  simp only [extSK_eqK, extDK_eqK, scaleM_eqK] at hprin
  set s' := extSK (Risch.GC.K.repS inp.s c.rep) c.ext
  set X := G5.xMults c.E c.A (degEK s' c.E)
  have hsupp' := hs'
  have hs := Risch.GC.K.checkSupp_of_repOld_of inp.C inp.B inp.mc inp.Bi inp.mci inp.s c.rep c.ext
    hold hsupp'
  have hrs := Risch.GC.K.checkSupp_of_extS_of inp.C inp.B inp.mc inp.Bi inp.mci _ c.ext hsupp'
  have hlen : inp.D.fin.length = (Risch.GC.K.repS inp.s c.rep).fins.length := by
    have hm' := hprin
    simp only [Risch.GC.K.checkPrinRest, Bool.and_eq_true] at hm'
    exact len_of_checkMults_extK (Risch.GC.K.repS inp.s c.rep) c.ext inp.D c.m hm'.1.1.1.1.1.1.1.1
  obtain ⟨D', E', hD', hE', hrel⟩ :=
    Risch.GC.K.prin_sound_of inp.C inp.B inp.mc inp.Bi inp.mci _ _ _ _ hsupp' hprin
  rintro ⟨k, hk, Ek, bb, hEk, hb⟩
  refine kprime5_ofR R σ₀ hR inp c hsupp' hdr k hk
    ⟨k • E', bb ^ c.m * (Risch.GC.K.aElem inp.C inp.B s' c.pc ^ k)⁻¹, ?_, ?_, ?_⟩
  · funext P; simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, hE']; rfl
  · exact mul_ne_zero (pow_ne_zero _ hb.1) (inv_ne_zero (pow_ne_zero _ hrel.1))
  · intro P
    rw [Risch.G5.K.Place.val_mul'K, placeVal_powK, Risch.G5.K.Place.val_inv'K _ _ (pow_ne_zero _ hrel.1), placeVal_powK,
      hb.2 P, hrel.2 P]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul,
      hEk, zero_sub]
    rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add]
    congr 1
    have hDP : D' P = (c.m : ℤ) * Risch.GC.K.wdivFun inp.C inp.s inp.D P := by
      rw [hD', Risch.GC.K.wdivFun_scaleM,
        show s' = Risch.GC.K.extS (Risch.GC.K.repS inp.s c.rep) c.ext from rfl, Risch.GC.K.wdivFun_extD inp.C (Risch.GC.K.repS inp.s c.rep)
        c.ext inp.D hlen,
        Risch.GC.K.wdivFun_repS_of inp.B inp.mc inp.Bi inp.mci inp.s c.rep inp.D hs hrs]
    rw [hDP, hE']
    simp only [nsmul_eq_mul]
    ring

end Risch.G5.K
