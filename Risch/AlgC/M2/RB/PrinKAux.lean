import Risch.AlgC.M2.RB.PrinKRep
import Risch.AlgC.M1.PrinFwd

/-!
# ADR 0058 part B, B3: helpers for `prinOfK`'s completeness (M2-S11K)

`PowCtx C`: `prinOfK`'s coordinates (`powBK`, `mcPowK`) are a basis of the integral closure, and `C` is
superelliptic with `gcd(n, deg f) = 1`, a Bézout pair, `deg f ≥ 2` (`PowCtx.of_bc`: on a base-changed
`superM1` curve). Then milestone 1's `PrinVal`, `PrinInf` and the clearing lemma over `K`:
`clearExp` clears (`clearExpK_ge`, `tWK_eq`), `δ`'s value at a listed place (`val_piPow_listedK`), one
place at infinity (`inf_len_oneK`), the degree bounds are the value at infinity (`degBnd_iffK`), and
`δ·a` has coordinates within them (`exists_clearedK`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {S : IrrCertSystem K W}

/-- `prinOfK`'s context on a curve over `K`. -/
structure PowCtx (C : Curve K) [Fact (Irreducible C.toPolyK)] : Prop where
  hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowK C)
  hspan : (powBK C.n).span C = (integralClosure (Polynomial K) (FF C)).toSubmodule
  ex : ∃ f : Poly K, Risch.GC.K.superF C = some f ∧ 2 ≤ f.natDegree ∧ Nat.gcd C.n f.natDegree = 1 ∧
    f.natDegree ≤ C.n * C.infExp ∧
    ∃ gw : Risch.GC.K.GoodWK K, gw.s * f + gw.t * CPolynomial.derivative f = 1

lemma PowCtx.of_bc (C₀ : Curve) [Fact (Irreducible C₀.toPolyK)]
    [Fact (Irreducible (C₀.baseChange K).toPolyK)] (hS : M1.superM1 C₀ = true) :
    PowCtx (C₀.baseChange K) := by
  obtain ⟨f, hf, -, hd2, hgcd, hdk, gw, hgw⟩ := bcCurve_facts (K := K) C₀ hS
  exact ⟨prinK_basisFacts C₀ hS, prinK_span C₀ hS,
    ⟨f, hf, hd2, hgcd, by rw [infExp_bc]; exact hdk, gw, hgw⟩⟩

/-- `prinOfK`'s clearing exponents. -/
def aexpOfK (s : Risch.GC.K.WSuppK K W) (mD : Mults) : List ℕ :=
  (s.fins.zip mD.fin).map fun fd => clearExpK fd.1 fd.2

omit [CharZero K] in
variable [PerfectField K] in
lemma aexpOfK_length {s : Risch.GC.K.WSuppK K W} {mD : Mults} (hm : Risch.GC.K.checkMults s mD = true) :
    (aexpOfK s mD).length = s.fins.length := by
  obtain ⟨h1, -, -⟩ := Risch.GC.K.checkMults_spec hm
  simp [aexpOfK, h1]

omit [CharZero K] in
variable [PerfectField K] in
lemma aexpOfK_getD {s : Risch.GC.K.WSuppK K W} {mD : Mults} (hm : Risch.GC.K.checkMults s mD = true)
    (k : ℕ) (hk : k < s.fins.length) :
    (aexpOfK s mD).getD k 0 = clearExpK s.fins[k] (mD.fin.getD k []) := by
  obtain ⟨h1, -, -⟩ := Risch.GC.K.checkMults_spec hm
  rw [List.getD_eq_getElem _ _ (by rw [aexpOfK_length hm]; exact hk),
    List.getD_eq_getElem _ _ (by omega : k < mD.fin.length)]
  simp [aexpOfK]

omit [CharZero K] in
/-- **The clearing exponent clears.** -/
lemma clearExpK_ge (fw : Risch.GC.K.FibreWK K W) (ds : List ℤ) (wd : Risch.GC.K.PlaceWK K W × ℤ)
    (hwd : wd ∈ fw.places.zip ds) (he : 1 ≤ wd.1.e) : 0 ≤ wd.2 + (wd.1.e : ℤ) * clearExpK fw ds := by
  have h := (M1.le_foldl_max' (fw.places.zip ds)
    (fun wd => (((wd.1.e : ℤ) - 1 - wd.2) / (wd.1.e : ℤ)).toNat) 0).2 wd hwd
  rw [← List.foldl_map] at h
  change _ ≤ clearExpK fw ds at h
  set e : ℤ := (wd.1.e : ℤ) with hedef
  have he' : 0 < e := by rw [hedef]; exact_mod_cast he
  have hq := Int.self_le_toNat ((e - 1 - wd.2) / e)
  have hqA : (e - 1 - wd.2) / e ≤ (clearExpK fw ds : ℤ) := hq.trans (by exact_mod_cast h)
  have hdiv := Int.mul_ediv_add_emod (e - 1 - wd.2) e
  have hmod := Int.emod_lt_of_pos (e - 1 - wd.2) he'
  have : e * ((e - 1 - wd.2) / e) ≤ e * (clearExpK fw ds : ℤ) := mul_le_mul_of_nonneg_left hqA he'.le
  linarith

section Supp
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
  {Bi : OrderBasis K} {mci : MaxCert K} {s : Risch.GC.K.WSuppK K W}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

omit [CharZero K] in
variable [PerfectField K] [Algebra.IsSeparable (RatFunc K) (FF C)] in
lemma tWK_eq (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (mD : Mults)
    (hm : Risch.GC.K.checkMults s mD = true)
    (k : ℕ) (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length) :
    (tWK s mD k i : ℤ) = (((s.fins[k].places[i]).e * (aexpOfK s mD).getD k 0 : ℕ) : ℤ) +
      (mD.fin.getD k []).getD i 0 := by
  obtain ⟨-, h2, -⟩ := Risch.GC.K.checkMults_spec hm
  have pcw := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec (hs.fibs _ (List.getElem_mem hk))).1 _
    (List.getElem_mem hi))
  have hdl := h2 k hk
  have hmem : (s.fins[k].places[i], (mD.fin.getD k []).getD i 0) ∈ s.fins[k].places.zip (mD.fin.getD k []) := by
    refine List.mem_iff_getElem.2 ⟨i, by rw [List.length_zip, hdl]; omega, ?_⟩
    rw [List.getElem_zip, List.getD_eq_getElem _ _ (by omega : i < (mD.fin.getD k []).length)]
  have hge := clearExpK_ge s.fins[k] (mD.fin.getD k []) _ hmem pcw.e_pos
  simp only at hge
  rw [tWK, aexpOfK_getD hm k hk, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hi]
  have h0 : (0 : ℤ) ≤ ((clearExpK s.fins[k] (mD.fin.getD k []) * (s.fins[k].places[i]).e : ℕ) : ℤ) +
      (mD.fin.getD k []).getD i 0 := by push_cast; linarith
  rw [Int.toNat_of_nonneg h0]
  push_cast; ring

omit [CharZero K] in
variable [PerfectField K] [Algebra.IsSeparable (RatFunc K) (FF C)] in
/-- **`δ`'s valuation at a listed place.** -/
lemma val_piPow_listedK (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (k : ℕ) (hk : k < s.fins.length)
    (i : ℕ) (hi : i < s.fins[k].places.length) (aexp : List ℕ) (hlen : aexp.length = s.fins.length)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (hv : Risch.GC.K.PlaceIs C (s.fins[k].places[i]) v.asIdeal) :
    Risch.GC.K.Place.val C (.inl v) (ιA (tp (piPow (s.fins.map (·.π)) aexp))) =
      WithZero.exp (-(((s.fins[k].places[i]).e * aexp.getD k 0 : ℕ) : ℤ)) := by
  have hfw := hs.fibs _ (List.getElem_mem hk)
  have hw := (Risch.GC.K.checkFibre_spec hfw).1 _ (List.getElem_mem hi)
  have pcw := Risch.GC.K.placeCheck_of hw
  have : Fact (Irreducible (tp (s.fins[k].places[i]).μ)) := ⟨S.sound _ _ pcw.μIrr⟩
  obtain ⟨v0, ε, hε, -, huniq, hbr⟩ := Risch.GC.K.val_bridge_of C B mc hs.fin s.fins[k] hfw ⟨i, hi⟩
  have hvv : v = v0 := (huniq v).1 hv
  subst hvv
  have hεw : Risch.GC.K.IsExpansion C (s.fins[k].places[i]) (RingEquiv.refl _) ε := hε
  have hδo := order_rhoW_piPowK s.fins aexp hlen k hk pcw (pi_coprimeK hs k hk)
  refine M1.val_eq_of_bridge _ ?_ (hbr _)
  rw [Risch.GC.K.eps_algebraMap hεw, Risch.GC.K.orderTop_ofPS hδo]

omit [CharZero K] in
variable [Algebra.IsSeparable (RatFunc K) (FF C)] in
lemma val_a_eqK (mD : Mults) (E : Risch.GC.K.Divisor C) (a : FF C)
    (hE : ⇑E = Risch.GC.K.wdivFun C s mD) (ha : Risch.GC.K.PrincipalRel C E 0 a) (P : Risch.GC.K.Place C) :
    Risch.GC.K.Place.val C P a = WithZero.exp (-Risch.GC.K.wdivFun C s mD P) := by
  rw [ha.2 P, ← hE]; simp

lemma vecL_ne_zero_iffK (u : List (Poly K)) (h : Risch.GC.K.vecL (powBK C.n) C u ≠ 0) :
    ∃ k < C.n, lget u k ≠ 0 := by
  by_contra hno
  push Not at hno
  apply h
  rw [Risch.GC.K.vecL_powB]
  exact Finset.sum_eq_zero fun k hk => by
    rw [hno k (Finset.mem_range.1 hk), CPolynomial.toPoly_zero, map_zero, zero_mul]

/-- **Exactly one place is listed at infinity.** -/
theorem inf_len_oneK (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hc : PowCtx C) :
    s.inf.places.length = 1 := by
  obtain ⟨f, hf, -, hgcd, -, gw, hgw⟩ := hc.ex
  obtain ⟨hpl, hsum, -⟩ := Risch.GC.K.checkFibre_spec hs.fibInf
  have hn2 : 2 ≤ C.n := Risch.G5.K.two_le_n_of_superFK hf
  have hπ : s.inf.π.natDegree = 1 := by
    rw [hs.piInf, CPolynomial.natDegree_toPoly, pXK, CPolynomial.X_toPoly, natDegree_X]
  have hterm : ∀ w ∈ s.inf.places, C.n ≤ w.e * (w.μ.natDegree / s.inf.π.natDegree) := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    rw [Risch.G5.K.inf_e_eq_n_of C f hf gw hgw hgcd hs i hi, hπ, Nat.div_one]
    have pc := Risch.GC.K.placeCheck_of (hpl _ hw)
    have hirr := S.sound _ _ pc.μIrr
    have hd : 1 ≤ (s.inf.places[i]).μ.natDegree := by
      rw [CPolynomial.natDegree_toPoly]
      exact Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
    nlinarith
  have hn : C.atInf.n = C.n := rfl
  rw [hn] at hsum
  have hge : s.inf.places.length * C.n ≤ C.n := by
    calc s.inf.places.length * C.n = (s.inf.places.map fun _ => C.n).sum := by
          simp [List.sum_replicate, List.map_const']
      _ ≤ _ := List.sum_le_sum fun w hw => hterm w hw
      _ = C.n := hsum
  rcases Nat.lt_or_ge s.inf.places.length 1 with h0 | h1
  · have hnil : s.inf.places = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hsum; simp at hsum; omega
  · have : s.inf.places.length ≤ 1 := by
      by_contra hc; push Not at hc; nlinarith
    omega

/-- **The degree bounds are the value at infinity.** -/
theorem degBnd_iffK (hc : PowCtx C) (w : Risch.GC.K.InfPlace C) (δ : Poly K) (hδ : tp δ ≠ 0)
    (u : List (Poly K)) (hu : ∃ k < C.n, lget u k ≠ 0) (dinf : ℤ) :
    Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL (powBK C.n) C u / ιA (tp δ)) ≤ WithZero.exp (-dinf) ↔
      ∀ k < C.n, lget u k ≠ 0 → ((lget u k).natDegree : ℤ) ≤
        M1.degBnd C.n ((Risch.GC.K.superF C).getD 0).natDegree δ.natDegree dinf k := by
  obtain ⟨f, hf, -, hgcd, -, gw, hgw⟩ := hc.ex
  have hn0 : 0 < C.n := by have := Risch.G5.K.two_le_n_of_superFK hf; omega
  obtain ⟨k₀, hk₀, hk₀0, hmax, hvv⟩ := vInf_vecL f hf hgcd gw hgw w u hu
  have hvd := vInf_poly f hf hgcd gw hgw w (tp δ) hδ
  rw [← Risch.G5.K.vInf_applyK, map_div₀, hvv, hvd, ← WithZero.exp_sub, WithZero.exp_le_exp, hf,
    Option.getD_some, ← CPolynomial.natDegree_toPoly]
  have hdb : ∀ k, (((lget u k).natDegree : ℤ) ≤ M1.degBnd C.n f.natDegree δ.natDegree dinf k ↔
      ((C.n * (lget u k).natDegree + f.natDegree * k : ℕ) : ℤ) ≤ C.n * δ.natDegree - dinf) := by
    intro k
    rw [M1.degBnd, Int.le_ediv_iff_mul_le (by exact_mod_cast hn0)]
    push_cast; constructor <;> intro h <;> linarith
  simp only [hdb]
  constructor
  · intro h k hk hk0
    have := hmax k hk hk0
    have : ((C.n * (lget u k).natDegree + f.natDegree * k : ℕ) : ℤ) ≤
        ((C.n * (lget u k₀).natDegree + f.natDegree * k₀ : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h ⊢
    linarith
  · intro h
    have := h k₀ hk₀ hk₀0
    push_cast at this ⊢
    linarith

/-- The support's place at infinity is the infinite place. -/
lemma inf_setupK (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hc : PowCtx C)
    (hi0 : 0 < s.inf.places.length) :
    ∃ w : Risch.GC.K.InfPlace C, (∀ w' : Risch.GC.K.InfPlace C, w' = w) ∧
      Risch.GC.K.PlaceIs C.atInf (s.inf.places[0]) w.1.asIdeal := by
  obtain ⟨f, hf, -, hgcd, -, gw, hgw⟩ := hc.ex
  obtain ⟨w, -, -, -, huniq, -⟩ :=
    Risch.GC.K.val_bridge_inf_of C Bi mci hs.inf s.inf hs.piInf hs.fibInf ⟨0, hi0⟩
  exact ⟨w, fun w' => Risch.G5.K.infPlace_uniqueK C f hf hgcd gw hgw w' w, (huniq w).2 rfl⟩

/-- **Clearing a principal divisor:** `δ·a` has coordinates within the degree bounds. -/
theorem exists_clearedK (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hc : PowCtx C) (mD : Mults)
    (hm : Risch.GC.K.checkMults s mD = true) (E : Risch.GC.K.Divisor C) (a : FF C)
    (hE : ⇑E = Risch.GC.K.wdivFun C s mD) (ha : Risch.GC.K.PrincipalRel C E 0 a) :
    ∃ u0 : List (Poly K), Risch.GC.K.vecL (powBK C.n) C u0 = ιA (tp (piPow (s.fins.map (·.π)) (aexpOfK s mD))) * a ∧
      ∀ k < C.n, tp (lget u0 k) ≠ 0 → ((tp (lget u0 k)).natDegree : ℤ) ≤
        M1.degBnd C.n ((Risch.GC.K.superF C).getD 0).natDegree
          (piPow (s.fins.map (·.π)) (aexpOfK s mD)).natDegree (mD.inf.getD 0 0) k := by
  classical
  set δ := piPow (s.fins.map (·.π)) (aexpOfK s mD) with hδdef
  set dinf := mD.inf.getD 0 0 with hdinf
  have hlenA := aexpOfK_length hm
  have hδ : tp δ ≠ 0 := Risch.GC.K.toPoly_piPow_ne_zero hs.fin s.fins hs.fibs _
  have hδA : ιA (tp δ) ≠ 0 := fun h => hδ (Risch.GC.K.algebraMap_injective C (h.trans (map_zero _).symm))
  set z0 := ιA (tp δ) * a with hz0
  have hz00 : z0 ≠ 0 := mul_ne_zero hδA ha.1
  have hint : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C), v.valuation (FF C) z0 ≤ 1 := by
    intro v
    rw [hz0, Valuation.map_mul]
    by_cases hn : ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,
        Risch.GC.K.PlaceIs C (s.fins[k].places[i]) v.asIdeal
    · obtain ⟨k, hk, i, hi, hv⟩ := hn
      have h1 := val_piPow_listedK hs k hk i hi (aexpOfK s mD) hlenA v hv
      have h2 := val_a_eqK mD E a hE ha (.inl v)
      rw [Risch.GC.K.wdivFun_inl_of C hs hm k hk i hi v hv] at h2
      have h3 := tWK_eq hs mD hm k hk i hi
      simp only [Risch.GC.K.Place.val] at h1 h2
      rw [h1, h2, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    · have hun : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ¬ Risch.GC.K.PlaceIs C w v.asIdeal := by
        intro fw hfw w hw hP
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfw
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        exact hn ⟨k, hk, i, hi, hP⟩
      have h2 := val_a_eqK mD E a hE ha (.inl v)
      rw [Risch.GC.K.wdivFun_inl_zero C v hun] at h2
      simp only [Risch.GC.K.Place.val, neg_zero, WithZero.exp_zero] at h2
      rw [h2, mul_one]
      exact Risch.GC.K.val_poly_le_one v _
  have hzint : z0 ∈ integralClosure (Polynomial K) (FF C) := by
    obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF C) z0 hint
    rw [← hy]; exact y.2
  obtain ⟨u0, -, hu0⟩ := Risch.GC.K.exists_coords_of hc.hmax hc.hspan z0 hzint
  have hu0ne := vecL_ne_zero_iffK u0 (by rw [hu0]; exact hz00)
  have hi0 : 0 < s.inf.places.length := by rw [inf_len_oneK hs hc]; exact Nat.one_pos
  obtain ⟨w, -, hPw⟩ := inf_setupK hs hc hi0
  have hdeg := (degBnd_iffK hc w δ hδ u0 hu0ne dinf).1 (by
    rw [hu0, hz0, mul_div_cancel_left₀ _ hδA, val_a_eqK mD E a hE ha,
      Risch.GC.K.wdivFun_inr_of C hs hm 0 hi0 w hPw])
  refine ⟨u0, hu0, fun k hk h0 => ?_⟩
  rw [← CPolynomial.natDegree_toPoly]
  exact hdeg k hk fun h => h0 (by rw [h, CPolynomial.toPoly_zero])

end Supp

end Risch.AlgC.M2
