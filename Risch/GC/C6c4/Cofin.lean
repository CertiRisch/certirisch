import Risch.GC.C6c4.GateAt
/-!
# ADR 0065 C6c-4b L4-2, L4-3: `GateAt` is cofinite

Signed statement draft v1 (2026-12-18, sha256 `2e7882e2664a5e94…`; ADR 0065 §28.25), texts verbatim.
-/


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Gate

open CompPoly Risch Risch.GC Risch.AlgC Polynomial
open Risch.GC.C6 (RedData PI rc rcL rPoly IL rcC rcB rcMC IC IB IMC)
open Risch.GC.K (DegOnePrime DegOnePrimeSystem PlaceWK FibreWK WSuppK checkPlaceK)
open Risch.GC.C6c.Ord

local notation "tp" => CPolynomial.toPoly

/-! ## Helpers: finite lists of `K`-polynomials, integral at the `b`-th service prime -/

namespace CofD

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- Every polynomial of `L` is integral at the `b`-th service prime. -/
def IA (Dsys : DegOnePrimeSystem K) (k b : ℕ) (L : List (Poly K)) : Prop :=
  ∀ a ∈ L, (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
    intP (Dsys.find b k) a) = true

lemma IA_append {Dsys : DegOnePrimeSystem K} {k b : ℕ} {L L' : List (Poly K)} :
    IA Dsys k b (L ++ L') ↔ IA Dsys k b L ∧ IA Dsys k b L' := by
  simp only [IA, List.mem_append, or_imp, forall_and]

/-- Finitely many "cofinite once finitely many polynomials are integral" facts combine. -/
lemma exists_IA_all {α : Type} (Dsys : DegOnePrimeSystem K) (k : ℕ) (Q : α → ℕ → Prop) :
    ∀ l : List α, (∀ x ∈ l, ∃ L, ∀ b, IA Dsys k b L → Q x b) → ∃ L, ∀ b, IA Dsys k b L → ∀ x ∈ l, Q x b
  | [], _ => ⟨[], fun _ _ x hx => absurd hx List.not_mem_nil⟩
  | y :: l, h => by
    obtain ⟨L1, h1⟩ := h y List.mem_cons_self
    obtain ⟨L2, h2⟩ := exists_IA_all Dsys k Q l fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨L1 ++ L2, fun b hb x hx => ?_⟩
    rw [IA_append] at hb
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1 b hb.1
    · exact h2 b hb.2 x hx


/-- `μ̄` squarefree at the `b`-th prime. -/
def SqAt (Dsys : DegOnePrimeSystem K) (k : ℕ) (μ : Poly K) (b : ℕ) : Prop :=
  letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
  Squarefree (tp (redP0 (Dsys.find b k) μ))

/-- `μ̄, ν̄` coprime at the `b`-th prime. -/
def CopAt (Dsys : DegOnePrimeSystem K) (k : ℕ) (μ ν : Poly K) (b : ℕ) : Prop :=
  letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
  IsCoprime (tp (redP0 (Dsys.find b k) μ)) (tp (redP0 (Dsys.find b k) ν))

/-- `FibreAt` at the `b`-th prime. -/
def FibAt (Dsys : DegOnePrimeSystem K) (k : ℕ) (C : Curve K) (B : OrderBasis K) (fw : FibreWK K W) (b : ℕ) : Prop :=
  letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
  FibreAt (Dsys.find b k) C B fw

/-- A `BezR` witness: the Bézout inverse over `K` (`exists_bez`) is one polynomial. -/
lemma exists_bezR (Dsys : DegOnePrimeSystem K) (k : ℕ) {μ : Poly K} (hμ : Irreducible (tp μ))
    (hm : (tp μ).Monic) (T : ℕ) (u : List (Poly K)) :
    ∃ L, ∀ b, IA Dsys k b L → (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
      BezR (Dsys.find b k) μ T u) := by
  by_cases hT : sord μ T u < T
  · obtain ⟨c, hc⟩ := exists_bez hμ hm ((Risch.GC.K.sord_spec μ T u).2 hT)
    exact ⟨[c], fun b hb _ => ⟨c, hb c List.mem_cons_self, hc⟩⟩
  · exact ⟨[], fun b _ h => absurd h hT⟩

/-- Squarefreeness of `μ̄` from the `K`-level Bézout pair (`exists_bez_sep`, `squarefree_red`). -/
lemma exists_sqf (Dsys : DegOnePrimeSystem K) (k : ℕ) {μ : Poly K} (hμ : Irreducible (tp μ)) :
    ∃ L, ∀ b, IA Dsys k b L → SqAt Dsys k μ b := by
  obtain ⟨a, c, h⟩ := exists_bez_sep μ hμ
  refine ⟨[μ, a, c], fun b hb => ?_⟩
  let _ : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
  obtain ⟨σ, hR⟩ := Dsys.realizes b k
  have hI : ∀ x ∈ [μ, a, c], x ∈ PI (RedData.ofPrime (Dsys.find b k) hR) := fun x hx =>
    (intP_iff (Dsys.find b k) hR x).1 (hb x hx)
  show Squarefree (tp (redP0 (Dsys.find b k) μ))
  rw [redP0_eq (Dsys.find b k) hR (hI μ (by simp))]
  exact squarefree_red _ μ a c (hI μ (by simp)) (hI a (by simp)) (hI c (by simp)) h

/-- Coprimality of `π̄, ν̄` from the `K`-level Bézout pair (`exists_bez_coprime`, `coprime_red`). -/
lemma exists_cop (Dsys : DegOnePrimeSystem K) (k : ℕ) {μ ν : Poly K} (hμ : Irreducible (tp μ))
    (hν : Irreducible (tp ν)) (hμm : μ.leadingCoeff = 1) (hνm : ν.leadingCoeff = 1) (hne : μ ≠ ν) :
    ∃ L, ∀ b, IA Dsys k b L → CopAt Dsys k μ ν b := by
  obtain ⟨a, c, h⟩ := exists_bez_coprime μ ν hμ hν hμm hνm hne
  refine ⟨[μ, ν, a, c], fun b hb => ?_⟩
  let _ : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
  obtain ⟨σ, hR⟩ := Dsys.realizes b k
  have hI : ∀ x ∈ [μ, ν, a, c], x ∈ PI (RedData.ofPrime (Dsys.find b k) hR) := fun x hx =>
    (intP_iff (Dsys.find b k) hR x).1 (hb x hx)
  show IsCoprime (tp (redP0 (Dsys.find b k) μ)) (tp (redP0 (Dsys.find b k) ν))
  rw [redP0_eq (Dsys.find b k) hR (hI μ (by simp)), redP0_eq (Dsys.find b k) hR (hI ν (by simp))]
  exact coprime_red _ μ ν a c (hI μ (by simp)) (hI ν (by simp)) (hI a (by simp)) (hI c (by simp)) h

/-- The conjuncts of a passing place check that the witnesses need. -/
lemma place_facts {S : IrrCertSystem K W} {C : Curve K} {B : OrderBasis K} {π : Poly K} {w : PlaceWK K W}
    (h : checkPlaceK S C B π w = true) :
    π.leadingCoeff = 1 ∧ w.μ.leadingCoeff = 1 ∧ Irreducible (tp π) ∧ Irreducible (tp w.μ) ∧
      nred w.μ (sevalQ w.μ 1 π [w.α]).head! = 0 := by
  unfold checkPlaceK at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hπ, hμ, hπc, hμc, -, hr, -⟩ := h
  exact ⟨hπ, hμ, S.sound _ _ hπc, S.sound _ _ hμc, hr⟩

lemma monic_of_lc {a : Poly K} (h : a.leadingCoeff = 1) : (tp a).Monic := by
  rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, h]

/-- The witnesses of one place of `FibreAt`. -/
lemma place_wit (Dsys : DegOnePrimeSystem K) (k : ℕ) {S : IrrCertSystem K W} {C : Curve K} {B : OrderBasis K}
    {π : Poly K} {w : PlaceWK K W} (h : checkPlaceK S C B π w = true) :
    ∃ L, ∀ b, IA Dsys k b L → (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
      Squarefree (tp (redP0 (Dsys.find b k) w.μ)) ∧ PlaceBez (Dsys.find b k) C B w ∧
      ∀ l < w.μ.natDegree, ∃ a : Fin (w.μ.natDegree / π.natDegree) → Poly K,
        (∀ i, intP (Dsys.find b k) (a i) = true) ∧
        tp w.μ ∣ X ^ l - ∑ i, (tp (a i)).comp (tp w.α) * X ^ (i : ℕ)) := by
  obtain ⟨hπ1, hμ1, hπi, hμi, hr⟩ := place_facts h
  have hroot := (sevalQ_one_head w.μ π w.α (monic_of_lc hμ1)).1 hr
  obtain ⟨-, hsp⟩ := exists_span w.μ π w.α hμi hπi hroot
  choose A hA using hsp
  obtain ⟨L1, h1⟩ := exists_sqf Dsys k hμi
  set T := max (w.M + 1) (w.ys.length + 1)
  obtain ⟨L2, h2⟩ := exists_bezR Dsys k hμi (monic_of_lc hμ1) T (w.elemSeries C B T w.unif).2
  obtain ⟨L3, h3⟩ := exists_bezR Dsys k hμi (monic_of_lc hμ1) T (w.elemSeries C B T w.unif).1
  refine ⟨L1 ++ L2 ++ L3 ++ (List.range w.μ.natDegree).flatMap (fun l => List.ofFn (A l)), fun b hb => ?_⟩
  simp only [IA_append] at hb
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hb
  refine ⟨h1 b hb1, ⟨h2 b hb2, h3 b hb3⟩, fun l hl => ⟨A l, fun i => hb4 _ ?_, hA l⟩⟩
  exact List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, List.mem_ofFn.2 ⟨i, rfl⟩⟩

lemma lt_of_mem_zip_fibrePairs {r : ℕ} {sep : List (List (Poly K))} {ab : (ℕ × ℕ) × List (Poly K)}
    (h : ab ∈ (Risch.GC.K.fibrePairs r).zip sep) : ab.1.2 < r := by
  have hm := (List.of_mem_zip h).1
  simp only [Risch.GC.K.fibrePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hm
  obtain ⟨i, -, j, ⟨hj, -⟩, he⟩ := hm
  rw [← he]; exact hj

/-- `FibreAt` from finitely many integral polynomials, for a checked fibre. -/
lemma fibre_wit (Dsys : DegOnePrimeSystem K) (k : ℕ) {S : IrrCertSystem K W} {C : Curve K} {B : OrderBasis K}
    {fw : FibreWK K W} (h : Risch.GC.K.checkFibreK S C B fw = true) :
    ∃ L, ∀ b, IA Dsys k b L → FibAt Dsys k C B fw b := by
  rw [checkFibreK_eq] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hpl, -⟩, -⟩, -⟩ := h
  have hpc : ∀ w ∈ fw.places, checkPlaceK S C B fw.π w = true := fun w hw => (hpl w hw).1
  obtain ⟨L1, h1⟩ := exists_IA_all Dsys k (fun w b => letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
      Squarefree (tp (redP0 (Dsys.find b k) w.μ)) ∧ PlaceBez (Dsys.find b k) C B w ∧
      ∀ l < w.μ.natDegree, ∃ a : Fin (w.μ.natDegree / fw.π.natDegree) → Poly K,
        (∀ i, intP (Dsys.find b k) (a i) = true) ∧
        tp w.μ ∣ X ^ l - ∑ i, (tp (a i)).comp (tp w.α) * X ^ (i : ℕ)) fw.places
    (fun w hw => place_wit Dsys k (hpc w hw))
  obtain ⟨L2, h2⟩ := exists_IA_all Dsys k (fun ab b => letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
      BezR (Dsys.find b k) (fw.places.getD ab.1.2 default).μ
      (max ((fw.places.getD ab.1.2 default).M + 1) ((fw.places.getD ab.1.2 default).ys.length + 1))
      ((fw.places.getD ab.1.2 default).elemSeries C B
        (max ((fw.places.getD ab.1.2 default).M + 1) ((fw.places.getD ab.1.2 default).ys.length + 1)) ab.2).1)
    ((Risch.GC.K.fibrePairs fw.places.length).zip fw.sep) (fun ab hab => by
      have hj := lt_of_mem_zip_fibrePairs hab
      have hmem : fw.places.getD ab.1.2 default ∈ fw.places := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      obtain ⟨-, hμ1, -, hμi, -⟩ := place_facts (hpc _ hmem)
      exact exists_bezR Dsys k hμi (monic_of_lc hμ1) _ _)
  refine ⟨L1 ++ L2, fun b hb => ?_⟩
  rw [IA_append] at hb
  let _ : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
  show FibreAt (Dsys.find b k) C B fw
  exact ⟨h1 b hb.1, h2 b hb.2⟩

/-- Every polynomial of the support (what `intSuppC` tests). -/
def suppPolys (s : WSuppK K W) : List (Poly K) :=
  (s.fins ++ [s.inf]).flatMap fun fw =>
    fw.π :: (fw.places.flatMap (fun w => [w.μ, w.α, w.c, w.cinv, w.z0, w.dinv] ++ w.ys ++ w.unif ++ w.resgen) ++
      fw.sep.flatten)

lemma intSuppC_of_IA {Dsys : DegOnePrimeSystem K} {k b : ℕ} [Fact (Dsys.find b k).p.Prime] {s : WSuppK K W}
    (h : IA Dsys k b (suppPolys s)) : intSuppC (Dsys.find b k) s = true := by
  unfold intSuppC intPlace
  simp only [List.all_eq_true, Bool.and_eq_true]
  intro fw hfw
  have hm : ∀ x ∈ fw.π :: (fw.places.flatMap (fun w => [w.μ, w.α, w.c, w.cinv, w.z0, w.dinv] ++ w.ys ++ w.unif ++
      w.resgen) ++ fw.sep.flatten), intP (Dsys.find b k) x = true := fun x hx =>
    h x (List.mem_flatMap.2 ⟨fw, hfw, hx⟩)
  refine ⟨⟨hm _ List.mem_cons_self, fun w hw x hx => hm x (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨w, hw, hx⟩)))⟩, fun u hu x hx => hm x (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatten.2 ⟨u, hu, hx⟩)))⟩

/-- A checked fibre over a curve of positive degree has a place (its sum condition is `n`). -/
lemma exists_place {S : IrrCertSystem K W} {C : Curve K} {B : OrderBasis K} {fw : FibreWK K W}
    (h : Risch.GC.K.checkFibreK S C B fw = true) (hn : 0 < C.n) :
    ∃ w ∈ fw.places, checkPlaceK S C B fw.π w = true := by
  rw [checkFibreK_eq] at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hpl, hsum⟩, -⟩, -⟩ := h
  cases hp : fw.places with
  | nil => rw [hp] at hsum; simp at hsum; omega
  | cons w l => exact ⟨w, List.mem_cons_self, (hpl w (by rw [hp]; exact List.mem_cons_self)).1⟩

end CofD

section Gate

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
/-- **L4-2 `cofinite_intP`** (item 0). Finitely many polynomials over `K` are integral at almost every service
prime (`cofinite_listK` on their coefficients). -/
theorem cofinite_intP (Dsys : DegOnePrimeSystem K) (k : ℕ) (L : List (Poly K)) :
    ∃ b₀, ∀ b, b₀ ≤ b → ∀ a ∈ L,
      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
       intP (Dsys.find b k) a) = true := by
  obtain ⟨b₀, hb⟩ := Risch.G5.K.cofinite_listK Dsys k (Risch.GC.C6.coeffsLK L)
  refine ⟨b₀, fun b hb' a ha => ?_⟩
  let _ : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
  obtain ⟨σ, hR⟩ := Dsys.realizes b k
  show intP (Dsys.find b k) a = true
  rw [intP_iff (Dsys.find b k) hR]
  refine Risch.GC.C6.IL_of_coeffsLK (RedData.ofPrime (Dsys.find b k) hR) (fun r hr => ?_) a ha
  by_cases h0 : r = 0
  · rw [h0]; exact Subring.zero_mem _
  · exact ((RedData.ofPrime (Dsys.find b k) hR).isIn_iff r).1 (hb b hb' r hr h0).1

/-- **New (§28.27 (A)): `goodInfAt_cofinite`.** The support pair reduces well at almost every service prime (as
C6-7a's `goodAt_cofinite` for the accepted pair: finitely many coefficients integral, finitely many leading
coefficients and determinants units, then C5a's `checkMaxAt_red`). -/
theorem goodInfAt_cofinite (Dsys : DegOnePrimeSystem K) (k : ℕ) {C : Curve K} {Bs : OrderBasis K}
    {mcs : MaxCert K} (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) :
    ∃ b₀, ∀ b, b₀ ≤ b →
      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
       goodInfCK (Dsys.find b k) C Bs mcs) = true := by
  classical
  set L : List K := Risch.GC.C6.coeffsLK C.low ++ Risch.GC.C6.coeffsLK Bs.num.flatten ++
    Risch.GC.C6.coeffsLK Bs.den ++ Risch.GC.C6.coeffsMCK mcs ++
    (Bs.den ++ [mcs.p] ++ C.low.filter (· != 0)).map (fun a => (tp a).leadingCoeff) ++
    [(tp (mdet ((List.range C.n).map fun i => (List.range C.n).map fun j => lget (Bs.num.getD j []) i)
      C.n)).leadingCoeff] with hL
  obtain ⟨b₀, hb₀⟩ := Risch.G5.K.cofinite_listK Dsys k L
  refine ⟨b₀, fun b hb => ?_⟩
  have hgood := hb₀ b hb
  letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
  obtain ⟨σ, hR⟩ := Dsys.realizes b k
  set R := Dsys.find b k
  set q := RedData.ofPrime R hR
  have hint : ∀ r ∈ L, r ∈ q.S := fun r hr => by
    by_cases h0 : r = 0
    · rw [h0]; exact q.S.zero_mem
    · exact (q.isIn_iff r).1 (hgood r hr h0).1
  have hsub : ∀ {l : List K}, (∀ r ∈ l, r ∈ L) → ∀ r ∈ l, r ∈ q.S := fun hs r hr => hint r (hs r hr)
  have hC : IC q C := Risch.GC.C6.IL_of_coeffsLK q (hsub fun r hr => by simp [hL, hr])
  have hB : IB q Bs := ⟨Risch.GC.C6.IM_of_flatK q (Risch.GC.C6.IL_of_coeffsLK q (hsub fun r hr => by simp [hL, hr])),
    Risch.GC.C6.IL_of_coeffsLK q (hsub fun r hr => by simp [hL, hr])⟩
  have hmc : IMC q mcs := Risch.GC.C6.IMC_of_coeffsK q (hsub fun r hr => by simp [hL, hr])
  have hmem : ∀ a ∈ (Bs.den ++ [mcs.p] ++ C.low.filter (· != 0)), a ≠ 0 → R.res (tp a).leadingCoeff ≠ 0 :=
    fun a ha ha0 => (hgood _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩)))
      (Risch.GC.C6.lc_neK ha0)).2
  have hlc : Risch.GC.C6.LcUnit q C := fun a ha ha0 => hmem a (by simp [ha, ha0]) ha0
  have hden : ∀ j < C.n, rc q (lget Bs.den j) ≠ 0 := fun j hj => by
    have h0 := Risch.GC.C6.den_ne_of_checkMaxAt (C := C.atInf) hBs hj
    exact Risch.GC.C6.rc_ne_zero q (hmem _ (by simp [Risch.GC.C6.lget_mem_of_neK h0]) h0)
  have hp0 : mcs.p ≠ 0 := Risch.GC.C6.p_ne_of_checkMaxAt hBs
  have hdet : R.res (tp (mdet ((List.range C.n).map fun i => (List.range C.n).map fun j =>
      lget (Bs.num.getD j []) i) C.n)).leadingCoeff ≠ 0 :=
    (hgood _ (List.mem_append_right _ (List.mem_singleton.2 rfl)) (Risch.GC.C6.lc_neK
      (Risch.GC.C6.det_ne_of_checkMaxAt (C := C.atInf) hBs))).2
  have hred := Risch.GC.C6.checkMaxAt_red q (Risch.GC.C6.IC_atInf q hC) hB hmc hden
    (Risch.GC.C6.rc_ne_zero q hdet) hp0 (hmem _ (by simp) hp0) hBs
  rw [← Risch.GC.C6.atInf_rc q hlc] at hred
  have hf : Risch.GC.C6.redRatK R = Risch.GC.C6.redRatG q := rfl
  have hP : Risch.GC.C6.redPK R = Risch.GC.C6.redPG q := by
    funext a; simp only [Risch.GC.C6.redPK, Risch.GC.C6.redPG, hf]
  have hLL : Risch.GC.C6.redLK R = Risch.GC.C6.redLG q := by
    funext l; simp only [Risch.GC.C6.redLK, Risch.GC.C6.redLG, hP]
  have hM : Risch.GC.C6.redMK R = Risch.GC.C6.redMG q := by
    funext m; simp only [Risch.GC.C6.redMK, Risch.GC.C6.redMG, hLL]
  have hM3 : Risch.GC.C6.redM3K R = Risch.GC.C6.redM3G q := by
    funext m; simp only [Risch.GC.C6.redM3K, Risch.GC.C6.redM3G, hM]
  have hBK : Risch.GC.C6.redBK R Bs = some (rcB q Bs) := by
    rw [← Risch.GC.C6.redB_eq q hB]; simp only [Risch.GC.C6.redBK, Risch.GC.C6.redBG, hLL, hM]
  have hMCK : Risch.GC.C6.redMCK R mcs = some (rcMC q mcs) := by
    rw [← Risch.GC.C6.redMC_eq q hmc]; simp only [Risch.GC.C6.redMCK, Risch.GC.C6.redMCG, hLL, hM, hM3, hP]
  have hCK : Risch.GC.C6.redCK R C = some (rcC q C) := by
    rw [Risch.GC.C6c.Gate.GateD.redCK_eq R hR, Risch.GC.C6.redC_eq _ hC]
  show goodInfCK R C Bs mcs = true
  unfold goodInfCK
  rw [hCK, hBK, hMCK]
  exact hred

/-- **L4-3 `gateAt_cofinite` (amended, §28.27 (A)).** `hs` on the support's pair, and `hBs` (the support pair's
`checkMaxAt` over `K`, from which `goodS` is cofinite by `goodInfAt_cofinite`). -/
theorem gateAt_cofinite (Dsys : DegOnePrimeSystem K) (k : ℕ) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K}
    {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) :
    ∃ b₀, ∀ b, b₀ ≤ b →
      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
       GateAt (Dsys.find b k) C B mc Bi mci Bs mcs δ s) := by
  have hn := Risch.GC.C5b.OverK.n_pos_of_accept hA
  -- `π` of every finite fibre: monic irreducible (from one of its places)
  have hπ : ∀ fw ∈ s.fins, fw.π.leadingCoeff = 1 ∧ Irreducible (tp fw.π) := fun fw hfw => by
    obtain ⟨w, -, hw⟩ := Risch.GC.C6c.Gate.CofD.exists_place (hs.fibs fw hfw) hn
    obtain ⟨h1, -, h2, -⟩ := Risch.GC.C6c.Gate.CofD.place_facts hw
    exact ⟨h1, h2⟩
  have t1 : ∀ fw ∈ s.fins, ∃ L, ∀ b, Risch.GC.C6c.Gate.CofD.IA Dsys k b L → Risch.GC.C6c.Gate.CofD.SqAt Dsys k fw.π b :=
    fun fw hfw => Risch.GC.C6c.Gate.CofD.exists_sqf Dsys k (hπ fw hfw).2
  have t2 := Risch.GC.C6c.Gate.CofD.exists_IA_all (α := FibreWK K W) Dsys k (fun fw b => Risch.GC.C6c.Gate.CofD.SqAt Dsys k fw.π b) s.fins t1
  obtain ⟨Lsq, hsq⟩ := t2
  set n := s.fins.length
  have t3 := Risch.GC.C6c.Gate.CofD.exists_IA_all (α := ℕ × ℕ) Dsys k (fun ij b =>
    ij.1 < ij.2 → ij.2 < n → Risch.GC.C6c.Gate.CofD.CopAt Dsys k (s.fins.getD ij.1 default).π (s.fins.getD ij.2 default).π b)
    ((List.range n).flatMap fun i => (List.range n).map (Prod.mk i)) fun ij _ => by
      by_cases hij : ij.1 < ij.2 ∧ ij.2 < n
      · have hi : ij.1 < n := by omega
        have hmi : s.fins.getD ij.1 default ∈ s.fins := by
          rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
        have hmj : s.fins.getD ij.2 default ∈ s.fins := by
          rw [List.getD_eq_getElem _ _ hij.2]; exact List.getElem_mem hij.2
        have hne : (s.fins.getD ij.1 default).π ≠ (s.fins.getD ij.2 default).π := by
          have := hs.dist ij.1 ij.2 hi hij.2 (by omega)
          simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hij.2, List.getD_eq_getElem _ _ hi,
            List.getD_eq_getElem _ _ hij.2] using this
        obtain ⟨L, hL⟩ := Risch.GC.C6c.Gate.CofD.exists_cop Dsys k (hπ _ hmi).2 (hπ _ hmj).2 (hπ _ hmi).1 (hπ _ hmj).1 hne
        exact ⟨L, fun b hb _ _ => hL b hb⟩
      · exact ⟨[], fun b _ h1 h2 => absurd ⟨h1, h2⟩ hij⟩
  obtain ⟨Lcp, hcp⟩ := t3
  have t4 : ∀ fw ∈ s.fins, ∃ L, ∀ b, Risch.GC.C6c.Gate.CofD.IA Dsys k b L → Risch.GC.C6c.Gate.CofD.FibAt Dsys k C B fw b :=
    fun fw hfw => Risch.GC.C6c.Gate.CofD.fibre_wit Dsys k (hs.fibs fw hfw)
  have t5 := Risch.GC.C6c.Gate.CofD.exists_IA_all (α := FibreWK K W) Dsys k (fun fw b => Risch.GC.C6c.Gate.CofD.FibAt Dsys k C B fw b) s.fins t4
  obtain ⟨Lf, hf⟩ := t5
  obtain ⟨Li, hi⟩ := Risch.GC.C6c.Gate.CofD.fibre_wit Dsys k (W := W) hs.fibInf
  obtain ⟨b1, hb1⟩ := Risch.GC.C6c.Gate.cofinite_intP Dsys k (Risch.GC.C6c.Gate.CofD.suppPolys s ++ Lsq ++ Lcp ++ Lf ++ Li)
  obtain ⟨b2, hb2⟩ := Risch.GC.C6.goodAt_cofinite Dsys k hA
  obtain ⟨b4, hb4⟩ := goodInfAt_cofinite Dsys k hBs
  obtain ⟨b3, hb3⟩ := Risch.G5.K.cofinite_listK Dsys k (C.low.map fun a => (tp a).leadingCoeff)
  refine ⟨max (max (max b1 b2) b4) (max b3 C.n), fun b hb => ?_⟩
  have hIA : Risch.GC.C6c.Gate.CofD.IA Dsys k b (Risch.GC.C6c.Gate.CofD.suppPolys s ++ Lsq ++ Lcp ++ Lf ++ Li) := hb1 b (by omega)
  simp only [Risch.GC.C6c.Gate.CofD.IA_append] at hIA
  obtain ⟨⟨⟨⟨hIs, hIsq⟩, hIcp⟩, hIf⟩, hIi⟩ := hIA
  have hg := hb2 b (by omega)
  let _ : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
  simp only [Risch.GC.C6.goodAt, Bool.and_eq_true, bne_iff_ne, ne_eq] at hg
  show GateAt (Dsys.find b k) C B mc Bi mci Bs mcs δ s
  have hgt := Dsys.gt b k
  refine ⟨hg.1, ?_, hg.2, hb4 b (by omega), fun a ha ha0 => (hb3 b (by omega) _ (List.mem_map.2 ⟨a, ha, rfl⟩)
    (Risch.GC.C6.lc_neK ha0)).2, Risch.GC.C6c.Gate.CofD.intSuppC_of_IA hIs, fun fw hfw => hsq b hIsq fw hfw,
    fun i j hij hj => hcp b hIcp (i, j) (List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega),
      List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩) hij hj, fun fw hfw => hf b hIf fw hfw, hi b hIi⟩
  rw [Nat.mod_eq_of_lt (by omega)]; omega

end Gate

end Risch.GC.C6c.Gate
