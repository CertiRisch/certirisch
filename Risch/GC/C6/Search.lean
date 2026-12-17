import Risch.GC.C6.Prime
import Risch.GC.C5.RedGood

/-!
# ADR 0065 C6-7a: S1–S3 (§22.2, with D-C67a-2 as amended in §22.6)

* **S1 `goodRedCK_of_units`**: integral data and unit leading coefficients give good reduction (C5a-S1 through the
  generic chain at `RedData.ofPrime`).
* **D3 `goodAt`**, **S2 `goodAt_cofinite`**: good at all but finitely many of the service's primes (`cofinite`).
* **D4 `primeSearchCK := Nat.find (exists_goodAt …)`**, **S3 `primeSearchCK_spec`**: the result is good and least.
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Risch.GC.K

namespace Risch.GC.C6

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K]

/-! ## Coefficient lists (C5a's `coeffsL`, `coeffsMC`, over `K`) -/

def coeffsLK (l : List (Poly K)) : List K := l.flatMap fun a => (List.range (a.natDegree + 1)).map a.coeff
def coeffsMCK (c : MaxCert K) : List K :=
  coeffsLK (c.one ++ c.m.flatten.flatten ++ [c.p, c.a, c.a₂, c.w, c.al', c.be', c.s, c.t] ++ c.U.flatten ++
    c.V.flatten ++ c.Vi.flatten ++ c.d ++ c.g ++ c.h ++ c.al ++ c.be ++ c.ch.flatten.flatten ++
    c.chW.flatten.flatten.flatten ++ c.Cw.flatten.flatten ++ c.Psi.flatten ++ c.R.flatten)

section Generic

variable {Fk : Type} [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

lemma coeff_mem_coeffsLK {l : List (Poly K)} {a : Poly K} (ha : a ∈ l) {i : ℕ} (hi : i ≤ a.natDegree) :
    a.coeff i ∈ coeffsLK l :=
  List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩⟩

lemma IL_of_coeffsLK {l : List (Poly K)} (h : ∀ r ∈ coeffsLK l, r ∈ q.S) : IL q l := by
  intro a ha
  refine mem_PI_of_coeff q fun i => ?_
  rw [← CPolynomial.coeff_toPoly]
  by_cases hi : i ≤ a.natDegree
  · exact h _ (coeff_mem_coeffsLK ha hi)
  · rw [CPolynomial.coeff_toPoly, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [← CPolynomial.natDegree_toPoly]; omega)]
    exact q.S.zero_mem

lemma IL_subK {l L : List (Poly K)} (h : IL q L) (hs : ∀ x ∈ l, x ∈ L) : IL q l := fun x hx => h x (hs x hx)

lemma IM_of_flatK {A : Mat K} (h : IL q A.flatten) : IM q A := fun r hr x hx => h x (List.mem_flatten.2 ⟨r, hr, hx⟩)

lemma I3_of_flatK {T : List (Mat K)} (h : IL q T.flatten.flatten) : I3 q T := fun A hA =>
  IM_of_flatK q fun x hx => by
    obtain ⟨r, hr, hx⟩ := List.mem_flatten.1 hx
    exact h x (List.mem_flatten.2 ⟨r, List.mem_flatten.2 ⟨A, hA, hr⟩, hx⟩)

lemma IMC_of_coeffsK {c : MaxCert K} (h : ∀ r ∈ coeffsMCK c, r ∈ q.S) : IMC q c := by
  unfold coeffsMCK at h
  have hL := IL_of_coeffsLK q h
  have s : ∀ {l : List (Poly K)}, (∀ x ∈ l, x ∈ c.one ++ c.m.flatten.flatten ++ [c.p, c.a, c.a₂, c.w, c.al', c.be',
      c.s, c.t] ++ c.U.flatten ++ c.V.flatten ++ c.Vi.flatten ++ c.d ++ c.g ++ c.h ++ c.al ++ c.be ++
      c.ch.flatten.flatten ++ c.chW.flatten.flatten.flatten ++ c.Cw.flatten.flatten ++ c.Psi.flatten ++ c.R.flatten) →
      IL q l := fun hs => IL_subK q hL hs
  have e : ∀ x, x ∈ [c.p, c.a, c.a₂, c.w, c.al', c.be', c.s, c.t] → x ∈ PI q := fun x hx =>
    hL x (by simp only [List.mem_append, hx, true_or, or_true])
  refine ⟨s fun x hx => ?_, I3_of_flatK q (s fun x hx => ?_), e _ (by simp), e _ (by simp), e _ (by simp),
    e _ (by simp), e _ (by simp), e _ (by simp), e _ (by simp), e _ (by simp), IM_of_flatK q (s fun x hx => ?_),
    IM_of_flatK q (s fun x hx => ?_), IM_of_flatK q (s fun x hx => ?_), s fun x hx => ?_, s fun x hx => ?_,
    s fun x hx => ?_, s fun x hx => ?_, s fun x hx => ?_, I3_of_flatK q (s fun x hx => ?_), fun T hT => ?_,
    I3_of_flatK q (s fun x hx => ?_), IM_of_flatK q (s fun x hx => ?_), IM_of_flatK q (s fun x hx => ?_)⟩
  all_goals first
    | simp only [List.mem_append, hx, true_or, or_true]
    | exact I3_of_flatK q (s fun x hx => by
        have : x ∈ c.chW.flatten.flatten.flatten := by
          obtain ⟨r, hr, hx⟩ := List.mem_flatten.1 hx
          obtain ⟨A, hA, hr⟩ := List.mem_flatten.1 hr
          exact List.mem_flatten.2 ⟨r, List.mem_flatten.2 ⟨A, List.mem_flatten.2 ⟨T, hT, hA⟩, hr⟩, hx⟩
        simp only [List.mem_append, this, true_or, or_true])

end Generic

/-! ## Facts a passing certificate gives -/

lemma lget_mem_of_neK {u : List (Poly K)} {j : ℕ} (h : lget u j ≠ 0) : lget u j ∈ u := by
  rw [lget, List.getD_eq_getElem?_getD] at h ⊢
  cases hx : u[j]? with
  | none => rw [hx] at h; exact absurd rfl h
  | some x => rw [Option.getD_some]; exact List.mem_of_getElem? hx

lemma den_ne_of_checkMaxAt {C : Curve K} {B : OrderBasis K} {c : MaxCert K} (hM : checkMaxAt C B c = true)
    {j : ℕ} (hj : j < C.n) : lget B.den j ≠ 0 := by
  simp only [checkMaxAt, Bool.and_eq_true] at hM
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hdj⟩, -⟩, -⟩, -⟩, -⟩, -, -⟩ := hM
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne] at hdj
  exact (hdj j hj).1

lemma p_ne_of_checkMaxAt {C : Curve K} {B : OrderBasis K} {c : MaxCert K} (hM : checkMaxAt C B c = true) :
    c.p ≠ 0 := by
  simp only [checkMaxAt, Bool.and_eq_true] at hM
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hst⟩, -⟩, -⟩, -⟩⟩, -, -⟩ := hM
  rintro h0
  have := congrArg CPolynomial.toPoly (beq_iff_eq.1 hst)
  simp [h0, CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.derivative_toPoly] at this

/-! ## S1 -/

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]}

/-- Every datum is `R`-integral (C5a's `IC ∧ IB ∧ IMC` at `RedData.ofPrime`). -/
def AllInt (hR : R.Realizes σ) (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) : Prop :=
  IC (RedData.ofPrime R hR) C ∧ IB (RedData.ofPrime R hR) B ∧ IMC (RedData.ofPrime R hR) mc ∧
    IB (RedData.ofPrime R hR) Bi ∧ IMC (RedData.ofPrime R hR) mci

/-- **C6-7a-S1.** -/
theorem goodRedCK_of_units (hR : R.Realizes σ) {C : Curve K} {B Bi : OrderBasis K} {mc mci : MaxCert K}
    {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hI : AllInt R hR C B mc Bi mci)
    (hU : ∀ a ∈ (B.den ++ Bi.den ++ [mc.p, mci.p, mc.w] ++ C.low.filter (· != 0)), a ≠ 0 →
      R.res (CPolynomial.toPoly a).leadingCoeff ≠ 0)
    (hdet : R.res (CPolynomial.toPoly (mdet ((List.range C.n).map fun i => (List.range C.n).map fun j =>
      lget (B.num.getD j []) i) C.n)).leadingCoeff ≠ 0)
    (hdetI : R.res (CPolynomial.toPoly (mdet ((List.range C.n).map fun i => (List.range C.n).map fun j =>
      lget (Bi.num.getD j []) i) C.n)).leadingCoeff ≠ 0) :
    goodRedCK R C B mc Bi mci δ = true := by
  rw [goodRedCK_eq_G R hR]
  set q := RedData.ofPrime R hR
  obtain ⟨hC, hB, hmc, hBi, hmci⟩ := hI
  have hA' := hA
  simp only [Risch.GC.AC.checkAccept, checkMax, Bool.and_eq_true] at hA'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, -⟩, hw0⟩, hMI⟩, hX⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hA'
  have hmem : ∀ a, a ∈ (B.den ++ Bi.den ++ [mc.p, mci.p, mc.w] ++ C.low.filter (· != 0)) →
      a ≠ 0 → q.ρ (tp a).leadingCoeff ≠ 0 := hU
  have hlc : LcUnit q C := fun a ha ha0 => hmem a (by simp [ha, ha0]) ha0
  have hden : ∀ j < C.n, rc q (lget B.den j) ≠ 0 := fun j hj => by
    have h0 := den_ne_of_checkMaxAt hM hj
    exact rc_ne_zero q (hmem _ (by simp [lget_mem_of_neK h0]) h0)
  have hdenI : ∀ j < C.n, rc q (lget Bi.den j) ≠ 0 := fun j hj => by
    have h0 := den_ne_of_checkMaxAt (C := C.atInf) hMI hj
    exact rc_ne_zero q (hmem _ (by simp [lget_mem_of_neK h0]) h0)
  have hp0 := p_ne_of_checkMaxAt hM
  have hpI0 : mci.p ≠ 0 := p_ne_of_checkMaxAt hMI
  have hw : mc.w ≠ 0 := by simpa using hw0
  have hgood := checkAccept_red q hC hlc hB hBi hmc hmci hden hdenI (rc_ne_zero q hdet) (rc_ne_zero q hdetI)
    (hmem _ (by simp) hp0) (hmem _ (by simp) hpI0) (rc_ne_zero q (hmem _ (by simp) hw)) hA
  simp only [goodRedCG, redC_eq q hC, redB_eq q hB, redMC_eq q hmc, redB_eq q hBi, redMC_eq q hmci]
  exact hgood

lemma det_ne_of_checkMaxAt {C : Curve K} {B : OrderBasis K} {c : MaxCert K} (hM : checkMaxAt C B c = true) :
    mdet ((List.range C.n).map fun i => (List.range C.n).map fun j => lget (B.num.getD j []) i) C.n ≠ 0 := by
  simp only [checkMaxAt, Bool.and_eq_true] at hM
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hdet'⟩, -⟩, -⟩, -⟩, -, -⟩ := hM
  simpa using hdet'

lemma lc_neK {a : Poly K} (h : a ≠ 0) : (tp a).leadingCoeff ≠ 0 := by
  rw [Ne, Polynomial.leadingCoeff_eq_zero]
  intro h0; exact h (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))

/-! ## D3, S2 -/

/-- **C6-7a-D3.** -/
def goodAt (D : DegOnePrimeSystem K) (m : ℕ) (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (δ : List ℤ) (b : ℕ) : Bool :=
  haveI : Fact (D.find b m).p.Prime := ⟨D.prime b m⟩
  (D.find b m).p != 2 && goodRedCK (D.find b m) C B mc Bi mci δ

/-- The data's coefficients and the units' leading coefficients (what `cofinite` is applied to). -/
noncomputable def goodList (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) : List K :=
  coeffsLK C.low ++ coeffsLK B.num.flatten ++ coeffsLK B.den ++ coeffsMCK mc ++ coeffsLK Bi.num.flatten ++
    coeffsLK Bi.den ++ coeffsMCK mci ++
    (B.den ++ Bi.den ++ [mc.p, mci.p, mc.w] ++ C.low.filter (· != 0)).map (fun a => (tp a).leadingCoeff) ++
    [(tp (mdet ((List.range C.n).map fun i => (List.range C.n).map fun j => lget (B.num.getD j []) i) C.n)).leadingCoeff,
     (tp (mdet ((List.range C.n).map fun i => (List.range C.n).map fun j => lget (Bi.num.getD j []) i) C.n)).leadingCoeff]

/-- **C6-7a-S2.** -/
theorem goodAt_cofinite [CharZero K] (D : DegOnePrimeSystem K) (m : ℕ) {C : Curve K} {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    ∃ b₀, ∀ b, b₀ ≤ b → goodAt D m C B mc Bi mci δ b = true := by
  obtain ⟨b₀, hb₀⟩ := Risch.G5.K.cofinite_listK D m (goodList C B mc Bi mci)
  refine ⟨max b₀ 2, fun b hb => ?_⟩
  have hgood := hb₀ b (le_of_max_le_left hb)
  have hp2 : (D.find b m).p ≠ 2 := by have := D.gt b m; have := le_of_max_le_right hb; omega
  haveI : Fact (D.find b m).p.Prime := ⟨D.prime b m⟩
  obtain ⟨σ, hR⟩ := D.realizes b m
  set R := D.find b m
  set q := RedData.ofPrime R hR
  have hint : ∀ r ∈ goodList C B mc Bi mci, r ∈ q.S := fun r hr => by
    by_cases h0 : r = 0
    · rw [h0]; exact q.S.zero_mem
    · exact (q.isIn_iff r).1 (hgood r hr h0).1
  have hsub : ∀ {l : List K}, (∀ r ∈ l, r ∈ goodList C B mc Bi mci) → ∀ r ∈ l, r ∈ q.S :=
    fun hs r hr => hint r (hs r hr)
  have hI : AllInt R hR C B mc Bi mci := by
    refine ⟨IL_of_coeffsLK q (hsub fun r hr => by simp [goodList, hr]),
      ⟨IM_of_flatK q (IL_of_coeffsLK q (hsub fun r hr => by simp [goodList, hr])),
        IL_of_coeffsLK q (hsub fun r hr => by simp [goodList, hr])⟩,
      IMC_of_coeffsK q (hsub fun r hr => by simp [goodList, hr]),
      ⟨IM_of_flatK q (IL_of_coeffsLK q (hsub fun r hr => by simp [goodList, hr])),
        IL_of_coeffsLK q (hsub fun r hr => by simp [goodList, hr])⟩,
      IMC_of_coeffsK q (hsub fun r hr => by simp [goodList, hr])⟩
  have hA' := hA
  simp only [Risch.GC.AC.checkAccept, checkMax, Bool.and_eq_true] at hA'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, -⟩, -⟩, hMI⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hA'
  have hU : ∀ a ∈ (B.den ++ Bi.den ++ [mc.p, mci.p, mc.w] ++ C.low.filter (· != 0)), a ≠ 0 →
      R.res (tp a).leadingCoeff ≠ 0 := fun a ha ha0 =>
    (hgood _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩))) (lc_neK ha0)).2
  have hdet : R.res (tp (mdet ((List.range C.n).map fun i => (List.range C.n).map fun j =>
      lget (B.num.getD j []) i) C.n)).leadingCoeff ≠ 0 :=
    (hgood _ (List.mem_append_right _ (by simp)) (lc_neK (det_ne_of_checkMaxAt hM))).2
  have hdetI : R.res (tp (mdet ((List.range C.n).map fun i => (List.range C.n).map fun j =>
      lget (Bi.num.getD j []) i) C.n)).leadingCoeff ≠ 0 :=
    (hgood _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)))
      (lc_neK (det_ne_of_checkMaxAt (C := C.atInf) hMI))).2
  simp only [goodAt, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨hp2, goodRedCK_of_units R hR hA hI hU hdet hdetI⟩

/-! ## D4, S3 (D-C67a-2 as amended: `Nat.find`, no fuel) -/

lemma exists_goodAt [CharZero K] (D : DegOnePrimeSystem K) (m : ℕ) {C : Curve K} {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    ∃ b, goodAt D m C B mc Bi mci δ b = true := by
  obtain ⟨b₀, h⟩ := goodAt_cofinite D m hA
  exact ⟨b₀, h b₀ le_rfl⟩

/-- **C6-7a-D4 `primeSearchCK`**: the least good index of the service. -/
noncomputable def primeSearchCK [CharZero K] (D : DegOnePrimeSystem K) (m : ℕ) {C : Curve K} {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) : ℕ :=
  Nat.find (exists_goodAt D m hA)

/-- **C6-7a-S3.** The search's result is good, and it is the least good index. -/
theorem primeSearchCK_spec [CharZero K] (D : DegOnePrimeSystem K) (m : ℕ) {C : Curve K} {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    goodAt D m C B mc Bi mci δ (primeSearchCK D m hA) = true ∧
      ∀ b < primeSearchCK D m hA, goodAt D m C B mc Bi mci δ b = false := by
  refine ⟨Nat.find_spec (exists_goodAt D m hA), fun b hb => ?_⟩
  have := Nat.find_min (exists_goodAt D m hA) hb
  simpa using this

end Risch.GC.C6
