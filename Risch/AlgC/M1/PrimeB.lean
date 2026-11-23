import Risch.AlgC.M1.TorB
import Risch.G5.GoodPrime
import Risch.G5.RedDefs
import Risch.Linear.SolveF

/-!
# ADR 0054 amendment E: the prime search on `S1b` and the run's prime bounds

Amendment E's texts (signed off 2026-11-23, items 4 and 6 included), verbatim from the namespaced
draft: `piProd`, `SepRed` (`hsep`), M1-D24ᵇ `taylorInv`, `primeOKB`, `primeOfB`, `witBound`,
`polyInt_of_witBound`, `sepBound`, `sepRed_of_sepBound`, M1-S23ᵇ `primeOfB_spec`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.G5

/-- The product of the support's finite fibre polynomials. -/
def piProd (s : WSupp) : PQ := (s.fins.map (·.π)).prod

/-- **Amendment E item 6 (`hsep`). Separated reduction at `p`:** the fibre polynomials are
`p`-integral, their product reduces to a separable polynomial, and each reduced `π̄` divides `f̄` or is
coprime to it. With `goodRed5` (`f̄` separable, `p ∤ n`) the reduced points of distinct places are
distinct and every `μ̄` is squarefree. -/
def SepRed (p : ℕ) [Fact p.Prime] (s : WSupp) (f : PQ) : Prop :=
  (∀ fw ∈ s.fins, polyInt p fw.π = true) ∧
  (redPoly (p := p) (CPolynomial.toPoly (piProd s))).Separable ∧
  ∀ fw ∈ s.fins, redPoly (p := p) (CPolynomial.toPoly fw.π) ∣ redPoly (p := p) (CPolynomial.toPoly f) ∨
    IsCoprime (redPoly (p := p) (CPolynomial.toPoly fw.π)) (redPoly (p := p) (CPolynomial.toPoly f))

/-- The inverse of the `g × g` Taylor matrix at the base point, as rows (`Risch/Linear`'s `solveF`;
row `a` solves `xᵀ·W = e_a`; an empty row if `W` is singular, which `nonWeier5` excludes). -/
def taylorInv (n : ℕ) (f : PQ) (x₀ y₀ : ℚ) : List (List ℚ) :=
  let g := supGenus n f.natDegree
  let W := taylorM n f x₀ y₀ g
  let A : Matrix (Fin g) (Fin g) ℚ := fun i j => sget (W.getD j []) i
  (List.range g).map fun a =>
    match Risch.Linear.solveF g g A (fun i => if (i : ℕ) = a then 1 else 0) with
    | .inl x => (List.range g).map fun j => if h : j < g then x ⟨j, h⟩ else 0
    | .inr _ => []

/-- `p` passes D5's prime conditions at `(x₀, y₀)`: `goodRed5`, `pInt p x₀`, `pUnit p y₀`, and for
each `d ≤ g` the first `d` rows of `taylorInv` are a left inverse mod `p` of the Taylor matrix's
first `d` columns (`leftInvP`). -/
def primeOKB (n : ℕ) (f : PQ) (gw : GoodW) (x₀ y₀ : ℚ) (p : ℕ) : Bool :=
  goodRed5 p n f gw && pInt p x₀ && pUnit p y₀ &&
  (List.range (supGenus n f.natDegree)).all fun d' =>
    leftInvP p ((taylorInv n f x₀ y₀).take (d' + 1)) (taylorM n f x₀ y₀ (d' + 1)) (d' + 1)

/-- **M1-D24ᵇ. The prime search** (computed; rule 9c): the least `p ∈ (B, B + fuel]` passing
`primeOKB` at `(x₀, y₀)`. -/
def primeOfB (C : Curve) (f : PQ) (gw : GoodW) (x₀ y₀ : ℚ) (B fuel : ℕ) : Option ℕ :=
  ((List.range fuel).map fun i => B + 1 + i).find? (primeOKB C.n f gw x₀ y₀)

/-- The run's bound for the prime search: past every denominator (and numerator) of the listed
witnesses' `μ`, `α`, `y(0)` coefficients (G5's `ratBound`), so the chosen prime meets `hint`. -/
def witBound (s : WSupp) : ℕ :=
  ratBound ((s.fins.flatMap fun fw => fw.places.flatMap fun w =>
    [w.μ, w.α, lget w.ys 0]).flatMap fun a => (List.range (a.natDegree + 1)).map a.coeff)

/-- **Amendment E (`hint` met by the run):** past `witBound s`, every prime makes the witnesses
`p`-integral. -/
theorem polyInt_of_witBound (s : WSupp) (p : ℕ) (hp : witBound s < p) :
    ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true := by
  intro fw hfw w hw
  have key : ∀ a ∈ [w.μ, w.α, lget w.ys 0], polyInt p a = true := by
    intro a ha
    unfold polyInt
    simp only [List.all_eq_true, List.mem_range]
    intro i hi
    apply pInt_of_lt
    have hmem : a.coeff i ∈ ((s.fins.flatMap fun fw => fw.places.flatMap fun w =>
        [w.μ, w.α, lget w.ys 0]).flatMap fun a => (List.range (a.natDegree + 1)).map a.coeff) := by
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨a, ⟨fw, hfw, w, hw, ha⟩, i, hi, rfl⟩
    have := le_ratBound hmem
    unfold witBound at hp
    omega
  exact ⟨key _ (by simp), key _ (by simp), key _ (by simp)⟩

/-! ### Helpers for `sepRed_of_sepBound` -/

section SepHelpers

open Polynomial

/-- For coprime inputs, `normXgcd`'s cofactors are a Bézout pair for `1`. -/
lemma normXgcd_bezout_one (a b : PQ) (h : IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b)) :
    (CPolynomial.normXgcd a b 0).2.1 * a + (CPolynomial.normXgcd a b 0).2.2 * b = 1 := by
  have h1 : (CPolynomial.normXgcd a b 0).1 = 1 := by
    rw [← CPolynomial.toPoly_inj, CPolynomial.normXgcd_fst_toPoly, CPolynomial.toPoly_one,
      normalize_eq_one]
    obtain ⟨u, v, huv⟩ := h
    refine isUnit_of_dvd_one ?_
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
  have hb := CPolynomial.normXgcd_bezout a b 0
  revert h1 hb
  rcases CPolynomial.normXgcd a b 0 with ⟨r, u, v⟩
  intro h1 hb
  simp only [CPolynomial.Bezout] at h1 hb ⊢
  rw [h1] at hb
  exact hb.symm

variable {p : ℕ} [Fact p.Prime]

/-- Division by a monic `p`-integral polynomial keeps `p`-integrality. -/
lemma qInt_of_monic_mul {π c : ℚ[X]} (hπm : π.Monic) (hπ : QInt p π) (hf : QInt p (π * c)) :
    QInt p c := by
  intro i
  have hmap : ∀ (P : ℚ[X]) (h : QInt p P),
      (zLift P h).map (algebraMap ℤ_[p] ℚ_[p]) = P.map (algebraMap ℚ ℚ_[p]) := fun P h => by
    rw [zLift, map_liftZP]
  have hπzm : (zLift π hπ).Monic := by
    apply Polynomial.monic_of_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])
    rw [hmap]; exact hπm.map _
  have hc : ((zLift (π * c) hf) /ₘ (zLift π hπ)).map (algebraMap ℤ_[p] ℚ_[p]) =
      c.map (algebraMap ℚ ℚ_[p]) := by
    rw [Polynomial.map_divByMonic _ hπzm, hmap, hmap, Polynomial.map_mul,
      Polynomial.mul_divByMonic_cancel_left _ (hπm.map _)]
  have := congrArg (fun q => q.coeff i) hc
  simp only [coeff_map] at this
  rw [eq_ratCast] at this
  rw [← this]
  exact PadicInt.norm_le_one _

/-- A `p`-integral Bézout identity reduces to coprimality over the residue field. -/
lemma redPoly_isCoprime_of_bezout {u a v b : ℚ[X]} (hu : QInt p u) (ha : QInt p a) (hv : QInt p v)
    (hb : QInt p b) (h : u * a + v * b = 1) :
    IsCoprime (redPoly (p := p) a) (redPoly (p := p) b) := by
  have hB := congrArg (redPoly (p := p)) h
  rw [redPoly_add (qInt_mul hu ha) (qInt_mul hv hb), redPoly_mul hu ha, redPoly_mul hv hb,
    redPoly_one] at hB
  exact ⟨_, _, hB⟩

end SepHelpers

/-- The run's bound for `hsep` (amendment E item 6): past the coefficients of the support's fibre
polynomials, of a Bézout pair for `P = Π π` and `P′`, and of a Bézout pair for each `π` and `f`.
These coefficients' denominators divide the discriminant of `P` and the resultants `Res(π, f)`. -/
def sepBound (s : WSupp) (f : PQ) : ℕ :=
  let P := piProd s
  let bz := CPolynomial.normXgcd P (CPolynomial.derivative P) 0
  let polys : List PQ := [P, bz.2.1, bz.2.2] ++ s.fins.flatMap fun fw =>
    let bz' := CPolynomial.normXgcd fw.π f 0
    [fw.π, bz'.2.1, bz'.2.2]
  ratBound (polys.flatMap fun a => (List.range (a.natDegree + 1)).map a.coeff)

/-- **Amendment E item 6 (`hsep` met by the run):** on a checked support (monic, irreducible,
pairwise coprime `π`s), past `sepBound s f`, every prime with `goodRed5` meets `SepRed`. -/
theorem sepRed_of_sepBound (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (s : WSupp) (hs : checkSuppP C s = true) (p : ℕ)
    [Fact p.Prime] (hp5 : goodRed5 p C.n f gw = true) (hp : sepBound s f < p) : SepRed p s f := by
  classical
  obtain ⟨-, hfp, -, -, -, -⟩ := goodRed5_unpack hp5
  have hfq : QInt p (CPolynomial.toPoly f) := qInt_toPoly f hfp
  set P := piProd s with hPdef
  -- every polynomial `sepBound` reads is `p`-integral
  have hlist : ∀ a ∈ ([P, (CPolynomial.normXgcd P (CPolynomial.derivative P) 0).2.1,
      (CPolynomial.normXgcd P (CPolynomial.derivative P) 0).2.2] ++ s.fins.flatMap fun fw =>
        [fw.π, (CPolynomial.normXgcd fw.π f 0).2.1, (CPolynomial.normXgcd fw.π f 0).2.2]),
      polyInt p a = true := by
    intro a ha
    unfold polyInt
    simp only [List.all_eq_true, List.mem_range]
    intro i hi
    apply pInt_of_lt
    have hmem : a.coeff i ∈ (([P, (CPolynomial.normXgcd P (CPolynomial.derivative P) 0).2.1,
        (CPolynomial.normXgcd P (CPolynomial.derivative P) 0).2.2] ++ s.fins.flatMap fun fw =>
          [fw.π, (CPolynomial.normXgcd fw.π f 0).2.1, (CPolynomial.normXgcd fw.π f 0).2.2]).flatMap
          fun a => (List.range (a.natDegree + 1)).map a.coeff) :=
      List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩
    have h1 := le_ratBound hmem
    have h2 : sepBound s f = ratBound (([P, (CPolynomial.normXgcd P (CPolynomial.derivative P) 0).2.1,
        (CPolynomial.normXgcd P (CPolynomial.derivative P) 0).2.2] ++ s.fins.flatMap fun fw =>
          [fw.π, (CPolynomial.normXgcd fw.π f 0).2.1, (CPolynomial.normXgcd fw.π f 0).2.2]).flatMap
          fun a => (List.range (a.natDegree + 1)).map a.coeff) := rfl
    omega
  have hq : ∀ a ∈ ([P, (CPolynomial.normXgcd P (CPolynomial.derivative P) 0).2.1,
      (CPolynomial.normXgcd P (CPolynomial.derivative P) 0).2.2] ++ s.fins.flatMap fun fw =>
        [fw.π, (CPolynomial.normXgcd fw.π f 0).2.1, (CPolynomial.normXgcd fw.π f 0).2.2]),
      QInt p (CPolynomial.toPoly a) := fun a ha => qInt_toPoly a (hlist a ha)
  have hmemF : ∀ fw ∈ s.fins, ∀ a ∈ [fw.π, (CPolynomial.normXgcd fw.π f 0).2.1,
      (CPolynomial.normXgcd fw.π f 0).2.2], a ∈ ([P, (CPolynomial.normXgcd P (CPolynomial.derivative P) 0).2.1,
      (CPolynomial.normXgcd P (CPolynomial.derivative P) 0).2.2] ++ s.fins.flatMap fun fw =>
        [fw.π, (CPolynomial.normXgcd fw.π f 0).2.1, (CPolynomial.normXgcd fw.π f 0).2.2]) :=
    fun fw hfw a ha => List.mem_append_right _ (List.mem_flatMap.2 ⟨fw, hfw, ha⟩)
  -- the fibre polynomials are monic, irreducible and pairwise coprime
  have hF := checkSuppP_facts hs
  have hpi : ∀ fw ∈ s.fins, (CPolynomial.toPoly fw.π).Monic ∧ Irreducible (CPolynomial.toPoly fw.π) := by
    intro fw hfw
    obtain ⟨hpl, hsum, -⟩ := checkFibre_spec (hF.fibs _ hfw)
    obtain ⟨w, hw⟩ : ∃ w, w ∈ fw.places := by
      by_contra hno
      push Not at hno
      rw [List.eq_nil_iff_forall_not_mem.2 hno, List.map_nil, List.sum_nil] at hsum
      obtain ⟨-, -, hn2, -⟩ := infData_facts h
      omega
    have pc' := placeCheck_of (hpl w hw)
    exact ⟨monic_of_checkIrrQZ pc'.πIrr, irreducible_of_checkIrrQZ _ _ _ pc'.πIrr⟩
  -- `P` is separable over `ℚ`
  have hprod : ∀ l : List PQ, CPolynomial.toPoly l.prod = (l.map CPolynomial.toPoly).prod := by
    intro l
    induction l with
    | nil => simp [CPolynomial.toPoly_one]
    | cons a l ih => simp [List.prod_cons, CPolynomial.toPoly_mul, ih]
  have hPpoly : CPolynomial.toPoly P =
      ∏ i : Fin s.fins.length, CPolynomial.toPoly (s.fins[i]).π := by
    rw [hPdef, piProd, hprod, List.map_map, ← List.prod_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  have hPsep : (CPolynomial.toPoly P).Separable := by
    rw [hPpoly]
    refine Polynomial.separable_prod (fun j k hjk => ?_) (fun j => (hpi _ (List.getElem_mem j.2)).2.separable)
    exact pi_coprime_of_checkSuppP C h s hs k k.2 j (fun e => hjk (Fin.ext e))
  have hbz := normXgcd_bezout_one P (CPolynomial.derivative P) (by
    rw [CPolynomial.derivative_toPoly]; exact hPsep)
  have hbz' := congrArg CPolynomial.toPoly hbz
  rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
    CPolynomial.derivative_toPoly, CPolynomial.toPoly_one] at hbz'
  have hPq : QInt p (CPolynomial.toPoly P) := hq P (by simp)
  refine ⟨fun fw hfw => hlist _ (hmemF fw hfw _ (by simp)), ?_, fun fw hfw => ?_⟩
  · -- `P̄` separable
    have hc := redPoly_isCoprime_of_bezout (hq _ (by simp)) hPq (hq _ (by simp))
      (qInt_derivative hPq) hbz'
    rw [redPoly_derivative hPq] at hc
    exact hc
  · obtain ⟨hπm, hπi⟩ := hpi fw hfw
    have hπq : QInt p (CPolynomial.toPoly fw.π) := hq _ (hmemF fw hfw _ (by simp))
    by_cases hd : CPolynomial.toPoly fw.π ∣ CPolynomial.toPoly f
    · left
      obtain ⟨c, hc⟩ := hd
      have hcq : QInt p c := qInt_of_monic_mul hπm hπq (hc ▸ hfq)
      refine ⟨redPoly (p := p) c, ?_⟩
      rw [hc, redPoly_mul hπq hcq]
    · right
      have hcop : IsCoprime (CPolynomial.toPoly fw.π) (CPolynomial.toPoly f) :=
        (hπi.coprime_iff_not_dvd).2 hd
      have hb := congrArg CPolynomial.toPoly (normXgcd_bezout_one fw.π f hcop)
      rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
        CPolynomial.toPoly_one] at hb
      exact redPoly_isCoprime_of_bezout (hq _ (hmemF fw hfw _ (by simp))) hπq
        (hq _ (hmemF fw hfw _ (by simp))) hfq hb

/-! ### Helpers for `primeOfB_spec` (review L-2) -/

section PrimeHelpers

open Matrix

/-- With a nonsingular Taylor matrix, `taylorInv`'s rows are the rows of its inverse. -/
lemma taylorInv_eq_invL (n : ℕ) (f : PQ) (x₀ y₀ : ℚ)
    (hdet : (tayMat n f x₀ y₀ (supGenus n f.natDegree)).det ≠ 0) :
    taylorInv n f x₀ y₀ = invL n f x₀ y₀ (supGenus n f.natDegree) (supGenus n f.natDegree) := by
  classical
  set g := supGenus n f.natDegree with hg
  set M := tayMat n f x₀ y₀ g with hM
  have hA : (fun i j : Fin g => sget ((taylorM n f x₀ y₀ g).getD j []) i) = Mᵀ := by
    ext i j; simp [hM, tayMat, toMatQ]
  have hAu : IsUnit (Mᵀ).det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hdet
  unfold taylorInv invL
  dsimp only
  rw [hA]
  apply List.map_congr_left
  intro a ha
  rw [List.mem_range] at ha
  rcases hs : Risch.Linear.solveF g g Mᵀ (fun i => if (i : ℕ) = a then 1 else 0) with x | y
  · have hx := (solveF_cases g g Mᵀ _).1 x hs
    have hx' : x = (Mᵀ)⁻¹ *ᵥ (fun i : Fin g => if (i : ℕ) = a then (1 : ℚ) else 0) := by
      rw [← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAu, Matrix.one_mulVec]
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    simp only [invEnt]
    rw [dif_pos hj, dif_pos ⟨ha, hj⟩, hx']
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨a, ha⟩]
    · simp only [↓reduceIte, mul_one]
      rw [hM, ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]
    · intro b _ hb
      have : (b : ℕ) ≠ a := fun e => hb (Fin.ext e)
      simp [this]
    · simp
  · obtain ⟨h1, h2⟩ := (solveF_cases g g Mᵀ _).2 y hs
    exfalso
    apply h2
    have hy : y = 0 := by
      have := congrArg (fun v => v ᵥ* (Mᵀ)⁻¹) h1
      simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hAu] using this
    simp [hy]

lemma take_invL (n : ℕ) (f : PQ) (x₀ y₀ : ℚ) (g d : ℕ) (hd : d ≤ g) :
    (invL n f x₀ y₀ g g).take d = invL n f x₀ y₀ g d := by
  unfold invL
  rw [← List.map_take, List.take_range, Nat.min_eq_left hd]

end PrimeHelpers

/-- **M1-S23ᵇ (the prime search answers, and its answer is a D5 prime).** -/
theorem primeOfB_spec (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ y₀ : ℚ)
    (hA : basePt C = some (x₀, y₀)) (B : ℕ) :
    (∃ fuel p, primeOfB C f gw x₀ y₀ B fuel = some p) ∧
    ∀ fuel p, primeOfB C f gw x₀ y₀ B fuel = some p →
      B < p ∧ goodRed5 p C.n f gw = true ∧ pInt p x₀ = true ∧ pUnit p y₀ = true ∧
      ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
        ∃ L, leftInvP p L (taylorM C.n f x₀ y₀ d) d = true := by
  classical
  obtain ⟨hon, hy0, hW⟩ := basePt_sound C f hf x₀ y₀ hA
  have hsc : inScope5 C = true := by
    have h' := h
    simp only [superM1, Bool.and_eq_true] at h'
    exact h'.1
  have hcop : Nat.gcd C.n f.natDegree = 1 := by
    have h' := hsc
    simp only [inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
    exact h'.1.1
  have hn2 := two_le_n_of_superF hf
  have hlen : (holoIdx C.n f.natDegree).length = supGenus C.n f.natDegree :=
    length_holoIdx C.n _ (by omega) hcop
  have hdet : (tayMat C.n f x₀ y₀ (supGenus C.n f.natDegree)).det ≠ 0 := by
    have hW' := hW
    unfold nonWeier5 at hW'
    rw [bne_iff_ne, ne_eq] at hW'
    rwa [tayMat, ← detQ_eq_det _ _ (by simp [taylorM]; exact hlen)
      (fun r hr => by
        simp only [taylorM, List.mem_map] at hr
        obtain ⟨ij, -, rfl⟩ := hr
        exact length_taylorRow _ _ _ _ _ _)]
  have hTI := taylorInv_eq_invL C.n f x₀ y₀ hdet
  have hsound : ∀ fuel p, primeOfB C f gw x₀ y₀ B fuel = some p →
      B < p ∧ goodRed5 p C.n f gw = true ∧ pInt p x₀ = true ∧ pUnit p y₀ = true ∧
      ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
        ∃ L, leftInvP p L (taylorM C.n f x₀ y₀ d) d = true := by
    intro fuel p hp
    unfold primeOfB at hp
    have hmem := List.mem_of_find?_eq_some hp
    have hok := List.find?_some hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hmem
    unfold primeOKB at hok
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
    refine ⟨by omega, h1, h2, h3, fun d hd1 hdg => ⟨(taylorInv C.n f x₀ y₀).take d, ?_⟩⟩
    have := h4 (d - 1) (by omega)
    rwa [Nat.sub_add_cancel hd1] at this
  refine ⟨?_, hsound⟩
  obtain ⟨p, hBp, hp5, hx, hy, hL⟩ := exists_good_prime5_inv C f hf hsc x₀ y₀ hon hy0 gw hgw hW B
  have hok : primeOKB C.n f gw x₀ y₀ p = true := by
    unfold primeOKB
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨hp5, hx⟩, hy⟩, fun d' hd' => ?_⟩
    rw [hTI, take_invL _ _ _ _ _ _ (by omega)]
    exact hL (d' + 1) (by omega) (by omega)
  refine ⟨p - B, ?_⟩
  unfold primeOfB
  cases hfind : ((List.range (p - B)).map fun i => B + 1 + i).find? (primeOKB C.n f gw x₀ y₀) with
  | some q => exact ⟨q, rfl⟩
  | none =>
    exfalso
    have := List.find?_eq_none.1 hfind p
      (List.mem_map.2 ⟨p - B - 1, List.mem_range.2 (by omega), by omega⟩)
    simp [hok] at this

end Risch.AlgC.M1
