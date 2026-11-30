import Risch.G5.K.Det
import Risch.G5.HoloCount
import Risch.G5.K.TaylorPrefix
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# K0-3: K0-G9 (G5-S10 over `K`), good service primes where the rank check passes exist

`main`'s proof over `K`. For a superelliptic curve in scope and a non-Weierstrass `K`-point `A`
(`nonWeier5K`: the `g × g` Taylor matrix `M` is nonsingular over `K`), the first `d` rows of `M⁻¹`
are an exact left inverse of the first `d` columns of `M` (`d ≤ g`), which are `taylorMK … d`
(`sget_taylorRow_monoK`). `main` takes a prime `p ≡ 1 (mod n)` above every denominator and numerator
involved; over `K` the finitely many elements are read by the service: past `cofinite`'s bound
every nonzero one is integral and a unit, `0` is integral with residue `0` (`realizes`), and the
service prime `p` itself is returned by `atPrime` (`least`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] (S : IrrCertSystem K W) (D : DegOnePrimeSystem K)

open CompPoly

/-! ### Reading `K` at the service's primes -/

omit [DecidableEq K] [CharZero K] in
/-- At a realized reading, `0` is integral with residue `0`. -/
lemma isInt_zero_res_zeroσ (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (h : R.Realizes σ) :
    R.isInt 0 = true ∧ R.res 0 = 0 := by
  have h0 : ‖σ 0‖ ≤ 1 := by simp
  refine ⟨(h.isInt_iff 0).2 h0, ?_⟩
  rw [← h.res_eq 0 h0]
  convert map_zero (PadicInt.toZMod (p := R.p)) using 2
  congr 1
  exact Subtype.ext (by simp only [PadicInt.coe_zero]; exact map_zero σ)

omit [DecidableEq K] [CharZero K] in
/-- `cofinite` for a finite list: past one bound, every nonzero element is integral and a unit. -/
lemma cofinite_listK (n : ℕ) : ∀ Q : List K, ∃ B₀, ∀ B, B₀ ≤ B → ∀ a ∈ Q, a ≠ 0 →
    (D.find B n).isInt a = true ∧ (D.find B n).res a ≠ 0
  | [] => ⟨0, by simp⟩
  | a :: Q => by
    obtain ⟨B₁, h₁⟩ := cofinite_listK n Q
    by_cases ha : a = 0
    · refine ⟨B₁, fun B hB b hb hb0 => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact absurd ha hb0
      · exact h₁ B hB b hb hb0
    · obtain ⟨B₂, h₂⟩ := D.cofinite n a ha
      refine ⟨max B₁ B₂, fun B hB b hb hb0 => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h₂ B (le_of_max_le_right hB)
      · exact h₁ B (le_of_max_le_left hB) b hb hb0

/-! ### List sums against `range` -/

private lemma zip_range_sum (h : List K → K) : ∀ (M : List (List K)) (φ : ℕ → K),
    ((((List.range M.length).map φ).zip M).map fun lr => lr.1 * h lr.2).sum =
      ((List.range M.length).map fun i => φ i * h (M.getD i [])).sum
  | [], _ => by simp
  | r :: rs, φ => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.zip_cons_cons,
      List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_map]
    congr 1
    have := zip_range_sum h rs (φ ∘ Nat.succ)
    simpa [Function.comp_def] using this

lemma getD_taylorMK (n : ℕ) (f : (Poly K)) (xA yA : K) (Kc i : ℕ) (hi : i < (holoIdx n f.natDegree).length) :
    (taylorMK n f xA yA Kc).getD i [] = taylorRowK n f xA yA Kc ((holoIdx n f.natDegree)[i]) := by
  unfold taylorMK
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]

/-! ### The exact left inverse -/

section LeftInv

variable (n : ℕ) (f : (Poly K)) (xA yA : K)

/-- The `g × g` Taylor matrix (`nonWeier5`'s). -/
noncomputable def tayMat (g : ℕ) : Matrix (Fin g) (Fin g) K := toMatK g (taylorMK n f xA yA g)

/-- Row `a` of `M⁻¹`, as a function of `ℕ` indices (`0` outside). -/
noncomputable def invEnt (g a i : ℕ) : K :=
  if h : a < g ∧ i < g then (tayMat n f xA yA g)⁻¹ ⟨a, h.1⟩ ⟨i, h.2⟩ else 0

/-- The left inverse of `taylorMK … d`: the first `d` rows of `M⁻¹`. -/
noncomputable def invL (g d : ℕ) : List (List K) :=
  (List.range d).map fun a => (List.range g).map fun i => invEnt n f xA yA g a i

lemma invL_mulK (g d : ℕ) (hd : d ≤ g) (hlen : (holoIdx n f.natDegree).length = g)
    (hdet : (tayMat n f xA yA g).det ≠ 0) (a b : ℕ) (ha : a < d) (hb : b < d) :
    ((((invL n f xA yA g d).getD a []).zip (taylorMK n f xA yA d)).map
      fun lr => lr.1 * sgetK lr.2 b).sum = if a = b then 1 else 0 := by
  have hMlen : (taylorMK n f xA yA d).length = g := by simp [taylorMK, hlen]
  have hrow : (invL n f xA yA g d).getD a [] = (List.range g).map (invEnt n f xA yA g a) := by
    unfold invL
    rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map, List.getElem_range]
  rw [hrow, ← hMlen, zip_range_sum (fun r => sgetK r b), hMlen, sum_range_listK]
  have hinv := Matrix.nonsing_inv_mul (tayMat n f xA yA g) (isUnit_iff_ne_zero.2 hdet)
  have hab := congrFun (congrFun hinv ⟨a, by omega⟩) ⟨b, by omega⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at hab
  have hab' : (if (⟨a, by omega⟩ : Fin g) = ⟨b, by omega⟩ then (1 : K) else 0) =
      if a = b then 1 else 0 := by
    by_cases h : a = b <;> simp [h, Fin.ext_iff]
  rw [← hab', ← hab]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (i : ℕ) < (holoIdx n f.natDegree).length := by omega
  unfold invEnt
  simp only [show a < g ∧ (i : ℕ) < g from ⟨by omega, i.2⟩]
  congr 1
  unfold tayMat toMatK
  rw [Matrix.of_apply, getD_taylorMK _ _ _ _ _ _ hi, getD_taylorMK _ _ _ _ _ _ hi]
  exact sget_taylorRow_monoK n f xA yA d g hd _ b hb

end LeftInv

/-! ### G5-S10 -/

lemma two_le_n_of_superFK {C : Curve K} {f : (Poly K)} (hf : Risch.GC.K.superF C = some f) : 2 ≤ C.n := by
  unfold Risch.GC.K.superF at hf
  split_ifs at hf with h
  simp only [Bool.and_eq_true, Curve.Valid, decide_eq_true_eq, beq_iff_eq] at h
  exact h.1.1

set_option linter.unusedVariables false in
/-- `exists_good_prime5K` with the left inverses explicit: the first `d` rows of the Taylor matrix's
inverse (`invL`). -/
theorem exists_good_prime5K_invK (C : Curve K) (f : (Poly K)) (hf : Risch.GC.K.superF C = some f)
    (hs : inScope5K C = true) (xA yA : K) (hA : yA ^ C.n = f.eval xA) (hy : yA ≠ 0)
    (gw : (GoodWK K)) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hW : nonWeier5K C.n f xA yA = true) (B : ℕ) :
    ∃ p R, B < p ∧ D.atPrime p C.n = some R ∧ goodRed5K R C.n f gw = true ∧
      pIntK R xA = true ∧ pUnitK R yA = true ∧
      ∀ d, 1 ≤ d → d ≤ G5.supGenus C.n f.natDegree →
        leftInvPK R (invL C.n f xA yA (supGenus C.n f.natDegree) d) (taylorMK C.n f xA yA d) d = true := by
  set n := C.n
  set Dg := f.natDegree
  set g := supGenus n Dg
  have hn2 : 2 ≤ n := two_le_n_of_superFK hf
  have hsc := hs
  unfold inScope5K at hsc
  rw [hf] at hsc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsc
  obtain ⟨hcop0, hg10⟩ := hsc
  have hcop : Nat.gcd n Dg = 1 := hcop0
  have hg1 : 1 ≤ g := hg10
  have hlen : (holoIdx n Dg).length = g := length_holoIdx n Dg (by omega) hcop
  -- the Taylor matrix is nonsingular
  have hdet : (tayMat n f xA yA g).det ≠ 0 := by
    have hW' := hW
    unfold nonWeier5K at hW'
    rw [bne_iff_ne, ne_eq] at hW'
    rwa [tayMat, ← detK_eq_det_toMatK g _ (by simp [taylorMK]; exact hlen)
      (fun r hr => by
        simp only [taylorMK, List.mem_map] at hr
        obtain ⟨ij, -, rfl⟩ := hr
        exact length_taylorRowK _ _ _ _ _ _)]
  -- `f ≠ 0`: its degree is positive (genus ≥ 1)
  have hD : 1 ≤ Dg := by
    by_contra h
    have h0 : Dg = 0 := by omega
    have : g = 0 := by
      change supGenus n Dg = 0
      rw [h0]; simp [supGenus]
    omega
  have hlc : f.coeff f.natDegree ≠ 0 := by
    rw [CPolynomial.coeff_toPoly, CPolynomial.natDegree_toPoly]
    have hf0 : (f : Polynomial K) ≠ 0 := by
      intro h0
      have : Dg = 0 := by simp [Dg, CPolynomial.natDegree_toPoly, h0]
      omega
    exact Polynomial.leadingCoeff_ne_zero.2 hf0
  -- the finitely many rationals to read at `p`
  let Q : List K := [xA, yA, f.coeff f.natDegree] ++
    (List.range (Dg + 1)).map f.coeff ++
    (List.range (gw.s.natDegree + 1)).map gw.s.coeff ++
    (List.range (gw.t.natDegree + 1)).map gw.t.coeff ++
    (List.range (g + 1)).flatMap (fun d => (taylorMK n f xA yA d).flatten) ++
    (List.range g).flatMap (fun a => (List.range g).map fun i => invEnt n f xA yA g a i)
  -- the service prime: past `cofinite`'s bound for `Q`, returned by `atPrime` (`least`)
  obtain ⟨B₀, hB₀⟩ := cofinite_listK D n Q
  set B' := max B₀ (B + 2)
  set p := (D.find B' n).p
  have hgt : B' < p := D.gt B' n
  have hpp : (D.find (p - 1) n).p = p := by
    rcases Nat.lt_or_ge B' (p - 1) with h | h
    · exact D.least B' n (p - 1) h (by omega)
    · have e : p - 1 = B' := by omega
      rw [e]
  set R := D.find (p - 1) n with hR
  have hat : D.atPrime p n = some R := by
    simp [DegOnePrimeSystem.atPrime, ← hR, hpp]
  have : Fact R.p.Prime := ⟨D.prime (p - 1) n⟩
  obtain ⟨σ, hσ⟩ := D.realizes (p - 1) n
  have hz := isInt_zero_res_zeroσ R hσ
  have hB₀p : B₀ ≤ p - 1 := by omega
  have hQ : ∀ q ∈ Q, pIntK R q = true := fun q hq => by
    by_cases h0 : q = 0
    · subst h0; exact hz.1
    · exact (hB₀ (p - 1) hB₀p q hq h0).1
  have hU : ∀ q ∈ Q, q ≠ 0 → pUnitK R q = true := fun q hq h0 => by
    have h := hB₀ (p - 1) hB₀p q hq h0
    simp only [pUnitK, Bool.and_eq_true, bne_iff_ne, ne_eq]; exact h
  refine ⟨p, R, by omega, hat, ?_, hQ xA (by simp [Q]), hU yA (by simp [Q]) hy, ?_⟩
  · -- `p` is eligible
    unfold goodRed5K
    have hmod : R.p % n = 1 := by
      rw [D.cong (p - 1) n (by omega), Nat.mod_eq_of_lt (by omega)]
    have hpoly : ∀ a : (Poly K), (∀ i ≤ a.natDegree, pIntK R (a.coeff i) = true) → polyIntK R a = true := by
      intro a ha
      unfold polyIntK
      simp only [List.all_eq_true, List.mem_range]
      intro i hi
      exact ha i (by omega)
    have hpf : polyIntK R f = true := hpoly f fun i hi => hQ _ (by
      simp only [Q, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩)))))
    have hps : polyIntK R gw.s = true := hpoly gw.s fun i hi => hQ _ (by
      simp only [Q, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩))))
    have hpt : polyIntK R gw.t = true := hpoly gw.t fun i hi => hQ _ (by
      simp only [Q, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩)))
    have hlcu : pUnitK R (f.coeff f.natDegree) = true := by
      exact hU _ (by simp [Q]) hlc
    have hp2 : R.p ≠ 2 := by rw [hpp]; omega
    rw [hpf, hps, hpt, hlcu]
    simp [hmod, hp2, hgw]
  · -- the left inverses
    intro d hd1 hdg
    unfold leftInvPK
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨by simp [invL], ?_⟩, ?_⟩, ?_⟩
    · intro r hr
      simp only [invL, List.mem_map, List.mem_range] at hr
      obtain ⟨a, ha, rfl⟩ := hr
      refine ⟨by simp [taylorMK]; exact hlen.symm, ?_⟩
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hQ _ (by simp only [Q, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]; right; exact ⟨a, by omega, i, hi, rfl⟩)
    · intro r hr x hx
      exact hQ _ (by
        simp only [Q, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_flatten]
        left; right; exact ⟨d, by omega, r, hr, hx⟩)
    · intro a ha b hb
      rw [invL_mulK n f xA yA g d hdg hlen hdet a b ha hb, sub_self]
      simp [pZeroK, hz.1, hz.2]

/-- **K0-G9 (G5-S10 over `K`; T20′: good service primes where the rank check passes exist).** For a
superelliptic curve in scope, a `K`-point `A` with `y_A ≠ 0` that is not a Weierstrass point
(`nonWeier5K`), and a Bézout pair over `K`, there are arbitrarily large service primes (`atPrime`)
at which `A` is integral and non-branch and the Taylor matrix has a left inverse mod `p` for
**every** `d ≤ g`. -/
theorem exists_good_prime5K (C : Curve K) (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (hs : inScope5K C = true) (xA yA : K) (hA : yA ^ C.n = f.eval xA) (hy : yA ≠ 0)
    (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hW : nonWeier5K C.n f xA yA = true) (B : ℕ) :
    ∃ p R, B < p ∧ D.atPrime p C.n = some R ∧ goodRed5K R C.n f gw = true ∧
      pIntK R xA = true ∧ pUnitK R yA = true ∧
      ∀ d, 1 ≤ d → d ≤ G5.supGenus C.n f.natDegree →
        ∃ L, leftInvPK R L (taylorMK C.n f xA yA d) d = true := by
  obtain ⟨p, R, h0, h1, h2, h3, h4, h5⟩ :=
    exists_good_prime5K_invK D C f hf hs xA yA hA hy gw hgw hW B
  exact ⟨p, R, h0, h1, h2, h3, h4, fun d hd1 hdg => ⟨_, h5 d hd1 hdg⟩⟩

end Risch.G5.K
