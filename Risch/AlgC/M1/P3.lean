import Risch.AlgC.M1.P2
import Risch.G5.RepExt
import Risch.G5.PlaceWit

/-!
# ADR 0054 stage P3 (M1⁰ part): the fibre at infinity

M1-D9 (`fibreInfOf`, a computable producer) and M1-S6 (`checkFibre_fibreInfOf`, statement verbatim
from ADR 0054 Appendix A v3). On `yⁿ = T` the curve at infinity is `wⁿ = U`, `U = tʳ·V`,
`r = n·E − deg T` coprime to `n`, `V(0) = ℓ = lc T`; the place over `t = 0` is totally ramified and
rational. The witness: `x = c·tⁿ` with `c = ℓ^{−a}` (`a·r − b·n = 1`), `y = tʳ·S(t)` with
`Sⁿ = c^r·V(c tⁿ)` and `S(0) = ℓ^{−b}` (the coefficient recursion `rootCoeffs`, `rootC_pow`), the
uniformizer `b_a = wᵃ/t^b`, the residue generator `0`. The Hensel conjuncts come from
`(A + B)ⁿ − Aⁿ = B·Σ (A+B)ⁱ Aⁿ⁻¹⁻ⁱ` (`fPS_infW_fac`, `hensel_conj`), the readings from the series'
orders (`sord_eq_of_coeff`). M1-S5 (the finite fibres) is stage M1c.
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt Risch.G5 Polynomial

/-- The inverse of `r` mod `n`: the least `a < n` with `a·r ≡ 1 (mod n)` (`0` if none). -/
def invMod (r n : ℕ) : ℕ := ((List.range n).find? fun a => a * r % n == 1 % n).getD 0

/-- Coefficient `K` of `(Σ sᵢ tⁱ)ⁿ` (lists of rationals). -/
def powCoeff (s : List ℚ) (n K : ℕ) : ℚ :=
  let mulT (u v : List ℚ) : List ℚ :=
    let ua := u.toArray
    let va := v.toArray
    (List.range (K + 1)).map fun k =>
      ((List.range (k + 1)).map fun i => ua.getD i 0 * va.getD (k - i) 0).sum
  ((List.range n).foldl (fun p _ => mulT p s) [1]).getD K 0

/-- The first `K` coefficients of the power series `S` with `Sⁿ = G`, `S(0) = s0` (`s0ⁿ = G 0`):
`s_k = (G_k − [tᵏ](S_{<k})ⁿ)/(n·s0^{n−1})`. -/
def rootCoeffs (n : ℕ) (s0 : ℚ) (G : ℕ → ℚ) : ℕ → List ℚ
  | 0 => []
  | K + 1 =>
    let s := rootCoeffs n s0 G K
    s ++ [if K = 0 then s0 else (G K - powCoeff s n K) / (n * s0 ^ (n - 1))]

/-- The data of the place at infinity of `yⁿ = T`: `r = n·E − deg T`, `a = r⁻¹ mod n`,
`b = (a·r − 1)/n`, `ℓ = lc T`, `c = ℓ^{−a}`, `s0 = ℓ^{−b}`. -/
structure InfData where
  n : ℕ
  r : ℕ
  a : ℕ
  b : ℕ
  ℓ : ℚ
  U : PQ
  sumA : ℕ
  E : ℕ

def infData (C : Curve) : InfData :=
  match superF C with
  | some T =>
    let n := C.n
    let r := n * C.infExp - T.natDegree
    let a := invMod r n
    ⟨n, r, a, (a * r - 1) / n, T.leadingCoeff, -(C.atInf.low.getD 0 0),
      ((List.range n).map fun i => i * r / n).sum, C.infExp⟩
  | none => ⟨0, 0, 0, 0, 1, 0, 0, 0⟩

/-- `G_m = [tᵐ] U(c tⁿ)/t^{n r}`: `c^{r + m/n} U_{r + m/n}` when `n ∣ m`, else `0`. -/
def infG (D : InfData) (m : ℕ) : ℚ :=
  if m % D.n = 0 then (D.ℓ ^ D.a)⁻¹ ^ (D.r + m / D.n) * D.U.coeff (D.r + m / D.n) else 0

/-- The precision of the witness at infinity: `N = n·Σ aᵢ + r + 2 + n²·E` (ADR 0054 amendment A
item 3: the `n²·E` makes the closed-form `L(D)` certificate fit). -/
def infN (D : InfData) : ℕ := D.n * D.sumA + D.r + 2 + D.n * D.n * D.E

/-- The constants: `c = ℓ^{−a}` (`x = c tⁿ`) and `s0 = ℓ^{−b}` (`S(0)`). -/
def infc (D : InfData) : ℚ := (D.ℓ ^ D.a)⁻¹
def infs0 (D : InfData) : ℚ := (D.ℓ ^ D.b)⁻¹

/-- The coefficients of `S`. -/
def infS (D : InfData) : List ℚ := rootCoeffs D.n (infs0 D) (infG D) (infN D + 1 - D.r)

/-- The place witness at infinity: `μ = π = z`, `e = n`, `x = c tⁿ`, `y = tʳ S(t)` to precision
`N` (`S` computed once), Hensel index `M = (n−1)r + N`, root `z0 = S_{N−r}`, `dinv = 1/(n·s0^{n−1})`, uniformizer `b_a`,
residue generator `0`. -/
abbrev infWOf (D : InfData) : PlaceW :=
  let S := infS D
  { πIrr := default, μ := pX, μIrr := default, α := 0, e := D.n, c := pC (infc D),
    cinv := pC (D.ℓ ^ D.a),
    ys := (List.range (infN D)).map fun i => if i < D.r then 0 else pC (S.getD (i - D.r) 0),
    M := (D.n - 1) * D.r + infN D,
    z0 := pC (S.getD (infN D - D.r) 0), dinv := pC ((D.n * infs0 D ^ (D.n - 1))⁻¹),
    unif := (List.range D.n).map fun i => if i = D.a then 1 else 0, resgen := [] }

/-- **M1-D9. The fibre at infinity** (one totally ramified rational place, `gcd(n, deg T) = 1`). -/
def fibreInfOf (C : Curve) : FibreW := ⟨pX, [infWOf (infData C)], []⟩

/-! ### The root series -/

/-- A list of rationals as a polynomial. -/
noncomputable def polyL (u : List ℚ) : ℚ[X] := ∑ i ∈ Finset.range u.length, Polynomial.C (u.getD i 0) * X ^ i

lemma coeff_polyL (u : List ℚ) (k : ℕ) : (polyL u).coeff k = u.getD k 0 := by
  rw [polyL, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < u.length
  · rw [Finset.sum_eq_single k (fun b _ hb => if_neg (Ne.symm hb)) (fun h => absurd (Finset.mem_range.2 hk) h),
      if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (by intro h; subst h; exact hk (Finset.mem_range.1 hb))),
      List.getD_eq_default _ _ (by omega)]

/-- The truncated product: `(mulT u v)ₖ = Σ_{i ≤ k} uᵢ v_{k−i}` for `k ≤ K`. -/
lemma powCoeff_spec (s : List ℚ) (n K : ℕ) : powCoeff s n K = (polyL s ^ n).coeff K := by
  have harr : ∀ (u : List ℚ) (i : ℕ), u.toArray.getD i 0 = u.getD i 0 := fun u i => by simp
  unfold powCoeff
  simp only [harr]
  set mulT : List ℚ → List ℚ → List ℚ := fun u v => (List.range (K + 1)).map fun k =>
    ((List.range (k + 1)).map fun i => u.getD i 0 * v.getD (k - i) 0).sum with hmulT
  have key : ∀ m, ∀ k ≤ K, ((List.range m).foldl (fun p _ => mulT p s) [1]).getD k 0 =
      (polyL s ^ m).coeff k := by
    intro m
    induction m with
    | zero =>
      intro k _
      rcases k with _ | k <;> simp [Polynomial.coeff_one]
    | succ m ih =>
      intro k hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ,
        Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [hmulT]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      rw [Risch.GC.list_sum_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih i (by have := Finset.mem_range.1 hi; omega), coeff_polyL]
  exact key n K le_rfl

lemma length_rootCoeffs (n : ℕ) (s0 : ℚ) (G : ℕ → ℚ) (K : ℕ) : (rootCoeffs n s0 G K).length = K := by
  induction K with
  | zero => rfl
  | succ K ih => simp [rootCoeffs, ih]

lemma rootCoeffs_prefix (n : ℕ) (s0 : ℚ) (G : ℕ → ℚ) (j : ℕ) :
    ∀ K, j < K → (rootCoeffs n s0 G K).getD j 0 = (rootCoeffs n s0 G (j + 1)).getD j 0 := by
  intro K hK
  induction K with
  | zero => omega
  | succ K ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hK with h | h
    · rw [← ih h]
      simp only [rootCoeffs]
      rw [List.getD_append _ _ _ _ (by rw [length_rootCoeffs]; exact h)]
    · subst h; rfl

/-- The root's coefficients. -/
def rootC (n : ℕ) (s0 : ℚ) (G : ℕ → ℚ) (k : ℕ) : ℚ := (rootCoeffs n s0 G (k + 1)).getD k 0

lemma rootCoeffs_getD (n : ℕ) (s0 : ℚ) (G : ℕ → ℚ) (K j : ℕ) (hj : j < K) :
    (rootCoeffs n s0 G K).getD j 0 = rootC n s0 G j := rootCoeffs_prefix n s0 G j K hj

lemma rootC_succ (n : ℕ) (s0 : ℚ) (G : ℕ → ℚ) (K : ℕ) (hK : 1 ≤ K) :
    rootC n s0 G K = (G K - powCoeff (rootCoeffs n s0 G K) n K) / (n * s0 ^ (n - 1)) := by
  simp only [rootC, rootCoeffs]
  rw [List.getD_append_right _ _ _ _ (by rw [length_rootCoeffs]), length_rootCoeffs, Nat.sub_self]
  simp [show K ≠ 0 by omega]

lemma rootC_zero (n : ℕ) (s0 : ℚ) (G : ℕ → ℚ) : rootC n s0 G 0 = s0 := by
  simp [rootC, rootCoeffs]

/-- `(A + B)^{n+1} = A^{n+1} + (n+1)·Aⁿ·B + B²·Q`. -/
lemma pow_add_eq_sq {R : Type*} [CommRing R] (A B : R) (n : ℕ) :
    ∃ Q, (A + B) ^ (n + 1) = A ^ (n + 1) + (n + 1) * A ^ n * B + B ^ 2 * Q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨(n + 1) * A ^ n + Q * (A + B), ?_⟩
    rw [pow_succ, hQ]
    push_cast
    ring

/-- The root series: `Sⁿ = G` (`S(0) = s0`, `s0ⁿ = G 0`, `n·s0^{n−1} ≠ 0`). -/
theorem rootC_pow (n : ℕ) (s0 : ℚ) (G : ℕ → ℚ) (h0 : s0 ^ n = G 0) (hd : (n : ℚ) * s0 ^ (n - 1) ≠ 0) :
    (PowerSeries.mk (rootC n s0 G)) ^ n = PowerSeries.mk G := by
  ext K
  rw [PowerSeries.coeff_mk]
  -- only the first `K + 1` coefficients matter
  have htr : PowerSeries.coeff K ((PowerSeries.mk (rootC n s0 G)) ^ n) =
      ((polyL (rootCoeffs n s0 G (K + 1))) ^ n).coeff K := by
    have e1 : (polyL (rootCoeffs n s0 G (K + 1))) = PowerSeries.trunc (K + 1) (PowerSeries.mk (rootC n s0 G)) := by
      ext j
      rw [coeff_polyL, PowerSeries.coeff_trunc]
      split_ifs with hj
      · rw [rootCoeffs_getD _ _ _ _ _ hj, PowerSeries.coeff_mk]
      · exact List.getD_eq_default _ _ (by rw [length_rootCoeffs]; omega)
    have h2 := congrArg (fun p => Polynomial.coeff p K)
      (PowerSeries.trunc_trunc_pow (PowerSeries.mk (rootC n s0 G)) (K + 1) n)
    simp only [PowerSeries.coeff_trunc, if_pos (Nat.lt_succ_self K)] at h2
    rw [← h2, e1, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  rw [htr]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero,
      coeff_polyL]
    simp [rootCoeffs, h0]
  · -- `A_{K+1} = A_K + s_K tᴷ`
    have hsplit : polyL (rootCoeffs n s0 G (K + 1)) =
        polyL (rootCoeffs n s0 G K) + Polynomial.C (rootC n s0 G K) * X ^ K := by
      ext j
      rw [Polynomial.coeff_add, coeff_polyL, coeff_polyL, Polynomial.coeff_C_mul_X_pow]
      rcases lt_trichotomy j K with hj | rfl | hj
      · rw [rootCoeffs_getD _ _ _ _ _ (by omega), rootCoeffs_getD _ _ _ _ _ hj, if_neg (by omega), add_zero]
      · rw [rootCoeffs_getD _ _ _ _ _ (Nat.lt_succ_self _),
          List.getD_eq_default _ _ (by rw [length_rootCoeffs]), if_pos rfl, zero_add]
      · rw [List.getD_eq_default _ _ (by rw [length_rootCoeffs]; omega),
          List.getD_eq_default _ _ (by rw [length_rootCoeffs]; omega), if_neg (by omega), add_zero]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hd
      · omega⟩
    obtain ⟨Q, hQ⟩ := pow_add_eq_sq (polyL (rootCoeffs (m + 1) s0 G K)) (Polynomial.C (rootC (m + 1) s0 G K) * X ^ K) m
    rw [hsplit, hQ, Polynomial.coeff_add, Polynomial.coeff_add]
    have hsq : (((Polynomial.C (rootC (m + 1) s0 G K) * X ^ K) ^ 2 * Q)).coeff K = 0 := by
      rw [mul_pow, ← pow_mul, mul_comm, ← mul_assoc, Polynomial.coeff_mul_X_pow', if_neg (by omega)]
    have h1 : (((m : ℚ[X]) + 1) * polyL (rootCoeffs (m + 1) s0 G K) ^ m *
        (Polynomial.C (rootC (m + 1) s0 G K) * X ^ K)).coeff K =
          (m + 1) * s0 ^ m * rootC (m + 1) s0 G K := by
      have e : ((m : ℚ[X]) + 1) * polyL (rootCoeffs (m + 1) s0 G K) ^ m *
          (Polynomial.C (rootC (m + 1) s0 G K) * X ^ K) =
          (Polynomial.C (((m : ℚ) + 1) * rootC (m + 1) s0 G K) * polyL (rootCoeffs (m + 1) s0 G K) ^ m) *
            X ^ K := by
        rw [Polynomial.C_mul, Polynomial.C_add, Polynomial.C_eq_natCast, Polynomial.C_1]; ring
      rw [e, Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_mul,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero,
        coeff_polyL, rootCoeffs_getD _ _ _ _ _ hK, rootC_zero]
      ring
    rw [hsq, h1, add_zero, ← powCoeff_spec, rootC_succ _ _ _ _ hK]
    simp only [Nat.add_sub_cancel] at hd ⊢
    push_cast at hd ⊢
    have key : ((m : ℚ) + 1) * s0 ^ m * ((G K - powCoeff (rootCoeffs (m + 1) s0 G K) (m + 1) K) /
        (((m : ℚ) + 1) * s0 ^ m)) = G K - powCoeff (rootCoeffs (m + 1) s0 G K) (m + 1) K :=
      mul_div_cancel₀ _ hd
    linear_combination key

/-! ### Arithmetic at infinity -/

lemma invMod_spec {r n : ℕ} (hn : 2 ≤ n) (hcop : Nat.Coprime r n) :
    invMod r n < n ∧ invMod r n * r % n = 1 := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fact (1 < n) := ⟨by omega⟩
  have hex : ∃ a < n, a * r % n = 1 := by
    set u := ZMod.unitOfCoprime r hcop
    refine ⟨((u⁻¹ : (ZMod n)ˣ) : ZMod n).val, ZMod.val_lt _, ?_⟩
    have h1 : ((((u⁻¹ : (ZMod n)ˣ) : ZMod n).val * r : ℕ) : ZMod n) = 1 := by
      push_cast
      rw [ZMod.natCast_zmod_val, show (r : ZMod n) = (u : ZMod n) from (ZMod.coe_unitOfCoprime r hcop).symm,
        Units.inv_mul]
    have := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_one] at this
  obtain ⟨a, ha, har⟩ := hex
  have hsome : ((List.range n).find? fun a => a * r % n == 1 % n).isSome := by
    rw [Option.isSome_iff_ne_none, Ne, List.find?_eq_none]
    push_neg
    exact ⟨a, List.mem_range.2 ha, by simp [har, Nat.mod_eq_of_lt (by omega : 1 < n)]⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hsome
  have hmem := List.mem_of_find?_eq_some hb
  have hp := List.find?_some hb
  simp only [beq_iff_eq, Nat.mod_eq_of_lt (by omega : 1 < n)] at hp
  rw [invMod, hb, Option.getD_some]
  exact ⟨List.mem_range.1 hmem, hp⟩

/-- The arithmetic of the data at infinity on G5's curves. -/
lemma infData_facts {C : Curve} (h : superM1 C = true) :
    ∃ T : PQ, superF C = some T ∧ 2 ≤ C.n ∧ 2 ≤ T.natDegree ∧ Nat.gcd C.n T.natDegree = 1 ∧
      T.natDegree ≤ C.n * C.infExp ∧ infData C = ⟨C.n, C.n * C.infExp - T.natDegree,
        invMod (C.n * C.infExp - T.natDegree) C.n,
        (invMod (C.n * C.infExp - T.natDegree) C.n * (C.n * C.infExp - T.natDegree) - 1) / C.n,
        T.leadingCoeff, -(C.atInf.low.getD 0 0),
        ((List.range C.n).map fun i => i * (C.n * C.infExp - T.natDegree) / C.n).sum, C.infExp⟩ := by
  obtain ⟨T, hT, -⟩ := squarefree_of_superM1 h
  obtain ⟨hV, -, hT0⟩ := superF_valid hT
  have hn2 : 2 ≤ C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  have hsc : inScope5 C = true := by unfold superM1 at h; simp only [Bool.and_eq_true] at h; exact h.1
  unfold inScope5 at hsc
  simp only [hT, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsc
  obtain ⟨⟨hgcd, hg1⟩, -⟩ := hsc
  have hd2 : 2 ≤ T.natDegree := by
    unfold supGenus at hg1
    by_contra hlt
    have : T.natDegree - 1 ≤ 1 := by omega
    have : (C.n - 1) * (T.natDegree - 1) / 2 ≤ (C.n - 1) * 1 / 2 := by
      apply Nat.div_le_div_right; exact Nat.mul_le_mul_left _ this
    interval_cases h2 : T.natDegree <;> simp_all
  have hdk : T.natDegree ≤ C.n * C.infExp := by
    have := natDegree_le_infExp C 0 (by omega)
    have hl : C.low.getD 0 0 = -T := by rw [hT0, neg_neg]
    rw [hl, CPolynomial.toPoly_neg, Polynomial.natDegree_neg, ← CPolynomial.natDegree_toPoly,
      Nat.sub_zero] at this
    exact this
  refine ⟨T, hT, hn2, hd2, hgcd, hdk, ?_⟩
  simp [infData, hT]

lemma infData_arith {C : Curve} {T : PQ} (hn2 : 2 ≤ C.n) (hgcd : Nat.gcd C.n T.natDegree = 1)
    (hdk : T.natDegree ≤ C.n * C.infExp) :
    let r := C.n * C.infExp - T.natDegree
    let a := invMod r C.n
    1 ≤ r ∧ r < C.n * C.infExp + 1 ∧ Nat.Coprime r C.n ∧ a < C.n ∧ a * r = (a * r - 1) / C.n * C.n + 1 := by
  intro r a
  have hcop : Nat.Coprime r C.n := by
    have hg : Nat.gcd r C.n ∣ T.natDegree := by
      have e : T.natDegree = C.n * C.infExp - r := by omega
      rw [e]
      exact Nat.dvd_sub (Dvd.dvd.mul_right (Nat.gcd_dvd_right r C.n) _) (Nat.gcd_dvd_left r C.n)
    have : Nat.gcd r C.n ∣ Nat.gcd C.n T.natDegree := Nat.dvd_gcd (Nat.gcd_dvd_right r C.n) hg
    rw [hgcd] at this
    exact Nat.eq_one_of_dvd_one this
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have : C.n ∣ T.natDegree := ⟨C.infExp, by omega⟩
    have := Nat.eq_one_of_dvd_one (hgcd ▸ Nat.dvd_gcd dvd_rfl this)
    omega
  obtain ⟨ha, har⟩ := invMod_spec hn2 hcop
  refine ⟨hr1, by omega, hcop, ha, ?_⟩
  have har' : a * r % C.n = 1 := har
  have h2 : a * r = C.n * (a * r / C.n) + 1 := by have := Nat.div_add_mod (a * r) C.n; omega
  have h3 : (a * r - 1) / C.n = a * r / C.n := by
    rw [show a * r - 1 = C.n * (a * r / C.n) by omega, Nat.mul_div_cancel_left _ (by omega)]
  rw [h3]; linarith

/-! ### The Hensel conjuncts from a factorization `fPS = t^M·P` -/

lemma hensel_conj {C : Curve} {w : PlaceW} (hμ : (CPolynomial.toPoly w.μ).Monic)
    (hdeg : 0 < (CPolynomial.toPoly w.μ).natDegree) {T : ℕ} (hMT : w.M < T)
    (P : (PowerSeries (Kμ w.μ))[X]) (hfw : fPS C w = Polynomial.C (PowerSeries.X ^ w.M) * P)
    (D0 : Kμ w.μ) (hPbar : P.map PowerSeries.constantCoeff =
      Polynomial.C D0 * (Polynomial.X - Polynomial.C (ev w.μ w.z0)))
    (hD : D0 * ev w.μ w.dinv = 1) :
    (∀ s ∈ w.G C T, ∀ j < w.M, nred w.μ (lget s j) = 0) ∧
    nred w.μ ((List.range ((w.G C T).map fun s => lget s w.M).length).foldl
      (fun a i => a + lget ((w.G C T).map fun s => lget s w.M) i * w.z0 ^ i) 0) = 0 ∧
    nred w.μ ((List.range ((w.G C T).map fun s => lget s w.M).length).foldl
      (fun a (i : ℕ) => a + pC (i : ℚ) * lget ((w.G C T).map fun s => lget s w.M) i * w.z0 ^ (i - 1)) 0 *
        w.dinv) = 1 := by
  have happ : ZApprox w.μ T (w.G C T) (fPS C w) := zapprox_G C w hμ T
  set hZ' := (w.G C T).map fun s => lget s w.M with hZ'def
  have hbar : ∀ i, (P.map PowerSeries.constantCoeff).coeff i = ev w.μ (lget hZ' i) := by
    intro i
    rw [Polynomial.coeff_map, hZ'def, lget_map_lget]
    rw [happ i w.M hMT, hfw, Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [le_refl, ite_true, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff]
  have hbar0 : ∀ i, hZ'.length ≤ i → (P.map PowerSeries.constantCoeff).coeff i = 0 := fun i hi => by
    rw [hbar, lget_eq_zero hi, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro s hs j hj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have hz : zget (w.G C T) i = (w.G C T)[i] := by
      simp [zget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [← hz, ← ev_nred_eq_zero hμ, ev_nred hμ]
    rw [happ i j (lt_trans hj hMT), hfw, Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [show ¬ (w.M ≤ j) by exact Nat.not_le.2 hj, ite_false]
  · rw [← ev_nred_eq_zero hμ, ev_nred hμ]
    rw [foldl_add_range, zero_add, map_sum]
    simp only [map_mul, map_pow, ← hbar]
    rw [← eval_eq_sum_of_coeff _ _ hbar0, hPbar]
    simp
  · apply nred_eq_one hμ hdeg
    rw [map_mul, foldl_add_range, zero_add, map_sum]
    simp only [map_mul, map_pow, ev_pC, map_natCast, ← hbar]
    have : ∑ i ∈ Finset.range hZ'.length, (i : Kμ w.μ) * (P.map PowerSeries.constantCoeff).coeff i *
        ev w.μ w.z0 ^ (i - 1) = ∑ i ∈ Finset.range hZ'.length,
          (P.map PowerSeries.constantCoeff).coeff i * i * ev w.μ w.z0 ^ (i - 1) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [this, ← derivative_eval_eq_sum_of_coeff _ _ hbar0, hPbar]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_sub, Polynomial.derivative_X, sub_zero, mul_one, Polynomial.eval_C]
    exact hD

/-! ### The witness's series -/

section Series

variable (D : InfData)

local notation "κ" => algebraMap ℚ (Kμ pX)

/-- `S` over `ℚ(θ) = ℚ[z]/(z)`. -/
noncomputable def infSk : PowerSeries (Kμ pX) :=
  PowerSeries.map κ (PowerSeries.mk (rootC D.n (infs0 D) (infG D)))

/-- `W = tʳ S`. -/
noncomputable def infWs : PowerSeries (Kμ pX) := PowerSeries.X ^ D.r * infSk D

lemma coeff_infWs (k : ℕ) : PowerSeries.coeff k (infWs D) =
    if D.r ≤ k then κ (rootC D.n (infs0 D) (infG D) (k - D.r)) else 0 := by
  rw [infWs, PowerSeries.coeff_X_pow_mul', infSk, PowerSeries.coeff_map, PowerSeries.coeff_mk]

lemma xPS_infW : xPS (infWOf D) = PowerSeries.C (κ (infc D)) * PowerSeries.X ^ D.n := by
  rw [xPS]
  show PowerSeries.C (ev pX 0) + PowerSeries.C (ev pX (pC (infc D))) *
    PowerSeries.X ^ D.n = _
  rw [map_zero, map_zero, zero_add, ev_pC]

lemma length_infW_ys : (infWOf D).ys.length = infN D := by simp [infWOf]

lemma coeff_yPS_infW (k : ℕ) : PowerSeries.coeff k (yPS (infWOf D)) =
    if k < infN D then PowerSeries.coeff k (infWs D) else 0 := by
  rw [coeff_infWs]
  rw [yPS, PowerSeries.coeff_mk]
  simp only [infWOf, lget]
  by_cases h1 : k < infN D
  · rw [List.getD_eq_getElem _ _ (by simpa using h1)]
    simp only [List.getElem_map, List.getElem_range, if_pos h1]
    by_cases h2 : k < D.r
    · rw [if_pos h2, if_neg (by omega), map_zero]
    · rw [if_neg h2, if_pos (by omega), ev_pC, infS, rootCoeffs_getD _ _ _ _ _ (by omega)]
  · rw [List.getD_eq_default _ _ (by simpa using h1), if_neg h1, map_zero]

/-- The tail `R` with `W = Y_N + t^N R`. -/
noncomputable def infR : PowerSeries (Kμ pX) :=
  PowerSeries.mk fun i => PowerSeries.coeff (i + infN D) (infWs D)

lemma infWs_eq : infWs D = yPS (infWOf D) + PowerSeries.X ^ infN D * infR D := by
  ext k
  rw [map_add, coeff_yPS_infW, PowerSeries.coeff_X_pow_mul', infR, PowerSeries.coeff_mk]
  by_cases h : k < infN D
  · rw [if_pos h, if_neg (by omega), add_zero]
  · rw [if_neg h, if_pos (by omega), zero_add, Nat.sub_add_cancel (by omega)]

/-- `U(c tⁿ) = t^{nr}·G` when `U`'s coefficients below `r` vanish. -/
lemma aeval_xPS_U (hn1 : 1 ≤ D.n) (hU : ∀ m < D.r, (CPolynomial.toPoly D.U).coeff m = 0) :
    Polynomial.aeval (xPS (infWOf D)) (CPolynomial.toPoly D.U) =
      PowerSeries.X ^ (D.n * D.r) * PowerSeries.map κ (PowerSeries.mk (infG D)) := by
  set L := (CPolynomial.toPoly D.U).natDegree + 1
  have hterm : ∀ j i, PowerSeries.coeff j ((CPolynomial.toPoly D.U).coeff i •
      (PowerSeries.C (κ (infc D)) * PowerSeries.X ^ D.n) ^ i) =
      if j = D.n * i then κ ((CPolynomial.toPoly D.U).coeff i * infc D ^ i) else 0 := by
    intro j i
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply, mul_pow, ← map_pow, ← pow_mul, ← mul_assoc,
      ← map_mul, PowerSeries.coeff_C_mul_X_pow, map_mul, map_pow]
  ext j
  rw [xPS_infW, Polynomial.aeval_eq_sum_range, map_sum, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_map, PowerSeries.coeff_mk]
  simp only [hterm]
  by_cases hdv : D.n ∣ j
  · obtain ⟨q, rfl⟩ := hdv
    rw [Finset.sum_eq_single q (fun i _ hiq => if_neg (fun h => hiq
      (Nat.eq_of_mul_eq_mul_left (by omega) h).symm)) (fun hq => by
        rw [if_pos rfl, Polynomial.coeff_eq_zero_of_natDegree_lt (by simp [L] at hq; omega),
          zero_mul, map_zero]), if_pos rfl]
    by_cases hrq : D.r ≤ q
    · rw [if_pos (Nat.mul_le_mul_left _ hrq), infG, ← Nat.mul_sub, Nat.mul_mod_right, if_pos rfl,
        Nat.mul_div_cancel_left _ (by omega), Nat.add_sub_cancel' hrq, ← CPolynomial.toPoly_coeff]
      simp only [infc]; ring_nf
    · rw [if_neg (fun h => hrq (Nat.le_of_mul_le_mul_left h (by omega))), hU q (by omega), zero_mul,
        map_zero]
  · rw [Finset.sum_eq_zero (fun i _ => if_neg (fun h => hdv ⟨i, h⟩))]
    split_ifs with hj
    · rw [infG, if_neg]
      · rw [map_zero]
      · intro h0
        exact hdv (by
          have := Nat.dvd_of_mod_eq_zero h0
          have h2 : D.n ∣ D.n * D.r := Dvd.intro _ rfl
          have := (Nat.dvd_add_right h2).2 this
          rwa [Nat.add_sub_cancel' hj] at this)
    · rfl

end Series

section Fac

variable (D : InfData)

local notation "κ" => algebraMap ℚ (Kμ pX)

/-- `f(x(t), Y_N + t^N Z) = (Y_N + t^N Z)ⁿ − U(x(t))` on the curve at infinity. -/
lemma fPS_infW (C : Curve) (hn : C.atInf.n = D.n) (hn1 : 1 ≤ D.n)
    (hlow0 : C.atInf.low.getD 0 0 = -D.U)
    (hlowi : ∀ i, 1 ≤ i → i < D.n → C.atInf.low.getD i 0 = 0) :
    fPS C.atInf (infWOf D) = yZ (infWOf D) ^ D.n -
      Polynomial.C (Polynomial.aeval (xPS (infWOf D)) (CPolynomial.toPoly D.U)) := by
  rw [fPS, Risch.GC.list_sum_range, hn, Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega)]
  have hmid : ∑ i ∈ Finset.Ico 1 D.n, Polynomial.C (Polynomial.aeval (xPS (infWOf D))
      (CPolynomial.toPoly (coefA C.atInf i))) * yZ (infWOf D) ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    rw [coefA, hn, if_neg (by omega), hlowi i h1 h2, CPolynomial.toPoly_zero, map_zero, map_zero,
      zero_mul]
  rw [hmid, coefA, coefA, hn, if_neg (by omega), if_pos rfl, hlow0, CPolynomial.toPoly_neg,
    CPolynomial.toPoly_one, map_one, map_neg, map_neg, pow_zero, mul_one, map_one, one_mul]
  ring

lemma infWs_pow (hs : infs0 D ^ D.n = infG D 0) (hd : (D.n : ℚ) * infs0 D ^ (D.n - 1) ≠ 0) :
    infWs D ^ D.n = PowerSeries.X ^ (D.n * D.r) * PowerSeries.map κ (PowerSeries.mk (infG D)) := by
  rw [infWs, mul_pow, ← pow_mul, mul_comm D.r D.n, infSk, ← map_pow, rootC_pow _ _ _ hs hd]

/-- The factorization `fPS = t^M·P` with `P mod t = n·s0^{n−1}·(X − W_N)`. -/
lemma fPS_infW_fac (C : Curve) (hn : C.atInf.n = D.n) (hn1 : 1 ≤ D.n)
    (hlow0 : C.atInf.low.getD 0 0 = -D.U)
    (hlowi : ∀ i, 1 ≤ i → i < D.n → C.atInf.low.getD i 0 = 0)
    (hU : ∀ m < D.r, (CPolynomial.toPoly D.U).coeff m = 0)
    (hs : infs0 D ^ D.n = infG D 0) (hd : (D.n : ℚ) * infs0 D ^ (D.n - 1) ≠ 0)
    (hrN : D.r < infN D) :
    ∃ P : (PowerSeries (Kμ pX))[X], fPS C.atInf (infWOf D) =
        Polynomial.C (PowerSeries.X ^ (infWOf D).M) * P ∧
      P.map PowerSeries.constantCoeff = Polynomial.C ((D.n : Kμ pX) * κ (infs0 D) ^ (D.n - 1)) *
        (Polynomial.X - Polynomial.C (ev pX (infWOf D).z0)) := by
  set N := infN D
  set W := infWs D
  set Sk := infSk D
  set R := infR D
  set Y : (PowerSeries (Kμ pX))[X] := Polynomial.X - Polynomial.C R with hY
  set A : (PowerSeries (Kμ pX))[X] := Polynomial.C W
  set E : (PowerSeries (Kμ pX))[X] := Polynomial.C Sk + Polynomial.C (PowerSeries.X ^ (N - D.r)) * Y
  have hW : W = yPS (infWOf D) + PowerSeries.X ^ N * R := infWs_eq D
  have hyZ : yZ (infWOf D) = A + Polynomial.C (PowerSeries.X ^ N) * Y := by
    rw [yZ, length_infW_ys, hY, show A = Polynomial.C W from rfl, hW]
    simp only [map_add, map_mul]
    ring
  have hAB : A + Polynomial.C (PowerSeries.X ^ N) * Y = Polynomial.C (PowerSeries.X ^ D.r) * E := by
    have : (PowerSeries.X : PowerSeries (Kμ pX)) ^ N =
        PowerSeries.X ^ D.r * PowerSeries.X ^ (N - D.r) := by
      rw [← pow_add, Nat.add_sub_cancel' hrN.le]
    rw [show A = Polynomial.C W from rfl, show W = PowerSeries.X ^ D.r * Sk from rfl, this]
    simp only [E, map_mul, map_add]
    ring
  have hA : A = Polynomial.C (PowerSeries.X ^ D.r) * Polynomial.C Sk := by
    rw [show A = Polynomial.C W from rfl, ← map_mul]; rfl
  set Q' : (PowerSeries (Kμ pX))[X] := ∑ i ∈ Finset.range D.n, E ^ i * Polynomial.C Sk ^ (D.n - 1 - i)
  refine ⟨Q' * Y, ?_, ?_⟩
  · rw [fPS_infW D C hn hn1 hlow0 hlowi, aeval_xPS_U D hn1 hU, ← infWs_pow D hs hd, hyZ]
    have hgeom := geom_sum₂_mul (A + Polynomial.C (PowerSeries.X ^ N) * Y) A D.n
    rw [show Polynomial.C (W ^ D.n) = A ^ D.n by rw [map_pow], ← hgeom, add_sub_cancel_left]
    have hterm : ∀ i ∈ Finset.range D.n, (A + Polynomial.C (PowerSeries.X ^ N) * Y) ^ i *
        A ^ (D.n - 1 - i) = Polynomial.C (PowerSeries.X ^ (D.r * (D.n - 1))) *
          (E ^ i * Polynomial.C Sk ^ (D.n - 1 - i)) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [hAB, hA, mul_pow, mul_pow, ← map_pow, ← map_pow, ← pow_mul, ← pow_mul]
      have : D.r * (D.n - 1) = D.r * i + D.r * (D.n - 1 - i) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [this, pow_add, map_mul]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    show _ = Polynomial.C (PowerSeries.X ^ ((D.n - 1) * D.r + N)) * _
    rw [pow_add, map_mul, mul_comm (D.n - 1) D.r]
    ring
  · have hS0 : PowerSeries.constantCoeff Sk = κ (infs0 D) := by
      rw [show Sk = infSk D from rfl, infSk, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_map, PowerSeries.coeff_mk, rootC_zero]
    have hR0 : PowerSeries.constantCoeff R = ev pX (infWOf D).z0 := by
      rw [show R = infR D from rfl, infR, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_mk, zero_add, coeff_infWs, if_pos hrN.le]
      show _ = ev pX (pC ((infS D).getD (infN D - D.r) 0))
      rw [ev_pC, infS, rootCoeffs_getD _ _ _ _ _ (by omega)]
    have hX0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries (Kμ pX)) ^ (N - D.r)) = 0 := by
      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
    have hE : E.map PowerSeries.constantCoeff = Polynomial.C (κ (infs0 D)) := by
      simp only [E, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hS0, hX0, map_zero,
        zero_mul, add_zero]
    rw [Polynomial.map_mul, Polynomial.map_sum]
    simp only [Polynomial.map_mul, Polynomial.map_pow, hE, Polynomial.map_C, hS0]
    rw [hY, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hR0]
    have hsum : ∑ i ∈ Finset.range D.n, Polynomial.C (κ (infs0 D)) ^ i *
        Polynomial.C (κ (infs0 D)) ^ (D.n - 1 - i) =
        Polynomial.C ((D.n : Kμ pX) * κ (infs0 D) ^ (D.n - 1)) := by
      rw [Finset.sum_congr rfl fun i hi => by
        rw [← pow_add, Nat.add_sub_cancel' (by have := Finset.mem_range.1 hi; omega)]]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_mul, map_natCast, ← map_pow]
    rw [hsum]

end Fac

/-! ### The readings -/

lemma lget_numPolyL_biInf (C : Curve) (u : List PQ) (i : ℕ) (hi : i < C.n) :
    lget (numPolyL (biInf C) C.n u) i = lget u i * denExcept (biInf C) C.n i := by
  have key : ∀ m ≤ C.n, lget ((List.range m).foldl (fun acc j =>
      ladd acc (lscale (lget u j * denExcept (biInf C) C.n j) ((biInf C).num.getD j []))) []) i =
      if i < m then lget u i * denExcept (biInf C) C.n i else 0 := by
    intro m hm
    induction m with
    | zero => simp [lget]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, lget_ladd, ih (by omega),
        lget_lscale]
      have hrow : lget ((biInf C).num.getD m []) i = if m = i then 1 else 0 := by
        simp [biInf, powB, lget, List.getD_eq_getElem?_getD, show m < C.n by omega, hi]
      rw [hrow]
      by_cases hmi : m = i
      · subst hmi; simp
      · by_cases h : i < m
        · simp [h, hmi, show i < m + 1 by omega]
        · simp [h, hmi, show ¬ i < m + 1 by omega]
  rw [numPolyL, key C.n le_rfl, if_pos hi]

lemma list_prod_X_pow (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map fun k => (X : ℚ[X]) ^ f k).prod = X ^ ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, List.sum_append, ih, pow_add]
    simp

/-! ### Constants of the witness (`μ = π = z`) -/

lemma toPoly_pX : CPolynomial.toPoly pX = X := by rw [pX, CPolynomial.X_toPoly]

lemma pX_monic : (CPolynomial.toPoly pX).Monic := by rw [toPoly_pX]; exact Polynomial.monic_X

lemma pX_natDegree_pos : 0 < (CPolynomial.toPoly pX).natDegree := by rw [toPoly_pX, Polynomial.natDegree_X]; omega

lemma pX_natDegree : pX.natDegree = 1 := by
  rw [CPolynomial.natDegree_toPoly, toPoly_pX, Polynomial.natDegree_X]

lemma checkIrrQZ_pX : checkIrrQZ pX default none = true := by
  have hlc : pX.leadingCoeff = 1 := by
    rw [CPolynomial.leadingCoeff_toPoly, toPoly_pX, Polynomial.leadingCoeff_X]
  simp [checkIrrQZ, checkIrrQ, hlc, pX_natDegree]

lemma ev_pX_self : ev pX pX = 0 := by
  rw [ev_apply]; exact AdjoinRoot.mk_self

lemma kappa_injective : Function.Injective (algebraMap ℚ (Kμ pX)) :=
  AdjoinRoot.of.injective_of_degree_ne_zero (by rw [toPoly_pX, Polynomial.degree_X]; exact one_ne_zero)

lemma nred_pX_alpha : nred pX (sevalQ pX 1 pX [0]).head! = 0 := by
  have hx : Approx pX 1 [0] (PowerSeries.C (ev pX 0)) := by
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [lget]
  have h := approx_sevalQ pX_monic le_rfl pX hx 0 one_pos
  have hX : Polynomial.aeval (PowerSeries.C (ev pX 0)) (CPolynomial.toPoly pX) = PowerSeries.C (ev pX 0) := by
    conv_lhs => arg 2; rw [toPoly_pX]
    exact Polynomial.aeval_X _
  rw [hX, map_zero, PowerSeries.coeff_zero_C, ← head!_eq_lget] at h
  rw [← ev_nred_eq_zero pX_monic, ev_nred pX_monic, h]

/-! ### M1-S6 -/

/-- **M1-S6 (P3 complete, infinity; against `biInf`).** -/
theorem checkFibre_fibreInfOf (C : Curve) (h : superM1 C = true) :
    checkFibre C.atInf (biInf C) (fibreInfOf C) = true := by
  obtain ⟨T, hT, hn2, hd2, hgcd, hdk, hD⟩ := infData_facts h
  obtain ⟨hr1, -, hcop, ha, har⟩ := infData_arith hn2 hgcd hdk
  set D := infData C with hDdef
  set r := C.n * C.infExp - T.natDegree with hr
  have hDn : D.n = C.n := by rw [hD]
  have hDr : D.r = r := by rw [hD]
  have hDa : D.a = invMod r C.n := by rw [hD]
  have hDb : D.b = (invMod r C.n * r - 1) / C.n := by rw [hD]
  have hDl : D.ℓ = T.leadingCoeff := by rw [hD]
  have hDU : D.U = -(C.atInf.low.getD 0 0) := by rw [hD]
  have hDs : D.sumA = ((List.range C.n).map fun i => i * r / C.n).sum := by rw [hD]
  haveI : Fact (Irreducible C.toPolyK) := ⟨irreducible_of_checkEis' C _ (checkEis_eisOf C h)⟩
  simp only [checkFibre, fibreInfOf, ← hDdef, List.all_cons, List.all_nil, Bool.and_true,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
    Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  rotate_left
  · show pX.natDegree % pX.natDegree = 0; rw [pX_natDegree]
  · show D.n * (pX.natDegree / pX.natDegree) + 0 = C.n; rw [pX_natDegree, hDn]; simp
  · decide
  · simp
  simp only [checkPlace, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  -- the data's facts
  have hℓ : T.leadingCoeff ≠ 0 := by
    intro h0
    rw [CPolynomial.leadingCoeff_toPoly, Polynomial.leadingCoeff_eq_zero] at h0
    have := congrArg Polynomial.natDegree h0
    rw [← CPolynomial.natDegree_toPoly, Polynomial.natDegree_zero] at this
    omega
  have hTi := superF_atInf hT
  obtain ⟨-, hdropi, -⟩ := superF_valid hTi
  have hlow0 : C.atInf.low.getD 0 0 = -D.U := by rw [hDU, neg_neg]
  have hlowi : ∀ i, 1 ≤ i → i < D.n → C.atInf.low.getD i 0 = 0 := by
    intro i hi1 hin
    have hlen : C.atInf.low.length = C.n := by simp [Curve.atInf]
    have hm : C.atInf.low[i]'(by omega) ∈ C.atInf.low.drop 1 := by
      rw [List.mem_iff_getElem]; exact ⟨i - 1, by simp; omega, by simp; congr 1; omega⟩
    rw [List.getD_eq_getElem _ _ (by omega)]
    simpa using (List.all_eq_true.1 hdropi) _ hm
  have hUc : ∀ m, (CPolynomial.toPoly D.U).coeff m =
      if m ≤ C.n * C.infExp then (CPolynomial.toPoly T).coeff (C.n * C.infExp - m) else 0 := by
    intro m; rw [hDU]; exact coeff_U_atInf hT m
  have hU : ∀ m < D.r, (CPolynomial.toPoly D.U).coeff m = 0 := by
    intro m hm
    rw [hUc, if_pos (by omega)]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [← CPolynomial.natDegree_toPoly]; omega
  have hUr : D.U.coeff D.r = D.ℓ := by
    rw [← CPolynomial.toPoly_coeff, hUc, if_pos (by omega), hDr, hDl,
      show C.n * C.infExp - r = T.natDegree by omega, CPolynomial.natDegree_toPoly,
      CPolynomial.leadingCoeff_toPoly]
    rfl
  have har' : D.a * D.r = D.b * D.n + 1 := by rw [hDa, hDr, hDb, hDn]; exact har
  have hs : infs0 D ^ D.n = infG D 0 := by
    rw [infG, if_pos (Nat.zero_mod _), Nat.zero_div, add_zero, hUr, infs0, inv_pow, ← pow_mul,
      inv_pow, ← pow_mul, har']
    have hl : D.ℓ ≠ 0 := by rw [hDl]; exact hℓ
    rw [pow_succ]
    field_simp
  have hd : (D.n : ℚ) * infs0 D ^ (D.n - 1) ≠ 0 := by
    have hl : D.ℓ ≠ 0 := by rw [hDl]; exact hℓ
    refine mul_ne_zero (by rw [hDn]; exact_mod_cast (by omega : C.n ≠ 0)) (pow_ne_zero _ ?_)
    rw [infs0]; exact inv_ne_zero (pow_ne_zero _ hl)
  have hn1 : 1 ≤ D.n := by rw [hDn]; omega
  have hrN : D.r < infN D := by rw [infN]; omega
  -- the denominator series: `c^{Σa} t^{n Σa}`
  set κ := algebraMap ℚ (Kμ pX) with hκ
  set Tt := max ((infWOf D).M + 1) ((infWOf D).ys.length + 1) with hTt
  set o := D.n * D.sumA with ho
  have hNlen : (infWOf D).ys.length = infN D := length_infW_ys D
  have hoN : o + 1 < infN D := by rw [infN]; omega
  have hNT : infN D < Tt := by rw [hTt, hNlen]; omega
  have hc0 : κ (infc D) ≠ 0 := by
    rw [hκ, ne_eq, ← map_zero (algebraMap ℚ (Kμ pX))]
    intro h0
    exact (inv_ne_zero (pow_ne_zero _ (show D.ℓ ≠ 0 by rw [hDl]; exact hℓ))) (kappa_injective h0)
  have hdenT : ∀ k < C.n, CPolynomial.toPoly (lget (biInf C).den k) = X ^ (k * r / C.n) := by
    intro k hk
    have : lget (biInf C).den k = pX ^ (k * r / C.n) := by
      simp [biInf, infA, hT, lget, List.getD_eq_getElem?_getD, hk, hr]
    rw [this, pX, CPolynomial.toPoly_pow, CPolynomial.X_toPoly]
  have hdall : CPolynomial.toPoly (denExcept (biInf C) C.atInf.n C.atInf.n) = X ^ D.sumA := by
    show CPolynomial.toPoly (denExcept (biInf C) C.n C.n) = _
    rw [toPoly_denAll, List.map_congr_left (fun k hk => hdenT k (List.mem_range.1 hk)),
      list_prod_X_pow, hDs]
  have hden_ser : Polynomial.aeval (xPS (infWOf D)) (CPolynomial.toPoly
      (denExcept (biInf C) C.atInf.n C.atInf.n)) = PowerSeries.C (κ (infc D) ^ D.sumA) * PowerSeries.X ^ o := by
    rw [hdall, map_pow, Polynomial.aeval_X, xPS_infW, mul_pow, ← map_pow, ← pow_mul]
  have hde : ∀ u, sord pX Tt ((infWOf D).elemSeries C.atInf (biInf C) Tt u).2 = o := by
    intro u
    refine sord_eq_of_coeff pX_monic (approx_elem_den (w := infWOf D) pX_monic Tt u) (fun j hj => ?_) ?_
      (by omega) (by omega)
    · rw [hden_ser, PowerSeries.coeff_C_mul_X_pow, if_neg (by omega)]
    · rw [hden_ser, PowerSeries.coeff_C_mul_X_pow, if_pos rfl, ← map_pow]
      intro h0
      exact pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ (show D.ℓ ≠ 0 by rw [hDl]; exact hℓ)))
        (kappa_injective (h0.trans (map_zero _).symm))
  have hY : ∀ k < infN D, ev (infWOf D).μ (lget (infWOf D).ys k) = PowerSeries.coeff k (infWs D) := by
    intro k hk
    have := coeff_yPS_infW D k
    rw [if_pos hk] at this
    rw [← this, yPS, PowerSeries.coeff_mk]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨checkIrrQZ_pX, checkIrrQZ_pX⟩, by show 1 ≤ D.n; exact hn1⟩, nred_pX_alpha⟩, ?_⟩, ?_⟩, ?_⟩,
    ?_⟩, ?_⟩
  · apply nred_eq_one pX_monic pX_natDegree_pos
    show ev pX (pC (infc D) * pC (D.ℓ ^ D.a)) = 1
    rw [map_mul, ev_pC, ev_pC, ← map_mul, infc, inv_mul_cancel₀ (pow_ne_zero _ (by rw [hDl]; exact hℓ)),
      map_one]
  · show (infWOf D).ys.length ≤ (D.n - 1) * D.r + infN D
    rw [length_infW_ys]; omega
  · obtain ⟨P, hfw, hPbar⟩ := fPS_infW_fac D C (by show C.n = D.n; rw [hDn]) hn1 hlow0 hlowi hU hs hd hrN
    refine hensel_conj (C := C.atInf) (w := infWOf D)
      (T := max ((infWOf D).M + 1) ((infWOf D).ys.length + 1)) pX_monic pX_natDegree_pos
      (lt_max_of_lt_left (Nat.lt_succ_self _)) P hfw _ hPbar ?_
    show (D.n : Kμ pX) * algebraMap ℚ (Kμ pX) (infs0 D) ^ (D.n - 1) *
      ev pX (pC ((D.n * infs0 D ^ (D.n - 1))⁻¹)) = 1
    rw [ev_pC, ← map_pow, ← map_natCast (algebraMap ℚ (Kμ pX)), ← map_mul, ← map_mul,
      mul_inv_cancel₀ hd, map_one]
  · -- the uniformizer `b_a`: order `n Σa + 1`
    refine ⟨by rw [hde, hNlen]; omega, ?_⟩
    rw [hde]
    have happ := approx_elem_num (C := C.atInf) (B := biInf C) (w := infWOf D) pX_monic
      (N := infN D) (T := Tt) hNT.le hY (infWOf D).unif
    have hb : D.a * r / C.n = D.b := by
      rw [← hDr, har', hDn, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < C.n),
        Nat.div_eq_of_lt (by omega : 1 < C.n), zero_add]
    have hdenA : CPolynomial.toPoly (denExcept (biInf C) C.n D.a) = X ^ (D.sumA - D.b) := by
      have h1 := toPoly_denExcept_mul (biInf C) C.n D.a (by rw [hDa]; exact ha)
      rw [hdenT _ (by rw [hDa]; exact ha), hb] at h1
      have h2 : CPolynomial.toPoly (denExcept (biInf C) C.n C.n) = X ^ D.sumA := hdall
      rw [h2] at h1
      have hbs : D.b ≤ D.sumA := by
        rw [hDs, ← hb]
        exact List.le_sum_of_mem (List.mem_map.2 ⟨D.a, List.mem_range.2 (by rw [hDa]; exact ha), rfl⟩)
      have h3 : (X : ℚ[X]) ^ D.sumA = X ^ (D.sumA - D.b) * X ^ D.b := by
        rw [← pow_add, Nat.sub_add_cancel hbs]
      rw [h3] at h1
      exact mul_right_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) h1
    have hnum : ∀ i ∈ Finset.range C.atInf.n, Polynomial.aeval (xPS (infWOf D))
        (CPolynomial.toPoly (lget (numPolyL (biInf C) C.atInf.n (infWOf D).unif) i)) * infWs D ^ i =
        if i = D.a then PowerSeries.C (κ (infc D) ^ (D.sumA - D.b)) *
          PowerSeries.X ^ (D.n * (D.sumA - D.b)) * infWs D ^ D.a else 0 := by
      intro i hi
      have hi' : i < C.n := Finset.mem_range.1 hi
      rw [show C.atInf.n = C.n from rfl, lget_numPolyL_biInf C _ i hi']
      have hu : lget (infWOf D).unif i = if i = D.a then 1 else 0 := by
        show lget ((List.range D.n).map fun i => if i = D.a then (1 : PQ) else 0) i = _
        simp [lget, List.getD_eq_getElem?_getD, hDn, hi']
      rw [hu]
      split_ifs with hia
      · subst hia
        rw [one_mul, hdenA, map_pow, Polynomial.aeval_X, xPS_infW, mul_pow, ← map_pow, ← pow_mul]
      · rw [zero_mul, CPolynomial.toPoly_zero, map_zero, zero_mul]
    rw [Finset.sum_congr rfl hnum, Finset.sum_ite_eq' (Finset.range C.atInf.n) D.a,
      if_pos (Finset.mem_range.2 (by show D.a < C.n; rw [hDa]; exact ha))] at happ
    -- the series `c^{Σa−b} t^{n(Σa−b)} · tʳᵃ S^a` has order `n Σa + 1`
    have hord : D.n * (D.sumA - D.b) + D.r * D.a = o + 1 := by
      have hbs : D.b ≤ D.sumA := by
        rw [hDs, ← hb]
        exact List.le_sum_of_mem (List.mem_map.2 ⟨D.a, List.mem_range.2 (by rw [hDa]; exact ha), rfl⟩)
      rw [ho, Nat.mul_sub, mul_comm D.r D.a, har']
      have : D.n * D.b ≤ D.n * D.sumA := Nat.mul_le_mul_left _ hbs
      rw [mul_comm D.b D.n]; omega
    have hser : PowerSeries.C (κ (infc D) ^ (D.sumA - D.b)) * PowerSeries.X ^ (D.n * (D.sumA - D.b)) *
        infWs D ^ D.a = PowerSeries.C (κ (infc D) ^ (D.sumA - D.b)) * PowerSeries.X ^ (o + 1) *
          infSk D ^ D.a := by
      rw [infWs, mul_pow, ← pow_mul, ← hord, pow_add]; ring
    rw [hser] at happ
    refine sord_eq_of_coeff pX_monic happ (fun j hj => ?_) ?_ (by omega) (by omega)
    · rw [mul_assoc, mul_comm (PowerSeries.X ^ (o + 1)), ← mul_assoc, PowerSeries.coeff_mul_X_pow',
        if_neg (by omega)]
    · rw [mul_assoc, mul_comm (PowerSeries.X ^ (o + 1)), ← mul_assoc, PowerSeries.coeff_mul_X_pow',
        if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
        map_pow, PowerSeries.constantCoeff_C, map_pow]
      have hS0 : PowerSeries.constantCoeff (infSk D) = κ (infs0 D) := by
        rw [infSk, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_mk, rootC_zero]
      rw [hS0, ← map_pow, ← map_pow, ← map_mul]
      intro h0
      have hl : D.ℓ ≠ 0 := by rw [hDl]; exact hℓ
      refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hl)))
        (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hl))) (kappa_injective (h0.trans (map_zero _).symm))
  · -- the residue generator `0`
    rw [hde]
    have happ := approx_elem_num (C := C.atInf) (B := biInf C) (w := infWOf D) pX_monic
      (N := infN D) (T := Tt) hNT.le hY []
    have hzero : ∀ i, CPolynomial.toPoly (lget (numPolyL (biInf C) C.atInf.n []) i) = 0 := by
      intro i
      by_cases hi : i < C.n
      · rw [show C.atInf.n = C.n from rfl, lget_numPolyL_biInf C [] i hi]; simp [lget]
      · rw [lget_eq_zero, CPolynomial.toPoly_zero]
        exact le_trans (length_foldl_ladd _ C.n C.n fun k hk => by
          rw [lscale, List.length_map]; exact (length_powB_num C.n k hk).le) (by
            show C.n ≤ i; omega)
    simp only [hzero, map_zero, zero_mul, Finset.sum_const_zero] at happ
    refine ⟨⟨by rw [hNlen]; omega, le_sord_of_coeff pX_monic happ (fun j _ => by simp) (by omega) (by omega)⟩, ?_⟩
    rw [← ev_nred_eq_zero pX_monic, ev_nred pX_monic, map_sub, map_mul, happ o (by omega), ev_pX_self]
    simp

end Risch.AlgC.M1
