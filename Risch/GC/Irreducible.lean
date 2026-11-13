import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Risch.GC.Defs
import Risch.Jac.Disc.Integral

/-!
# General curves: the irreducibility certificate (ADR 0025, stage G1a: S1, S2)

* `rabin`: Rabin's test, the sufficiency direction, over a finite field (Mathlib polynomials). The
  core is Mathlib's `Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`.
* The computable checker `rabinCheck` (ADR 0025 G1-E2) agrees with it (`powMod`, `frob` as remainders
  of powers; `%` by a monic polynomial is Mathlib's `%`).
* **S2** `irreducible_of_checkIrrQ`: Rabin over `𝔽_q` ⇒ irreducible over `ℤ_[q]`
  (`Monic.irreducible_of_irreducible_map`) ⇒ over `ℚ_[q]` (Gauss) ⇒ over `ℚ`.
* **S1** `irreducible_of_checkIrr`: S2 for `f(a, y)`, specialization along `evalRingHom a`, then Gauss
  from `ℚ[x]` to `ℚ(x)`.
-/

open Polynomial

namespace Risch.GC

section Rabin

variable {k : Type*} [Field k] [Fintype k]

/-- **Rabin's test (sufficiency).** A monic `g` of degree `n ≥ 1` over a finite field with
`g ∣ X^(qⁿ) − X` and, for every prime `r ∣ n`, `X^(q^(n/r)) − X` coprime to `g`, is irreducible. -/
theorem rabin {g : k[X]} (hg : g.Monic) (hn : 0 < g.natDegree)
    (hdiv : g ∣ X ^ (Fintype.card k) ^ g.natDegree - X)
    (hcop : ∀ r : ℕ, r.Prime → r ∣ g.natDegree →
      IsCoprime (X ^ (Fintype.card k) ^ (g.natDegree / r) - X : k[X]) g) :
    Irreducible g := by
  have hg0 : g ≠ 0 := hg.ne_zero
  have hgu : ¬ IsUnit g := fun hu => by
    rw [Polynomial.natDegree_eq_zero_of_isUnit hu] at hn; exact lt_irrefl 0 hn
  obtain ⟨h, hirr, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
  have hcard : Nat.card k = Fintype.card k := Nat.card_eq_fintype_card
  -- deg h ∣ n
  have hdn : h.natDegree ∣ g.natDegree := by
    rw [hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, hcard]
    exact hdvd.trans hdiv
  have hpos : 0 < h.natDegree := hirr.natDegree_pos
  -- deg h = n
  have heq : h.natDegree = g.natDegree := by
    by_contra hne
    obtain ⟨m, hm⟩ := hdn
    have hm1 : m ≠ 1 := fun h1 => hne (by rw [hm, h1, mul_one])
    obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm1
    have hrn : r ∣ g.natDegree := hm ▸ dvd_mul_of_dvd_right hrm _
    have hdr : h.natDegree ∣ g.natDegree / r := by
      obtain ⟨m', rfl⟩ := hrm
      refine ⟨m', ?_⟩
      rw [hm, ← mul_assoc, mul_comm _ r, mul_assoc, Nat.mul_div_cancel_left _ hr.pos]
    have h1 : h ∣ X ^ (Fintype.card k) ^ (g.natDegree / r) - X := by
      rw [← hcard]; exact (hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).1 hdr
    exact hirr.not_isUnit ((hcop r hr hrn).isUnit_of_dvd' h1 hdvd)
  -- g = h · u with deg u = 0, so g is associated to h
  obtain ⟨u, rfl⟩ := hdvd
  have hu0 : u ≠ 0 := right_ne_zero_of_mul hg0
  have hh0 : h ≠ 0 := left_ne_zero_of_mul hg0
  have hdu : u.natDegree = 0 := by
    rw [natDegree_mul hh0 hu0] at heq; omega
  have huu : IsUnit u := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdu]
    exact Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 fun h0 => hu0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdu, h0, map_zero]))
  exact (irreducible_mul_isUnit huu).2 hirr

end Rabin

section Bridge

open CompPoly

/-- A list sum over `List.range` is the `Finset` sum. -/
lemma list_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- `toPoly` of a list sum. -/
lemma toPoly_list_sum {R : Type*} [CommRing R] [BEq R] [LawfulBEq R] [Nontrivial R]
    (l : List (CPolynomial R)) : CPolynomial.toPoly l.sum = (l.map CPolynomial.toPoly).sum :=
  map_list_sum (CPolynomial.ringEquiv (R := R)) l

variable {F : Type} [Field F] [BEq F] [LawfulBEq F]

/-- `%` by a monic polynomial is Mathlib's `%` (CompPoly's carries the factor `lc⁻¹`). -/
lemma toPoly_mod_monic {a m : CPolynomial F} (hm : (CPolynomial.toPoly m).Monic) :
    CPolynomial.toPoly (a % m) = CPolynomial.toPoly a % CPolynomial.toPoly m := by
  show CPolynomial.toPoly (a.mod m) = _
  rw [CPolynomial.mod_toPoly_eq_smul_mod, CPolynomial.leadingCoeff_toPoly, hm.leadingCoeff, inv_one,
    one_smul]

omit [BEq F] [LawfulBEq F] in
lemma dvd_sub_of_mod_eq {a b M : F[X]} (h : a % M = b % M) : M ∣ a - b := by
  have ha := EuclideanDomain.div_add_mod a M
  have hb := EuclideanDomain.div_add_mod b M
  exact ⟨a / M - b / M, by linear_combination -ha + hb + h⟩

omit [BEq F] [LawfulBEq F] in
lemma dvd_mod_sub (a M : F[X]) : M ∣ a % M - a :=
  ⟨-(a / M), by linear_combination EuclideanDomain.div_add_mod a M⟩

omit [BEq F] [LawfulBEq F] in
lemma mod_mod' (a M : F[X]) : a % M % M = a % M := Polynomial.mod_eq_of_dvd_sub (dvd_mod_sub a M)

omit [BEq F] [LawfulBEq F] in
lemma pow_mod' (a M : F[X]) (n : ℕ) : (a % M) ^ n % M = a ^ n % M :=
  Polynomial.mod_eq_of_dvd_sub ((dvd_mod_sub a M).trans (sub_dvd_pow_sub_pow _ _ n))

variable (q : ℕ) [Fact q.Prime]

lemma toPoly_powMod (m b : Poly (ZMod q)) (hm : (CPolynomial.toPoly m).Monic) (e : ℕ) :
    CPolynomial.toPoly (powMod q m b e) = CPolynomial.toPoly b ^ e % CPolynomial.toPoly m := by
  set M := CPolynomial.toPoly m
  set B := CPolynomial.toPoly b
  have hmod : ∀ a : Poly (ZMod q), CPolynomial.toPoly (a % m) = CPolynomial.toPoly a % M :=
    fun a => toPoly_mod_monic hm
  have h0 : (1 % m * (1 % m)) % m = (1 % m : Poly (ZMod q)) := by
    apply CPolynomial.toPoly_injective
    rw [hmod, CPolynomial.toPoly_mul, hmod, CPolynomial.toPoly_one, ← Polynomial.mul_mod, one_mul]
  induction e using Nat.binaryRec with
  | zero => simp only [powMod, Nat.binaryRec_zero, hmod, CPolynomial.toPoly_one, pow_zero]
  | bit bt n ih =>
    simp only [powMod] at ih ⊢
    rw [Nat.binaryRec_eq bt n (Or.inl (by simpa using h0))]
    have h2 : CPolynomial.toPoly ((Nat.binaryRec (1 % m) (fun bit _ acc =>
        let a2 := (acc * acc) % m; if bit then (a2 * b) % m else a2) n) *
        (Nat.binaryRec (1 % m) (fun bit _ acc =>
        let a2 := (acc * acc) % m; if bit then (a2 * b) % m else a2) n) % m) = B ^ (2 * n) % M := by
      rw [hmod, CPolynomial.toPoly_mul, ih, ← Polynomial.mul_mod, ← pow_add, two_mul]
    cases bt with
    | false => simpa [Nat.bit_val] using h2
    | true =>
      simp only [↓reduceIte]
      rw [hmod, CPolynomial.toPoly_mul, h2, Polynomial.mul_mod, mod_mod', ← Polynomial.mul_mod,
        ← pow_succ, Nat.bit_val]
      simp

lemma toPoly_frob (m : Poly (ZMod q)) (hm : (CPolynomial.toPoly m).Monic) (k : ℕ) :
    CPolynomial.toPoly (frob q m k) = Polynomial.X ^ q ^ k % CPolynomial.toPoly m := by
  induction k with
  | zero =>
    simp only [frob, List.range_zero, List.foldl_nil, pow_zero, pow_one]
    rw [toPoly_mod_monic hm, CPolynomial.X_toPoly]
  | succ k ih =>
    simp only [frob, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [toPoly_powMod q _ _ hm, ih, pow_mod', ← pow_mul, ← pow_succ]

lemma toPoly_ofIntList_mul_sub (q : ℕ) [Fact q.Prime] (g : Poly (ZMod q)) (hg : (CPolynomial.toPoly g).Monic)
    (k : ℕ) (s t : List ℤ)
    (h : ofIntList q s * (frob q g k - CPolynomial.X % g) + ofIntList q t * g = 1) :
    IsCoprime (Polynomial.X ^ q ^ k - Polynomial.X : (ZMod q)[X]) (CPolynomial.toPoly g) := by
  have h' := congrArg CPolynomial.toPoly h
  rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, CPolynomial.toPoly_sub,
    toPoly_frob q g hg, toPoly_mod_monic hg, CPolynomial.X_toPoly, CPolynomial.toPoly_one] at h'
  set G := CPolynomial.toPoly g
  obtain ⟨u, hu⟩ := dvd_mod_sub (Polynomial.X ^ q ^ k) G
  obtain ⟨v, hv⟩ := dvd_mod_sub (Polynomial.X : (ZMod q)[X]) G
  refine ⟨CPolynomial.toPoly (ofIntList q s),
    CPolynomial.toPoly (ofIntList q s) * (u - v) + CPolynomial.toPoly (ofIntList q t), ?_⟩
  linear_combination h' - CPolynomial.toPoly (ofIntList q s) * (hu - hv)

/-- The checker's Rabin test gives Rabin's hypotheses (for a monic `ḡ`). -/
lemma rabinCheck_spec (q : ℕ) [Fact q.Prime] (g : Poly (ZMod q)) (hg : (CPolynomial.toPoly g).Monic)
    (n : ℕ) (w : List (List ℤ × List ℤ)) (h : rabinCheck q g n w = true) :
    CPolynomial.toPoly g ∣ Polynomial.X ^ q ^ n - Polynomial.X ∧
      ∀ r : ℕ, r.Prime → r ∣ n → n ≠ 0 →
        IsCoprime (Polynomial.X ^ q ^ (n / r) - Polynomial.X : (ZMod q)[X]) (CPolynomial.toPoly g) := by
  simp only [rabinCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hf, hlen⟩, hall⟩ := h
  refine ⟨?_, fun r hr hrn hn0 => ?_⟩
  · have := congrArg CPolynomial.toPoly hf
    rw [toPoly_frob q g hg, toPoly_mod_monic hg, CPolynomial.X_toPoly] at this
    exact dvd_sub_of_mod_eq this
  · have hmem : r ∈ n.primeFactorsList.dedup :=
      List.mem_dedup.2 ((Nat.mem_primeFactorsList hn0).2 ⟨hr, hrn⟩)
    obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hmem
    have hi' : i < w.length := hlen ▸ hi
    have hz : (r, w[i]) ∈ n.primeFactorsList.dedup.zip w := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hi, hi'], by simp [hri]⟩
    have := hall _ hz
    exact toPoly_ofIntList_mul_sub q g hg (n / r) _ _ this

end Bridge

section Statements

open CompPoly

/-- The `q`-integral lift of `g` to `ℤ_[q]` (coefficients from `exists_ratInt`). -/
lemma exists_lift (q : ℕ) [Fact q.Prime] (g : PQ) (hint : ∀ i ≤ g.natDegree, ¬ q ∣ (g.coeff i).den) :
    ∃ Gz : (ℤ_[q])[X],
      Gz.map (PadicInt.Coe.ringHom : ℤ_[q] →+* ℚ_[q]) = (CPolynomial.toPoly g).map (algebraMap ℚ ℚ_[q]) ∧
      Gz.map (PadicInt.toZMod (p := q)) = CPolynomial.toPoly (redQ q g) := by
  classical
  set n := g.natDegree
  let z : ℕ → ℤ_[q] := fun i =>
    if h : i ≤ n then (Risch.Jac.Padic.exists_ratInt (hint i h)).choose else 0
  have hz1 : ∀ i (h : i ≤ n), ((z i : ℤ_[q]) : ℚ_[q]) = ((g.coeff i : ℚ) : ℚ_[q]) := fun i h => by
    simp only [z, h, ↓reduceDIte]; exact (Risch.Jac.Padic.exists_ratInt (hint i h)).choose_spec.1
  have hz2 : ∀ i (h : i ≤ n), PadicInt.toZMod (z i) =
      ((g.coeff i).num : ZMod q) * (((g.coeff i).den : ℕ) : ZMod q)⁻¹ := fun i h => by
    simp only [z, h, ↓reduceDIte]; exact (Risch.Jac.Padic.exists_ratInt (hint i h)).choose_spec.2
  have hcoef : ∀ (R : Type) [CommRing R] (φ : ℤ_[q] →+* R) (i : ℕ),
      ((∑ j ∈ Finset.range (n + 1), Polynomial.C (z j) * Polynomial.X ^ j).map φ).coeff i =
        if i ∈ Finset.range (n + 1) then φ (z i) else 0 := by
    intro R _ φ i
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  refine ⟨∑ i ∈ Finset.range (n + 1), Polynomial.C (z i) * Polynomial.X ^ i, ?_, ?_⟩
  · ext i
    rw [hcoef, Polynomial.coeff_map]
    by_cases hi : i ≤ n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_range.2 (by omega))), ← CPolynomial.coeff_toPoly]
      simpa using hz1 i hi
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)), Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [← CPolynomial.natDegree_toPoly]; omega), map_zero]
  · rw [redQ, toPoly_list_sum, List.map_map, list_sum_range, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := by simp at hi; omega
    simp only [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.C_toPoly,
      CPolynomial.toPoly_pow, CPolynomial.X_toPoly, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, hz2 i hi']

/-- **S2 (G1).** The same for a polynomial over `ℚ` (residue fields `μ`, fibres `π`). -/
theorem irreducible_of_checkIrrQ (g : PQ) (c : IrrCert) (h : checkIrrQ g c = true) :
    Irreducible (CPolynomial.toPoly g) := by
  simp only [checkIrrQ, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨hlc, hdeg⟩, hcase⟩ := h
  set G := CPolynomial.toPoly g with hGdef
  have hG : G.Monic := by rw [Polynomial.Monic.def, ← CPolynomial.leadingCoeff_toPoly, hlc]
  have hGn : G.natDegree = g.natDegree := (CPolynomial.natDegree_toPoly g).symm
  rcases hcase with h1 | hq
  · exact Polynomial.irreducible_of_degree_eq_one (by
      rw [Polynomial.degree_eq_natDegree hG.ne_zero, hGn, h1]; rfl)
  split_ifs at hq with hpr
  have : Fact c.q.Prime := ⟨hpr⟩
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hq
  obtain ⟨hint, hr⟩ := hq
  have hint' : ∀ i ≤ g.natDegree, ¬ c.q ∣ (g.coeff i).den := fun i hi hd =>
    hint i (by omega) (Nat.mod_eq_zero_of_dvd hd)
  obtain ⟨Gz, hm1, hm2⟩ := exists_lift c.q g hint'
  have hinj : Function.Injective (PadicInt.Coe.ringHom : ℤ_[c.q] →+* ℚ_[c.q]) :=
    Subtype.val_injective
  have hGz : Gz.Monic := Polynomial.monic_of_injective hinj (by rw [hm1]; exact hG.map _)
  have hR : (CPolynomial.toPoly (redQ c.q g)).Monic := hm2 ▸ hGz.map _
  have hRn : (CPolynomial.toPoly (redQ c.q g)).natDegree = g.natDegree := by
    rw [← hm2, hGz.natDegree_map, ← Polynomial.natDegree_map_eq_of_injective hinj, hm1,
      Polynomial.natDegree_map, hGn]
  obtain ⟨hdv, hcop⟩ := rabinCheck_spec c.q _ hR g.natDegree c.rabin hr
  have hcard : Fintype.card (ZMod c.q) = c.q := ZMod.card c.q
  have hirrR : Irreducible (CPolynomial.toPoly (redQ c.q g)) := by
    refine rabin hR (by rw [hRn]; omega) (by rw [hcard, hRn]; exact hdv) fun r hr' hrn => ?_
    rw [hcard, hRn]
    exact hcop r hr' (hRn ▸ hrn) (by omega)
  have hirrZ : Irreducible Gz :=
    Polynomial.Monic.irreducible_of_irreducible_map (PadicInt.toZMod (p := c.q)) Gz hGz (hm2 ▸ hirrR)
  have hirrQp : Irreducible (Gz.map (algebraMap ℤ_[c.q] ℚ_[c.q])) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hGz).1 hirrZ
  have halg : (algebraMap ℤ_[c.q] ℚ_[c.q]) = PadicInt.Coe.ringHom := rfl
  rw [halg, hm1] at hirrQp
  exact Polynomial.Monic.irreducible_of_irreducible_map (algebraMap ℚ ℚ_[c.q]) G hG hirrQp

/-- `f(a, y)` is `f` specialized along `x ↦ a`. -/
lemma toPoly_spec (C : Curve) (a : ℚ) :
    CPolynomial.toPoly (C.spec a) = C.toPoly.map (Polynomial.evalRingHom a) := by
  rw [Curve.spec, Curve.toPoly, CPolynomial.toPoly_add, CPolynomial.toPoly_pow, toPoly_list_sum,
    List.map_map, list_sum_range]
  simp only [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.C_toPoly,
    CPolynomial.toPoly_pow, pX, pC, CPolynomial.X_toPoly, CPolynomial.eval_toPoly, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.coe_evalRingHom]

lemma toPoly_monic (C : Curve) : C.toPoly.Monic := by
  refine Polynomial.monic_X_pow_add ?_
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro j hj
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  refine Finset.sum_eq_zero fun i hi => ite_eq_right_of_eq_false _ _ (eq_false ?_)
  simp at hi; omega

/-- **S1 (G1).** A passing curve certificate makes `f` irreducible over `ℚ(x)` (so `FF C` is a field).
Proof plan: Rabin (`ḡ` irreducible over `𝔽_q`) ⇒ `f(a, y)` irreducible over `ℤ_(q)` and then `ℚ`
(`Monic.irreducible_of_irreducible_map`, Gauss); specialization `x ↦ a`
(`Monic.irreducible_of_irreducible_map` along `evalRingHom a`) ⇒ over `ℚ[x]`; Gauss
(`Monic.irreducible_iff_irreducible_map_fraction_map`) ⇒ over `ℚ(x)`. -/
theorem irreducible_of_checkIrr (C : Curve) (a : ℚ) (c : IrrCert) (h : checkIrr C a c = true) :
    Irreducible C.toPolyK := by
  simp only [checkIrr, Curve.Valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨-, hq⟩ := h
  have hmon := toPoly_monic C
  have hs := irreducible_of_checkIrrQ _ _ hq
  rw [toPoly_spec] at hs
  have hirr : Irreducible C.toPoly :=
    Polynomial.Monic.irreducible_of_irreducible_map (Polynomial.evalRingHom a) C.toPoly hmon hs
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ) hmon).1 hirr

end Statements

end Risch.GC
