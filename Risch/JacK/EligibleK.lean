import Risch.JacK.CompleteK

/-!
# ADR 0027 K6: T20 — eligible primes exist

A prime factor `q` of `N²·D₀ − 1` (`N` the product of every bad number, `D₀ = num(d)·den(d)`)
avoids the bad set, and `d ≡ (N·D₀)²/D₀²·… ` is a square mod `q`: `(N·D₀)² ≡ D₀ (mod q)`.
-/

open Polynomial

namespace Risch.JacK

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Jac CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

/-- `checkCurve`'s Bézout pair, over `ℚ[X]`. -/
lemma checkCurve_bezout {inp : HypInput} {c : HypCert} (h : checkCurve inp c = true) :
    ∃ a b : ℚ[X], a * numQ inp.P + b * derivative (numQ inp.P) = 1 := by
  simp only [checkCurve, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hP, -⟩, hs⟩, ht⟩, hb⟩ := h
  have hb' := congrArg toR0 hb
  rw [map_add, map_mul, map_mul, map_one, toR0_D0_of_isPoly hP,
    toRF_of_isPoly hP, toRF_of_isPoly hs, toRF_of_isPoly ht, ← map_mul, ← map_mul,
    ← map_add, ← map_one (algebraMap ℚ[X] (RatFunc ℚ))] at hb'
  exact ⟨numQ c.s, numQ c.t, RatFunc.algebraMap_injective ℚ hb'⟩

section Red

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ιz" => (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])

/-- A `p`-integral rational polynomial's model. -/
lemma qmodel (f : ℚ[X]) (hf : ∀ i, pInt p (f.coeff i) = true) :
    ∃ fz : ℤ_[p][X], fz.map ιz = f.map (Rat.castHom ℚ_[p]) ∧
      ∀ i, (fz.map red).coeff i = modP p (f.coeff i) := by
  obtain ⟨fz, h1, h2⟩ := exists_model (Rat.castHom ℚ_[p]) (CPolynomial.ringEquiv.symm f)
    (fun i => modP p (f.coeff i)) fun i => by
      obtain ⟨w, hw, hwr⟩ := exists_ratInt' (p := p) (hf i)
      exact ⟨w, by rw [tp_symm, hw]; rfl, hwr⟩
  rw [tp_symm] at h1
  exact ⟨fz, h1, h2⟩

/-- **Good reduction from `checkCurve`**: at a prime not dividing the denominators of `P` and of the
Bézout pair, `P̄` is squarefree. -/
lemma squarefree_pbar {P : Lvl 0} {a b : ℚ[X]} (hab : a * numQ P + b * derivative (numQ P) = 1)
    (hP : ∀ i, pInt p (pcoeff P i) = true) (ha : ∀ i, pInt p (a.coeff i) = true)
    (hb : ∀ i, pInt p (b.coeff i) = true) : Squarefree (tp (pbarPoly p P)) := by
  have hinj : Function.Injective ιz := fun x y h => PadicInt.coe_inj.1 h
  obtain ⟨Pz, hP1, hP2⟩ := qmodel (numQ P) (fun i => by rw [← pcoeff_eq]; exact hP i)
  obtain ⟨az, ha1, ha2⟩ := qmodel a ha
  obtain ⟨bz, hb1, hb2⟩ := qmodel b hb
  have hz : az * Pz + bz * derivative Pz = 1 := by
    apply Polynomial.map_injective ιz hinj
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, ha1, hP1, hb1,
      derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hab,
      Polynomial.map_one, Polynomial.map_one]
  have hred := congrArg (Polynomial.map red) hz
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
    ← derivative_map] at hred
  have hPb : Pz.map red = tp (pbarPoly p P) := Polynomial.ext fun i => by
    rw [hP2, tp_pbarPoly (e := (⟨p, 0, 0, 0⟩ : PEmb)), pcoeff_eq]
  rw [hPb] at hred
  exact (Polynomial.separable_def' _ |>.2 ⟨_, _, hred⟩).squarefree

end Red

/-- **A good prime**: a prime factor `q` of `N²·D₀ − 1` does not divide `N` or `D₀`, and `D₀` is a
square mod `q` (`(N·D₀)² ≡ D₀`). -/
lemma exists_good_prime (N : ℕ) (hN : 2 ≤ N) (D0 : ℤ) (hD0 : D0 ≠ 0) :
    ∃ q : ℕ, q.Prime ∧ ¬ q ∣ N ∧ ¬ (q : ℤ) ∣ D0 ∧ (q : ℤ) ∣ ((N : ℤ) * D0) ^ 2 - D0 := by
  set K : ℤ := (N : ℤ) ^ 2 * D0 - 1
  have hN2 : (4 : ℤ) ≤ (N : ℤ) ^ 2 := by nlinarith [show (2 : ℤ) ≤ N by exact_mod_cast hN]
  have hK : K.natAbs ≠ 1 := by
    intro h1
    rcases Int.natAbs_eq K with h | h <;> rw [h1] at h
    · -- `N²·D₀ = 2`
      have : (N : ℤ) ^ 2 * D0 = 2 := by simp only [K] at h; push_cast at h; linarith
      rcases lt_or_gt_of_ne hD0 with hn | hp'
      · nlinarith
      · nlinarith
    · have : (N : ℤ) ^ 2 * D0 = 0 := by simp only [K] at h; push_cast at h; linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · nlinarith
      · exact hD0 h0
  obtain ⟨π, hπ, hπK⟩ := Int.exists_prime_and_dvd hK
  have hq : π.natAbs.Prime := Int.prime_iff_natAbs_prime.1 hπ
  have hqK : ((π.natAbs : ℕ) : ℤ) ∣ K := Int.natAbs_dvd.2 hπK
  refine ⟨π.natAbs, hq, fun hdN => ?_, fun hdD => ?_, ?_⟩
  · have h1 : ((π.natAbs : ℕ) : ℤ) ∣ (N : ℤ) ^ 2 * D0 :=
      dvd_mul_of_dvd_left (dvd_pow (Int.natCast_dvd_natCast.2 hdN) two_ne_zero) _
    have h2 : ((π.natAbs : ℕ) : ℤ) ∣ 1 := by
      have := dvd_sub h1 hqK; simp only [K, sub_sub_cancel] at this; exact this
    exact hq.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h2)
  · have h1 : ((π.natAbs : ℕ) : ℤ) ∣ (N : ℤ) ^ 2 * D0 := dvd_mul_of_dvd_right hdD _
    have h2 : ((π.natAbs : ℕ) : ℤ) ∣ 1 := by
      have := dvd_sub h1 hqK; simp only [K, sub_sub_cancel] at this; exact this
    exact hq.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h2)
  · have : ((N : ℤ) * D0) ^ 2 - D0 = D0 * K := by simp only [K]; ring
    rw [this]; exact dvd_mul_of_dvd_right hqK _

lemma modP_ne_zero {q : ℕ} [Fact q.Prime] {x : ℚ} (hn : ¬ (q : ℤ) ∣ x.num) (hd : ¬ q ∣ x.den) :
    modP q x ≠ 0 := by
  rw [modP]
  refine mul_ne_zero (fun h => hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)) (inv_ne_zero ?_)
  rw [Ne, ZMod.natCast_eq_zero_iff]; exact hd

lemma dvd_of_mem_dvd_prod {q : ℕ} {L : List ℕ} {x : ℕ} (hx : x ∈ L) (h : ¬ q ∣ L.prod) : ¬ q ∣ x :=
  fun hq => h (hq.trans (List.dvd_prod hx))

section Statements

open Classical

/-- **T20 (K6: eligible primes exist).** With checked residue witnesses, some prime is eligible. -/
theorem exists_eligible {inp : HypInput} {res : TorCert} (hres : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] : ∃ p, Eligible inp res p := by
  have hr := hres
  simp only [checkRes, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hodd : Odd (pdeg inp.P) := hr.1.1.1.1.1.2
  have h5 : 5 ≤ pdeg inp.P := hr.1.1.1.1.2
  obtain ⟨a, b, hab⟩ := checkCurve_bezout (checkCurve_of_checkRes hres)
  set P := inp.P
  set d := res.d
  set D := resDiv P res
  have hd0 : d ≠ 0 := by
    intro h; exact (Fact.out : ¬ IsSquare res.d) ⟨0, by simp [d] at h; rw [h]; ring⟩
  have hlc : pcoeff P (pdeg P) ≠ 0 := by
    rw [pcoeff_eq, pdeg_eq]
    refine leadingCoeff_ne_zero.2 fun h0 => ?_
    have := h5; rw [pdeg_eq, h0, natDegree_zero] at this; omega
  -- the bad numbers
  set L : List ℕ := [2, (genus P).factorial, (pcoeff P (pdeg P)).num.natAbs, d.den, d.num.natAbs] ++
    (List.range (pdeg P + 1)).map (fun i => (pcoeff P i).den) ++
    (List.range (a.natDegree + 1)).map (fun i => (a.coeff i).den) ++
    (List.range (b.natDegree + 1)).map (fun i => (b.coeff i).den) ++
    (List.range (D.u.natDegree + 1)).map (fun i => (D.u.coeff i).re.den * (D.u.coeff i).im.den) ++
    (List.range (D.v.natDegree + 1)).map (fun i => (D.v.coeff i).re.den * (D.v.coeff i).im.den)
  have hLpos : ∀ x ∈ L, 0 < x := by
    simp only [L, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
      List.mem_range, List.forall_mem_nil]
    refine ⟨⟨⟨⟨⟨⟨by norm_num, Nat.factorial_pos _, Int.natAbs_pos.2 (Rat.num_ne_zero.2 hlc),
      Rat.den_pos _, Int.natAbs_pos.2 (Rat.num_ne_zero.2 hd0), fun _ h => absurd h List.not_mem_nil⟩, fun _ _ => Rat.den_pos _⟩,
      fun _ _ => Rat.den_pos _⟩, fun _ _ => Rat.den_pos _⟩,
      fun _ _ => Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)⟩,
      fun _ _ => Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)⟩
  have hN : 2 ≤ L.prod := by
    have h2 : 2 ∣ L.prod := List.dvd_prod (by simp [L])
    have hpos : 0 < L.prod := List.prod_pos hLpos
    exact Nat.le_of_dvd hpos h2
  set D0 : ℤ := d.num * d.den
  have hD0 : D0 ≠ 0 := mul_ne_zero (Rat.num_ne_zero.2 hd0) (by exact_mod_cast d.den_nz)
  obtain ⟨q, hq, hqN, hqD, hqsq⟩ := exists_good_prime L.prod hN D0 hD0
  haveI : Fact q.Prime := ⟨hq⟩
  have hbad : ∀ x ∈ L, ¬ q ∣ x := fun x hx => dvd_of_mem_dvd_prod hx hqN
  have hm0 : ∀ x ∈ [2, (genus P).factorial, (pcoeff P (pdeg P)).num.natAbs, d.den, d.num.natAbs],
      ¬ q ∣ x := fun x hx => hbad x (by
        simp only [L, List.mem_append]; left; left; left; left; left; exact hx)
  have hm1 : ∀ i ≤ pdeg P, ¬ q ∣ (pcoeff P i).den := fun i hi => hbad _ (by
    simp only [L, List.mem_append]; left; left; left; left; right
    exact List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)
  have hm2 : ∀ i ≤ a.natDegree, ¬ q ∣ (a.coeff i).den := fun i hi => hbad _ (by
    simp only [L, List.mem_append]; left; left; left; right
    exact List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)
  have hm3 : ∀ i ≤ b.natDegree, ¬ q ∣ (b.coeff i).den := fun i hi => hbad _ (by
    simp only [L, List.mem_append]; left; left; right
    exact List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)
  have hm4 : ∀ i ≤ D.u.natDegree, ¬ q ∣ (D.u.coeff i).re.den * (D.u.coeff i).im.den :=
    fun i hi => hbad _ (by
      simp only [L, List.mem_append]; left; right
      exact List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)
  have hm5 : ∀ i ≤ D.v.natDegree, ¬ q ∣ (D.v.coeff i).re.den * (D.v.coeff i).im.den :=
    fun i hi => hbad _ (by
      simp only [L, List.mem_append]; right
      exact List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)
  have hq2 : q ≠ 2 := fun h => hm0 2 (by simp) (by rw [h])
  have hqg : genus P < q := by
    by_contra hle
    exact hm0 _ (by simp) (Nat.dvd_factorial hq.pos (not_lt.1 hle))
  have hpint0 : ∀ x : ℚ, x = 0 → pInt q x = true := by
    intro x hx; rw [hx, pInt_iff]; simpa using hq.one_lt.ne'
  have hdenP : ∀ i, pInt q (pcoeff P i) = true := by
    intro i
    by_cases hi : i ≤ pdeg P
    · rw [pInt_iff]; exact hm1 i hi
    · exact hpint0 _ (pcoeff_eq_zero P (by omega))
  have hcoefInt : ∀ (f : ℚ[X]), (∀ i ≤ f.natDegree, ¬ q ∣ (f.coeff i).den) →
      ∀ i, pInt q (f.coeff i) = true := by
    intro f hf i
    by_cases hi : i ≤ f.natDegree
    · rw [pInt_iff]; exact hf i hi
    · exact hpint0 _ (coeff_eq_zero_of_natDegree_lt (by omega))
  have hnotdvd : ∀ x : ℤ, ¬ q ∣ x.natAbs → ¬ (q : ℤ) ∣ x := fun x h h' =>
    h (Int.natCast_dvd.1 h')
  have hgood : GoodRed q P := by
    refine ⟨hdenP, modP_ne_zero (hnotdvd _ (hm0 _ (by simp))) (hm1 _ le_rfl), hodd, ?_⟩
    exact squarefree_pbar hab hdenP (hcoefInt a hm2) (hcoefInt b hm3)
  -- `D` is integral
  have hsplit : ∀ x y : ℕ, ¬ q ∣ x * y → ¬ q ∣ x ∧ ¬ q ∣ y := fun x y h =>
    ⟨fun h' => h (dvd_mul_of_dvd_left h' _), fun h' => h (dvd_mul_of_dvd_right h' _)⟩
  have hredC : ∀ (s' : ℕ) (f : Poly (QF d)),
      (∀ i ≤ f.natDegree, ¬ q ∣ (f.coeff i).re.den * (f.coeff i).im.den) →
      ∃ l, redCoeffs q s' f = some l := by
    intro s' f hf
    refine mapM_isSome _ _ fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hi' := hf i (by have := List.mem_range.1 hi; omega)
    obtain ⟨h1, h2⟩ := hsplit _ _ hi'
    simp only [id, redQF]
    rw [if_pos (by rw [Bool.and_eq_true, pInt_iff, pInt_iff]; exact ⟨h1, h2⟩)]
    exact ⟨_, rfl⟩
  have hredMP : ∀ s', (redMP q s' D).isSome := by
    intro s'
    obtain ⟨cu, hcu⟩ := hredC s' D.u hm4
    obtain ⟨cv, hcv⟩ := hredC s' D.v hm5
    simp only [redMP, hcu, hcv, Option.isSome_some]
  -- the square root of `d`
  have hdenD : ¬ q ∣ d.den := hm0 _ (by simp)
  have hnumD : ¬ (q : ℤ) ∣ d.num := hnotdvd _ (hm0 _ (by simp))
  have hden0 : (d.den : ZMod q) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hdenD
  set y : ℤ := (L.prod : ℤ) * D0
  have hy : ((y : ZMod q)) ^ 2 = (D0 : ZMod q) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hqsq
    push_cast at this
    exact sub_eq_zero.1 (by simpa [y] using this)
  set s := ((y : ZMod q) * (d.den : ZMod q)⁻¹).val
  have hs2 : ((s : ℕ) : ZMod q) ^ 2 = modP q d := by
    rw [ZMod.natCast_zmod_val, mul_pow, hy, modP]
    simp only [D0]; push_cast
    field_simp
  refine ⟨q, hq, hq2, hqg, hgood, ?_⟩
  by_cases hrat : ratRes inp res = true
  · refine ⟨0, ?_, hredMP 0⟩
    simp [sqrtsFor, hrat, hq2]
  · refine ⟨s, ?_, hredMP s⟩
    simp only [sqrtsFor, hrat, Bool.false_eq_true, if_false, sqrtsMod]
    have hpd : pInt q d = true := by rw [pInt_iff]; exact hdenD
    have hcond : (decide (q ≠ 2) && pInt q d && decide (modP q d ≠ 0)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hq2, hpd⟩, modP_ne_zero hnumD hdenD⟩
    rw [if_pos hcond]
    exact List.mem_filter.2 ⟨List.mem_range.2 (ZMod.val_lt _), by simpa using hs2⟩

/-- `searchK` succeeds once its prime bound reaches a prime whose step succeeds. -/
lemma searchK_isSome {bK : KBounds} {inp : HypInput} {res : TorCert} [Fact (¬ IsSquare res.d)]
    {p : ℕ} (hpr : Nat.Prime p) (hp : p ≤ bK.maxP)
    (hstep : haveI : Fact (Nat.Prime p) := ⟨hpr⟩; (stepK bK inp res p).isSome) :
    (searchK bK inp res).isSome := by
  have hd := not_sq_num_den (Fact.out : ¬ IsSquare res.d)
  unfold searchK
  simp only [hd, not_false_eq_true, ↓reduceDIte]
  rw [List.findSome?_isSome_iff]
  refine ⟨p, List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simpa using hpr⟩, ?_⟩
  simp only [hpr, ↓reduceDIte]
  exact hstep

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **T21 (totality, genus 2–3; the headline).** With residue witnesses that pass `checkRes`, in
genus 2–3, for all large enough bounds the run never answers `noPrime`: it answers through
`rischJac` (`base`, `notElementaryJac`, or a refusal other than `noCertificate`), `notElementaryK`,
or `torsionK`. -/
theorem rischK_total (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (b : SearchBounds) (inp : HypInput) {res : TorCert}
    (hR : prodR inp = some res) (hres : checkRes inp res = true) (hscope : inScopeK inp = true) :
    ∃ B : KBounds, ∀ bK : KBounds, B.maxP ≤ bK.maxP → B.maxK ≤ bK.maxK →
      ∀ r b' b'', rischK prodA prodL prodK prodT prodR b bK inp ≠ .refused r (.noPrime b' b'') := by
  have hr := hres
  simp only [checkRes, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at hr
  haveI := QF.fact_not_isSquare hr.1.2
  obtain ⟨p, hel⟩ := exists_eligible hres
  obtain ⟨k0, hk0⟩ := stepK_complete hres hscope hel
  refine ⟨⟨p, k0⟩, fun bK hP hK r b' b'' => ?_⟩
  have hs := searchK_isSome hel.1 hP (hk0 bK hK)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨-, hspec⟩ := searchK_spec hc
  unfold rischK
  split
  · rw [hR]
    simp only [hres, hscope, Bool.and_self, ↓reduceIte, hc]
    split_ifs with h1 h2
    · exact fun h => by cases h
    · exact fun h => by cases h
    · exfalso
      rcases hspec with h | h
      · exact h2 h
      · exact h1 (h hres)
  · exact fun h => by cases h

end Statements

end Risch.JacK
