import Risch.GC.C6c4.Defs
import Risch.AlgC.M2.RB.ResDivKSep
import Risch.GC.C6.RedAccept
import Risch.GC.C6.RedChain

/-!
# ADR 0065 C6c-4b L0, L1: the prime as a reduction datum and the series-reduction layer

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

/-! ## L0 the prime as a reduction datum -/

section Prime

variable {K : Type} [Field K] [DecidableEq K] (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]}
  (hR : R.Realizes σ)

namespace LayerA

theorem redPK_eq : Risch.GC.C6.redPK R = Risch.GC.C6.redPG (RedData.ofPrime R hR) := by
  have hf : Risch.GC.C6.redRatK R = Risch.GC.C6.redRatG (RedData.ofPrime R hR) := rfl
  funext a; simp only [Risch.GC.C6.redPK, Risch.GC.C6.redPG, hf]

theorem rho_natCast' (n : ℕ) : (RedData.ofPrime R hR).ρ (n : K) = n := by
  rw [(RedData.ofPrime R hR).ρ_eq _ (natCast_mem (RedData.ofPrime R hR).S n)]
  have : (⟨(n : K), natCast_mem (RedData.ofPrime R hR).S n⟩ : (RedData.ofPrime R hR).S) = (n : _) :=
    Subtype.ext (by simp)
  rw [this, map_natCast]

end LayerA

/-- **L0a.** The gate's integrality test is membership in C6's `PI` at `RedData.ofPrime`. -/
theorem intP_iff (a : Poly K) : intP R a = true ↔ a ∈ PI (RedData.ofPrime R hR) := by
  unfold intP
  rw [LayerA.redPK_eq R hR]
  constructor
  · intro h; exact Risch.GC.C6.mem_PI_of_redPG _ h
  · intro h; rw [Risch.GC.C6.redP_eq _ h]; rfl

/-- **L0b.** On integral polynomials the gate's total reduction `redP0` is C6's `rc`. -/
theorem redP0_eq {a : Poly K} (ha : a ∈ PI (RedData.ofPrime R hR)) :
    redP0 R a = rc (RedData.ofPrime R hR) a := by
  unfold redP0
  rw [LayerA.redPK_eq R hR, Risch.GC.C6.redP_eq _ ha]; rfl

/-- **L0c `liftPZ`.** An `𝔽_p` polynomial lifted to `K` coefficientwise (`0 ≤ val < p`), the lift `g̃` of a
factor `μk` that the same-place separators need (item 11). -/
def liftPZ [CharZero K] (g : Poly (ZMod R.p)) : Poly K :=
  ((List.range (g.natDegree + 1)).map fun i =>
    CPolynomial.C (Risch.GC.C6c.Srch.liftZ R (g.coeff i)) * CPolynomial.X ^ i).sum

namespace LayerA

theorem coeff_liftPZ [CharZero K] (g : Poly (ZMod R.p)) (j : ℕ) :
    (tp (liftPZ R g)).coeff j = Risch.GC.C6c.Srch.liftZ R ((tp g).coeff j) := by
  rw [liftPZ, Risch.GC.toPoly_list_sum, List.map_map, Risch.GC.list_sum_range, Polynomial.finsetSum_coeff]
  simp only [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, CPolynomial.toPoly_pow,
    CPolynomial.X_toPoly, Polynomial.coeff_C_mul_X_pow, CPolynomial.coeff_toPoly]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)]
    simp [Risch.GC.C6c.Srch.liftZ]

end LayerA

/-- **L0d.** The lift is integral, reduces back to `g`, and keeps a monic `g`'s degree. -/
theorem liftPZ_spec [CharZero K] (g : Poly (ZMod R.p)) (hg : g.leadingCoeff = 1) :
    liftPZ R g ∈ PI (RedData.ofPrime R hR) ∧ rc (RedData.ofPrime R hR) (liftPZ R g) = g ∧
      (liftPZ R g).natDegree = g.natDegree := by
  have hz : ∀ z : ZMod R.p, Risch.GC.C6c.Srch.liftZ R z = 0 ↔ z = 0 := fun z => by
    rw [Risch.GC.C6c.Srch.liftZ, Nat.cast_eq_zero, ZMod.val_eq_zero]
  have hint : liftPZ R g ∈ PI (RedData.ofPrime R hR) := Risch.GC.C6.mem_PI_of_coeff _ fun i => by
    rw [LayerA.coeff_liftPZ]; exact natCast_mem _ _
  refine ⟨hint, ?_, ?_⟩
  · apply CPolynomial.toPoly_injective
    ext j
    rw [Risch.GC.C6.tp_rc, Risch.GC.C6.coeff_rPoly, LayerA.coeff_liftPZ, Risch.GC.C6c.Srch.liftZ,
      LayerA.rho_natCast', ZMod.natCast_zmod_val]
  · rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly]
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [LayerA.coeff_liftPZ, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hj)]
      simp [Risch.GC.C6c.Srch.liftZ]
    · by_cases h0 : tp g = 0
      · rw [h0]; simp
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [LayerA.coeff_liftPZ, Ne, hz]
        exact Polynomial.leadingCoeff_ne_zero.2 h0

end Prime

/-! ## L1 the series-reduction layer (generic over a reduction datum `q : RedData K Fk`) -/

section Layer

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

/-- **L1-D1 `rq`.** Reduction mod `μk` over the residue field (`cbc_q` of `CheckBC.lean` without `CharZero`). -/
noncomputable def rq (μk : Poly Fk) : Poly Fk →+* (Polynomial Fk ⧸ Ideal.span {tp μk}) :=
  (Ideal.Quotient.mk _).comp (CPolynomial.ringEquiv (R := Fk)).toRingHom

/-- **L1-D2 `SRp`. The series relation**: every entry of the `K`-series `u` is `q`-integral, and the reduced series
`v` is entrywise congruent mod `μk` to `u` reduced (`cbc_SR` with `mapP` replaced by `rc q`, plus integrality). -/
def SRp (μk : Poly Fk) (u : List (Poly K)) (v : List (Poly Fk)) : Prop :=
  ∀ i, lget u i ∈ PI q ∧ rq μk (lget v i) = rq μk (rc q (lget u i))

/-- **L1-D3 `ZRp`.** The relation for polynomials in `Z` with series coefficients: same length, coefficientwise
`SRp`. -/
def ZRp (μk : Poly Fk) (U : SZ K) (V : SZ Fk) : Prop :=
  U.length = V.length ∧ ∀ i, SRp q μk (zget U i) (zget V i)

/-- **L1-D4 `ModRed`. The modulus hypotheses**: `μ` monic and `q`-integral over `K`, `μk` monic over `Fk`, and
`μk ∣ μ̄`. -/
structure ModRed (μ : Poly K) (μk : Poly Fk) : Prop where
  int : μ ∈ PI q
  monic : (tp μ).Monic
  kmonic : (tp μk).Monic
  dvd : tp μk ∣ tp (rc q μ)

/-- **L1-D5 `BezAt`. The exactness witness for one `sord`**: if the `K`-order `o` is inside the truncation, the
coefficient at `o` has a `q`-integral inverse mod `μ`. (Over `K` the inverse always exists, `exists_bez`; only its
integrality depends on the prime.) -/
def BezAt (μ : Poly K) (T : ℕ) (u : List (Poly K)) : Prop :=
  sord μ T u < T → ∃ b ∈ PI q, nred μ (b * lget u (sord μ T u)) = 1

variable {q}

namespace LayerA

theorem rq_apply (μk a : Poly Fk) : rq μk a = Ideal.Quotient.mk (Ideal.span {tp μk}) (tp a) := rfl

theorem rq_eq_iff (μk a b : Poly Fk) : rq μk a = rq μk b ↔ tp μk ∣ tp a - tp b := by
  rw [rq_apply, rq_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem rq_eq_zero (μk a : Poly Fk) : rq μk a = 0 ↔ tp μk ∣ tp a := by
  rw [rq_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem nred_eq_zero_of_dvd {F : Type} [Field F] [DecidableEq F] {μ a : Poly F} (hk : (tp μ).Monic)
    (h : tp μ ∣ tp a) : nred μ a = 0 := by
  apply CPolynomial.toPoly_injective
  rw [nred, Risch.GC.toPoly_mod_monic hk, CPolynomial.toPoly_zero, EuclideanDomain.mod_eq_zero]
  exact h

theorem dvd_of_nred_eq_zero {F : Type} [Field F] [DecidableEq F] {μ a : Poly F} (hk : (tp μ).Monic)
    (h : nred μ a = 0) : tp μ ∣ tp a := by
  have := congrArg CPolynomial.toPoly h
  rw [nred, Risch.GC.toPoly_mod_monic hk, CPolynomial.toPoly_zero, EuclideanDomain.mod_eq_zero] at this
  exact this

theorem nred_eq_one_of_dvd {F : Type} [Field F] [DecidableEq F] {μ a : Poly F} (hm : (tp μ).Monic)
    (hirr : Irreducible (tp μ)) (h : tp μ ∣ tp a - 1) : nred μ a = 1 := by
  apply CPolynomial.toPoly_injective
  rw [nred, Risch.GC.toPoly_mod_monic hm, CPolynomial.toPoly_one, ← Polynomial.modByMonic_eq_mod _ hm,
    Polynomial.modByMonic_eq_of_dvd_sub hm h, Polynomial.modByMonic_eq_self_iff hm, Polynomial.degree_one]
  exact Polynomial.degree_pos_of_irreducible hirr

theorem rq_ne_one_zero {μk : Poly Fk} (hk : 0 < (tp μk).natDegree) : rq μk 1 ≠ 0 := by
  intro h
  rw [rq_eq_zero, CPolynomial.toPoly_one] at h
  have := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one h)
  omega

theorem coeff_mem {a : Poly K} (ha : a ∈ PI q) (i : ℕ) : a.coeff i ∈ q.S := by
  rw [CPolynomial.coeff_toPoly]; exact Risch.GC.C6.coeff_mem_of_PI q ha i

theorem pCK_mem {c : K} (hc : c ∈ q.S) : pCK c ∈ PI q := Risch.GC.C6.mem_PI_of_coeff q fun i => by
  simp only [pCK, CPolynomial.C_toPoly, Polynomial.coeff_C]
  split_ifs
  · exact hc
  · exact q.S.zero_mem

theorem rc_pCK (c : K) : rc q (pCK c) = pCK (q.ρ c) := by
  apply CPolynomial.toPoly_injective
  ext j
  rw [Risch.GC.C6.tp_rc, Risch.GC.C6.coeff_rPoly]
  simp only [pCK, CPolynomial.C_toPoly, Polynomial.coeff_C]
  split_ifs
  · rfl
  · exact q.ρ_zero

theorem rho_natCast (n : ℕ) : q.ρ (n : K) = n := by
  rw [q.ρ_eq _ (natCast_mem q.S n)]
  have : (⟨(n : K), natCast_mem q.S n⟩ : q.S) = (n : q.S) := Subtype.ext (by simp)
  rw [this, map_natCast]

theorem SRp_congr {μk : Poly Fk} {u : List (Poly K)} {v v' : List (Poly Fk)}
    (hv : ∀ i, rq μk (lget v i) = rq μk (lget v' i)) (h : SRp q μk u v) : SRp q μk u v' :=
  fun i => ⟨(h i).1, by rw [← hv i]; exact (h i).2⟩

theorem foldl_inv {α γ : Type} (P : α → Prop) (Q : γ → Prop) (f : α → γ → α)
    (hf : ∀ a x, Q x → P a → P (f a x)) : ∀ (l : List γ), (∀ x ∈ l, Q x) → ∀ a, P a → P (l.foldl f a)
  | [], _, _, h => h
  | x :: l, hl, a, h => foldl_inv P Q f hf l (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _
      (hf a x (hl x List.mem_cons_self) h)

theorem le_sord {F : Type} [Field F] [DecidableEq F] {μ : Poly F} {T o : ℕ} {s : List (Poly F)} (ho : o ≤ T)
    (h : ∀ j < o, nred μ (lget s j) = 0) : o ≤ sord μ T s := by
  by_contra hlt
  push Not at hlt
  exact (Risch.GC.K.sord_spec μ T s).2 (by omega) (h _ hlt)

end LayerA

/-- **L1-1.** `nred μk` is invisible mod `μk`. -/
theorem rq_nred {μk : Poly Fk} (hk : (tp μk).Monic) (a : Poly Fk) : rq μk (nred μk a) = rq μk a := by
  rw [LayerA.rq_eq_iff, nred, Risch.GC.toPoly_mod_monic hk, EuclideanDomain.mod_eq_sub_mul_div]
  exact ⟨-(tp a / tp μk), by ring⟩

/-- **L1-2. Division by a monic integral `μ` stays integral**, and `nred μ` is invisible mod `μk ∣ μ̄`. This is
where the layer's integrality comes from: every intermediate value is a ring expression in integral inputs,
reduced by `nred μ`, so no separate integrality bookkeeping is needed. -/
theorem nred_red {μ : Poly K} {μk : Poly Fk} (h : ModRed q μ μk) {a : Poly K} (ha : a ∈ PI q) :
    nred μ a ∈ PI q ∧ rq μk (rc q (nred μ a)) = rq μk (rc q a) := by
  obtain ⟨a', ha'⟩ := (Risch.GC.C6.mem_PI q).1 ha
  obtain ⟨m', hm'⟩ := (Risch.GC.C6.mem_PI q).1 h.int
  have hinj := q.S.subtype_injective
  have hmm : m'.Monic := Polynomial.monic_of_injective hinj (by rw [← hm']; exact h.monic)
  have hlift : Risch.GC.C6.Lift q (tp (nred μ a)) (a' %ₘ m') := by
    rw [Risch.GC.C6.Lift, nred, Risch.GC.toPoly_mod_monic h.monic, ← Polynomial.modByMonic_eq_mod _ h.monic, ha',
      hm', Polynomial.map_modByMonic _ hmm]
  refine ⟨(Risch.GC.C6.mem_PI q).2 ⟨_, hlift⟩, ?_⟩
  rw [LayerA.rq_eq_iff, Risch.GC.C6.rc_eq_map q hlift, Risch.GC.C6.rc_eq_map q ha']
  refine h.dvd.trans ?_
  rw [Risch.GC.C6.rc_eq_map q hm']
  have e := congrArg (Polynomial.map q.φ) (Polynomial.modByMonic_add_div a' m')
  rw [Polynomial.map_add, Polynomial.map_mul] at e
  rw [← e]
  exact ⟨-(Polynomial.map q.φ (a' /ₘ m')), by ring⟩

/-- **L1-3.** Integral series are related to their reductions. -/
theorem SRp_rcL (μk : Poly Fk) {u : List (Poly K)} (hu : IL q u) : SRp q μk u (rcL q u) := by
  exact fun i => ⟨Risch.GC.C6.lget_mem q hu i, by rw [Risch.GC.C6.lget_rcL]⟩

theorem SRp_nil (μk : Poly Fk) : SRp q μk [] [] := by
  intro i
  simp only [lget, List.getD_nil]
  exact ⟨(PI q).zero_mem, by rw [Risch.GC.C6.rc_zero]⟩

/-- **L1-4.** -/
theorem SRp_sadd (μk : Poly Fk) (T : ℕ) {u u' : List (Poly K)} {v v' : List (Poly Fk)} (h : SRp q μk u v)
    (h' : SRp q μk u' v') : SRp q μk (sadd T u u') (sadd T v v') := by
  intro k
  unfold sadd
  rw [Risch.AlgC.M2.cbc_lget_range_map, Risch.AlgC.M2.cbc_lget_range_map]
  split_ifs
  · exact ⟨(PI q).add_mem (h k).1 (h' k).1, by
      rw [map_add, (h k).2, (h' k).2, Risch.GC.C6.rc_add q (h k).1 (h' k).1, map_add]⟩
  · exact ⟨(PI q).zero_mem, by rw [Risch.GC.C6.rc_zero]⟩

/-- **L1-5.** -/
theorem SRp_smul' {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (T : ℕ) {u u' : List (Poly K)}
    {v v' : List (Poly Fk)} (h : SRp q μk u v) (h' : SRp q μk u' v') :
    SRp q μk (smul' μ T u u') (smul' μk T v v') := by
  intro k
  unfold smul'
  rw [Risch.AlgC.M2.cbc_lget_range_map, Risch.AlgC.M2.cbc_lget_range_map]
  split_ifs
  · have hS : IL q ((List.range (k + 1)).map fun i => lget u i * lget u' (k - i)) :=
      Risch.GC.C6.IL_map q _ _ fun i _ => (PI q).mul_mem (h i).1 (h' (k - i)).1
    obtain ⟨h1, h2⟩ := nred_red hm (Risch.GC.C6.sum_mem' q _ hS)
    refine ⟨h1, ?_⟩
    rw [rq_nred hm.kmonic, h2, Risch.GC.C6.rc_sum q _ hS, map_list_sum, map_list_sum, Risch.GC.C6.rcL,
      List.map_map, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, map_mul, (h i).2, (h' (k - i)).2,
      Risch.GC.C6.rc_mul q (h i).1 (h' (k - i)).1]
  · exact ⟨(PI q).zero_mem, by rw [Risch.GC.C6.rc_zero]⟩

/-- **L1-6.** Horner evaluation. `a'` is `a` reduced; its degree may drop (a leading coefficient divisible by `p`):
the extra Horner steps over `K` then produce series that reduce to `0`, which the pointwise relation absorbs. -/
theorem SRp_sevalQ {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (T : ℕ) {a : Poly K} (ha : a ∈ PI q)
    {xs : List (Poly K)} {xs' : List (Poly Fk)} (hx : SRp q μk xs xs') :
    SRp q μk (sevalQ μ T a xs) (sevalQ μk T (rc q a) xs') := by
  have hc1 : ∀ c : K, c ∈ q.S → SRp q μk [pCK c] [pCK (q.ρ c)] := fun c hc => by
    have : [pCK (q.ρ c)] = rcL q [pCK c] := by simp [Risch.GC.C6.rcL, LayerA.rc_pCK]
    rw [this]
    exact SRp_rcL μk (fun x hx => by
      rw [List.mem_singleton] at hx; subst hx; exact LayerA.pCK_mem hc)
  have hstep : ∀ (acc : List (Poly K)) (acc' : List (Poly Fk)) (i : ℕ), SRp q μk acc acc' →
      SRp q μk (sadd T (smul' μ T acc xs) [pCK (a.coeff i)])
        (sadd T (smul' μk T acc' xs') [pCK ((rc q a).coeff i)]) := by
    intro acc acc' i h
    refine SRp_sadd μk T (SRp_smul' hm T h hx) ?_
    rw [Risch.GC.C6.coeff_rc]
    exact hc1 _ (LayerA.coeff_mem ha i)
  have hz : ∀ (acc : List (Poly K)) (i : ℕ), (rc q a).natDegree < i → SRp q μk acc [] →
      SRp q μk (sadd T (smul' μ T acc xs) [pCK (a.coeff i)]) [] := by
    intro acc i hi h
    have h1 := hstep acc [] i h
    have hc : (rc q a).coeff i = 0 := by
      rw [CPolynomial.coeff_toPoly]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; exact hi)
    rw [hc] at h1
    refine LayerA.SRp_congr (fun k => ?_) h1
    unfold sadd
    rw [Risch.AlgC.M2.cbc_lget_range_map]
    split_ifs
    · unfold smul'
      rw [map_add, Risch.AlgC.M2.cbc_lget_range_map, if_pos (by assumption), rq_nred hm.kmonic]
      simp [lget, pCK]
    · rfl
  unfold sevalQ
  have hd := Risch.GC.C6.natDegree_rc_le q a
  have hsplit : (List.range (a.natDegree + 1)).reverse =
      ((List.range (a.natDegree - (rc q a).natDegree)).map ((rc q a).natDegree + 1 + ·)).reverse ++
        (List.range ((rc q a).natDegree + 1)).reverse := by
    rw [← List.reverse_append, ← List.range_add]; congr 2; omega
  rw [hsplit, List.foldl_append]
  refine Risch.AlgC.M2.cbc_foldl_rel (SRp q μk) _ _ (fun acc acc' i h => hstep acc acc' i h) _ _ _ ?_
  refine LayerA.foldl_inv (fun acc => SRp q μk acc []) (fun i => (rc q a).natDegree < i) _
    (fun acc i hi h => hz acc i hi h) _ ?_ _ (SRp_nil μk)
  intro x hx
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨j, -, rfl⟩ := hx
  omega

/-- **L1-7.** -/
theorem ZRp_zadd (μk : Poly Fk) (T : ℕ) {U U' : SZ K} {V V' : SZ Fk} (h : ZRp q μk U V) (h' : ZRp q μk U' V') :
    ZRp q μk (zadd T U U') (zadd T V V') := by
  unfold zadd
  refine ⟨by simp [h.1, h'.1], fun i => ?_⟩
  rw [Risch.AlgC.M2.cbc_zget_range_map, Risch.AlgC.M2.cbc_zget_range_map, h.1, h'.1]
  split_ifs
  · exact SRp_sadd μk T (h.2 i) (h'.2 i)
  · exact SRp_nil μk

/-- **L1-8.** -/
theorem ZRp_zmul {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (T : ℕ) {U U' : SZ K} {V V' : SZ Fk}
    (h : ZRp q μk U V) (h' : ZRp q μk U' V') : ZRp q μk (zmul μ T U U') (zmul μk T V V') := by
  unfold zmul
  refine ⟨by simp [h.1, h'.1], fun k => ?_⟩
  rw [Risch.AlgC.M2.cbc_zget_range_map, Risch.AlgC.M2.cbc_zget_range_map, h.1, h'.1]
  split_ifs
  · refine Risch.AlgC.M2.cbc_foldl_rel (SRp q μk) _ _ (fun acc acc' i hacc => ?_) _ _ _ (SRp_nil μk)
    exact SRp_sadd μk T hacc (SRp_smul' hm T (h.2 i) (h'.2 (k - i)))
  · exact SRp_nil μk

/-- **L1-9. `sord` can only grow** under reduction (vanishing mod `μ` is kept; no witness needed). -/
theorem sord_le_red {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (T : ℕ) {u : List (Poly K)}
    {v : List (Poly Fk)} (h : SRp q μk u v) : sord μ T u ≤ sord μk T v := by
  refine LayerA.le_sord (Risch.GC.K.sord_le μ T u) fun j hj => ?_
  apply LayerA.nred_eq_zero_of_dvd hm.kmonic
  rw [← LayerA.rq_eq_zero, (h j).2, ← (nred_red hm (h j).1).2, (Risch.GC.K.sord_spec μ T u).1 j hj,
    Risch.GC.C6.rc_zero, map_zero]

/-- **L1-10. `sord` is exact** given the Bézout witness (`b·u_o ≡ 1 mod μ` with `b` integral reduces to
`b̄·v_o ≡ 1 mod μk`, so `v_o ≢ 0`). `μk` of positive degree (it is irreducible at every use). -/
theorem sord_red_eq {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (hk : 0 < (tp μk).natDegree) (T : ℕ)
    {u : List (Poly K)} {v : List (Poly Fk)} (h : SRp q μk u v) (hb : BezAt q μ T u) :
    sord μk T v = sord μ T u := by
  apply le_antisymm _ (sord_le_red hm T h)
  by_cases ho : sord μ T u < T
  · obtain ⟨b, hb, hb1⟩ := hb ho
    by_contra hgt
    push Not at hgt
    have h0 := (Risch.GC.K.sord_spec μk T v).1 _ hgt
    have hv0 : rq μk (lget v (sord μ T u)) = 0 := by rw [← rq_nred hm.kmonic, h0, map_zero]
    have hbu := (nred_red hm ((PI q).mul_mem hb (h (sord μ T u)).1)).2
    rw [hb1, Risch.GC.C6.rc_one, Risch.GC.C6.rc_mul q hb (h (sord μ T u)).1, map_mul, ← (h _).2, hv0,
      mul_zero] at hbu
    exact LayerA.rq_ne_one_zero hk hbu
  · push Not at ho
    exact le_trans (Risch.GC.K.sord_le μk T v) ho

/-- **L1-11.** A congruence `≡ 0 mod μ` over `K` reduces. -/
theorem nred_zero_red {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) {a : Poly K} {b : Poly Fk}
    (ha : a ∈ PI q) (hab : rq μk b = rq μk (rc q a)) (h0 : nred μ a = 0) : nred μk b = 0 := by
  apply LayerA.nred_eq_zero_of_dvd hm.kmonic
  rw [← LayerA.rq_eq_zero, hab, ← (nred_red hm ha).2, h0, Risch.GC.C6.rc_zero, map_zero]

/-- **L1-12.** A congruence `≡ 1 mod μ` over `K` reduces (`μk` irreducible, so `1` is reduced mod `μk`). -/
theorem nred_one_red {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (hk : Irreducible (tp μk)) {a : Poly K}
    {b : Poly Fk} (ha : a ∈ PI q) (hab : rq μk b = rq μk (rc q a)) (h1 : nred μ a = 1) : nred μk b = 1 := by
  have h' : rq μk b = rq μk 1 := by rw [hab, ← (nred_red hm ha).2, h1, Risch.GC.C6.rc_one]
  rw [LayerA.rq_eq_iff, CPolynomial.toPoly_one] at h'
  exact LayerA.nred_eq_one_of_dvd hm.kmonic hk h'

/-- **L1-13.** Over `K` the Bézout inverse exists (`μ` irreducible): the prime enters only through its
integrality. -/
theorem exists_bez {μ : Poly K} (hμ : Irreducible (tp μ)) (hm : (tp μ).Monic) {a : Poly K} (ha : nred μ a ≠ 0) :
    ∃ b : Poly K, nred μ (b * a) = 1 := by
  have hnd : ¬ tp μ ∣ tp a := fun hd => ha (LayerA.nred_eq_zero_of_dvd hm hd)
  obtain ⟨s, t, hst⟩ := (hμ.coprime_iff_not_dvd).2 hnd
  refine ⟨(CPolynomial.ringEquiv (R := K)).symm t, ?_⟩
  apply LayerA.nred_eq_one_of_dvd hm hμ
  rw [CPolynomial.toPoly_mul, ← CPolynomial.ringEquiv_apply ((CPolynomial.ringEquiv (R := K)).symm t),
    RingEquiv.apply_symm_apply]
  exact ⟨-s, by linear_combination hst⟩

/-- **L1-14.** `polyAtCoords` commutes with reduction (via C6's `cmul_rc`; `prodCoords` is `cmul`). -/
theorem polyAtCoords_red (n : ℕ) {mc : MaxCert K} (hmc : IMC q mc) {g : Poly K} (hg : g ∈ PI q)
    (hdeg : (rc q g).natDegree = g.natDegree) {rg : List (Poly K)} (hrg : IL q rg) :
    IL q (Risch.AlgC.M2.polyAtCoords n mc g rg) ∧
      ∀ j, lget (Risch.AlgC.M2.polyAtCoords n (rcMC q mc) (rc q g) (rcL q rg)) j =
        rc q (lget (Risch.AlgC.M2.polyAtCoords n mc g rg) j) := by
  have hm3 : Risch.GC.C6.I3 q mc.m := hmc.2.1
  have hone : IL q mc.one := hmc.1
  have hC : ∀ t, CPolynomial.C ((rc q g).coeff t) = rc q (CPolynomial.C (g.coeff t)) := fun t => by
    rw [Risch.GC.C6.coeff_rc]; exact (LayerA.rc_pCK (g.coeff t)).symm
  have hCm : ∀ t, CPolynomial.C (g.coeff t) ∈ PI q := fun t => LayerA.pCK_mem (LayerA.coeff_mem hg t)
  have key : ∀ (l : List ℕ) (acc : List (Poly K)), IL q acc →
      IL q (l.foldl (fun acc t => ladd (prodCoords n mc acc rg) (lscale (CPolynomial.C (g.coeff t)) mc.one)) acc) ∧
      l.foldl (fun acc t => ladd (prodCoords n (rcMC q mc) acc (rcL q rg))
          (lscale (CPolynomial.C ((rc q g).coeff t)) (rcMC q mc).one)) (rcL q acc) =
        rcL q (l.foldl (fun acc t => ladd (prodCoords n mc acc rg) (lscale (CPolynomial.C (g.coeff t)) mc.one))
          acc) := by
    intro l
    induction l with
    | nil => intro acc h; exact ⟨h, rfl⟩
    | cons t l ih =>
      intro acc h
      simp only [List.foldl_cons]
      have hp : IL q (prodCoords n mc acc rg) := Risch.GC.C6.cmul_mem q hm3 n h hrg
      have hl : IL q (lscale (CPolynomial.C (g.coeff t)) mc.one) := Risch.GC.C6.lscale_mem q (hCm t) hone
      have hnext := Risch.GC.C6.ladd_mem q hp hl
      refine ⟨(ih _ hnext).1, ?_⟩
      rw [← (ih _ hnext).2, ← Risch.GC.C6.ladd_rcL q hp hl, ← Risch.GC.C6.lscale_rcL q (hCm t) hone, ← hC t]
      congr 2
      exact Risch.GC.C6.cmul_rc q hm3 n h hrg
  have h0 : IL q ((List.range n).map fun _ => (0 : Poly K)) :=
    Risch.GC.C6.IL_map q _ _ fun _ _ => (PI q).zero_mem
  have h0' : rcL q ((List.range n).map fun _ => (0 : Poly K)) = (List.range n).map fun _ => (0 : Poly Fk) := by
    simp [Risch.GC.C6.rcL, Risch.GC.C6.rc_zero]
  obtain ⟨k1, k2⟩ := key (List.range (g.natDegree + 1)).reverse _ h0
  refine ⟨k1, fun j => ?_⟩
  unfold Risch.AlgC.M2.polyAtCoords
  rw [hdeg, ← h0', ← Risch.GC.C6.lget_rcL]
  exact congrArg (fun l => lget l j) k2

end Layer

end Risch.GC.C6c.Gate
