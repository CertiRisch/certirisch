import Risch.C7a.Monic
import Risch.C7a.Defs
import Risch.C7a.SrcDef
import Risch.C7a.Bridge
import Risch.S2b.RadDyn

/-!
# ADR 0065 C7a: lemmas (b) and (c) for AC-4 (ADR 0068 §17, part 3)

The statements were sent to the lead for sign-off on 2026-12-19 (an addition to the signed v2.1 text); (a) waits for the
analytic session's confirmation. (b): form 3's `Q`, `T` and curve as functions of `p`. (c): what `monicModel` checked,
as identities in `ℚ[x][Y]`.
-/

namespace Risch.C7a

open CompPoly Risch.GC Risch.G0 Risch.GCRoute Risch.AlgC Risch.Route Risch.Build Polynomial
open scoped Differential

local notation "τ" => CompPoly.CPolynomial.toPoly

/-! ## (b) form 3: `Q`, `T` and the curve as functions of `p` -/

/-- **AC4-b1.** The curve of form 3 is `wⁿ − T` with `T = P·Q^(n−1)`, `P/Q = a` (`p.a`'s reduced numerator and
denominator). -/
theorem curveOf_spec (p : XYProblem) :
    curveOf p = ⟨p.n, (-curveT p) :: List.replicate (p.n - 1) 0⟩ ∧
      curveT p = p.a.1.num * p.a.1.den ^ (p.n - 1) := ⟨rfl, rfl⟩

/-- **AC4-b2.** As a polynomial in `w` over `ℚ[x]`: `wⁿ − T`. -/
theorem curveOf_toPoly (p : XYProblem) (hn : 1 ≤ p.n) :
    (curveOf p).toPoly = X ^ p.n - Polynomial.C (τ (curveT p)) := by
  obtain ⟨k, hk⟩ : ∃ k, p.n = k + 1 := ⟨p.n - 1, by omega⟩
  simp only [curveOf, Curve.toPoly]
  rw [hk, Finset.sum_range_succ']
  have h0 : ∀ i ∈ Finset.range k, Polynomial.C (τ ((((-curveT p) :: List.replicate (k + 1 - 1) 0) : List PQ).getD
      (i + 1) 0)) * (X : (Polynomial ℚ)[X]) ^ (i + 1) = 0 := fun i hi => by
    have hi' : i < k := Finset.mem_range.1 hi
    simp [List.getD_eq_getElem?_getD, hi']
  rw [Finset.sum_congr rfl h0]
  simp [CPolynomial.toPoly_neg, sub_eq_add_neg]

/-- **AC4-b3.** At a point where `Q ≠ 0`, `w = Q·y` with `yⁿ = P/Q` satisfies `wⁿ = T` (any field; AC-4 takes `ℝ`). -/
theorem pow_Qy_eq_T {L : Type} [Field L] [CharZero L] (p : XYProblem) (hn : 1 ≤ p.n) (x y : L)
    (hQ : (τ p.a.1.den).eval₂ (algebraMap ℚ L) x ≠ 0)
    (hy : y ^ p.n = (τ p.a.1.num).eval₂ (algebraMap ℚ L) x / (τ p.a.1.den).eval₂ (algebraMap ℚ L) x) :
    ((τ p.a.1.den).eval₂ (algebraMap ℚ L) x * y) ^ p.n = (τ (curveT p)).eval₂ (algebraMap ℚ L) x := by
  obtain ⟨k, hk⟩ : ∃ k, p.n = k + 1 := ⟨p.n - 1, by omega⟩
  rw [curveT, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, eval₂_mul, eval₂_pow, mul_pow, hy, hk,
    Nat.add_sub_cancel]
  field_simp
  ring

/-! ### (a)'s proof: `fracGC` keeps `ℚ[x]` coefficients; the `wZero` check descends from `ℚ(x)[w]` to `ℚ[x][w]` -/

section ProofA

local notation "ρ" => Risch.G0.toR0
local notation "ι" => algebraMap ℚ[X] (RatFunc ℚ)

lemma ρ_injective : Function.Injective ρ := Frac.toRFHom_injective

lemma ρ_ofP (p : PQ) : ρ (Frac.ofP p : Lvl 0) = ι (τ p) := by
  show Frac.toRF (Frac.ofP p) = _
  rw [Frac.toRF_ofP, RatFn.toRatFunc_ofPoly]

/-- `u`'s coefficients lie in `ℚ[x]` (after `ρ : ℚ(x) ≅ RatFunc ℚ`). -/
def Lifts (u : WP) : Prop := wP ρ u ∈ Polynomial.liftsRing ι

lemma lifts_wAdd {a b : WP} (ha : Lifts a) (hb : Lifts b) : Lifts (wAdd a b) := by
  unfold Lifts at *; rw [wP_wAdd]; exact add_mem ha hb
lemma lifts_wMul {a b : WP} (ha : Lifts a) (hb : Lifts b) : Lifts (wMul a b) := by
  unfold Lifts at *; rw [wP_wMul]; exact mul_mem ha hb
lemma lifts_wNeg {a : WP} (ha : Lifts a) : Lifts (wNeg a) := by
  unfold Lifts at *; rw [wP_wNeg]; exact neg_mem ha
lemma lifts_wPow {a : WP} (ha : Lifts a) (k : ℕ) : Lifts (wPow a k) := by
  unfold Lifts at *; rw [wP_wPow]; exact pow_mem ha k
lemma wP_single_ofP {A : Type*} [CommRing A] (φ : Lvl 0 →+* A) (p : PQ) :
    wP φ [Frac.ofP p] = Polynomial.C (φ (Frac.ofP p)) := wP_single φ _

lemma lifts_single_ofP (p : PQ) : Lifts [Frac.ofP p] := by
  unfold Lifts; rw [wP_single_ofP, ρ_ofP, ← lifts_iff_liftsRing]; exact C_mem_lifts _ _
lemma lifts_one : Lifts [(1 : Lvl 0)] := by
  unfold Lifts; rw [wP_single, map_one, ← lifts_iff_liftsRing, ← map_one ι]; exact C_mem_lifts _ _
lemma lifts_w : Lifts [0, 1] := by
  unfold Lifts
  have : wP ρ [0, 1] = X := by
    ext k; rw [wP_coeff, coeff_X]
    rcases k with _ | _ | k <;> simp [wGet]
  rw [this, ← lifts_iff_liftsRing]; exact X_mem_lifts _

/-- **`fracGC` keeps coefficients in `ℚ[x]`** (with `T`, `Q` polynomials). -/
lemma fracGC_lifts {n : ℕ} (T Q : PQ) : ∀ (f : XYExpr) (N M : WP),
    fracGC n (Frac.ofP T) (Frac.ofP Q) f = some (N, M) → Lifts N ∧ Lifts M := by
  intro f
  induction f with
  | x =>
    intro N M h; simp only [fracGC, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨lifts_single_ofP CPolynomial.X, lifts_one⟩
  | y =>
    intro N M h; simp only [fracGC, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨lifts_w, lifts_single_ofP Q⟩
  | gen i => intro N M h; simp [fracGC] at h
  | rat q =>
    intro N M h; simp only [fracGC, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, lifts_one⟩
    have : ((q : ℚ) : Lvl 0) = Frac.ofP (CPolynomial.C q) := by
      apply ρ_injective
      rw [map_ratCast, ρ_ofP]
      simp [CPolynomial.C_toPoly]
    rw [this]; exact lifts_single_ofP _
  | add a b iha ihb =>
    intro N M h
    simp only [fracGC, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨na, ma⟩, ha, ⟨nb, mb⟩, hb, h⟩ := h
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := iha na ma ha; obtain ⟨h3, h4⟩ := ihb nb mb hb
    exact ⟨lifts_wAdd (lifts_wMul h1 h4) (lifts_wMul h3 h2), lifts_wMul h2 h4⟩
  | neg a iha =>
    intro N M h
    simp only [fracGC, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨na, ma⟩, ha, h⟩ := h
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := iha na ma ha
    exact ⟨lifts_wNeg h1, h2⟩
  | mul a b iha ihb =>
    intro N M h
    simp only [fracGC, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨na, ma⟩, ha, ⟨nb, mb⟩, hb, h⟩ := h
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := iha na ma ha; obtain ⟨h3, h4⟩ := ihb nb mb hb
    exact ⟨lifts_wMul h1 h3, lifts_wMul h2 h4⟩
  | inv a iha =>
    intro N M h
    simp only [fracGC, bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨⟨na, ma⟩, ha, h⟩ := h
    split_ifs at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := iha na ma ha
    exact ⟨h2, h1⟩
  | pow a k iha =>
    intro N M h
    simp only [fracGC, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨na, ma⟩, ha, h⟩ := h
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := iha na ma ha
    exact ⟨lifts_wPow h1 k, lifts_wPow h2 k⟩

lemma list_eq_map_ofP (u : List (Frac ℚ)) (g : ℕ → PQ) (h : ∀ k (hk : k < u.length), u[k] = Frac.ofP (g k)) :
    u = ((List.range u.length).map g).map Frac.ofP := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp [h k h1]

/-- A list with `ℚ[x]` coefficients is the image of a list of polynomials. -/
lemma list_of_lifts (u : WP) (h : Lifts u) : ∃ v : List PQ, u = v.map Frac.ofP := by
  unfold Lifts at h
  rw [← lifts_iff_liftsRing, mem_lifts] at h
  obtain ⟨P, hP⟩ := h
  let e := (CPolynomial.toPolyLinearEquiv (R := ℚ))
  refine ⟨(List.range u.length).map fun k => e.symm (P.coeff k), ?_⟩
  have hc : ∀ k, ρ (wGet u k) = ι (P.coeff k) := fun k => by
    have := congrArg (fun P => P.coeff k) hP
    simp only [coeff_map, wP_coeff] at this
    exact this.symm
  have hu : ∀ k (hk : k < u.length), (u : List (Frac ℚ))[k] =
      Frac.ofP (e.symm (P.coeff k)) := fun k hk => by
    apply ρ_injective
    rw [ρ_ofP]
    have : τ (e.symm (P.coeff k)) = P.coeff k := by
      rw [← CPolynomial.toPolyLinearEquiv_apply]; exact e.apply_symm_apply _
    rw [this, ← hc k]
    unfold wGet
    show _ = ρ (List.getD (u : List (Frac ℚ)) k 0)
    rw [List.getD_eq_getElem _ _ hk]
  exact list_eq_map_ofP u (fun k => e.symm (P.coeff k)) hu

lemma wGet_map_ofP (v : List PQ) (k : ℕ) : wGet (v.map Frac.ofP) k = Frac.ofP (lget v k) := by
  unfold wGet lget
  show List.getD ((v.map Frac.ofP : List (Frac ℚ))) k 0 = Frac.ofP (v.getD k 0)
  by_cases hk : k < v.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    apply ρ_injective
    rw [ρ_ofP, CPolynomial.toPoly_zero, map_zero]
    exact map_zero ρ

lemma wP_ρ_map (v : List PQ) : wP ρ (v.map Frac.ofP) = (K.toPolyY v).map ι := by
  ext k
  rw [wP_coeff, coeff_map, K.coeff_toPolyY, wGet_map_ofP, ρ_ofP]

/-- `wP` for the identity, mapped by `φ`, is `wP φ`. -/
lemma wP_map_id {A : Type*} [CommRing A] (φ : Lvl 0 →+* A) (u : WP) :
    (wP (RingHom.id (Lvl 0)) u).map φ = wP φ u := by
  ext k; rw [coeff_map, wP_coeff, wP_coeff]; rfl

/-- **The `wZero` check is divisibility by `wⁿ − T` over `ℚ(x)`** (through `AdjoinRoot`). -/
lemma dvd_of_wZero {n : ℕ} {T : Lvl 0} (hn : 1 ≤ n) {u : WP} (h : wZero n T u = true) :
    (X ^ n - Polynomial.C T) ∣ wP (RingHom.id (Lvl 0)) u := by
  set g : (Lvl 0)[X] := X ^ n - Polynomial.C T
  have ht : AdjoinRoot.root g ^ n = AdjoinRoot.of g T := by
    have := AdjoinRoot.eval₂_root g
    simp only [g, eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.mp this
  have h0 := eval_wP_of_wZero (AdjoinRoot.of g) hn ht h
  rw [← wP_map_id, Polynomial.eval_map, ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq] at h0
  exact AdjoinRoot.mk_eq_zero.mp h0

/-- The check's polynomial, mapped into `ℚ(x)[w]`, is `num·Mp − den·Np` over `ℚ[x]`. -/
lemma wP_ρ_check (num Np Mp : List PQ) (den : PQ) :
    (wP (RingHom.id (Lvl 0)) (wAdd (wMul (num.map Frac.ofP) (Mp.map Frac.ofP))
      (wNeg (wMul [Frac.ofP den] (Np.map Frac.ofP))))).map ρ =
      (K.toPolyY num * K.toPolyY Mp - Polynomial.C (τ den) * K.toPolyY Np).map ι := by
  rw [wP_map_id, wP_wAdd, wP_wNeg, wP_wMul, wP_wMul, wP_single_ofP, wP_ρ_map, wP_ρ_map, wP_ρ_map, ρ_ofP]
  simp [Polynomial.map_mul, sub_eq_add_neg]

lemma map_curve (T : PQ) (n : ℕ) :
    ((X : (Lvl 0)[X]) ^ n - Polynomial.C (R := Lvl 0) (Frac.ofP T)).map ρ = (X ^ n - Polynomial.C (τ T)).map ι := by
  rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_X, Polynomial.map_C]
  congr 1
  exact (Polynomial.map_C ρ).trans (congrArg Polynomial.C (ρ_ofP T))

end ProofA

/-! ## (a) form 3: the source check as a polynomial identity in `(x, w)` over `ℚ[x]` -/

/-- **AC4-a.** If `checkSrc3` passes, `toXY`'s source `N/M` (reading `y` as `w/Q`) has polynomial coefficients
`N = Np`, `M = Mp`, and `num(w)·Mp(w) − den·Np(w) = q·(wⁿ − T)` in `ℚ[x][w]` for some `q`. So at any point (real or
not) with `wⁿ = T(x)`, `num(w)·Mp(w) = den(x)·Np(w)`. -/
theorem checkSrc3_quot {p : XYProblem} {inp : AlgInput} (hs : checkSrc3 p inp = true) :
    ∃ (Np Mp : List PQ) (q : (Polynomial ℚ)[X]),
      fracGC p.n (Frac.ofP (curveT p)) (Frac.ofP p.a.1.den) p.src.f = some (Np.map Frac.ofP, Mp.map Frac.ofP) ∧
      K.toPolyY inp.num * K.toPolyY Mp - Polynomial.C (τ inp.den) * K.toPolyY Np = q * (curveOf p).toPoly := by
  obtain ⟨-, hg⟩ := checkSrc3_parts hs
  unfold checkSrcGC at hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨-, hn2⟩, -⟩, -⟩, hfr⟩ := hg
  split at hfr
  · rename_i N M hNM
    obtain ⟨hLN, hLM⟩ := fracGC_lifts (curveT p) p.a.1.den p.src.f N M hNM
    obtain ⟨Np, rfl⟩ := list_of_lifts N hLN
    obtain ⟨Mp, rfl⟩ := list_of_lifts M hLM
    have hd1 : Polynomial.map Risch.G0.toR0 ((X : (Lvl 0)[X]) ^ p.n - Polynomial.C (R := Lvl 0) (Frac.ofP (curveT p))) ∣
        Polynomial.map Risch.G0.toR0 (wP (RingHom.id (Lvl 0)) (wAdd (wMul (inp.num.map Frac.ofP) (Mp.map Frac.ofP))
          (wNeg (wMul [Frac.ofP inp.den] (Np.map Frac.ofP))))) :=
      Polynomial.map_dvd Risch.G0.toR0 (dvd_of_wZero (by omega) hfr)
    rw [wP_ρ_check] at hd1
    rw [map_curve, ← curveOf_toPoly p (by omega)] at hd1
    have hmon : ((curveOf p).toPoly).Monic := by
      rw [curveOf_toPoly p (by omega)]; exact monic_X_pow_sub_C _ (by omega)
    obtain ⟨q, hq⟩ := (map_dvd_map (algebraMap ℚ[X] (RatFunc ℚ)) (RatFunc.algebraMap_injective ℚ) hmon).mp hd1
    exact ⟨Np, Mp, q, hNM, by rw [hq, mul_comm]⟩
  · exact absurd hfr (by simp)

/-! ## (c) forms 1–2: `monicModel`'s `a(x)`, its curve, and the round trip as a polynomial congruence -/

/-- **AC4-c.** What `monicModel` checked, as identities in `ℚ[x][Y]`:
1. `a = lc_y F ≠ 0`, the curve is `F̃ = Yⁿ + Σ Fᵢ·a^(n−1−i)·Yⁱ` (`n = F.length − 1 ≥ 2`), `den ≠ 0`, `rDen ≠ 0`;
2. `F̃(a·Y) = a^(n−1)·F(Y)`;
3. `Σ rNumᵢ a^(m−i) (a·Y)ⁱ = a^m·rNum(Y)` (`m = rNum.length − 1`);
4. the round trip: `rDen·a^m·num(Y) − den·Σ rNumᵢ a^(m−i) Yⁱ = q·F̃` for some `q`.
So at `Y = a(x)·y` with `F(x, y) = 0` and `a(x), den(x), rDen(x) ≠ 0`: `num(Y)/den = r(x, y)`. -/
theorem monicModel_spec {F rNum : List PQ} {rDen : PQ} {inp : AlgInput} {a : PQ}
    (hm : monicModel F rNum rDen = some (inp, a)) :
    3 ≤ F.length ∧ a = F.getD (F.length - 1) 0 ∧ a ≠ 0 ∧ inp.C = ⟨F.length - 1, monicLow F a⟩ ∧
      inp.den ≠ 0 ∧ rDen ≠ 0 ∧
      inp.C.toPoly.comp (Polynomial.C (τ a) * X) = Polynomial.C (τ a ^ (F.length - 2)) * K.toPolyY F ∧
      (K.toPolyY (scaledNum rNum a)).comp (Polynomial.C (τ a) * X) =
        Polynomial.C (τ a ^ (rNum.length - 1)) * K.toPolyY rNum ∧
      ∃ q : (Polynomial ℚ)[X],
        Polynomial.C (τ (rDen * a ^ (rNum.length - 1))) * K.toPolyY inp.num -
          Polynomial.C (τ inp.den) * K.toPolyY (scaledNum rNum a) = q * inp.C.toPoly := by
  -- the checks (as in `monic_reads`)
  unfold monicModel at hm
  rcases hb : monicBody F rNum rDen with ⟨inp0, a0⟩
  rw [hb] at hm
  dsimp only at hm
  split_ifs at hm with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨e1, e2⟩ := hm
  subst inp0; subst a0
  obtain ⟨h3, ha, ha0, hn, hlow, hden, hrden, hrt⟩ := hc
  clear hb
  have hC : inp.C = ⟨F.length - 1, monicLow F a⟩ := by
    rcases hI : inp.C with ⟨Cn, Clow⟩
    rw [hI] at hn hlow
    simp only at hn hlow
    rw [hn, hlow]
  refine ⟨h3, ha, ha0, hC, hden, hrden, ?_, ?_, ?_⟩
  · -- `F̃(a·Y) = a^(n−1)·F(Y)`
    set n := F.length - 1 with hn'
    have hlen : F.length = n + 1 := by omega
    rw [hC]
    simp only [Curve.toPoly, add_comp, pow_comp, X_comp, Polynomial.sum_comp, mul_comp, C_comp]
    rw [K.toPolyY, hlen, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range n,
        Polynomial.C (τ ((monicLow F a).getD i 0)) * (Polynomial.C (τ a) * X) ^ i =
          Polynomial.C (τ a ^ (F.length - 2)) * (Polynomial.C (τ (lget F i)) * X ^ i) := fun i hi => by
      have hi' : i < n := Finset.mem_range.1 hi
      have hi2 : i < F.length - 1 := by omega
      have hg : (monicLow F a).getD i 0 = F.getD i 0 * a ^ (F.length - 2 - i) := by
        simp only [monicLow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi2,
          Option.map_some, Option.getD_some]
      have hp : τ a ^ (F.length - 2 - i) * τ a ^ i = τ a ^ (F.length - 2) := by
        rw [← pow_add]; congr 1; omega
      rw [hg, lget, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, mul_pow, ← C_pow, ← hp]
      simp only [C_mul]; ring
    rw [Finset.sum_congr rfl hterm, add_comm]
    congr 1
    have hp : τ a ^ (F.length - 2) * τ a = τ a ^ n := by rw [← pow_succ]; congr 1; omega
    rw [lget, show F.getD n 0 = a from ha.symm, mul_pow, ← C_pow, ← hp, C_mul]
    rw [show n + 1 - 2 = F.length - 2 by omega]; ring
  · -- `Σ rNumᵢ a^(m−i) (a·Y)ⁱ = a^m·rNum(Y)`
    have hl : (scaledNum rNum a).length = rNum.length := by simp [scaledNum]
    simp only [K.toPolyY, Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp, hl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < rNum.length := Finset.mem_range.1 hi
    have hg : lget (scaledNum rNum a) i = rNum.getD i 0 * a ^ (rNum.length - 1 - i) := by
      simp [lget, scaledNum, List.getD_eq_getElem?_getD, hi']
    have hp : τ a ^ (rNum.length - 1 - i) * τ a ^ i = τ a ^ (rNum.length - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hg, lget, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, mul_pow, ← C_pow, ← hp]
    simp only [C_mul]; ring
  · -- the round trip, from `toPolyY_yreduce`
    have hv : inp.C.low.length = inp.C.n := by rw [hC]; simp [monicLow]
    obtain ⟨q, hq⟩ := toPolyY_yreduce inp.C hv
      (ladd (lscale (rDen * a ^ (rNum.length - 1)) inp.num) (lscale (-inp.den) (scaledNum rNum a)))
    have hz : (yreduce inp.C.n inp.C.low
        (ladd (lscale (rDen * a ^ (rNum.length - 1)) inp.num) (lscale (-inp.den) (scaledNum rNum a)))).all
          (· == 0) = true := by
      rw [hC]; exact hrt
    rw [toPolyY_eq_zero_of_all hz, zero_add, K.toPolyY_ladd, K.toPolyY_lscale, K.toPolyY_lscale,
      CPolynomial.toPoly_neg, C_neg] at hq
    exact ⟨q, by rw [← hq]; ring⟩

/-! ## Addition (1), form 3: the root `toXY` picks is the principal radical `exp((1/n)·log A)` -/

/-- **AC4-a′ (the analytic session's addition 1).** `toXY_g0_def` with its `y` named: for the radicand node
`radicand e = some (A, n)` (`A ∈ e.subterms`, `n = p.n`), the realization's `y` is `exp((1/n)·log A)` in the
exp/log structure `S` (in the germ model, the principal branch), so AC-4's `W = Q·y` is the principal branch. -/
theorem toXY_g0_root {L : Type} [Field L] [Differential L] [CharZero L] (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk : p.kind = .g0) (S : ExpLog L) (X : L) (hdef : e.Defined S X) :
    ∃ A : Expr, radicand e = some (some (A, p.n)) ∧ A ∈ e.subterms ∧
    ∃ (y : L) (θ : ℕ → L), y = S.E ((((p.n : ℚ)⁻¹ : ℚ) : L) * S.Lg (A.eval S X)) ∧
      ((∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = p.kind.uVal X θ → y ^ p.n = ev p.a) ∧ y ≠ 0 ∧
      (∀ (i : ℕ) (st : SrcStep), p.src.steps[i]? = some st →
        match st.kind with
        | .log => st.arg.eval X y θ ≠ 0 ∧ (θ i)′ = Differential.logDeriv (st.arg.eval X y θ)
        | .exp => θ i ≠ 0 ∧ (θ i)′ = (st.arg.eval X y θ)′ * θ i) ∧
      (∀ i, p.src.steps.length ≤ i → θ i = 0) ∧
      p.src.f.eval X y θ = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (insert y (θ '' Set.Iio p.src.steps.length)))) ∧
      (insert y (θ '' Set.Iio p.src.steps.length) ⊆
        Subfield.closure (insert X {z | ∃ s ∈ e.subterms, z = s.eval S X}))) ∧
      XYDef X y θ p.src.f :=
  toXY_g0_root_u e p hp hk S X hdef

/-! ## Addition (2), forms 1–2: the user's `r(x, y)` as `Σ rNumᵢ yⁱ / rDen`, pointwise -/

/-- `u^k` for a polynomial in `y` over `ℚ[x]` (as a list). -/
def lpow (u : List PQ) : ℕ → List PQ
  | 0 => [1]
  | k + 1 => lmul (lpow u k) u

/-- **AC4-D1.** The user's `r(x, y)` (an `XYExpr` without generators) as `A/B`, polynomials in `y` over `ℚ[x]`
(ring operations only; `inv` swaps). `none` on a generator. -/
def fracXY : XYExpr → Option (List PQ × List PQ)
  | .x => some ([CPolynomial.X], [1])
  | .y => some ([0, 1], [1])
  | .gen _ => none
  | .rat q => some ([CPolynomial.C q], [1])
  | .add a b => do
    let (na, ma) ← fracXY a
    let (nb, mb) ← fracXY b
    pure (ladd (lmul na mb) (lmul nb ma), lmul ma mb)
  | .neg a => do
    let (na, ma) ← fracXY a
    pure (lscale (-1) na, ma)
  | .mul a b => do
    let (na, ma) ← fracXY a
    let (nb, mb) ← fracXY b
    pure (lmul na nb, lmul ma mb)
  | .inv a => do
    let (na, ma) ← fracXY a
    pure (ma, na)
  | .pow a k => do
    let (na, ma) ← fracXY a
    pure (lpow na k, lpow ma k)

/-- Long division of `u` by `f` over `ℚ(x)` (`f`'s top coefficient nonzero): quotient and remainder (untrusted helper
of `prodR`). -/
def divQX (f u : WP) : WP × WP := Id.run do
  let n := f.length - 1
  let lc := wGet f n
  let mut r := u
  let mut q : WP := List.replicate (u.length - n) 0
  for k in (List.range (u.length - n)).reverse do
    let c := wGet r (k + n) / lc
    q := q.set k c
    r := (List.range r.length).map fun i => if k ≤ i ∧ i ≤ k + n then wGet r i - c * wGet f (i - k) else wGet r i
  return (q, r.take n)

/-- **AC4-D2 (untrusted).** The producer: `(rNum, rDen, q)` with `B·rNum − rDen·A = q·F` (`B` inverted modulo `F`). -/
def prodR (F A B : List PQ) : Option (List PQ × PQ × List PQ) := do
  let n := F.length - 1
  if n = 0 then none
  let Fq : WP := F.map Frac.ofP
  let cols := (List.range n).map fun j => (divQX Fq (wMul (B.map Frac.ofP) (wPow [0, 1] j))).2
  let rhs := (divQX Fq (A.map Frac.ofP)).2
  let rows := (List.range n).map fun i => cols.map (wGet · i) ++ [wGet rhs i]
  let u ← Risch.S2b.RadDyn.gaussSolve n rows
  let (q, r) := divQX Fq (wAdd (wMul (B.map Frac.ofP) u) (wNeg (A.map Frac.ofP)))
  if r.any (· ≠ 0) then none
  let (all, den) := clearDen (u ++ q)
  pure (all.take n, den, all.drop n)

/-- **AC4-D3. The check:** `rDen ≠ 0` and `B·rNum − rDen·A = q·F` exactly, as polynomials in `y` over `ℚ[x]` (ring
operations and a comparison; no gcd). `q` is a witness (rule 9c). -/
def checkR (F A B rNum : List PQ) (rDen : PQ) (q : List PQ) : Bool :=
  let lhs := ladd (lmul B rNum) (lscale (-rDen) A)
  let rhs := lmul q F
  rDen != 0 && leqN (max lhs.length rhs.length) lhs rhs

/-- **AC4-D4.** `r(x, y)` on `F = 0` as `Σ rNumᵢ yⁱ / rDen` (forms 1–2's integrand for `monicModel`), checked. -/
def rOfXY (F : List PQ) (r : XYExpr) : Option (List PQ × PQ) := do
  let (A, B) ← fracXY r
  let (rNum, rDen, q) ← prodR F A B
  if checkR F A B rNum rDen q then some (rNum, rDen) else none

/-- The value of a list at `(x, y)`. -/
private lemma ev_lpow {L : Type} [Field L] [CharZero L] (x y : L) (u : List PQ) (k : ℕ) :
    (K.toPolyY (lpow u k)).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) x) y =
      (K.toPolyY u).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) x) y ^ k := by
  induction k with
  | zero => simp [lpow, K.toPolyY, lget]
  | succ k ih => rw [lpow, K.toPolyY_lmul, eval₂_mul, ih, pow_succ]

/-- **`fracXY`'s fraction is `r`'s value, with a nonzero denominator**, where `r` is defined (any field). -/
theorem fracXY_eval {L : Type} [Field L] [CharZero L] (x y : L) (θ : ℕ → L) :
    ∀ (r : XYExpr) (A B : List PQ), XYDef x y θ r → fracXY r = some (A, B) →
      (K.toPolyY B).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) x) y ≠ 0 ∧
      r.eval x y θ = (K.toPolyY A).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) x) y /
        (K.toPolyY B).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) x) y := by
  intro r
  induction r with
  | x =>
    intro A B _ h
    simp only [fracXY, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [K.toPolyY, lget, XYExpr.eval]
  | y =>
    intro A B _ h
    simp only [fracXY, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [K.toPolyY, lget, XYExpr.eval, Finset.sum_range_succ]
  | gen i => intro A B _ h; simp [fracXY] at h
  | rat q =>
    intro A B _ h
    simp only [fracXY, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [K.toPolyY, lget, XYExpr.eval]
  | add a b iha ihb =>
    intro A B hd h
    simp only [fracXY, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨na, ma⟩, ha, ⟨nb, mb⟩, hb, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hma, hva⟩ := iha na ma hd.1 ha
    obtain ⟨hmb, hvb⟩ := ihb nb mb hd.2 hb
    simp only [K.toPolyY_ladd, K.toPolyY_lmul, eval₂_add, eval₂_mul, XYExpr.eval, hva, hvb]
    exact ⟨mul_ne_zero hma hmb, by field_simp⟩
  | neg a iha =>
    intro A B hd h
    simp only [fracXY, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨na, ma⟩, ha, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hma, hva⟩ := iha na ma hd ha
    simp only [K.toPolyY_lscale, eval₂_mul, eval₂_C, XYExpr.eval, hva]
    refine ⟨hma, ?_⟩
    simp [CPolynomial.toPoly_neg, CPolynomial.toPoly_one, neg_div]
  | mul a b iha ihb =>
    intro A B hd h
    simp only [fracXY, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨na, ma⟩, ha, ⟨nb, mb⟩, hb, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hma, hva⟩ := iha na ma hd.1 ha
    obtain ⟨hmb, hvb⟩ := ihb nb mb hd.2 hb
    simp only [K.toPolyY_lmul, eval₂_mul, XYExpr.eval, hva, hvb]
    exact ⟨mul_ne_zero hma hmb, by field_simp⟩
  | inv a iha =>
    intro A B hd h
    simp only [fracXY, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨na, ma⟩, ha, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hma, hva⟩ := iha na ma hd.1 ha
    have hna : (K.toPolyY na).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) x) y ≠ 0 := by
      intro h0; apply hd.2; rw [hva, h0, zero_div]
    simp only [XYExpr.eval, hva, inv_div]
    exact ⟨hna, trivial⟩
  | pow a k iha =>
    intro A B hd h
    simp only [fracXY, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨na, ma⟩, ha, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hma, hva⟩ := iha na ma hd ha
    simp only [ev_lpow, XYExpr.eval, hva, div_pow]
    exact ⟨pow_ne_zero _ hma, trivial⟩

/-- **AC4-c′ (the analytic session's addition 2).** Pointwise, in any field of characteristic 0 (a real point, a germ
field): where `F(x, y) = 0`, `r` is defined at `(x, y)` (every inverse's argument nonzero) and `rDen(x) ≠ 0`, the
user's `r(x, y)` is `Σ rNumᵢ(x) yⁱ / rDen(x)`. No derivation, no realization. -/
theorem rOfXY_value {F : List PQ} {r : XYExpr} {rNum : List PQ} {rDen : PQ} (h : rOfXY F r = some (rNum, rDen))
    {L : Type} [Field L] [CharZero L] (x y : L) (θ : ℕ → L)
    (hF : ((List.range F.length).map fun i => (τ (F.getD i 0)).eval₂ (algebraMap ℚ L) x * y ^ i).sum = 0)
    (hd : XYDef x y θ r) (hr : (τ rDen).eval₂ (algebraMap ℚ L) x ≠ 0) :
    r.eval x y θ = ((List.range rNum.length).map fun i =>
      (τ (rNum.getD i 0)).eval₂ (algebraMap ℚ L) x * y ^ i).sum / (τ rDen).eval₂ (algebraMap ℚ L) x := by
  unfold rOfXY at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨A, B⟩, hAB, ⟨⟨rN, rD, q⟩, hpr, h⟩⟩ := h
  split_ifs at h with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  unfold checkR at hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  obtain ⟨-, hc⟩ := hc
  have hq := congrArg (fun P => P.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) x) y) (K.toPolyY_eq_of_leqN hc)
  simp only [K.toPolyY_ladd, K.toPolyY_lmul, K.toPolyY_lscale, eval₂_add, eval₂_mul, eval₂_C] at hq
  have hF' : (K.toPolyY F).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) x) y = 0 := by
    rw [eval_toPolyY, ← lsum_range]; exact hF
  rw [hF', mul_zero] at hq
  obtain ⟨hB, hr'⟩ := fracXY_eval x y θ r A B hd hAB
  rw [hr', lsum_range, ← eval_toPolyY, div_eq_div_iff hB hr]
  simp only [coe_eval₂RingHom, CPolynomial.toPoly_neg, eval₂_neg] at hq
  linear_combination -hq

end Risch.C7a
