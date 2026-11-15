import Risch.JacK.MumReduce
import Risch.Jac.Chain

/-!
# ADR 0027 K6 (F5, F6): Cantor's arithmetic over `K`, read at the points over `k`

For Mumford pairs over a field `K` (the run computes over `ZMod p`) and a field map `ι : K →+* k`
(`k = 𝓀[ℚ̄_p]`), `RelK D₀ A a` says: `A` is valid and some `(F + G·y)/n(x)` over `k` has, at every
point of `y² = P` over `k`, divisor `a·div(D₀) − div(A)`, in F1's orders. It holds for `MP.zero`,
is kept by composition (`compose_pt`) and reduction (`reduce_pt`), hence by `cadd` and `citer`
(`relK_citer`). **F6:** when the run's `citer m` is `(1, 0)` (as `ordMod` reports), there is a
function with divisor `m·div(D₀)` at every finite point (`exists_fn_of_citer`).
-/

open Polynomial

namespace Risch.JacK.Mum

open Risch.Jac CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {K k : Type} [Field K] [DecidableEq K] [Field k] (ι : K →+* k)

/-- A polynomial over `K` (computable), over `k`. -/
noncomputable def mapP (A : Poly K) : k[X] := (tp A).map ι

variable {ι}

/-- **The invariant**: `A` represents `a·D₀` through a function over `k`. -/
def RelK (P : Poly K) (D₀ A : MP K) (a : ℕ) : Prop :=
  A.Valid P ∧ ∃ F G n : K[X], n ≠ 0 ∧ ∀ x y : k, y ^ 2 = (mapP ι P).eval x →
    ordAt (mapP ι P) (F.map ι) (G.map ι) x y + mpDivK (mapP ι A.u) (mapP ι A.v) x y =
      ordAt (mapP ι P) (n.map ι) 0 x y + a * mpDivK (mapP ι D₀.u) (mapP ι D₀.v) x y

lemma mpDivK_one (v : k[X]) (x y : k) : mpDivK (1 : k[X]) v x y = 0 := by
  unfold mpDivK; simp

lemma relK_zero (P : Poly K) (D₀ : MP K) : RelK (ι := ι) P D₀ MP.zero 0 := by
  refine ⟨zero_valid P, 1, 0, 1, one_ne_zero, fun x y _ => ?_⟩
  simp only [MP.zero, mapP, CPolynomial.toPoly_one, Polynomial.map_one, Polynomial.map_zero,
    mpDivK_one, add_zero, zero_mul, Nat.cast_zero]

omit [DecidableEq K] in
lemma composeData_map {P u1 v1 u2 v2 u3 v3 d : K[X]} (h : ComposeData P u1 v1 u2 v2 u3 v3 d) :
    ComposeData (P.map ι) (u1.map ι) (v1.map ι) (u2.map ι) (v2.map ι) (u3.map ι) (v3.map ι)
      (d.map ι) := by
  obtain ⟨e1, e2, g, w, r, X1, X2, s1, s2, s3, c, hc, hd, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := h.ex
  refine ⟨⟨e1.map ι, e2.map ι, g.map ι, w.map ι, r.map ι, X1.map ι, X2.map ι, s1.map ι, s2.map ι,
    s3.map ι, ι c, (map_ne_zero ι).2 hc, (Polynomial.map_ne_zero_iff ι.injective).2 hd, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first
    | (have := congrArg (Polynomial.map ι) H1; simpa using this)
    | (have := congrArg (Polynomial.map ι) H2; simpa using this)
    | (have := congrArg (Polynomial.map ι) H3; simpa using this)
    | (have := congrArg (Polynomial.map ι) H4; simpa using this)
    | (have := congrArg (Polynomial.map ι) H5; simpa using this)
    | (have := congrArg (Polynomial.map ι) H6; simpa using this)
    | (have := congrArg (Polynomial.map ι) H7; simpa using this)
    | (have := congrArg (Polynomial.map ι) H8; simpa using this)
    | (have := congrArg (Polynomial.map ι) H9; simpa using this)

omit [DecidableEq K] in
lemma mulA_map (P A₁ B₁ A₂ B₂ : K[X]) :
    (mulA P A₁ B₁ A₂ B₂).map ι = mulA (P.map ι) (A₁.map ι) (B₁.map ι) (A₂.map ι) (B₂.map ι) := by
  simp [mulA, Polynomial.map_add, Polynomial.map_mul]

omit [DecidableEq K] in
lemma mulB_map (A₁ B₁ A₂ B₂ : K[X]) :
    (mulB A₁ B₁ A₂ B₂).map ι = mulB (A₁.map ι) (B₁.map ι) (A₂.map ι) (B₂.map ι) := by
  simp [mulB, Polynomial.map_add, Polynomial.map_mul]

lemma ordAt_mul_x (h2 : (2 : k) ≠ 0) {P : k[X]} (n₁ n₂ : k[X]) {x y : k}
    (hxy : y ^ 2 = P.eval x) : ordAt P (n₁ * n₂) 0 x y = ordAt P n₁ 0 x y + ordAt P n₂ 0 x y := by
  have := ordAt_mul h2 P n₁ 0 n₂ 0 x y (fun _ => hxy)
  simpa [mulA, mulB] using this

lemma valid_map {P : Poly K} {D : MP K} (h : D.Valid P) :
    mapP ι D.u ≠ 0 ∧ mapP ι D.u ∣ mapP ι P - mapP ι D.v ^ 2 := by
  rw [valid_iff] at h
  refine ⟨(h.1.map ι).ne_zero, ?_⟩
  have := Polynomial.map_dvd ι h.2.2
  simpa [mapP, Polynomial.map_sub, Polynomial.map_pow] using this

/-- **Composition keeps the invariant.** -/
lemma relK_compose (h2 : (2 : k) ≠ 0) {P : Poly K} (hsep : (mapP ι P).Separable)
    (hodd : Odd (mapP ι P).natDegree) {D₀ A B : MP K} {a b : ℕ} (hA : RelK (ι := ι) P D₀ A a)
    (hB : RelK (ι := ι) P D₀ B b) : RelK (ι := ι) P D₀ (compose P A B) (a + b) := by
  obtain ⟨hAv, FA, GA, nA, hnA, hA'⟩ := hA
  obtain ⟨hBv, FB, GB, nB, hnB, hB'⟩ := hB
  obtain ⟨hCv, -⟩ := compose_valid hAv hBv
  have hdata := composeData_map (ι := ι) (compose_data hAv hBv)
  set d := (tp (composeD A B)).map ι
  have hd0 : d ≠ 0 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := hdata.ex; exact hd
  obtain ⟨hAu, hAd⟩ := valid_map (ι := ι) hAv
  obtain ⟨hBu, hBd⟩ := valid_map (ι := ι) hBv
  obtain ⟨hCu, hCd⟩ := valid_map (ι := ι) hCv
  refine ⟨hCv, mulA (tp P) (mulA (tp P) FA GA FB GB) (mulB FA GA FB GB) (tp (composeD A B)) 0,
    mulB (mulA (tp P) FA GA FB GB) (mulB FA GA FB GB) (tp (composeD A B)) 0, nA * nB,
    mul_ne_zero hnA hnB, fun x y hxy => ?_⟩
  simp only [mulA_map, mulB_map, Polynomial.map_zero, Polynomial.map_mul]
  rw [show (tp P).map ι = mapP ι P from rfl]
  have hc := compose_pt h2 hsep hodd hdata hAu hBu hCu hAd hBd hCd hxy
  rw [ordAt_mul h2 _ _ _ _ _ x y (fun _ => hxy), ordAt_mul h2 _ _ _ _ _ x y (fun _ => hxy),
    ordAt_mul_x h2 _ _ hxy]
  have eA := hA' x y hxy
  have eB := hB' x y hxy
  simp only [mapP] at eA eB hc ⊢
  push_cast
  calc ordAt _ (FA.map ι) (GA.map ι) x y + ordAt _ (FB.map ι) (GB.map ι) x y + ordAt _ d 0 x y +
        (mpDivK ((tp (compose P A B).u).map ι) ((tp (compose P A B).v).map ι) x y : ℕ∞)
      = ordAt _ (FA.map ι) (GA.map ι) x y + ordAt _ (FB.map ι) (GB.map ι) x y +
        ((mpDivK ((tp A.u).map ι) ((tp A.v).map ι) x y : ℕ∞) +
          (mpDivK ((tp B.u).map ι) ((tp B.v).map ι) x y : ℕ∞)) := by rw [hc]; ring
    _ = (ordAt _ (FA.map ι) (GA.map ι) x y + (mpDivK ((tp A.u).map ι) ((tp A.v).map ι) x y : ℕ∞)) +
        (ordAt _ (FB.map ι) (GB.map ι) x y + (mpDivK ((tp B.u).map ι) ((tp B.v).map ι) x y : ℕ∞)) := by ring
    _ = _ := by rw [eA, eB]; ring

/-- **A reduction step keeps the invariant.** -/
lemma relK_reduceStep (h2 : (2 : k) ≠ 0) {g : ℕ} {P : Poly K} (hP : (tp P).natDegree = 2 * g + 1)
    (hsep : (mapP ι P).Separable) (hodd : Odd (mapP ι P).natDegree) {D₀ A : MP K} {a : ℕ}
    (hA : RelK (ι := ι) P D₀ A a) (hg : g < (tp A.u).natDegree) :
    RelK (ι := ι) P D₀ (reduceStep P A) a := by
  obtain ⟨hAv, FA, GA, nA, hnA, hA'⟩ := hA
  obtain ⟨hA2v, -⟩ := reduceStep_valid hP hAv hg
  obtain ⟨c, hc, hfac, hdvd⟩ := reduceStep_fac hP hAv
  obtain ⟨hAu, -⟩ := valid_map (ι := ι) hAv
  obtain ⟨hA2u, hA2d⟩ := valid_map (ι := ι) hA2v
  set u := mapP ι A.u
  set v := mapP ι A.v
  set u' := mapP ι (reduceStep P A).u
  set v' := mapP ι (reduceStep P A).v
  set Pk := mapP ι P
  have hfac' : Pk - v ^ 2 = C (ι c) * u * u' := by
    have := congrArg (Polynomial.map ι) hfac; simpa [mapP, u, v, u', Pk] using this
  have hdvd' : u' ∣ v' + v := by
    have := Polynomial.map_dvd ι hdvd; simpa [mapP, u', v', v] using this
  have hPvK : tp P - tp A.v ^ 2 ≠ 0 := fun h0 => odd_ne_sq (v := v) hodd (by
    have := congrArg (Polynomial.map ι) h0
    simpa [mapP, Pk, v, Polynomial.map_sub, Polynomial.map_pow] using this)
  refine ⟨hA2v, mulA (tp P) (mulA (tp P) FA GA (tp A.u) 0) (mulB FA GA (tp A.u) 0) (-tp A.v) 1,
    mulB (mulA (tp P) FA GA (tp A.u) 0) (mulB FA GA (tp A.u) 0) (-tp A.v) 1,
    nA * (tp P - tp A.v ^ 2), mul_ne_zero hnA hPvK, fun x y hxy => ?_⟩
  simp only [mulA_map, mulB_map, Polynomial.map_zero, Polynomial.map_mul, Polynomial.map_neg,
    Polynomial.map_one, Polynomial.map_sub, Polynomial.map_pow]
  rw [show (tp P).map ι = Pk from rfl, show (tp A.u).map ι = u from rfl,
    show (tp A.v).map ι = v from rfl]
  have hr := reduce_pt h2 hsep hodd ((map_ne_zero ι).2 hc) hfac' hdvd' hAu hA2u hA2d hxy
  have eA := hA' x y hxy
  have hnorm : ordAt Pk v 1 x y + ordAt Pk (-v) 1 x y = ordAt Pk (Pk - v ^ 2) 0 x y := by
    rw [← ordAt_mul h2 Pk v 1 (-v) 1 x y (fun _ => hxy)]
    congr 1 <;> simp only [mulA, mulB] <;> ring
  rw [ordAt_mul h2 _ _ _ _ _ x y (fun _ => hxy), ordAt_mul h2 _ _ _ _ _ x y (fun _ => hxy),
    ordAt_mul_x h2 _ _ hxy, ← hnorm]
  calc ordAt Pk (FA.map ι) (GA.map ι) x y + ordAt Pk u 0 x y + ordAt Pk (-v) 1 x y + (mpDivK u' v' x y : ℕ∞)
      = ordAt Pk (FA.map ι) (GA.map ι) x y + (ordAt Pk u 0 x y + (mpDivK u' v' x y : ℕ∞)) +
        ordAt Pk (-v) 1 x y := by ring
    _ = ordAt Pk (FA.map ι) (GA.map ι) x y + (ordAt Pk v 1 x y + (mpDivK u v x y : ℕ∞)) +
        ordAt Pk (-v) 1 x y := by rw [hr]
    _ = (ordAt Pk (FA.map ι) (GA.map ι) x y + (mpDivK u v x y : ℕ∞)) +
        (ordAt Pk v 1 x y + ordAt Pk (-v) 1 x y) := by ring
    _ = _ := by rw [eA]; ring

/-- **Reduction keeps the invariant.** -/
lemma relK_reduce (h2 : (2 : k) ≠ 0) {g : ℕ} {P : Poly K} (hP : (tp P).natDegree = 2 * g + 1)
    (hsep : (mapP ι P).Separable) (hodd : Odd (mapP ι P).natDegree) {D₀ : MP K} {a : ℕ} :
    ∀ (n : ℕ) (A : MP K), RelK (ι := ι) P D₀ A a → RelK (ι := ι) P D₀ (reduce g P n A) a := by
  intro n
  induction n with
  | zero => intro A hA; exact hA
  | succ n ih =>
    intro A hA
    simp only [reduce]
    split_ifs with hle
    · exact hA
    · refine ih _ (relK_reduceStep h2 hP hsep hodd hA ?_)
      rw [CPolynomial.natDegree_toPoly] at hle; omega

lemma relK_cadd (h2 : (2 : k) ≠ 0) {g : ℕ} {P : Poly K} (hP : (tp P).natDegree = 2 * g + 1)
    (hsep : (mapP ι P).Separable) (hodd : Odd (mapP ι P).natDegree) {D₀ A B : MP K} {a b : ℕ}
    (hA : RelK (ι := ι) P D₀ A a) (hB : RelK (ι := ι) P D₀ B b) :
    RelK (ι := ι) P D₀ (cadd g P A B) (a + b) :=
  relK_reduce h2 hP hsep hodd _ _ (relK_compose h2 hsep hodd hA hB)

lemma relK_self {P : Poly K} {D₀ : MP K} (h : D₀.Valid P) : RelK (ι := ι) P D₀ D₀ 1 :=
  ⟨h, 1, 0, 1, one_ne_zero, fun x y _ => by simp⟩

/-- **The run's iterates**: `citer m` represents `m·D₀`. -/
lemma relK_citer (h2 : (2 : k) ≠ 0) {g : ℕ} {P : Poly K} (hP : (tp P).natDegree = 2 * g + 1)
    (hsep : (mapP ι P).Separable) (hodd : Odd (mapP ι P).natDegree) {D₀ : MP K}
    (hD : D₀.Valid P) (m : ℕ) : RelK (ι := ι) P D₀ (citer g P D₀ m) m := by
  induction m with
  | zero => exact relK_zero P D₀
  | succ m ih =>
    have e : citer g P D₀ (m + 1) = cadd g P (citer g P D₀ m) D₀ := by
      simp only [citer, Function.iterate_succ_apply']
    rw [e]
    exact relK_cadd h2 hP hsep hodd ih (relK_self hD)

/-- **F6: the run's order gives a function.** If `citer m = (1, 0)`, some `(F + G·y)/n` has divisor
`m·div(D₀)` at every finite point over `k`. -/
theorem exists_fn_of_citer (h2 : (2 : k) ≠ 0) {g : ℕ} {P : Poly K}
    (hP : (tp P).natDegree = 2 * g + 1) (hsep : (mapP ι P).Separable)
    (hodd : Odd (mapP ι P).natDegree) {D₀ : MP K} (hD : D₀.Valid P) {m : ℕ}
    (hm : (citer g P D₀ m).u = 1) :
    ∃ F G n : K[X], n ≠ 0 ∧ ∀ x y : k, y ^ 2 = (mapP ι P).eval x →
      ordAt (mapP ι P) (F.map ι) (G.map ι) x y = ordAt (mapP ι P) (n.map ι) 0 x y +
        m * mpDivK (mapP ι D₀.u) (mapP ι D₀.v) x y := by
  obtain ⟨-, F, G, n, hn, h⟩ := relK_citer (ι := ι) h2 hP hsep hodd hD m
  refine ⟨F, G, n, hn, fun x y hxy => ?_⟩
  have := h x y hxy
  have h1 : mapP ι (1 : Poly K) = 1 := by simp [mapP, CPolynomial.toPoly_one]
  rw [hm, h1, mpDivK_one, Nat.cast_zero, add_zero] at this
  exact this

/-- **`cnsmul` keeps the invariant** (the run's `X = cnsmul D m` represents `m·D`). -/
lemma relK_cnsmul (h2 : (2 : k) ≠ 0) {g : ℕ} {P : Poly K} (hP : (tp P).natDegree = 2 * g + 1)
    (hsep : (mapP ι P).Separable) (hodd : Odd (mapP ι P).natDegree) {D₀ B : MP K} {b : ℕ}
    (hB : RelK (ι := ι) P D₀ B b) (n : ℕ) : RelK (ι := ι) P D₀ (cnsmul g P B n) (n * b) := by
  induction n using Nat.binaryRec' with
  | zero => simpa [cnsmul, Nat.zero_bits] using relK_zero (ι := ι) P D₀
  | bit bt n hn ih =>
    have e : cnsmul g P B (Nat.bit bt n) =
        (let a2 := cadd g P (cnsmul g P B n) (cnsmul g P B n)
         if bt then cadd g P a2 B else a2) := by
      simp only [cnsmul, Nat.bits_append_bit n bt hn, List.foldr_cons]
    rw [e, Nat.bit_val]
    have h2' := relK_cadd h2 hP hsep hodd ih ih
    cases bt
    · simpa [two_mul, add_mul] using h2'
    · have h3 := relK_cadd h2 hP hsep hodd h2' hB
      simp only [↓reduceIte]
      convert h3 using 1
      simp only [Bool.toNat_true]; ring

end Risch.JacK.Mum
