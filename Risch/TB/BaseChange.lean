import Risch.TB.Base
import Risch.TB.Spec2b
import Risch.Rational.YunComplete

/-!
# ADR 0055 stage 2b: base change of the split (gcd, Yun, `decompLv`) along a field hom

TB-S8a's part (c) and L2's base change: the coefficient map `polyMapF φ` along a field hom
`φ : A →+* B` commutes with the operations the split uses.

* `polyMapF_sub`, `polyMapF_mul`, `polyMapF_div`, `polyMapF_derivative`, `polyMapF_C`: the ring
  operations, exact division and the derivative;
* `gcdMonic_polyMapF`, `gcdU_polyMapF`: the monic gcd (the normalized Mathlib gcd, `Polynomial.gcd_map`);
* `yunLoop_polyMapF`, `yun_polyMapF`: Yun's loop and Yun's factors (by the loop's structure: every
  step is one of the operations above, and the zero test commutes with an injective map).
-/

namespace Risch.TB.BC

open CompPoly CPolynomial Polynomial

variable {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B] (φ : A →+* B)

theorem polyMapF_inj {p q : CPolynomial A} (h : polyMapF φ p = polyMapF φ q) : p = q := by
  apply toPoly_injective
  have := congrArg CPolynomial.toPoly h
  rw [polyMapF_toPoly, polyMapF_toPoly] at this
  exact Polynomial.map_injective φ φ.injective this

theorem polyMapF_eq_zero {p : CPolynomial A} : polyMapF φ p = 0 ↔ p = 0 := by
  constructor
  · intro h
    apply toPoly_injective
    have := congrArg CPolynomial.toPoly h
    rw [polyMapF_toPoly, CPolynomial.toPoly_zero] at this
    rw [CPolynomial.toPoly_zero]
    exact (Polynomial.map_eq_zero_iff φ.injective).mp this
  · rintro rfl
    apply toPoly_injective
    rw [polyMapF_toPoly, CPolynomial.toPoly_zero, Polynomial.map_zero, CPolynomial.toPoly_zero]

theorem toPoly_sub' (p q : CPolynomial A) : (p - q).toPoly = p.toPoly - q.toPoly := by
  rw [← toPolyRingHom_apply, map_sub, toPolyRingHom_apply, toPolyRingHom_apply]

theorem toPoly_mul' (p q : CPolynomial A) : (p * q).toPoly = p.toPoly * q.toPoly := by
  rw [← toPolyRingHom_apply, map_mul, toPolyRingHom_apply, toPolyRingHom_apply]

theorem polyMapF_sub (p q : CPolynomial A) : polyMapF φ (p - q) = polyMapF φ p - polyMapF φ q := by
  apply toPoly_injective
  rw [toPoly_sub', polyMapF_toPoly, polyMapF_toPoly, polyMapF_toPoly, toPoly_sub', Polynomial.map_sub]

theorem polyMapF_mul (p q : CPolynomial A) : polyMapF φ (p * q) = polyMapF φ p * polyMapF φ q := by
  apply toPoly_injective
  rw [toPoly_mul', polyMapF_toPoly, polyMapF_toPoly, polyMapF_toPoly, toPoly_mul', Polynomial.map_mul]

theorem polyMapF_C (c : A) : polyMapF φ (CPolynomial.C c) = CPolynomial.C (φ c) := by
  apply toPoly_injective
  rw [polyMapF_toPoly, C_toPoly, C_toPoly, Polynomial.map_C]

theorem polyMapF_div (p q : CPolynomial A) : polyMapF φ (p / q) = polyMapF φ p / polyMapF φ q := by
  apply toPoly_injective
  rw [polyMapF_toPoly, Risch.Poly.toPoly_div', Risch.Poly.toPoly_div', polyMapF_toPoly,
    polyMapF_toPoly, Polynomial.map_div]

theorem polyMapF_derivative (p : CPolynomial A) :
    polyMapF φ (CPolynomial.derivative p) = CPolynomial.derivative (polyMapF φ p) := by
  apply toPoly_injective
  rw [polyMapF_toPoly, derivative_toPoly, derivative_toPoly, polyMapF_toPoly,
    Polynomial.derivative_map]

theorem polyMapF_leadingCoeff (p : CPolynomial A) :
    (polyMapF φ p).leadingCoeff = φ p.leadingCoeff := by
  rw [leadingCoeff_toPoly, leadingCoeff_toPoly, polyMapF_toPoly, Polynomial.leadingCoeff_map]

theorem polyMapF_natDegree (p : CPolynomial A) : (polyMapF φ p).natDegree = p.natDegree := by
  rw [natDegree_toPoly, natDegree_toPoly, polyMapF_toPoly, Polynomial.natDegree_map]

theorem normalize_map' (g : A[X]) : normalize (g.map φ) = (normalize g).map φ := by
  by_cases hg : g = 0
  · subst hg; simp
  have hm : (g.map φ) ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hg
  refine eq_of_monic_of_associated (Polynomial.monic_normalize hm)
    ((Polynomial.monic_normalize hg).map φ) ?_
  exact (normalize_associated _).trans ((normalize_associated g).symm.map (Polynomial.mapRingHom φ))

theorem gcdMonic_polyMapF (p q : CPolynomial A) :
    CPolynomial.gcdMonic (polyMapF φ p) (polyMapF φ q) = polyMapF φ (CPolynomial.gcdMonic p q) := by
  apply toPoly_injective
  rw [gcdMonic_toPoly_eq_normalize_gcd, polyMapF_toPoly, polyMapF_toPoly, polyMapF_toPoly,
    gcdMonic_toPoly_eq_normalize_gcd, Polynomial.gcd_map, normalize_map']

theorem gcdU_polyMapF (p q : CPolynomial A) :
    gcdU (polyMapF φ p) (polyMapF φ q) = polyMapF φ (gcdU p q) := by
  rw [gcdU_eq, gcdU_eq, gcdMonic_polyMapF]

theorem yunLoop_polyMapF : ∀ (n : ℕ) (s y : CPolynomial A) (acc : List (CPolynomial A)),
    Risch.Poly.yunLoop n (polyMapF φ s) (polyMapF φ y) (acc.map (polyMapF φ)) =
      (Risch.Poly.yunLoop n s y acc).map (polyMapF φ)
  | 0, s, y, acc => by simp [Risch.Poly.yunLoop]
  | n + 1, s, y, acc => by
    simp only [Risch.Poly.yunLoop]
    rw [← polyMapF_derivative, ← polyMapF_sub]
    by_cases hz : y - CPolynomial.derivative s = 0
    · rw [if_pos ((polyMapF_eq_zero φ).mpr hz), if_pos hz]; simp
    · rw [if_neg (fun h => hz ((polyMapF_eq_zero φ).mp h)), if_neg hz, gcdU_polyMapF,
        ← polyMapF_div, ← polyMapF_div]
      have := yunLoop_polyMapF n (s / gcdU s (y - CPolynomial.derivative s))
        ((y - CPolynomial.derivative s) / gcdU s (y - CPolynomial.derivative s))
        (acc ++ [gcdU s (y - CPolynomial.derivative s)])
      rw [List.map_append, List.map_singleton] at this
      exact this

/-- **Yun's factors commute with a field hom.** -/
theorem yun_polyMapF (a : CPolynomial A) :
    Risch.Poly.yun (polyMapF φ a) = (Risch.Poly.yun a).map (polyMapF φ) := by
  unfold Risch.Poly.yun
  dsimp only
  rw [polyMapF_leadingCoeff, ← map_inv₀, ← polyMapF_C, ← polyMapF_mul, ← polyMapF_derivative,
    gcdU_polyMapF, ← polyMapF_div, ← polyMapF_div, polyMapF_natDegree]
  simpa using yunLoop_polyMapF φ ((CPolynomial.C a.leadingCoeff⁻¹ * a).natDegree + 1) _ _ []

theorem polyMapF_one : polyMapF φ (1 : CPolynomial A) = 1 := by
  apply toPoly_injective
  rw [polyMapF_toPoly, ← toPolyRingHom_apply, map_one, Polynomial.map_one, ← toPolyRingHom_apply,
    map_one]

/-- **The map of a reduced fraction is reduced**: its numerator and denominator are the maps. -/
theorem frac_mapF_rep (f : Frac A) :
    ∃ hd hr, Frac.mapF φ f = ⟨⟨polyMapF φ f.1.num, polyMapF φ f.1.den, hd⟩, hr⟩ := by
  have hm : (polyMapF φ f.1.den).toPoly.Monic := by
    rw [polyMapF_toPoly]; exact ((monic_toPoly_iff _).mp f.2.1).map φ
  have hd : polyMapF φ f.1.den ≠ 0 := fun h => by
    rw [h, CPolynomial.toPoly_zero] at hm; exact Polynomial.not_monic_zero hm
  have hr : RatFn.IsReduced ⟨polyMapF φ f.1.num, polyMapF φ f.1.den, hd⟩ :=
    ⟨(monic_toPoly_iff _).mpr hm, by
      show CPolynomial.gcdMonic (polyMapF φ f.1.num) (polyMapF φ f.1.den) = 1
      rw [gcdMonic_polyMapF, f.2.2, polyMapF_one]⟩
  refine ⟨hd, hr, Frac.toRF_injective ?_⟩
  rw [Frac.toRF_mapF]
  show ratFuncMap φ f.1.toRatFunc = RatFn.toRatFunc ⟨polyMapF φ f.1.num, polyMapF φ f.1.den, hd⟩
  rw [RatFn.toRatFunc, RatFn.toRatFunc, map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap]
  dsimp only
  rw [polyMapF_toPoly, polyMapF_toPoly]

theorem frac_mapF_num (f : Frac A) : (Frac.mapF φ f).1.num = polyMapF φ f.1.num := by
  obtain ⟨hd, hr, h⟩ := frac_mapF_rep φ f; rw [h]

theorem frac_mapF_den (f : Frac A) : (Frac.mapF φ f).1.den = polyMapF φ f.1.den := by
  obtain ⟨hd, hr, h⟩ := frac_mapF_rep φ f; rw [h]

variable [CharZero A] [CharZero B]

theorem filter_pieces_map (l : List (CPolynomial A × ℕ)) :
    List.filter (fun ai => decide (0 < (ai.1 : CPolynomial B).natDegree))
        (l.map fun ai => (polyMapF φ ai.1, ai.2 + 1)) =
      (List.filter (fun ai => decide (0 < ai.1.natDegree)) (l.map fun ai => (ai.1, ai.2 + 1))).map
        fun ae => (polyMapF φ ae.1, ae.2) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.filter_cons, polyMapF_natDegree]
    split_ifs <;> simp [ih]

/-- **Yun's pieces commute with a field hom.** -/
theorem sqfPieces_polyMapF (p : CPolynomial A) :
    sqfPieces (polyMapF φ p) = (sqfPieces p).map fun ae => (polyMapF φ ae.1, ae.2) := by
  unfold sqfPieces
  rw [yun_polyMapF, List.zipIdx_map]
  have := filter_pieces_map φ (Risch.Poly.yun p).zipIdx
  simpa [Function.comp_def] using this

/-! ### The split keeps a property closed under gcd and division -/

/-- **`insertF` keeps a property closed under `gcdMonic` and exact division.** -/
theorem insertF_closed {F : Type} [Field F] [DecidableEq F] (Q : CPolynomial F → Prop)
    (hg : ∀ a b, Q a → Q b → Q (CPolynomial.gcdMonic a b)) (hd : ∀ a b, Q a → Q b → Q (a / b)) :
    ∀ (B : List (CPolynomial F × Bool)) (p : CPolynomial F), (∀ e ∈ B, Q e.1) → Q p →
      (∀ e ∈ (insertF B p).1, Q e.1) ∧ (∀ x ∈ (insertF B p).2.1, Q x) ∧
        (∀ x ∈ (insertF B p).2.2, Q x)
  | [], p, _, hp => by
    unfold insertF
    split_ifs <;> simp [hp]
  | (q, cv) :: B, p, hB, hp => by
    have hq : Q q := hB _ (List.mem_cons_self ..)
    have hB' : ∀ e ∈ B, Q e.1 := fun e he => hB e (List.mem_cons_of_mem _ he)
    unfold insertF
    dsimp only
    by_cases h0 : p.natDegree = 0
    · rw [if_pos h0]; simpa using hB
    rw [if_neg h0]
    by_cases h1 : (CPolynomial.gcdMonic q p).natDegree = 0
    · rw [if_pos h1]
      obtain ⟨r1, r2, r3⟩ := insertF_closed Q hg hd B p hB' hp
      refine ⟨?_, r2, r3⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hq
      · exact r1 e he
    rw [if_neg h1]
    have hgq := hg q p hq hp
    obtain ⟨r1, r2, r3⟩ := insertF_closed Q hg hd B (p / CPolynomial.gcdMonic q p) hB'
      (hd p _ hp hgq)
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      simp only [List.cons_append, List.mem_cons, List.mem_append] at he
      rcases he with rfl | he | he
      · exact hgq
      · split_ifs at he
        · simp at he
        · simp only [List.mem_singleton] at he; rw [he]; exact hd q _ hq hgq
      · exact r1 e he
    · intro x hx
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · split_ifs at hx
        · simp only [List.mem_singleton] at hx; rw [hx]; exact hgq
        · simp at hx
      · exact r2 x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hgq
      · exact r3 x hx

end Risch.TB.BC

namespace Risch.TB.BC

open CompPoly CPolynomial Polynomial

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K] (φ : K₀ →+* K)

/-- A piece's image (level by level). -/
noncomputable def pieceMap : Piece K₀ → Piece K
  | ⟨0, p⟩ => ⟨0, polyMapF φ (show Poly K₀ from p)⟩
  | ⟨j + 1, p⟩ => ⟨j + 1, polyMapF (LvlK.mapF φ j) (show Poly (LvlK K₀ j) from p)⟩

theorem pieceMap_fst (pc : Piece K₀) : (pieceMap φ pc).1 = pc.1 := by
  rcases pc with ⟨_ | j, p⟩ <;> rfl

/-- **`decompLv` commutes with the coefficient map.** -/
theorem decompLv_mapF : ∀ (n : ℕ) (v : LvlK K₀ n),
    decompLv n (LvlK.mapF φ n v) =
      ((decompLv n v).1.map (fun pe => (pieceMap φ pe.1, pe.2)), φ (decompLv n v).2)
  | 0, v => by
    have hn := frac_mapF_num φ (show Frac K₀ from v)
    have hd := frac_mapF_den φ (show Frac K₀ from v)
    simp only [decompLv, LvlK.mapF]
    rw [hn, hd, polyMapF_leadingCoeff, ← map_inv₀, ← polyMapF_C, ← polyMapF_mul, sqfPieces_polyMapF,
      sqfPieces_polyMapF]
    simp only [List.map_append, List.map_map, Prod.mk.injEq, and_true]
    constructor <;> rfl
  | n + 1, v => by
    have hn := frac_mapF_num (LvlK.mapRH φ n) (show Frac (LvlK K₀ n) from v)
    have hd := frac_mapF_den (LvlK.mapRH φ n) (show Frac (LvlK K₀ n) from v)
    have hmap : LvlK.mapF φ (n + 1) v = Frac.mapF (LvlK.mapRH φ n) (show Frac (LvlK K₀ n) from v) := by
      show Frac.mapF (LvlK.mapF φ n) _ = _
      rw [← LvlK.mapRH_coe]
    rw [hmap]
    simp only [decompLv]
    rw [hn, hd, polyMapF_leadingCoeff, ← map_inv₀, ← polyMapF_C, ← polyMapF_mul, sqfPieces_polyMapF,
      sqfPieces_polyMapF, LvlK.mapRH_coe, decompLv_mapF n]
    simp only [List.map_append, List.map_map, Prod.mk.injEq, and_true]
    rfl

/-- A constant multiple of a reduced fraction: the numerator scales, the denominator stays. -/
theorem frac_C_mul_rep {F : Type} [Field F] [DecidableEq F] (c : F) (hc : c ≠ 0) (f : Frac F) :
    ∃ hr, Frac.C c * f = ⟨⟨CPolynomial.C c * f.1.num, f.1.den, f.1.den_ne_zero⟩, hr⟩ := by
  have hco : IsCoprime (CPolynomial.C c * f.1.num).toPoly f.1.den.toPoly := by
    rw [toPoly_mul', C_toPoly]
    exact (isCoprime_mul_unit_left_left (Polynomial.isUnit_C.mpr (Ne.isUnit hc)) _ _).mpr
      (Risch.Poly.isCoprime_of_gcdMonic_eq_one f.2.2)
  have hr : RatFn.IsReduced ⟨CPolynomial.C c * f.1.num, f.1.den, f.1.den_ne_zero⟩ :=
    ⟨f.2.1, Risch.Poly.gcdMonic_eq_one_of_isCoprime hco⟩
  refine ⟨hr, Frac.toRF_injective ?_⟩
  rw [Frac.toRF_mul, Frac.toRF_C]
  show RatFunc.C c * f.1.toRatFunc = RatFn.toRatFunc ⟨CPolynomial.C c * f.1.num, f.1.den, _⟩
  rw [RatFn.toRatFunc, RatFn.toRatFunc]
  dsimp only
  rw [toPoly_mul', C_toPoly, map_mul, mul_div_assoc, ← RatFunc.algebraMap_C]

theorem frac_C_mul_num {F : Type} [Field F] [DecidableEq F] (c : F) (hc : c ≠ 0) (f : Frac F) :
    (Frac.C c * f).1.num = CPolynomial.C c * f.1.num := by
  obtain ⟨hr, h⟩ := frac_C_mul_rep c hc f; rw [h]

theorem frac_C_mul_den {F : Type} [Field F] [DecidableEq F] (c : F) (hc : c ≠ 0) (f : Frac F) :
    (Frac.C c * f).1.den = f.1.den := by
  obtain ⟨hr, h⟩ := frac_C_mul_rep c hc f; rw [h]

theorem monic_part_C_mul {F : Type} [Field F] [DecidableEq F] (c : F) (hc : c ≠ 0) (p : CPolynomial F) :
    CPolynomial.C (CPolynomial.C c * p).leadingCoeff⁻¹ * (CPolynomial.C c * p) =
      CPolynomial.C p.leadingCoeff⁻¹ * p := by
  apply toPoly_injective
  rw [toPoly_mul', toPoly_mul', C_toPoly, C_toPoly, leadingCoeff_toPoly, leadingCoeff_toPoly,
    toPoly_mul', C_toPoly, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← mul_assoc,
    ← Polynomial.C_mul, toPoly_mul', C_toPoly]
  congr 2
  field_simp

/-- **Constant multiples have the same pieces.** -/
theorem decompLv_cst_mul : ∀ (n : ℕ) (k : K) (_hk : k ≠ 0) (v : LvlK K n),
    (decompLv n (LvlK.cst n k * v)).1 = (decompLv n v).1
  | 0, k, hk, v => by
    have hn := frac_C_mul_num k hk (show Frac K from v)
    have hd := frac_C_mul_den k hk (show Frac K from v)
    simp only [decompLv]
    show _ ++ _ = _ ++ _
    rw [show (LvlK.cst 0 k * v : LvlK K 0) = Frac.C k * (show Frac K from v) from rfl, hn, hd,
      monic_part_C_mul k hk]
  | n + 1, k, hk, v => by
    have hk' : LvlK.cst n k ≠ 0 := (_root_.map_ne_zero _).mpr hk
    have hn := frac_C_mul_num (LvlK.cst n k) hk' (show Frac (LvlK K n) from v)
    have hd := frac_C_mul_den (LvlK.cst n k) hk' (show Frac (LvlK K n) from v)
    simp only [decompLv]
    rw [show (LvlK.cst (n + 1) k * v : LvlK K (n + 1)) =
        Frac.C (LvlK.cst n k) * (show Frac (LvlK K n) from v) from rfl, hn, hd,
      monic_part_C_mul _ hk']
    congr 1
    rw [leadingCoeff_toPoly, leadingCoeff_toPoly, toPoly_mul', C_toPoly, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C]
    exact decompLv_cst_mul n k hk _

section SplitClosed

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]

/-- **`splitIn` keeps a per-level property that `insertLv` keeps**: the new base, and the witnesses
are pieces with the property. -/
theorem splitIn_closed (Q : (j : ℕ) → PolyLv K j → Prop)
    (hins : ∀ j (B : List (PolyLv K j × Bool)) (p : PolyLv K j), (∀ e ∈ B, Q j e.1) → Q j p →
      (∀ e ∈ (insertLv j B p).1, Q j e.1) ∧ (∀ x ∈ (insertLv j B p).2.1, Q j x) ∧
        (∀ x ∈ (insertLv j B p).2.2, Q j x)) :
    ∀ (ps : List (Piece K × ℤ)) (B : List (Piece K × Bool)), (∀ e ∈ B, Q e.1.1 e.1.2) →
      (∀ x ∈ ps, Q x.1.1 x.1.2) →
      (∀ e ∈ (splitIn B ps).1, Q e.1.1 e.1.2) ∧ ∃ wsP : List (Piece K),
        (splitIn B ps).2 = wsP.map (fun pc => pieceLW pc.1 pc.2) ∧ ∀ pc ∈ wsP, Q pc.1 pc.2
  | [], B, hB, _ => ⟨hB, [], rfl, by simp⟩
  | (⟨j, a⟩, e) :: ps, B, hB, hps => by
    have hpa : Q j a := hps _ (List.mem_cons_self ..)
    have hps' : ∀ x ∈ ps, Q x.1.1 x.1.2 := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    have hL : ∀ e ∈ baseAt B j, Q j e.1 := fun e he =>
      hB _ (mem_baseAt.mp (show (e.1, e.2) ∈ baseAt B j from he))
    have hstep := hins j (baseAt B j) a hL hpa
    simp only [splitIn]
    generalize insertLv j (baseAt B j) a = r at hstep ⊢
    obtain ⟨g1, g2, g3⟩ := hstep
    generalize hBj : (List.map (fun bc => if ((r.2.2.any fun q => PolyLv.beq j bc.1 q) ||
      r.2.1.any fun q => PolyLv.beq j bc.1 q) = true then (bc.1, true) else bc) r.1) = Bj
    have hBj : ∀ e ∈ Bj, Q j e.1 := by
      rw [← hBj]
      intro e he
      obtain ⟨bc, hbc, rfl⟩ := List.mem_map.mp he
      split_ifs <;> exact g1 bc hbc
    generalize hws : r.2.1 ++ List.filter (fun q => Option.any (fun x => !x.2)
      (List.find? (fun bc => PolyLv.beq j bc.1 q) r.1)) r.2.2 = ws
    have hwsQ : ∀ w ∈ ws, Q j w := by
      rw [← hws]
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact g2 w hw
      · exact g3 w (List.mem_of_mem_filter hw)
    have hB' : ∀ e ∈ setAt B j Bj, Q e.1.1 e.1.2 := by
      intro pc hpc
      rcases mem_setAt.mp hpc with ⟨h, -⟩ | ⟨e', he', rfl⟩
      · exact hB pc h
      · exact hBj e' he'
    obtain ⟨hBr, wsP', hws', hQ'⟩ := splitIn_closed Q hins ps (setAt B j Bj) hB' hps'
    refine ⟨hBr, ws.map (fun w => (⟨j, w⟩ : Piece K)) ++ wsP', ?_, ?_⟩
    · rw [hws', List.map_append, List.map_map]; rfl
    · intro pc hpc
      rcases List.mem_append.mp hpc with hpc | hpc
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hpc
        exact hwsQ w hw
      · exact hQ' pc hpc

end SplitClosed

section Lifts

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K] [Risch.S2.ConstSpan K] (φ : K₀ →+* K)

/-- A level-`j` polynomial is the image of one over `K₀`. -/
def LiftsLv : (j : ℕ) → PolyLv K j → Prop
  | 0, a => ∃ a₀ : Poly K₀, polyMapF φ a₀ = (show Poly K from a)
  | j + 1, a => ∃ a₀ : Poly (LvlK K₀ j), polyMapF (LvlK.mapRH φ j) a₀ = (show Poly (LvlK K j) from a)

theorem liftsLv_pieceMap (pc : Piece K₀) : LiftsLv φ (pieceMap φ pc).1 (pieceMap φ pc).2 := by
  rcases pc with ⟨_ | j, p⟩
  · exact ⟨p, rfl⟩
  · exact ⟨p, by show _ = polyMapF (LvlK.mapF φ j) p; rw [← LvlK.mapRH_coe]⟩

theorem insertLv_lifts (j : ℕ) (B : List (PolyLv K j × Bool)) (p : PolyLv K j)
    (hB : ∀ e ∈ B, LiftsLv φ j e.1) (hp : LiftsLv φ j p) :
    (∀ e ∈ (insertLv j B p).1, LiftsLv φ j e.1) ∧ (∀ x ∈ (insertLv j B p).2.1, LiftsLv φ j x) ∧
      (∀ x ∈ (insertLv j B p).2.2, LiftsLv φ j x) := by
  cases j with
  | zero =>
    exact insertF_closed (F := K) (fun q => ∃ a₀ : Poly K₀, polyMapF φ a₀ = q)
      (fun a b ⟨a₀, ha⟩ ⟨b₀, hb⟩ => ⟨CPolynomial.gcdMonic a₀ b₀, by rw [← gcdMonic_polyMapF, ha, hb]⟩)
      (fun a b ⟨a₀, ha⟩ ⟨b₀, hb⟩ => ⟨a₀ / b₀, by rw [polyMapF_div, ha, hb]⟩) B p hB hp
  | succ j =>
    exact insertF_closed (F := LvlK K j)
      (fun q => ∃ a₀ : Poly (LvlK K₀ j), polyMapF (LvlK.mapRH φ j) a₀ = q)
      (fun a b ⟨a₀, ha⟩ ⟨b₀, hb⟩ => ⟨CPolynomial.gcdMonic a₀ b₀, by rw [← gcdMonic_polyMapF, ha, hb]⟩)
      (fun a b ⟨a₀, ha⟩ ⟨b₀, hb⟩ => ⟨a₀ / b₀, by rw [polyMapF_div, ha, hb]⟩) B p hB hp

/-- **The split over a lifted base, of a lifted argument, lifts**: the new base and every witness. -/
theorem splitIn_lifts (ps : List (Piece K × ℤ)) (B : List (Piece K × Bool))
    (hB : ∀ e ∈ B, LiftsLv φ e.1.1 e.1.2) (hps : ∀ x ∈ ps, LiftsLv φ x.1.1 x.1.2) :
    (∀ e ∈ (splitIn B ps).1, LiftsLv φ e.1.1 e.1.2) ∧ ∃ wsP : List (Piece K),
      (splitIn B ps).2 = wsP.map (fun pc => pieceLW pc.1 pc.2) ∧ ∀ pc ∈ wsP, LiftsLv φ pc.1 pc.2 :=
  splitIn_closed (LiftsLv φ) (insertLv_lifts φ) ps B hB hps

/-- **The pieces of a constant times a lifted value lift.** -/
theorem decompLv_lifts (n : ℕ) (k : K) (hk : k ≠ 0) (v₀ : LvlK K₀ n) :
    ∀ x ∈ (decompLv n (LvlK.cst n k * LvlK.mapF φ n v₀)).1, LiftsLv φ x.1.1 x.1.2 := by
  rw [decompLv_cst_mul n k hk, decompLv_mapF]
  intro x hx
  obtain ⟨pe, -, rfl⟩ := List.mem_map.mp hx
  exact liftsLv_pieceMap φ pe.1

end Lifts

end Risch.TB.BC
