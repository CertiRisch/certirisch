import Risch.AlgC.M3.DS1Inf3
import Risch.AlgC.M3.SanityGcd3
import Risch.G5.Base.RiemTors
import Risch.G5.Base.RiemTorsAux
import Risch.G5.Base.RedSpec

/-!
# ADR 0060 stage S4: the orders at the points at infinity sum to `−deg N(b)` (K1)

For `b ≠ 0` on `yⁿ = F` over an algebraically closed `L` (`n ≠ 0` in `L`, `F ≠ 0`), the orders of
`Σ bₖ yᵏ` at the `g = gcd(n, deg F)` points at infinity of K1's datum sum to `−deg N(b)`
(`sum_ordInfDatum`). With D-D1's affine count (`sum_ordK_fibOver`) this is `deg div(b) = 0` on `PtK3`.

The route (cyclic-specific): on one branch `(x, y) = (s^{−e}, Y)`, the `n` conjugate sheets `(x, ζⁱy)`
multiply to `N(b)(x)`, of order `−e·deg N(b)` (`nrmK_eval₂_prod`). The sheet `(x, ζⁱy)` gives the order at
the point `ωⁱu₀` (`ω = ζᵉ`): its `z = yᵉx^{−β}` agrees with that point's branch (`laurent_root_unique`), so
the two `y`'s differ by an `e`-th root of unity, which does not change orders (`conj_orders`). Each of the
`g` points is met `e` times.
-/

namespace Risch.AlgC.M3

open Polynomial

variable {L : Type*} [Field L]

/-- **The norm on a branch is the product over the `n` sheets** `(X, ζⁱY)`. -/
lemma nrmK_eval₂_prod (n : ℕ) (F : L[X]) (b : Fin n → L[X]) (X Y : LaurentSeries L)
    (hY : Y ^ n = F.eval₂ (HahnSeries.C : L →+* LaurentSeries L) X) (hY0 : Y ≠ 0) (ζ : L)
    (hζ : IsPrimitiveRoot ζ n) :
    (Risch.G5.nrmK n F b).eval₂ (HahnSeries.C : L →+* LaurentSeries L) X =
      ∏ i : Fin n, evalBr b (X, HahnSeries.C (ζ ^ (i : ℕ)) * Y) := by
  classical
  set φ : L[X] →+* LaurentSeries L := Polynomial.eval₂RingHom HahnSeries.C X with hφ
  have hmat : φ.mapMatrix (Risch.G5.mulMatK n F b) = Risch.G5.mulMatG n (φ F) (fun k => φ (b k)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Risch.G5.mulMatK_eq, Risch.G5.mulMatG]
    split_ifs <;> simp [map_mul]
  have h1 : (Risch.G5.nrmK n F b).eval₂ (HahnSeries.C : L →+* LaurentSeries L) X =
      φ (Risch.G5.nrmK n F b) := rfl
  rw [h1, Risch.G5.nrmK, RingHom.map_det, hmat,
    Risch.G5.det_mulMatG_eq_prod n (φ F) _ (fun i : Fin n => HahnSeries.C (ζ ^ (i : ℕ)) * Y)]
  · rfl
  · intro j
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (j : ℕ) n, pow_mul, hζ.pow_eq_one, one_pow, map_one,
      one_mul, hY]
    rfl
  · intro i j h
    have hC : (HahnSeries.C (ζ ^ (i : ℕ)) : LaurentSeries L) = HahnSeries.C (ζ ^ (j : ℕ)) :=
      mul_right_cancel₀ hY0 h
    exact Fin.ext (hζ.pow_inj i.2 j.2 (HahnSeries.C_injective hC))

/-- A sum over `g·e` consecutive indices of a `g`-periodic function. -/
lemma sum_range_periodic {M : Type*} [AddCommMonoid M] (g e : ℕ) (f : ℕ → M) (hf : ∀ j, f (j + g) = f j) :
    ∑ j ∈ Finset.range (g * e), f j = e • ∑ j ∈ Finset.range g, f j := by
  have hper : ∀ t j, f (g * t + j) = f j := by
    intro t
    induction t with
    | zero => intro j; rw [mul_zero, zero_add]
    | succ t ih => intro j; rw [show g * (t + 1) + j = (g * t + j) + g by ring, hf, ih]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show g * (e + 1) = g * e + g by ring, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hper e j

lemma orderTop_C_mul {c : L} (hc : c ≠ 0) (z : LaurentSeries L) :
    ((HahnSeries.C c : LaurentSeries L) * z).orderTop = z.orderTop := by
  rw [HahnSeries.orderTop_mul, HahnSeries.C_apply, HahnSeries.orderTop_single hc, WithTop.coe_zero, zero_add]

lemma coeff_C_mul (c : L) (z : LaurentSeries L) (k : ℤ) :
    ((HahnSeries.C c : LaurentSeries L) * z).coeff k = c * z.coeff k := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

/-- **`Σ_{u : R(u) = 0} ord_u(b) = −deg N(b)`** at the points at infinity of K1's datum. -/
theorem sum_ordInfDatum [IsAlgClosed L] [DecidableEq L] (n : ℕ) (hn : 2 ≤ n) (hnL : (n : L) ≠ 0) (F : L[X]) (hF0 : F ≠ 0)
    (b : Fin n → L[X]) (hN : Risch.G5.nrmK n F b ≠ 0) :
    ∑ u ∈ (infDatumK1 n F).R.roots.toFinset, ordInfDatum (infDatumK1 n F) b u =
      ((-((Risch.G5.nrmK n F b).natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  classical
  set D := infDatumK1 n F with hD
  obtain ⟨-, -, -, hpt⟩ := infDatumK1_spec n F hnL hF0
  have hnorm := infDatumK1_normal n F
  set d := F.natDegree with hd
  set g := Nat.gcd n d with hg
  have hn0 : 0 < n := by omega
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hn0
  set e := n / g with he
  set β := d / g with hβ
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n d)
  have hβg : β * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right n d)
  have he0 : 0 < e := Nat.div_pos (Nat.le_of_dvd hn0 (Nat.gcd_dvd_left n d)) hg0
  have heL : (e : L) ≠ 0 := fun h => hnL (by rw [← heg, Nat.cast_mul, h, zero_mul])
  have : NeZero (n : L) := ⟨hnL⟩
  have : NeZero e := ⟨he0.ne'⟩
  have hlc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hF0
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_pow_nat_eq F.leadingCoeff hg0
  have hu₀0 : u₀ ≠ 0 := fun h => hlc (by rw [← hu₀, h, zero_pow hg0.ne'])
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L n
  have hω : IsPrimitiveRoot (ζ ^ e) g := hζ.pow hn0 (by rw [← heg])
  set ω := ζ ^ e with hωdef
  have hRdef : D.R = X ^ g - C F.leadingCoeff := rfl
  have hroot : ∀ u : L, D.R.IsRoot u ↔ u ^ g = F.leadingCoeff := by
    intro u; rw [hRdef, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
  have hroot_i : ∀ i : ℕ, D.R.IsRoot (ω ^ i * u₀) := by
    intro i; rw [hroot, mul_pow, ← pow_mul, mul_comm i g, pow_mul, hω.pow_eq_one, one_pow, one_mul, hu₀]
  set X0 : LaurentSeries L := HahnSeries.single (-(e : ℤ)) 1 with hX0
  have hDe : D.e = e := rfl
  have hDa : D.a = e := rfl
  have hDb : D.b = β := rfl
  -- the branch at a root, in normalized form
  have hbr : ∀ u, D.R.IsRoot u → (D.br u).1 = X0 := fun u hu => by rw [hnorm u hu, hDe]
  obtain ⟨hc₀, -, hzo₀, hzv₀, -⟩ := hpt u₀ ((hroot u₀).2 hu₀)
  set Y₀ := (D.br u₀).2 with hY₀
  rw [hbr u₀ ((hroot u₀).2 hu₀)] at hc₀ hzo₀ hzv₀
  rw [hDa, hDb] at hzo₀ hzv₀
  have hFX0 : F.eval₂ (HahnSeries.C : L →+* LaurentSeries L) X0 ≠ 0 := by
    intro h0
    have := orderTop_eval₂_single he0 hF0
    rw [h0, HahnSeries.orderTop_zero] at this
    exact WithTop.top_ne_coe this
  have hY₀0 : Y₀ ≠ 0 := by
    intro h0; rw [h0, zero_pow hn0.ne'] at hc₀; exact hFX0 hc₀.symm
  have hXβ0 : (X0 ^ β : LaurentSeries L) ≠ 0 :=
    pow_ne_zero _ (by rw [hX0]; exact HahnSeries.single_ne_zero one_ne_zero)
  -- (c) each sheet gives the order at a point at infinity
  have hsheet : ∀ i : ℕ, (evalBr b (X0, HahnSeries.C (ζ ^ i) * Y₀)).orderTop = ordInfDatum D b (ω ^ i * u₀) := by
    intro i
    set u := ω ^ i * u₀ with hu
    have hRu := hroot_i i
    obtain ⟨hcu, -, hzou, hzvu, hunifu⟩ := hpt u hRu
    set Yu := (D.br u).2 with hYu
    have hbru : D.br u = (X0, Yu) := Prod.ext (hbr u hRu) rfl
    rw [hbr u hRu] at hcu hzou hzvu hunifu
    rw [hDa, hDb] at hzou hzvu
    have hYu0 : Yu ≠ 0 := by
      intro h0; rw [h0, zero_pow hn0.ne'] at hcu; exact hFX0 hcu.symm
    set Yi := (HahnSeries.C (ζ ^ i) : LaurentSeries L) * Y₀ with hYi
    have hζi0 : ζ ^ i ≠ 0 := pow_ne_zero _ (hζ.ne_zero hn0.ne')
    -- `z` on the sheet equals `z` on `u`'s branch
    have hz_eq : Yi ^ e * (X0 ^ β)⁻¹ = Yu ^ e * (X0 ^ β)⁻¹ := by
      have hzi : Yi ^ e * (X0 ^ β)⁻¹ = HahnSeries.C (ω ^ i) * (Y₀ ^ e * (X0 ^ β)⁻¹) := by
        rw [hYi, mul_pow, ← map_pow, ← pow_mul, mul_comm i e, pow_mul, mul_assoc]
      have hgL : (g : L) ≠ 0 := fun h => hnL (by rw [← heg, Nat.cast_mul, h, mul_zero])
      have hzg : ∀ Y : LaurentSeries L, (Y ^ e * (X0 ^ β)⁻¹) ^ g = Y ^ n * ((X0 ^ β) ^ g)⁻¹ := fun Y => by
        rw [mul_pow, inv_pow, ← pow_mul, heg]
      have hYin : Yi ^ n = Y₀ ^ n := by
        rw [hYi, mul_pow, ← map_pow, ← pow_mul, mul_comm i n, pow_mul, hζ.pow_eq_one, one_pow, map_one,
          one_mul]
      refine laurent_root_unique g hgL _ _ ?_ hzou ?_ ?_
      · rw [hzi, orderTop_C_mul (pow_ne_zero _ (hω.ne_zero hg0.ne')), hzo₀]
      · rw [hzg, hzg, hYin, hc₀, hcu]
      · rw [hzi, coeff_C_mul, hzv₀, hzvu]
    have hpow : (Yi / Yu) ^ e = 1 := by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hYu0)]
      exact mul_right_cancel₀ (inv_ne_zero hXβ0) hz_eq
    -- the conjugate branches of `u` give equal orders
    obtain ⟨W, hW⟩ : ∃ W : LaurentSeries L, Yu ^ e * (X0 ^ β)⁻¹ = ee e he0 W := by
      obtain ⟨-, h⟩ := w_eq_ee n F hF0 hnL hg0 he0 Yu hcu u hzou hzvu
      exact ⟨_, h⟩
    obtain ⟨ρ, hρ, hconj⟩ := conj_orders e β he0 heL Yu W hW hYu0 hunifu
    have hCρ : IsPrimitiveRoot (HahnSeries.C ρ : LaurentSeries L) e :=
      hρ.map_of_injective (f := (HahnSeries.C : L →+* LaurentSeries L)) HahnSeries.C_injective
    obtain ⟨j, -, hj⟩ := hCρ.eq_pow_of_pow_eq_one hpow
    have hYij : Yi = HahnSeries.C (ρ ^ j) * Yu := by
      rw [map_pow, hj, div_mul_cancel₀ _ hYu0]
    rw [hYij, hconj n b j, ordInfDatum, hbru]
  -- (a), (b): the sheets multiply to the norm
  have hprod := nrmK_eval₂_prod n F b X0 Y₀ hc₀ hY₀0 ζ hζ
  have hord := congrArg HahnSeries.orderTop hprod
  rw [orderTop_eval₂_single he0 hN, orderTop_prod] at hord
  simp_rw [hsheet] at hord
  rw [Fin.sum_univ_eq_sum_range (fun i => ordInfDatum D b (ω ^ i * u₀)) n,
    show Finset.range n = Finset.range (g * e) by rw [← heg, mul_comm],
    sum_range_periodic g e _ (fun j => by rw [pow_add, hω.pow_eq_one, mul_one])] at hord
  -- (d) the `g` points are `ωʲu₀`, `j < g`
  have hroots : D.R.roots = Multiset.map (fun j => ω ^ j * u₀) (Multiset.range g) := by
    rw [hRdef, ← nthRoots]; exact hω.nthRoots_eq hu₀
  have hinj : Set.InjOn (fun j => ω ^ j * u₀) (Finset.range g : Set ℕ) := by
    intro i hi j hj h
    exact hω.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) (mul_right_cancel₀ hu₀0 h)
  have hfin : D.R.roots.toFinset = (Finset.range g).image (fun j => ω ^ j * u₀) := by
    rw [hroots, Multiset.toFinset_map]
    congr 1; ext j; simp
  rw [hfin, Finset.sum_image hinj]
  generalize hS : ∑ j ∈ Finset.range g, ordInfDatum D b (ω ^ j * u₀) = S at hord ⊢
  -- `−e·deg N = e • S`
  induction S using WithTop.recTopCoe with
  | top =>
    have htop : ∀ k : ℕ, (k + 1) • (⊤ : WithTop ℤ) = ⊤ := fun k => by rw [succ_nsmul, WithTop.add_top]
    rw [show e = (e - 1) + 1 by omega, htop] at hord
    exact absurd hord WithTop.coe_ne_top
  | coe s =>
    rw [← WithTop.coe_nsmul] at hord
    have h' := WithTop.coe_injective hord
    rw [nsmul_eq_mul] at h'
    have : (e : ℤ) * s = (e : ℤ) * (-((Risch.G5.nrmK n F b).natDegree : ℤ)) := by
      rw [← h']; push_cast; ring
    rw [mul_left_cancel₀ (by exact_mod_cast he0.ne') this]

open Classical in
/-- **`deg div(b) = 0` on `PtK3`**: D-D1's affine count (`sum_ordK_fibOver`) with `sum_ordInfDatum`, over any
finite set of points containing the affine zeros of `N(b)` and the points at infinity. -/
theorem sum_ordK3_zero [IsAlgClosed L] [DecidableEq L] (n : ℕ) (hn : 2 ≤ n) (hnL : (n : L) ≠ 0) (F : L[X])
    (hF0 : F ≠ 0) (b : Fin n → L[X]) (hN : Risch.G5.nrmK n F b ≠ 0) (T : Finset (PtK3 L))
    (hA : ∀ ξ η : L, η ^ n = F.eval ξ → (Risch.G5.nrmK n F b).eval ξ = 0 → (.inl (ξ, η) : PtK3 L) ∈ T)
    (hI : ∀ u : L, (infDatumK1 n F).R.IsRoot u → (.inr u : PtK3 L) ∈ T) :
    ∑ P ∈ T, (if onCurveK3 n F P then (ordK3 n F b P).untopD 0 else 0) = 0 := by
  classical
  have hn0 : 0 < n := by omega
  set N := Risch.G5.nrmK n F b with hNdef
  set f : Risch.G5.PtK L → PtK3 L := fun P => Option.elim P (.inr 0) Sum.inl with hf
  set A := (Risch.G5.fibOver n F N).image f with hAdef
  set I := (infDatumK1 n F).R.roots.toFinset.image (Sum.inr : L → PtK3 L) with hIdef
  have hR0 : (infDatumK1 n F).R ≠ 0 := by
    have hg0 : 0 < Nat.gcd n F.natDegree := Nat.gcd_pos_of_pos_left _ hn0
    intro h
    have := congrArg natDegree h
    rw [show (infDatumK1 n F).R = X ^ Nat.gcd n F.natDegree - C F.leadingCoeff from rfl,
      natDegree_X_pow_sub_C, natDegree_zero] at this
    omega
  have hsubT : A ∪ I ⊆ T := by
    intro P hP
    rcases Finset.mem_union.1 hP with h | h
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨ξ, η, rfl, hon, h0⟩ := (Risch.G5.mem_fibOver n hn0 F N hN Q).1 hQ
      exact hA ξ η hon h0
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
      exact hI u ((Polynomial.mem_roots hR0).1 (Multiset.mem_toFinset.1 hu))
  rw [← Finset.sum_subset hsubT fun P _ hP => ?_]
  · rw [Finset.sum_union (by
      rw [Finset.disjoint_left]
      intro P hPA hPI
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hPA
      obtain ⟨ξ, η, rfl, -, -⟩ := (Risch.G5.mem_fibOver n hn0 F N hN Q).1 hQ
      obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hPI
      cases hu)]
    -- the affine part: `deg N`
    have hAsum : ∑ P ∈ A, (if onCurveK3 n F P then (ordK3 n F b P).untopD 0 else 0) = (N.natDegree : ℤ) := by
      rw [hAdef, Finset.sum_image (fun P hP Q hQ h => by
        obtain ⟨ξ, η, rfl, -, -⟩ := (Risch.G5.mem_fibOver n hn0 F N hN P).1 hP
        obtain ⟨ξ', η', rfl, -, -⟩ := (Risch.G5.mem_fibOver n hn0 F N hN Q).1 hQ
        simp only [hf, Option.elim, Sum.inl.injEq] at h
        rw [h])]
      have h1 := Risch.G5.sum_ordK_fibOver n hnL F b hN
      have : ∀ P ∈ Risch.G5.fibOver n F N, Risch.G5.ordK n F b P =
          (((if onCurveK3 n F (f P) then (ordK3 n F b (f P)).untopD 0 else 0 : ℤ)) : WithTop ℤ) := by
        intro P hP
        obtain ⟨ξ, η, rfl, hon, -⟩ := (Risch.G5.mem_fibOver n hn0 F N hN P).1 hP
        rw [show f (some (ξ, η)) = .inl (ξ, η) from rfl, if_pos (show onCurveK3 n F (.inl (ξ, η)) from hon)]
        rw [show ordK3 n F b (.inl (ξ, η)) = Risch.G5.ordK n F b (some (ξ, η)) from rfl]
        exact Risch.G5.ordK_eq_ordZ n hnL F b hN _ hon
      rw [Finset.sum_congr rfl this, ← WithTop.coe_sum] at h1
      exact WithTop.coe_injective h1
    -- the part at infinity: `−deg N`
    have hIsum : ∑ P ∈ I, (if onCurveK3 n F P then (ordK3 n F b P).untopD 0 else 0) = -(N.natDegree : ℤ) := by
      have hs := sum_ordInfDatum n hn hnL F hF0 b hN
      have hfin : ∀ u ∈ (infDatumK1 n F).R.roots.toFinset, ordInfDatum (infDatumK1 n F) b u ≠ ⊤ := by
        intro u hu htop
        have : ∑ u ∈ (infDatumK1 n F).R.roots.toFinset, ordInfDatum (infDatumK1 n F) b u = ⊤ :=
          WithTop.sum_eq_top.2 ⟨u, hu, htop⟩
        rw [this] at hs; exact WithTop.top_ne_coe hs
      rw [hIdef, Finset.sum_image (fun u _ v _ h => Sum.inr.inj h)]
      have : ∀ u ∈ (infDatumK1 n F).R.roots.toFinset,
          ((if onCurveK3 n F (.inr u) then (ordK3 n F b (.inr u)).untopD 0 else 0 : ℤ) : WithTop ℤ) =
            ordInfDatum (infDatumK1 n F) b u := by
        intro u hu
        rw [if_pos (show onCurveK3 n F (.inr u) from (Polynomial.mem_roots hR0).1 (Multiset.mem_toFinset.1 hu))]
        rw [show ordK3 n F b (.inr u) = ordInfDatum (infDatumK1 n F) b u from rfl]
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (hfin u hu)
        rw [← hk]; rfl
      rw [← Finset.sum_congr rfl this, ← WithTop.coe_sum] at hs
      exact WithTop.coe_injective hs
    rw [hAsum, hIsum, add_neg_cancel]
  · -- outside `A ∪ I` the terms vanish
    rcases P with ⟨ξ, η⟩ | u
    · split_ifs with hon
      · have hξ : N.eval ξ ≠ 0 := fun h0 => hP (Finset.mem_union_left _ (Finset.mem_image.2
          ⟨some (ξ, η), (Risch.G5.mem_fibOver n hn0 F N hN _).2 ⟨ξ, η, rfl, hon, h0⟩, rfl⟩))
        rw [show ordK3 n F b (.inl (ξ, η)) = Risch.G5.ordK n F b (some (ξ, η)) from rfl,
          Risch.G5.ordK_eq_zero_of_not_root n hnL F b hN ξ η hon hξ]
        rfl
      · rfl
    · split_ifs with hon
      · exact absurd (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨u, Multiset.mem_toFinset.2 ((Polynomial.mem_roots hR0).2 hon), rfl⟩)) hP
      · rfl

end Risch.AlgC.M3
