import Risch.AlgC.M3.Sanity3
import Risch.AlgC.M3.ConstInf3

/-!
# ADR 0060 stage S4: M3-S12c `ordK3_gcd_one` (the model is conservative when `gcd(n, deg F) = 1`)

With `g = 1` there is one point at infinity, `u = lc F`, and the branch is `x = s⁻ⁿ`, `y = s⁻ᵈ·U`
(`U(0)ⁿ = lc F`; `hroot` gives `U`). The terms `bₖ(x)yᵏ` have the pairwise distinct orders `−(n·deg bₖ + d·k)`
(`gcd(n, d) = 1`), so `ord = −M`, `M` the largest weight (`orderTop_branch`); the same holds along each of
the `n` conjugate branches `(x, ζʲy)` over `K̄`, and the norm is their product (`det_mulMatG_eq_prod`), so
`ord N(s⁻ⁿ) = −n·deg N = −n·M`: `M = deg N`, D-D1's `ordK` at `none`.
-/

namespace Risch.AlgC.M3

open Polynomial

section Generic

variable {L : Type*} [Field L]

lemma revSer_constantCoeff {e : ℕ} (he : 0 < e) (F : L[X]) :
    PowerSeries.constantCoeff (revSer F e) = F.leadingCoeff := by
  rw [revSer, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    Polynomial.coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, zero_pow he.ne',
    ← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_reverse]

/-- `p(s^{−e})` has order `−e·deg p`. -/
lemma orderTop_eval₂_single {e : ℕ} (he : 0 < e) {p : L[X]} (hp : p ≠ 0) :
    (p.eval₂ (HahnSeries.C : L →+* LaurentSeries L) (HahnSeries.single (-(e : ℤ)) 1)).orderTop =
      ((-((e * p.natDegree : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
  rw [eval₂_single_eq he, orderTop_single_mul_ofPS]
  rw [revSer_constantCoeff he]; exact leadingCoeff_ne_zero.2 hp

/-- One term `p(x)·yᵏ` along `x = s^{−n}`, `y = s^{−d}·U`. -/
lemma orderTop_term {n d : ℕ} (hn : 0 < n) {U : PowerSeries L} (hU : PowerSeries.constantCoeff U ≠ 0)
    {p : L[X]} (hp : p ≠ 0) (k : ℕ) :
    (p.eval₂ (HahnSeries.C : L →+* LaurentSeries L) (HahnSeries.single (-(n : ℤ)) 1) *
      (HahnSeries.single (-(d : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ L U) ^ k).orderTop =
      ((-((n * p.natDegree + d * k : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
  rw [HahnSeries.orderTop_mul, orderTop_eval₂_single hn hp, mul_pow, single_pow_one, ← map_pow,
    orderTop_single_mul_ofPS _ (by rw [map_pow]; exact pow_ne_zero _ hU)]
  rw [← WithTop.coe_add]; congr 1; push_cast; ring

/-- A sum whose term `i0` has strictly smaller order than every other term. -/
lemma orderTop_sum_of_lt {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → LaurentSeries L) {i0 : ι} (hi0 : i0 ∈ s)
    (h0 : f i0 ≠ 0) (hlt : ∀ j ∈ s, j ≠ i0 → (f i0).orderTop < (f j).orderTop) :
    (∑ i ∈ s, f i).orderTop = (f i0).orderTop := by
  rw [← Finset.add_sum_erase s f hi0]
  apply HahnSeries.orderTop_add_eq_left
  have hP : ∀ x ∈ s.erase i0, (f i0).orderTop < (f x).orderTop := fun x hx =>
    hlt x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
  have hne : (f i0).orderTop ≠ ⊤ := HahnSeries.orderTop_ne_top.2 h0
  refine Finset.sum_induction f (fun x => (f i0).orderTop < x.orderTop) (fun a b ha hb => ?_) ?_ hP
  · exact lt_of_lt_of_le (lt_min ha hb) HahnSeries.min_orderTop_le_orderTop_add
  · rw [HahnSeries.orderTop_zero]; exact lt_top_iff_ne_top.2 hne

/-- **The order along a branch at infinity when `gcd(n, d) = 1`**: `−(n·deg b_{k₀} + d·k₀)` for the
term of largest weight. -/
theorem orderTop_branch {n d : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n d) {U : PowerSeries L}
    (hU : PowerSeries.constantCoeff U ≠ 0) (b : Fin n → L[X]) (k0 : Fin n) (hk0 : b k0 ≠ 0)
    (hmax : ∀ k, b k ≠ 0 → n * (b k).natDegree + d * (k : ℕ) ≤ n * (b k0).natDegree + d * (k0 : ℕ)) :
    (∑ k : Fin n, (b k).eval₂ (HahnSeries.C : L →+* LaurentSeries L) (HahnSeries.single (-(n : ℤ)) 1) *
      (HahnSeries.single (-(d : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ L U) ^ (k : ℕ)).orderTop =
      ((-((n * (b k0).natDegree + d * (k0 : ℕ) : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
  rw [orderTop_sum_of_lt Finset.univ _ (Finset.mem_univ k0), orderTop_term hn hU hk0]
  · intro h0
    have := orderTop_term (d := d) hn hU hk0 (k0 : ℕ)
    rw [h0, HahnSeries.orderTop_zero] at this; exact WithTop.top_ne_coe this
  · intro j _ hj
    by_cases hbj : b j = 0
    · rw [hbj, eval₂_zero, zero_mul, HahnSeries.orderTop_zero, orderTop_term hn hU hk0]
      exact WithTop.coe_lt_top _
    rw [orderTop_term hn hU hk0, orderTop_term hn hU hbj, WithTop.coe_lt_coe]
    have hle := hmax j hbj
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · omega
    · exfalso; apply hj
      apply Fin.ext
      refine eq_of_dvd_shift hcop j.2 k0.2 ((b j).natDegree - (b k0).natDegree : ℤ) ⟨0, ?_⟩
      have : ((n * (b j).natDegree + d * (j : ℕ) : ℕ) : ℤ) = ((n * (b k0).natDegree + d * (k0 : ℕ) : ℕ) : ℤ) := by
        rw [heq]
      push_cast at this ⊢
      linarith

end Generic

section MapL

variable {K K' : Type*} [Field K] [Field K']

/-- The coefficient map `K⸨s⸩ → K'⸨s⸩` of a field hom. -/
noncomputable def mapL (ι : K →+* K') : LaurentSeries K →+* LaurentSeries K' where
  toFun x := x.map ι
  map_one' := HahnSeries.map_one (ι : K →*₀ K')
  map_mul' _ _ := HahnSeries.map_mul (ι : K →ₙ+* K')
  map_zero' := by ext; simp
  map_add' _ _ := HahnSeries.map_add (ι : K →+ K')

lemma mapL_coeff (ι : K →+* K') (x : LaurentSeries K) (i : ℤ) : (mapL ι x).coeff i = ι (x.coeff i) := rfl

lemma mapL_single (ι : K →+* K') (a : ℤ) (c : K) : mapL ι (HahnSeries.single a c) = HahnSeries.single a (ι c) := by
  ext i; rw [mapL_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

lemma mapL_C (ι : K →+* K') (c : K) : mapL ι (HahnSeries.C c) = HahnSeries.C (ι c) := by
  rw [HahnSeries.C_apply, HahnSeries.C_apply, mapL_single]

lemma coeff_ofPS_int {L : Type*} [Field L] (V : PowerSeries L) (i : ℤ) :
    (HahnSeries.ofPowerSeries ℤ L V).coeff i = if 0 ≤ i then PowerSeries.coeff i.toNat V else 0 := by
  split_ifs with h
  · have : i = ((i.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg h).symm
    conv_lhs => rw [this]
    exact HahnSeries.ofPowerSeries_apply_coeff V _
  · rw [HahnSeries.ofPowerSeries_apply]
    apply HahnSeries.embDomain_of_notMem_range
    rintro ⟨m, hm⟩
    have : (m : ℤ) = i := by simpa using hm
    omega

lemma mapL_ofPS (ι : K →+* K') (V : PowerSeries K) :
    mapL ι (HahnSeries.ofPowerSeries ℤ K V) = HahnSeries.ofPowerSeries ℤ K' (PowerSeries.map ι V) := by
  ext i
  rw [mapL_coeff, coeff_ofPS_int, coeff_ofPS_int]
  split_ifs <;> simp [PowerSeries.coeff_map]

lemma mapL_eval₂ (ι : K →+* K') (p : K[X]) (x : LaurentSeries K) :
    mapL ι (p.eval₂ (HahnSeries.C : K →+* LaurentSeries K) x) =
      (p.map ι).eval₂ (HahnSeries.C : K' →+* LaurentSeries K') (mapL ι x) := by
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  ext c : 1
  simp only [RingHom.coe_comp, Function.comp_apply]
  exact mapL_C ι c

lemma mapL_injective (ι : K →+* K') : Function.Injective (mapL ι) := (mapL ι).injective

end MapL

lemma orderTop_prod {L : Type*} [Field L] {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries L) :
    (∏ i ∈ s, f i).orderTop = ∑ i ∈ s, (f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, HahnSeries.orderTop_mul, ih]

section Main

open Polynomial Risch.G5

/-- **M3-S12c. Conservativity of the model:** when `gcd(n, deg F) = 1` there is one point at infinity
(`.inr (lc F)`), and `ordK3` there is D-D1's `ordK` at `none`, **provided `lc F` has an `n`-th root in `K`**
(v3, re-review H-1: then the branch `brInfK` exists, by the binomial series in characteristic 0; every
algebraically closed `K` qualifies, `IsAlgClosed.exists_pow_nat_eq`). Without it the statement is false:
over `ℚ`, `F = 2X³ + 1`, `n = 2`, `b = y` gives `⊤` against `−3` (Appendix B, `T60f`). -/
theorem ordK3_gcd_one {K : Type*} [Field K] [CharZero K] (n : ℕ) (F : K[X]) (hn : 2 ≤ n)
    (hg : Nat.gcd n F.natDegree = 1) (hroot : ∃ c : K, c ^ n = F.leadingCoeff)
    (b : Fin n → K[X]) (u : K) (hu : onCurveK3 n F (.inr u)) :
    u = F.leadingCoeff ∧ ordK3 n F b (.inr u) = ordK n F b none := by
  classical
  have hn0 : 0 < n := by omega
  have hF : F ≠ 0 := by
    rintro rfl; rw [natDegree_zero, Nat.gcd_zero_right] at hg; omega
  have hlc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hF
  have hu' : u = F.leadingCoeff := by
    have : (X ^ Nat.gcd n F.natDegree - C F.leadingCoeff : K[X]).IsRoot u := hu
    rw [hg, pow_one] at this; simpa [sub_eq_zero] using this
  refine ⟨hu', ?_⟩
  have hnK : (n : K) ≠ 0 := by exact_mod_cast hn0.ne'
  obtain ⟨c, hc⟩ := hroot
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_pow hn0.ne'] at hc; exact hlc hc.symm
  have hex : ∃ U : PowerSeries K, U ^ n = revSer F (n / Nat.gcd n F.natDegree) ∧
      PowerSeries.constantCoeff U ^ (n / Nat.gcd n F.natDegree) = u := by
    rw [hg, Nat.div_one]
    obtain ⟨U, hU, hU0⟩ := exists_root_ps_of hnK (revSer F n) c (by rw [revSer_constantCoeff hn0, hc]) hc0
    exact ⟨U, hU, by rw [hU0, hc, hu']⟩
  have hbr : brInfK n F u = hex.choose := by unfold brInfK; rw [dif_pos hex]
  obtain ⟨hUn, hU0⟩ := hex.choose_spec
  obtain ⟨U, hUdef⟩ : ∃ U, U = hex.choose := ⟨_, rfl⟩
  rw [← hUdef] at hUn hU0 hbr
  rw [hg, Nat.div_one] at hUn hU0
  have hUc : PowerSeries.constantCoeff U ≠ 0 := by
    intro h0; rw [h0, zero_pow hn0.ne', hu'] at hU0; exact hlc hU0.symm
  obtain ⟨d, hd⟩ : ∃ d, d = F.natDegree := ⟨_, rfl⟩
  have hcop : Nat.Coprime n d := by rw [hd]; exact hg
  -- `ordK3` at `.inr u` is the order along the branch
  have hL : ordK3 n F b (.inr u) = (∑ k : Fin n, (b k).eval₂ (HahnSeries.C : K →+* LaurentSeries K)
      (HahnSeries.single (-(n : ℤ)) 1) * (HahnSeries.single (-(d : ℤ)) 1 *
        HahnSeries.ofPowerSeries ℤ K U) ^ (k : ℕ)).orderTop := by
    show (evalBr b ((infDatumK1 n F).br u)).orderTop = _
    have hB : (infDatumK1 n F).br u = (HahnSeries.single (-(n : ℤ)) 1,
        HahnSeries.single (-(d : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K U) := by
      show (HahnSeries.single (-((n / Nat.gcd n F.natDegree : ℕ) : ℤ)) 1,
        HahnSeries.single (-((F.natDegree / Nat.gcd n F.natDegree : ℕ) : ℤ)) 1 *
          HahnSeries.ofPowerSeries ℤ K (brInfK n F u)) = _
      rw [hbr, hg, Nat.div_one, Nat.div_one, hd]
    rw [hB]; rfl
  rw [hL]
  by_cases hb0 : ∀ k, b k = 0
  · have hN : nrmK n F b = 0 := by
      unfold nrmK
      have : mulMatK n F b = 0 := by
        ext i j; simp only [mulMatK, hb0, mul_zero, Matrix.zero_apply]; split_ifs <;> rfl
      rw [this]
      haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
      exact Matrix.det_zero
    simp only [ordK, hN, if_true, hb0, eval₂_zero, zero_mul, Finset.sum_const_zero, HahnSeries.orderTop_zero]
  push Not at hb0
  obtain ⟨k0, hk0S, hmax⟩ := (Finset.univ.filter fun k : Fin n => b k ≠ 0).exists_max_image
    (fun k : Fin n => n * (b k).natDegree + d * (k : ℕ))
    (by obtain ⟨k, hk⟩ := hb0; exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩)
  have hk0 : b k0 ≠ 0 := (Finset.mem_filter.1 hk0S).2
  have hmax' : ∀ k, b k ≠ 0 → n * (b k).natDegree + d * (k : ℕ) ≤ n * (b k0).natDegree + d * (k0 : ℕ) :=
    fun k hk => hmax k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩)
  rw [orderTop_branch hn0 hcop hUc b k0 hk0 hmax']
  obtain ⟨w, hw⟩ : ∃ w, w = n * (b k0).natDegree + d * (k0 : ℕ) := ⟨_, rfl⟩
  rw [← hw]
  -- the norm over `K̄`, a product over the `n` conjugate branches
  let ι : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  haveI : NeZero ((n : ℕ) : AlgebraicClosure K) :=
    ⟨by rw [← map_natCast ι]; exact (map_ne_zero ι).2 hnK⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) n
  set Xs : LaurentSeries K := HahnSeries.single (-(n : ℤ)) 1 with hXs
  set Y : LaurentSeries K := HahnSeries.single (-(d : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K U with hY
  have hYn : Y ^ n = F.eval₂ (HahnSeries.C : K →+* LaurentSeries K) Xs := by
    rw [hXs, eval₂_single_eq hn0, hY, mul_pow, single_pow_one, ← map_pow, hUn, ← hd]
    congr 2; push_cast; ring
  have hY0 : Y ≠ 0 := by
    intro h0
    have := orderTop_single_mul_ofPS (-(d : ℤ)) hUc
    rw [← hY, h0, HahnSeries.orderTop_zero] at this; exact WithTop.top_ne_coe this
  let ψ : K[X] →+* LaurentSeries (AlgebraicClosure K) :=
    (mapL ι).comp (Polynomial.eval₂RingHom (HahnSeries.C : K →+* LaurentSeries K) Xs)
  have hψ : ∀ p : K[X], ψ p = (p.map ι).eval₂ (HahnSeries.C : AlgebraicClosure K →+* _)
      (HahnSeries.single (-(n : ℤ)) 1) := by
    intro p
    show mapL ι (p.eval₂ HahnSeries.C Xs) = _
    rw [mapL_eval₂, hXs, mapL_single, map_one]
  let y : Fin n → LaurentSeries (AlgebraicClosure K) := fun j => HahnSeries.C (ζ ^ (j : ℕ)) * mapL ι Y
  have hy : ∀ j, y j ^ n = ψ F := by
    intro j
    show (HahnSeries.C (ζ ^ (j : ℕ)) * mapL ι Y) ^ n = mapL ι (F.eval₂ HahnSeries.C Xs)
    have hz : (ζ ^ (j : ℕ)) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [mul_pow, ← map_pow, hz, map_one, one_mul, ← map_pow, hYn]
  have hmY0 : mapL ι Y ≠ 0 := fun h0 => hY0 (mapL_injective ι (h0.trans (map_zero _).symm))
  have hinj : Function.Injective y := by
    intro i j h
    have h1 := mul_right_cancel₀ hmY0 h
    have h2 : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := by
      have := congrArg (fun z : LaurentSeries (AlgebraicClosure K) => z.coeff 0) h1
      simpa [HahnSeries.C_apply] using this
    exact Fin.ext (hζ.pow_inj i.2 j.2 h2)
  have hdet : ψ (nrmK n F b) = ∏ j, ∑ k : Fin n, ψ (b k) * y j ^ (k : ℕ) := by
    unfold nrmK
    rw [mulMatK_eq, RingHom.map_det, map_mulMatG, det_mulMatG_eq_prod _ _ _ y hy hinj]
  -- each conjugate branch has order `−w`
  have hfac : ∀ j : Fin n, (∑ k : Fin n, ψ (b k) * y j ^ (k : ℕ)).orderTop = ((-(w : ℤ) : ℤ) : WithTop ℤ) := by
    intro j
    have hyj : y j = HahnSeries.single (-(d : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K)
        (PowerSeries.C (ζ ^ (j : ℕ)) * PowerSeries.map ι U) := by
      show HahnSeries.C (ζ ^ (j : ℕ)) * mapL ι Y = _
      rw [hY, map_mul, mapL_single, map_one, mapL_ofPS, map_mul, HahnSeries.ofPowerSeries_C]; ring
    have hU' : PowerSeries.constantCoeff (PowerSeries.C (ζ ^ (j : ℕ)) * PowerSeries.map ι U) ≠ 0 := by
      rw [map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact mul_ne_zero (pow_ne_zero _ (hζ.ne_zero (by omega))) ((map_ne_zero ι).2 hUc)
    simp only [hψ, hyj]
    rw [orderTop_branch hn0 hcop hU' (fun k => (b k).map ι) k0 ((Polynomial.map_ne_zero_iff ι.injective).2 hk0)
      (fun k hk => by
        simp only [natDegree_map]
        exact hmax' k fun h => hk (by rw [h, Polynomial.map_zero]))]
    simp only [natDegree_map, hw]
  -- compare with `ord N(s⁻ⁿ) = −n·deg N`
  have htop : (ψ (nrmK n F b)).orderTop = ((-((n * w : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    rw [hdet, orderTop_prod, Finset.sum_congr rfl fun j _ => hfac j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← WithTop.coe_nsmul]
    congr 1; rw [nsmul_eq_mul]; push_cast; ring
  have hN0 : nrmK n F b ≠ 0 := by
    intro h0; rw [h0, map_zero, HahnSeries.orderTop_zero] at htop; exact WithTop.top_ne_coe htop
  have hdeg : (nrmK n F b).natDegree = w := by
    have h2 := orderTop_eval₂_single (L := AlgebraicClosure K) hn0
      ((Polynomial.map_ne_zero_iff ι.injective).2 hN0)
    rw [← hψ, htop, natDegree_map] at h2
    have h3 := WithTop.coe_injective h2
    have h4 : n * w = n * (nrmK n F b).natDegree := by omega
    exact (Nat.eq_of_mul_eq_mul_left hn0 h4).symm
  simp only [ordK, hN0, if_false, hdeg]

end Main

end Risch.AlgC.M3
