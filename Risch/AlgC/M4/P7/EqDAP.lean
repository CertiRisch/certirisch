import Risch.AlgC.M4.P7.EqDAPa

/-!
# ADR 0062 P7-S2 (A1): `ℓ(dĀ) = 1` at full rank on P, in any characteristic (F-S1 on P)

`euler_A`: let `W` (of `y`-degree `< n` and weight `≤ d`) vanish to order `≥ d` at every point over `x = ξ` other
than `A = (ξ, η)`, the fibre over `ξ` being separable. For each `h = xⁱyʲ` of `holoIdxP`, Euler's identity over the
`n` branches (`euler_branches`, applied to `(h·W) mod F`, of weight `≤ d + n − 3`) gives
`[s^{d−1}] (h·W)/F_y (Y_A) = [s^{d−1}] β(ξ + s) = 0` (`deg β ≤ d − 2`). That is the Taylor system at `A` applied to the
first `d` coefficients of `W(Y_A)`; at full rank they vanish, so `W` vanishes to order `≥ d` at `A` too.

`eq_dA_of_linEqP` (P7-S2) then follows milestone 2's F-S1 (`eq_dA_generic`), with Euler in place of the sheets.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC Risch.AlgC.M3 Risch.AlgC.M4 Risch.AlgC.M4.P6

namespace Risch.AlgC.M4.P7

variable {E : Type} [Field E] [IsAlgClosed E] [DecidableEq E]

/-- `ω_h/ds` along the branch at `(ξ, η)`: `h(ξ + s, Y(s)) / F_y(ξ + s, Y(s))`. -/
noncomputable def fHP (F : E[X][X]) (ξ η : E) (ij : ℕ × ℕ) : PowerSeries E :=
  (shiftX (hmon ij) ξ).eval (brY F ξ η) * ((shiftX (derivative F) ξ).eval (brY F ξ η))⁻¹

theorem ordAff_eq_order (F W : E[X][X]) (ξ y : E) (hy : evalAt (derivative F) ξ y ≠ 0) :
    ordAff F W ξ y = ((shiftX W ξ).eval (brY F ξ y)).order := by
  rw [ordAff, parP, if_pos hy, shiftX_eval]

theorem euler_A {n : ℕ} (hn3 : 3 ≤ n) (F : E[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n)
    (hFm : F.Monic) (hdeg : F.natDegree = n) (ξ η : E) (hA : evalAt F ξ η = 0)
    (hfib : (F.map (evalRingHom ξ)).Separable) (d : ℕ) (hd : 1 ≤ d)
    (hrank : ∀ v : Fin d → E,
      (∀ ij ∈ holoIdxP n, ∑ l : Fin d, PowerSeries.coeff (l : ℕ) (fHP F ξ η ij) * v l = 0) → v = 0)
    (W : E[X][X]) (hWdeg : W.natDegree < n) (hwt : WtLe W d)
    (hoth : ∀ y, evalAt F ξ y = 0 → y ≠ η → (d : ℕ∞) ≤ ordAff F W ξ y) :
    (d : ℕ∞) ≤ ordAff F W ξ η := by
  classical
  set f := F.map (evalRingHom ξ) with hfdef
  have hf0 : f ≠ 0 := (hFm.map _).ne_zero
  have hroot : ∀ y, evalAt F ξ y = 0 ↔ y ∈ f.roots := fun y => by
    rw [mem_roots hf0]; rfl
  have hFy : ∀ y, evalAt F ξ y = 0 → evalAt (derivative F) ξ y ≠ 0 := fun y hy => by
    have := Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id E) hfib hy
    rw [eval₂_id, hfdef, derivative_map] at this
    exact this
  -- the `n` roots of the fibre
  set S := f.roots.toFinset with hS
  have hScard : S.toList.length = n := by
    rw [Finset.length_toList, hS, Multiset.toFinset_card_of_nodup (nodup_roots hfib),
      IsAlgClosed.card_roots_eq_natDegree, hFm.natDegree_map, hdeg]
  set ηs : Fin n → E := fun i => S.toList.get ⟨i, by rw [hScard]; exact i.2⟩ with hηs
  have hinj : Function.Injective ηs := fun i j h => by
    have := (Finset.nodup_toList S).get_inj_iff.1 h
    exact Fin.ext (by simpa using this)
  have hmemS : ∀ i, evalAt F ξ (ηs i) = 0 := fun i => by
    rw [hroot, ← Multiset.mem_toFinset, ← hS, ← Finset.mem_toList]; exact List.get_mem _ _
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ηs i₀ = η := by
    have : η ∈ S.toList := by rw [Finset.mem_toList, hS, Multiset.mem_toFinset, ← hroot]; exact hA
    obtain ⟨k, hk⟩ := List.mem_iff_get.1 this
    exact ⟨⟨k, by rw [← hScard]; exact k.2⟩, hk⟩
  set ω := (shiftX W ξ).eval (brY F ξ η) with hω
  -- the Taylor system at `A` holds for the first `d` coefficients of `ω`
  have hsys : ∀ ij ∈ holoIdxP n,
      ∑ l : Fin d, PowerSeries.coeff (l : ℕ) (fHP F ξ η ij) * PowerSeries.coeff (d - 1 - l) ω = 0 := by
    intro ij hij
    set h := (hmon ij : E[X][X])
    set G := (h * W) %ₘ F with hG
    have hGdeg : G.natDegree < n := by
      rw [← hdeg]; exact natDegree_modByMonic_lt _ hFm (fun h1 => by rw [h1, natDegree_one] at hdeg; omega)
    have hGwt : WtLe G (n - 3 + d) :=
      wtLe_modByMonic hFm hdeg (wtLe_of_shape n F hsh) _ _ (wtLe_mul (wtLe_hmon ij hij) hwt)
    have hβ : G.coeff (n - 1) = 0 ∨ (G.coeff (n - 1)).natDegree < d - 1 := by
      by_cases h0 : G.coeff (n - 1) = 0
      · exact Or.inl h0
      · have := hGwt (n - 1) h0; right; omega
    have heul := euler_branches (by omega) F hFm hdeg ξ ηs hinj hmemS (fun i => hFy _ (hmemS i)) G hGdeg
    have hc := congrArg (PowerSeries.coeff (d - 1)) heul
    rw [coeff_shift_eq_zero _ _ _ hβ, map_sum] at hc
    -- `G = h·W` on the branches
    have hGY : ∀ i, (shiftX G ξ).eval (brY F ξ (ηs i)) =
        (shiftX h ξ).eval (brY F ξ (ηs i)) * (shiftX W ξ).eval (brY F ξ (ηs i)) := fun i => by
      have hY := (brY_spec F ξ (ηs i) (hmemS i) (hFy _ (hmemS i))).1
      have hdiv := modByMonic_add_div (h * W) F
      have := congrArg (fun P => (shiftX P ξ).eval (brY F ξ (ηs i))) hdiv
      simp only [shiftX, Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul] at this hY ⊢
      rw [IsRoot.def] at hY
      rw [hY, zero_mul, add_zero] at this
      rw [← hG] at this
      exact this
    rw [Finset.sum_eq_single i₀] at hc
    · rw [hGY, hi₀] at hc
      rw [show (shiftX h ξ).eval (brY F ξ η) * ω * ((shiftX (derivative F) ξ).eval (brY F ξ η))⁻¹ =
          fHP F ξ η ij * ω by rw [fHP]; ring, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a (fHP F ξ η ij) *
          PowerSeries.coeff b ω), show (d - 1).succ = d by omega, ← Fin.sum_univ_eq_sum_range] at hc
      exact hc
    · intro i _ hi
      rw [hGY]
      have hne : ηs i ≠ η := fun h' => hi (hinj (h'.trans hi₀.symm))
      have hord := hoth _ (hmemS i) hne
      rw [ordAff_eq_order F W ξ _ (hFy _ (hmemS i))] at hord
      have hdvd : PowerSeries.X ^ d ∣ (shiftX W ξ).eval (brY F ξ (ηs i)) := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro m hm
        exact PowerSeries.coeff_of_lt_order m (lt_of_lt_of_le (by exact_mod_cast hm) hord)
      obtain ⟨c, hc'⟩ := hdvd
      rw [hc', show (shiftX h ξ).eval (brY F ξ (ηs i)) * (PowerSeries.X ^ d * c) *
          ((shiftX (derivative F) ξ).eval (brY F ξ (ηs i)))⁻¹ = PowerSeries.X ^ d * (c *
          ((shiftX h ξ).eval (brY F ξ (ηs i)) * ((shiftX (derivative F) ξ).eval (brY F ξ (ηs i)))⁻¹)) by ring,
        PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv := hrank (fun l => PowerSeries.coeff (d - 1 - l) ω) hsys
  rw [ordAff_eq_order F W ξ η (hFy η hA), ← hω]
  refine PowerSeries.nat_le_order ω d fun m hm => ?_
  have := congrFun hv ⟨d - 1 - m, by omega⟩
  simp only [Pi.zero_apply] at this
  rwa [show d - 1 - (d - 1 - m) = m by omega] at this

/-- **P7-S2 (F-S1 on P, any characteristic).** On a smooth plane curve of class P's shape over an algebraically
closed field, at a point `A = (ξ, η)` with a separable fibre over `ξ`, if the `g × d` Taylor matrix of the `ω_h` has
full rank (`hrank`), an effective `D` linearly equivalent to `d·A` is `d·A`. -/
theorem eq_dA_of_linEqP {n : ℕ} (hn3 : 3 ≤ n) (F : E[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n)
    (hFm : F.Monic) (hdeg : F.natDegree = n) (hsm : SmoothProjP n F) (hsep : (topF n F).Separable)
    (ξ η : E) (hA : evalAt F ξ η = 0) (hfib : (F.map (evalRingHom ξ)).Separable) (d : ℕ) (hd : 1 ≤ d)
    (hrank : ∀ v : Fin d → E,
      (∀ ij ∈ holoIdxP n, ∑ l : Fin d, PowerSeries.coeff (l : ℕ) (fHP F ξ η ij) * v l = 0) → v = 0)
    (D : PtK3 E →₀ ℤ) (hD0 : 0 ≤ D) (hlin : LinEqP n F D ((d : ℤ) • Finsupp.single (.inl (ξ, η)) 1)) :
    D = (d : ℤ) • Finsupp.single (.inl (ξ, η)) 1 := by
  classical
  have hn1 : 1 ≤ n := by omega
  obtain ⟨b, q, hq0, hsupp, hord⟩ := hlin
  set A : PtK3 E := .inl (ξ, η) with hAdef
  set Dd := D - (d : ℤ) • Finsupp.single A 1 with hDd
  have hDdval : ∀ P, P ≠ A → Dd P = D P := fun P hP => by
    simp [hDd, Finsupp.single_apply, Ne.symm hP]
  have hDdA : Dd A = D A - d := by simp [hDd]
  have hDnn : ∀ P, 0 ≤ D P := fun P => hD0 P
  have hsmP := hsm.1
  have hfx : ∀ x, F.map (evalRingHom x) ≠ 0 := fun x => (hFm.map _).ne_zero
  set f := F.map (evalRingHom ξ) with hfdef
  have hmult : ∀ y, evalAt F ξ y = 0 → f.rootMultiplicity y = 1 := fun y hy =>
    le_antisymm (rootMultiplicity_le_one_of_separable hfib y) ((rootMultiplicity_pos (hfx ξ)).2 hy)
  -- orders of `b` and `q` at affine points
  have hfin : ∀ x y, evalAt F x y = 0 → ∃ m o : ℕ, ordAff F (bivOfVec b) x y = m ∧
      ordAff F (Polynomial.C q) x y = o ∧ (m : ℤ) = o + Dd (.inl (x, y)) := by
    intro x y h0
    have ho := ordAff_C F q x y h0 (hsmP x y h0) (hfx x) hq0
    have hh := hord (.inl (x, y)) h0
    simp only [ordP] at hh
    rw [bivOfVec_cstK n hn1 q, ho] at hh
    have hnt : ordAff F (bivOfVec b) x y ≠ ⊤ := fun htop => by
      rw [htop] at hh
      exact WithTop.top_ne_coe (hh.trans (by rw [← Nat.cast_mul]; rfl))
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hnt
    refine ⟨m, q.rootMultiplicity x * (F.map (evalRingHom x)).rootMultiplicity y, hm.symm, by rw [ho, Nat.cast_mul],
      ?_⟩
    rw [← hm] at hh
    have : ((m : ℤ) : WithTop ℤ) = (((q.rootMultiplicity x * (F.map (evalRingHom x)).rootMultiplicity y : ℕ) : ℤ) +
        Dd (.inl (x, y)) : ℤ) := by
      rw [WithTop.coe_add]; exact hh.trans (by rw [← Nat.cast_mul]; rfl)
    exact WithTop.coe_inj.1 this
  -- `q ∣ (x − ξ)ᵈ·b`
  have hdiv : Polynomial.C q ∣ Polynomial.C ((X - Polynomial.C ξ) ^ d) * bivOfVec b := by
    refine dvd_of_ordAff_ge n F hFm hdeg hsmP q hq0 _
      ((natDegree_C_mul_le _ _).trans_lt (natDegree_bivOfVec_lt n hn1 b)) fun x y h0 => ?_
    obtain ⟨m, o, hm, ho, hmo⟩ := hfin x y h0
    rw [ordAff_mul, ordAff_Ct F ξ d x y h0 (hsmP x y h0) (hfx x), hm, ho]
    by_cases hx : x = ξ
    · subst hx
      rw [if_pos rfl, hmult y h0, Nat.cast_one, mul_one]
      have hk : -(d : ℤ) ≤ Dd (.inl (x, y)) := by
        by_cases hy : (.inl (x, y) : PtK3 E) = A
        · rw [hy, hDdA]; have := hDnn A; omega
        · rw [hDdval _ hy]; have := hDnn (.inl (x, y)); omega
      exact_mod_cast (show o ≤ d + m by omega)
    · rw [if_neg hx, zero_add]
      have hk : 0 ≤ Dd (.inl (x, y)) := by
        rw [hDdval _ (fun h => hx (by simp [hAdef] at h; exact h.1))]; exact hDnn _
      exact_mod_cast (show o ≤ m by omega)
  obtain ⟨W, hW⟩ := hdiv
  have hWdeg : W.natDegree < n := by
    rw [← natDegree_C_mul (a := q) (p := W) hq0, ← hW]
    exact (natDegree_C_mul_le _ _).trans_lt (natDegree_bivOfVec_lt n hn1 b)
  set w : Fin n → E[X] := fun k => W.coeff k with hwdef
  have hWw : bivOfVec w = W := by
    ext1 k
    by_cases hk : k < n
    · exact coeff_bivOfVec w ⟨k, hk⟩
    · rw [coeff_bivOfVec_ge w k (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  have hcoef : ∀ k : Fin n, q * w k = (X - Polynomial.C ξ) ^ d * b k := fun k => by
    have := congrArg (fun P => P.coeff k) hW
    simp only [Polynomial.coeff_C_mul, coeff_bivOfVec] at this
    exact this.symm
  -- `W` vanishes to order `d` at the other points over `ξ`
  have hordW : ∀ y, evalAt F ξ y = 0 → y ≠ η → (d : ℕ∞) ≤ ordAff F W ξ y := by
    intro y h0 hy
    obtain ⟨m, o, hm, ho, hmo⟩ := hfin ξ y h0
    have h1 : ordAff F (Polynomial.C q) ξ y + ordAff F W ξ y =
        ordAff F (Polynomial.C ((X - Polynomial.C ξ) ^ d)) ξ y + ordAff F (bivOfVec b) ξ y := by
      rw [← ordAff_mul, ← ordAff_mul, hW]
    rw [ordAff_Ct F ξ d ξ y h0 (hsmP ξ y h0) (hfx ξ), if_pos rfl, hmult y h0, Nat.cast_one, mul_one, hm, ho] at h1
    have hk : 0 ≤ Dd (.inl (ξ, y)) := by
      rw [hDdval _ (fun h => hy (by simp [hAdef] at h; exact h))]; exact hDnn _
    induction h2 : ordAff F W ξ y using ENat.recTopCoe with
    | top => exact le_top
    | coe w' =>
      rw [h2] at h1
      have : o + w' = d + m := by exact_mod_cast h1
      exact_mod_cast (show d ≤ w' by omega)
  -- the weights of `W`
  have hwt' : ∀ k, w k ≠ 0 → (w k).natDegree + k ≤ d := fun k hk =>
    weight_le_of_ordInf' n d F (by rw [← hdeg]; exact hFm.coeff_natDegree) hsep w (fun u hu => by
      have e1 : ordInfDatum (infDatumP n F) (fun k => q * w k) u =
          ordInfDatum (infDatumP n F) (fun k => (X - Polynomial.C ξ) ^ d * b k) u := by
        rw [funext hcoef]
      rw [ordInf_smul n F u hn1, ordInf_smul n F u hn1, ordInf_cstK n F u hn1 q hq0,
        ordInf_cstK n F u hn1 _ (pow_ne_zero _ (X_sub_C_ne_zero ξ)), natDegree_pow, natDegree_X_sub_C,
        mul_one] at e1
      have hb := hord (.inr u) hu
      simp only [ordP] at hb
      rw [ordInf_cstK n F u hn1 q hq0, hDdval _ (by simp [hAdef])] at hb
      rw [hb, add_left_comm] at e1
      have e2 := (WithTop.add_left_inj WithTop.coe_ne_top).1 e1
      rw [e2, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.2 (by have := hDnn (.inr u); omega)) k hk
  have hwtW : WtLe W d := by rw [← hWw]; exact wtLe_bivOfVec w hwt'
  -- Euler at `A`, then `(x − ξ)ᵈ ∣ W`
  have hordA := euler_A hn3 F hsh hFm hdeg ξ η hA hfib d hd hrank W hWdeg hwtW hordW
  have hdiv2 : Polynomial.C ((X - Polynomial.C ξ) ^ d) ∣ W :=
    dvd_of_ordAff_ge n F hFm hdeg hsmP _ (pow_ne_zero _ (X_sub_C_ne_zero ξ)) W hWdeg fun x y h0 => by
      rw [ordAff_Ct F ξ d x y h0 (hsmP x y h0) (hfx x)]
      split_ifs with hx
      · subst hx
        rw [hmult y h0, Nat.cast_one, mul_one]
        by_cases hy : y = η
        · subst hy; exact hordA
        · exact hordW y h0 hy
      · exact bot_le
  obtain ⟨V, hV⟩ := hdiv2
  have hbV : bivOfVec b = Polynomial.C q * V := by
    have h1 : Polynomial.C ((X - Polynomial.C ξ) ^ d) * bivOfVec b =
        Polynomial.C ((X - Polynomial.C ξ) ^ d) * (Polynomial.C q * V) := by rw [hW, hV]; ring
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.2 (pow_ne_zero _ (X_sub_C_ne_zero ξ))) h1
  -- `V` is a constant `c`
  have hVc : ∀ k, V.coeff k ≠ 0 → k = 0 ∧ (V.coeff k).natDegree = 0 := by
    intro k hk
    have hWk : W.coeff k = (X - Polynomial.C ξ) ^ d * V.coeff k := by rw [hV, Polynomial.coeff_C_mul]
    have hWk0 : W.coeff k ≠ 0 := by rw [hWk]; exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero ξ)) hk
    have := hwtW k hWk0
    rw [hWk, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero ξ)) hk, natDegree_pow, natDegree_X_sub_C, mul_one] at this
    omega
  set c := (V.coeff 0).coeff 0 with hcdef
  have hV' : V = Polynomial.C (Polynomial.C c) := by
    ext1 k
    by_cases hk : k = 0
    · subst hk
      rw [coeff_C_zero]
      by_cases h0 : V.coeff 0 = 0
      · rw [h0, hcdef, h0, coeff_zero, map_zero]
      · exact eq_C_of_natDegree_eq_zero (hVc 0 h0).2
    · rw [coeff_C, if_neg hk]
      by_contra h0
      exact hk (hVc k h0).1
  have hbc : b = Risch.G5.cstK n (q * Polynomial.C c) := by
    funext k
    have := coeff_bivOfVec b k
    rw [hbV, hV', Polynomial.coeff_C_mul, coeff_C] at this
    rw [← this, Risch.G5.cstK]
    split_ifs <;> simp
  have hc0 : c ≠ 0 := by
    intro hc
    obtain ⟨m, o, hm, -, -⟩ := hfin ξ η hA
    rw [hbV, hV', hc, map_zero, map_zero, mul_zero] at hm
    simp [ordAff, evalSerL] at hm
  -- `Dd` vanishes
  have hzero : ∀ P, onCurveP n F P → Dd P = 0 := by
    intro P hP
    rcases P with ⟨x, y⟩ | u
    · obtain ⟨m, o, hm, ho, hmo⟩ := hfin x y hP
      have hcc : ordAff F (Polynomial.C (Polynomial.C c)) x y = 0 := by
        rw [ordAff_C F _ x y hP (hsmP x y hP) (hfx x) (by simpa using hc0), rootMultiplicity_C, Nat.cast_zero,
          zero_mul]
      rw [hbV, hV', ordAff_mul, hcc, add_zero, ho] at hm
      have : m = o := by exact_mod_cast hm.symm
      omega
    · have hb := hord (.inr u) hP
      simp only [ordP] at hb
      rw [hbc, ordInf_cstK n F u hn1 _ (mul_ne_zero hq0 (by simpa using hc0)), ordInf_cstK n F u hn1 q hq0,
        natDegree_mul_C hc0] at hb
      rw [← WithTop.coe_add] at hb
      have := WithTop.coe_inj.1 hb
      omega
  ext P
  by_cases hP : onCurveP n F P
  · have := hzero P hP
    simp only [hDd, Finsupp.coe_sub, Pi.sub_apply] at this
    exact sub_eq_zero.1 this
  · have : Dd P = 0 := by by_contra h; exact hP (hsupp P h)
    simp only [hDd, Finsupp.coe_sub, Pi.sub_apply] at this
    exact sub_eq_zero.1 this

end Risch.AlgC.M4.P7
