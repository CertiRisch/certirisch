import Risch.AlgC.M1.ResZeroIff

/-!
# ADR 0054 stage P4 (M1⁰): the run's antiderivatives (M1-D25, M1-S24s)

`antiderOf c cs = h + Σ c_{ji} xⁱ vⱼ` over the power basis (the Hermite witness plus the linear
system's solution), `ratAnti inp = H₀ + ∫ P₀` (the rational part of `g₀`'s Hermite decomposition;
on `S₁⁰` its log part `A₀/D₀` is `0`). `lin_sol_derivP` (M1-S24s): with the run's certificate
accepted and `lin = .sol cs`, the sum differentiates to `g`.
-/

namespace Risch.AlgC.M1

open Risch Risch.GC Risch.GCInt Risch.G5 Polynomial CompPoly
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

/-- A polynomial in `x` as an `AElt` coordinate (constant coefficients in `ℚ[z]`). -/
def aeltPoly (p : PQ) : List PQ := (List.range (p.natDegree + 1)).map fun i => pC (p.coeff i)

/-- The numerators of `h + Σ c_{ji} xⁱ vⱼ` over the power basis: `hₖ·δ + h_d·Σ cₜ wₜₖ`. -/
def antiNs (c : GCert) (cs : List ℚ) (k : ℕ) : PQ :=
  lget c.hw.h.c k * piPow (c.s.fins.map (·.π)) c.lc.dexp + c.hw.h.d *
    ((cs.zip (gIdx c.B.num.length c.lc)).map fun cj => pC cj.1 * lget (wElt c.B.num.length c.s c.lc cj.2).c k).sum

/-- Its denominator `h_d·δ`. -/
def antiDd (c : GCert) : PQ := c.hw.h.d * piPow (c.s.fins.map (·.π)) c.lc.dexp

/-- **M1-D25.** `h + Σ c_{ji} xⁱ vⱼ` over the power basis: `Σₖ (hₖ·δ + h_d·Σ cₜ wₜₖ) yᵏ / (h_d·δ)`. -/
def antiderOf (c : GCert) (cs : List ℚ) : AElt :=
  ⟨(List.range c.B.num.length).map fun k => aeltPoly (antiNs c cs k), aeltPoly (antiDd c)⟩

/-- The rational part's numerator and denominator: `H₀ + ∫P₀ = (H_num + ∫P₀·H_den)/H_den`. -/
def ratNr (inp : AlgInput) : PQ :=
  if h : inp.den = 0 then 0 else
    (Risch.decompose (g0Fn inp h)).1.num + Risch.Poly.antideriv (Risch.decompose (g0Fn inp h)).2.1 *
      (Risch.decompose (g0Fn inp h)).1.den

def ratDr (inp : AlgInput) : PQ :=
  if h : inp.den = 0 then 1 else (Risch.decompose (g0Fn inp h)).1.den

/-- **M1-D25.** The rational part of `g₀ = num₀/den`'s Hermite decomposition: `H₀ + ∫ P₀`. -/
def ratAnti (inp : AlgInput) : AElt := ⟨[aeltPoly (ratNr inp)], aeltPoly (ratDr inp)⟩

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

lemma kx_aeltPoly (R : AlgReal inp Ck L) (ρ : Ck) (p : PQ) : R.kx ρ (aeltPoly p) = R.vx p := by
  rw [AlgReal.kx, aeltPoly, List.length_map, List.length_range, AlgReal.vx,
    eval₂_eq_sum_range' (algebraMap ℚ L) (n := p.natDegree + 1)
      (by rw [← CPolynomial.natDegree_toPoly]; omega)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Finset.mem_range.1 hj),
    Option.map_some, Option.getD_some, cval, pC, CPolynomial.C_toPoly, eval₂_C, CPolynomial.coeff_toPoly]
  simp

/-- `vx` as a ring hom. -/
noncomputable def vxHom (R : AlgReal inp Ck L) : PQ →+* L :=
  (Polynomial.eval₂RingHom (algebraMap ℚ L) R.x).comp (CPolynomial.ringEquiv (R := ℚ)).toRingHom

lemma vxHom_apply (R : AlgReal inp Ck L) (p : PQ) : vxHom R p = R.vx p := rfl

lemma list_sum_finset_comm {α : Type*} (l : List α) (s : Finset ℕ) (f : α → ℕ → L) :
    (l.map fun a => ∑ k ∈ s, f a k).sum = ∑ k ∈ s, (l.map fun a => f a k).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- **The run's antiderivative in a realization** (`δ = 1`: no finite fibre). -/
lemma eval_antiderOf (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (ρ : Ck) (cs : List ℚ)
    (hhd : R.vx (gcertOf inp).hw.h.d ≠ 0) :
    R.eval ρ (antiderOf (gcertOf inp) cs) = (R.toG hS).eVal (gcertOf inp).B (gcertOf inp).hw.h +
      ((cs.zip (gIdx inp.C.n (gcertOf inp).lc)).map fun cj => algebraMap ℚ L cj.1 *
        (R.toG hS).eVal (gcertOf inp).B (wElt inp.C.n (gcertOf inp).s (gcertOf inp).lc cj.2)).sum := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  set G := R.toG hS
  have hB : (gcertOf inp).B = powB inp.C.n := rfl
  have hlenB : (gcertOf inp).B.num.length = inp.C.n := by rw [hB]; simp [powB]
  have hδ : piPow (((gcertOf inp).s.fins).map (·.π)) (gcertOf inp).lc.dexp = 1 := rfl
  have hev : ∀ e : BElt, G.eVal (gcertOf inp).B e = (∑ k ∈ Finset.range inp.C.n, R.vx (lget e.c k) * R.y ^ k) /
      R.vx e.d := fun e => by
    rw [GReal.eVal]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by
      rw [hB]; erw [G.bL_powB k (Finset.mem_range.1 hk)]; rfl
  simp only [AlgReal.eval, antiderOf, antiNs, antiDd, List.length_map, List.length_range, hlenB, hδ, mul_one]
  rw [kx_aeltPoly]
  have hkk : ∀ k ∈ Finset.range inp.C.n, R.kx ρ (((List.range inp.C.n).map fun k =>
      aeltPoly (lget (gcertOf inp).hw.h.c k + (gcertOf inp).hw.h.d *
        ((cs.zip (gIdx inp.C.n (gcertOf inp).lc)).map fun cj => pC cj.1 *
          lget (wElt inp.C.n (gcertOf inp).s (gcertOf inp).lc cj.2).c k).sum)).getD k []) =
      R.vx (lget (gcertOf inp).hw.h.c k) + R.vx (gcertOf inp).hw.h.d *
        ((cs.zip (gIdx inp.C.n (gcertOf inp).lc)).map fun cj => algebraMap ℚ L cj.1 *
          R.vx (lget (wElt inp.C.n (gcertOf inp).s (gcertOf inp).lc cj.2).c k)).sum := by
    intro k hk
    rw [getD_map_range _ _ (Finset.mem_range.1 hk), kx_aeltPoly, ← vxHom_apply, map_add, map_mul,
      map_list_sum, List.map_map]
    congr 2
    congr 1
    refine List.map_congr_left fun cj _ => ?_
    simp only [Function.comp, map_mul, vxHom_apply]
    congr 1
    simp [AlgReal.vx, pC, CPolynomial.C_toPoly]
  rw [Finset.sum_congr rfl fun k hk => by rw [hkk k hk], hev]
  have hw1 : ∀ cj : ℚ × (ℕ × ℕ), (wElt inp.C.n (gcertOf inp).s (gcertOf inp).lc cj.2).d = 1 := fun _ => rfl
  simp only [hev, hw1, show R.vx 1 = 1 by simp [AlgReal.vx], div_one]
  have h1 : ∀ k, (R.vx (lget (gcertOf inp).hw.h.c k) + R.vx (gcertOf inp).hw.h.d *
      ((cs.zip (gIdx inp.C.n (gcertOf inp).lc)).map fun cj => algebraMap ℚ L cj.1 *
        R.vx (lget (wElt inp.C.n (gcertOf inp).s (gcertOf inp).lc cj.2).c k)).sum) * R.y ^ k =
      R.vx (lget (gcertOf inp).hw.h.c k) * R.y ^ k + R.vx (gcertOf inp).hw.h.d *
        ((cs.zip (gIdx inp.C.n (gcertOf inp).lc)).map fun cj => algebraMap ℚ L cj.1 *
          (R.vx (lget (wElt inp.C.n (gcertOf inp).s (gcertOf inp).lc cj.2).c k) * R.y ^ k)).sum := fun k => by
    rw [add_mul, mul_assoc]
    congr 2
    rw [← List.sum_map_mul_right]
    exact congrArg _ (List.map_congr_left fun cj _ => by ring)
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_div, mul_div_cancel_left₀ _ hhd]
  congr 1
  rw [← list_sum_finset_comm]
  exact congrArg List.sum (List.map_congr_left fun cj _ => by rw [Finset.mul_sum])

/-- `decompose`'s log numerator is `0` when its denominator is a constant. -/
lemma decompose_A_zero_of_const (f : Risch.RatFn ℚ) (hc : (Risch.decompose f).2.2.2.natDegree = 0) :
    tp (Risch.decompose f).2.2.1 = 0 := by
  set h := (Risch.RatFn.hermiteReduce f).2
  have hA : tp (h.num - h.num / h.den * h.den) = tp h.num % tp h.den := by
    rw [CPolynomial.toPoly_sub, CPolynomial.toPoly_mul, Risch.Poly.toPoly_div', EuclideanDomain.mod_eq_sub_mul_div]
    ring
  have hD : tp h.den ≠ 0 := Risch.Poly.toPoly_ne_zero h.den_ne_zero
  show tp (h.num - h.num / h.den * h.den) = 0
  rw [hA]
  have hc' : (tp h.den).natDegree = 0 := by rw [← CPolynomial.natDegree_toPoly]; exact hc
  rw [Polynomial.eq_C_of_natDegree_eq_zero hc'] at hD ⊢
  exact EuclideanDomain.mod_eq_zero.2 (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (by
    intro h0; rw [h0, map_zero] at hD; exact hD rfl))).dvd

/-- **No log part for `g₀`** when `g₀ dx` has no residue at any place. -/
lemma g0_log_zero (hS : superM1 inp.C = true) (hd : inp.den ≠ 0) (R : AlgReal inp Ck L)
    (hres : ∀ p : DPlace Ck L, p.res (g0Val R) = 0) :
    R.ψ (algebraMap Ck[X] (RatFunc Ck) ((tp (Risch.decompose (g0Fn inp hd)).2.2.1).map (algebraMap ℚ Ck))) = 0 := by
  classical
  by_cases hc : (Risch.decompose (g0Fn inp hd)).2.2.2.natDegree = 0
  · rw [decompose_A_zero_of_const _ hc, Polynomial.map_zero, map_zero, map_zero]
  obtain ⟨-, hsq, -, hD0, hdeg⟩ := Risch.decompose_spec (g0Fn inp hd)
  obtain ⟨T, hT, hn2, -⟩ := infData_facts hS
  have hD0s : ((tp (Risch.decompose (g0Fn inp hd)).2.2.2).map (algebraMap ℚ Ck)).Separable :=
    separable_map_of_squarefree hsq
  suffices hA : (tp (Risch.decompose (g0Fn inp hd)).2.2.1).map (algebraMap ℚ Ck) = 0 by
    rw [hA, map_zero, map_zero]
  refine eq_zero_of_roots hD0s (fun α hα => ?_) (by rw [natDegree_map, natDegree_map]; exact hdeg hc)
  have hroot := (mem_roots hD0s.ne_zero).1 hα
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq ((tCk (Ck := Ck) T).eval α) (by omega : 0 < inp.C.n)
  obtain ⟨p, D, hφ, hφy, -⟩ := exists_dplace hS R hT α β hβ
  have hsx : p.φ R.x = D.s := by rw [← R.ψ_X, hφ, Hyp.expand_X]
  have hc0 : (p.φ R.x).coeff 0 = α := by
    have h1 := HahnSeries.coeff_eq_zero_of_lt_orderTop (x := D.s - HahnSeries.C α) (i := 0)
      (by rw [D.hse]; exact WithTop.coe_lt_coe.2 (by have := D.he; omega))
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_eq_zero] at h1
    rw [hsx, h1]
  have hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop := by
    rw [hsx]
    have h1 : D.s = HahnSeries.C α + (D.s - HahnSeries.C α) := by ring
    rw [h1]
    refine le_trans (le_min (orderTop_C α) ?_) HahnSeries.min_orderTop_le_orderTop_add
    rw [D.hse]; exact WithTop.coe_le_coe.2 (by have := D.he; omega)
  have hse : (p.φ R.x - HahnSeries.C ((p.φ R.x).coeff 0)).orderTop = (D.e : WithTop ℤ) := by
    rw [hc0, hsx]; exact D.hse
  have he0 : (D.e : Ck) ≠ 0 := by have := D.he; exact_mod_cast (show D.e ≠ 0 by omega)
  have h := hres p
  rw [g0Val_decomp hS hd R, DPlace.res_add, DPlace.res_deriv, zero_add,
    DPlace.res_fin_rat hS R p hT hx D.he hse _ hD0s, hc0, if_pos (show eval α _ = 0 from hroot)] at h
  have hd' : ((tp (Risch.decompose (g0Fn inp hd)).2.2.2).map (algebraMap ℚ Ck)).derivative.eval α ≠ 0 := by
    have := hD0s.aeval_derivative_ne_zero (x := α) (by rw [coe_aeval_eq_eval]; exact hroot)
    rwa [coe_aeval_eq_eval] at this
  rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right hd') with h1 | h1
  · exact absurd h1 he0
  · exact h1

lemma vx_ne_zero_E (hE : checkEis inp.C (eisOf inp.C) = true) (R : AlgReal inp Ck L) {p : PQ} (hp : p ≠ 0) :
    R.vx p ≠ 0 := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ hE⟩
  show (R.toGE hE).vx p ≠ 0
  rw [← (R.toGE hE).toFF_ιA]; exact (_root_.map_ne_zero _).2 (ιA_ne hp)

lemma vx_ne_zero (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) {p : PQ} (hp : p ≠ 0) : R.vx p ≠ 0 :=
  vx_ne_zero_E (checkEis_eisOf _ hS) R hp

/-- `ratAnti` in a realization: `Φ(H₀) + Φ(∫P₀)`. -/
lemma eval_ratAnti (hS : superM1 inp.C = true) (hd : inp.den ≠ 0) (R : AlgReal inp Ck L) (ρ : Ck) :
    R.eval ρ (ratAnti inp) = (R.toG hS).Φ₀ (Risch.decompose (g0Fn inp hd)).1.toRatFunc +
      (R.toG hS).Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) (tp (Risch.Poly.antideriv (Risch.decompose (g0Fn inp hd)).2.1))) := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  set G := R.toG hS
  have hHd : R.vx (Risch.decompose (g0Fn inp hd)).1.den ≠ 0 :=
    vx_ne_zero hS R (Risch.decompose (g0Fn inp hd)).1.den_ne_zero
  have hΦ : ∀ q : PQ, G.Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) (tp q)) = R.vx q := fun q => by
    rw [G.Φ₀_algebraMap]; rfl
  simp only [ratAnti, ratNr, ratDr, dif_neg hd, AlgReal.eval, List.length_singleton, Finset.sum_range_one, pow_zero, mul_one,
    List.getD_cons_zero, kx_aeltPoly]
  rw [Risch.RatFn.toRatFunc_def, map_div₀, hΦ, hΦ, hΦ]
  simp only [← vxHom_apply, map_add, map_mul] at hHd ⊢
  field_simp

/-- **M1-S24s (the `integral` answer is right; the re-review's M-1).** The restatement of GI's
`GReal.lin_sol_deriv` through the entry points: with the run's certificate passing `checkHerm`,
`checkLP` on the run-computed `D∞`, and `checkLinG` with `lin = .sol cs`, the run's concrete
antiderivative, plus `g₀`'s rational integral, differentiates to `g`. -/
theorem lin_sol_derivP {inp : AlgInput} (hS : S10 inp) (Ck L : Type) [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (hh : checkHerm inp.C (powB inp.C.n) (derivOf inp.C) (gcertOf inp).g (gcertOf inp).hw = true)
    (mD : Mults) (hmD : dInf inp.C (gcertOf inp) = some mD)
    (hL : checkLP inp.C (gcertOf inp).s mD (gcertOf inp).lc = true)
    (hlin : checkLinG inp.C.n (gcertOf inp) = true) (cs : List ℚ) (hcs : (gcertOf inp).lin = .sol cs)
    (ρ : Ck) :
    (R.eval ρ (antiderOf (gcertOf inp) cs) + R.eval ρ (ratAnti inp))′ = R.gVal := by
  obtain ⟨hsup, hd, hRF⟩ := hS
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hsup)⟩
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  set G := R.toG hsup
  have hhd : R.vx (gcertOf inp).hw.h.d ≠ 0 := by
    obtain ⟨T, hT, -⟩ := infData_facts hsup
    have : (gcertOf inp).hw.h.d = inp.den := by
      simp [gcertOf_hw, hermOf, hermDen, hT, gOf]
    rw [this]; exact vx_ne_zero hsup R hd
  obtain ⟨hHval, -⟩ := herm_sound (C := (gin inp).C) hh
  have hHL : G.eVal (gcertOf inp).B (gcertOf inp).g =
      (G.eVal (gcertOf inp).B (gcertOf inp).hw.h)′ + G.eVal (gcertOf inp).B (gcertOf inp).hw.r := by
    have := congrArg G.toFF hHval
    rwa [map_add, G.toFF_deriv, G.toFF_val, G.toFF_val, G.toFF_val] at this
  have hsrc : G.eVal (gcertOf inp).B (gcertOf inp).g = R.gVal - g0Val R := by
    rw [show (gcertOf inp).B = powB inp.C.n from rfl, show (gcertOf inp).g = gOf inp from rfl,
      eVal_gOf (low_length_of_superM1 hsup) G, AlgReal.gVal, g0Val]
    rfl
  have hδ : tp (piPow (((gcertOf inp).s.fins).map (·.π)) (gcertOf inp).lc.dexp) ≠ 0 := by
    rw [show (gcertOf inp).s.fins = [] from rfl]
    simp [piPow, CPolynomial.toPoly_one]
  have hsol := G.lin_sol_deriv_of (gcertOf inp) hδ hh cs hcs hlin
  have hup : (R.eval ρ (antiderOf (gcertOf inp) cs))′ = R.gVal - g0Val R := by
    rw [eval_antiderOf hsup R ρ cs hhd, map_add]
    erw [hsol]
    rw [← hHL, hsrc]
  have hlog := g0_log_zero hsup hd R (fun p => by
    have h1 := hRF Ck L R p
    have h2 : p.res (R.gVal - g0Val R) = 0 := by rw [← hup, DPlace.res_deriv]
    have h3 : R.gVal = (R.gVal - g0Val R) + g0Val R := by ring
    rw [h3, DPlace.res_add, h2, zero_add] at h1
    exact h1)
  rw [map_add, hup, eval_ratAnti hsup hd R ρ]
  have hg0 := g0Val_decomp hsup hd R
  rw [hlog, zero_div, add_zero] at hg0
  rw [← hg0]; ring

end Risch.AlgC.M1
