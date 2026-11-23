import Risch.AlgC.M1.Ram

/-!
# ADR 0054 stage M1c: the fibres pass `checkFibre` (towards M1-S5)

`checkFibre_of_parts`: a fibre `⟨π, ws, sepsOf cs⟩` passes when every place passes with
`deg π ∣ deg μ`, `Σ eᵢ·deg μᵢ/deg π = n`, and each pair `i < j` has its separator condition
(`sepOK`, `checkFibre`'s own). For unramified places the separator condition is read from the
values `Σₖ uₖ(A)·Bᵏ` at the two places (`sepOK_unram`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Polynomial

local notation "tp" => CPolynomial.toPoly

/-- `checkFibre`'s separator condition for the pair `(wi, wj)` and the element `u`. -/
def sepOK (C : Curve) (B : OrderBasis) (wi wj : PlaceW) (u : List PQ) : Bool :=
  let Ti := max (wi.M + 1) (wi.ys.length + 1)
  let Tj := max (wj.M + 1) (wj.ys.length + 1)
  let (ni, di) := wi.elemSeries C B Ti u
  let (nj, dj) := wj.elemSeries C B Tj u
  let oi := sord wi.μ Ti di
  let oj := sord wj.μ Tj dj
  oi + 1 < wi.ys.length && sord wi.μ Ti ni > oi &&
  oj < wj.ys.length && sord wj.μ Tj nj == oj

lemma zip_self_map {α β : Type*} (f : α → β) : ∀ l : List α, l.zip (l.map f) = l.map fun a => (a, f a)
  | [] => rfl
  | a :: l => by simp [zip_self_map f l]

lemma length_sepsOf (cs : List (List PQ)) : (sepsOf cs).length = (fibrePairs cs.length).length := by
  simp [sepsOf, fibrePairs]

/-- **A fibre from its parts.** -/
theorem checkFibre_of_parts (C : Curve) (B : OrderBasis) (π : PQ) (ws : List PlaceW)
    (cs : List (List PQ)) (hlen : cs.length = ws.length)
    (hpl : ∀ w ∈ ws, checkPlace C B π w = true ∧ w.μ.natDegree % π.natDegree = 0)
    (hsum : (ws.map fun w => w.e * (w.μ.natDegree / π.natDegree)).sum = C.n)
    (hsep : ∀ i j, i < j → j < ws.length → sepOK C B (ws.getD i default) (ws.getD j default) (cs.getD i []) = true) :
    checkFibre C B ⟨π, ws, sepsOf cs⟩ = true := by
  simp only [checkFibre, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨⟨fun w hw => ?_, hsum⟩, ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := hpl w hw
    simp [h1, h2]
  · rw [length_sepsOf, hlen]; rfl
  · intro x hx
    have hsepdef : sepsOf cs = (fibrePairs ws.length).map fun ij => cs.getD ij.1 [] := by
      rw [← hlen]; rfl
    rw [show (List.range ws.length).flatMap (fun i => ((List.range ws.length).filter (i < ·)).map fun j => (i, j)) =
      fibrePairs ws.length from rfl, hsepdef, zip_self_map] at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2⟩ := mem_fibrePairs hp
    have := hsep p.1 p.2 h1 h2
    simpa [sepOK] using this

/-- **The ramified fibre passes.** -/
theorem checkFibre_ramN {C : Curve} {T : PQ} (hT : superF C = some T) (π : PQ) (N : ℕ) (hN : 2 ≤ N)
    (hπ : π.leadingCoeff = 1) (hπirr : Irreducible (tp π))
    (hπT : ev π T = 0) (hT' : ev π (CPolynomial.derivative T) ≠ 0) :
    checkFibre C (powB C.n) ⟨π, [ramW C T π N], []⟩ = true := by
  have hdeg : 0 < π.natDegree := by
    rw [CPolynomial.natDegree_toPoly]; exact hπirr.natDegree_pos
  have h := checkFibre_of_parts C (powB C.n) π [ramW C T π N] [[]] rfl
    (fun w hw => by
      rw [List.mem_singleton.1 hw]
      exact ⟨checkPlace_ramWN hT π N hN hπ hπirr hπT hT', by show π.natDegree % π.natDegree = 0; simp⟩)
    (by show C.n * (π.natDegree / π.natDegree) + 0 = C.n; rw [Nat.div_self hdeg]; simp)
    (fun i j hij hj => absurd hj (by simp; omega))
  exact h

/-- **The ramified fibre passes** (default precision). -/
theorem checkFibre_ram {C : Curve} {T : PQ} (hT : superF C = some T) (π : PQ)
    (hπ : π.leadingCoeff = 1) (hπirr : Irreducible (tp π))
    (hπT : ev π T = 0) (hT' : ev π (CPolynomial.derivative T) ≠ 0) :
    checkFibre C (powB C.n) ⟨π, [ramW C T π], []⟩ = true :=
  checkFibre_ramN hT π 2 le_rfl hπ hπirr hπT hT'

variable {μ : PQ}

lemma constCoeff_aeval (x : PowerSeries (Kμ μ)) (p : ℚ[X]) :
    PowerSeries.constantCoeff (Polynomial.aeval x p) = Polynomial.aeval (PowerSeries.constantCoeff x) p := by
  have hq : ∀ q : ℚ, PowerSeries.constantCoeff (algebraMap ℚ (PowerSeries (Kμ μ)) q) = algebraMap ℚ (Kμ μ) q :=
    fun q => RingHom.congr_fun (Subsingleton.elim ((PowerSeries.constantCoeff).comp (algebraMap ℚ (PowerSeries (Kμ μ))))
      (algebraMap ℚ (Kμ μ))) q
  induction p using Polynomial.induction_on with
  | C q => simp [hq]
  | add p q hp hq' => simp [hp, hq']
  | monomial k q _ => simp [map_mul, map_pow, hq]

/-- The value of an element `Σₖ uₖ(x) yᵏ` at an unramified place. -/
noncomputable def unramVal (n : ℕ) (A B : Kμ μ) (u : List PQ) : Kμ μ :=
  ∑ k ∈ Finset.range n, Polynomial.aeval A (tp (lget u k)) * B ^ k

/-- The readings of an element at an unramified place (power basis, `T = N + 1`). -/
lemma unram_readings {C : Curve} (T π A B : PQ) (rg : List PQ) (N : ℕ) (hN : 2 ≤ N) (hμm : (tp μ).Monic)
    (hirr : Irreducible (tp μ)) (u : List PQ) :
    sord μ (N + 1) ((unramW C T π μ A B rg N).elemSeries C (powB C.n) (N + 1) u).2 = 0 ∧
    (unramVal C.n (ev μ A) (ev μ B) u = 0 →
      1 ≤ sord μ (N + 1) ((unramW C T π μ A B rg N).elemSeries C (powB C.n) (N + 1) u).1) ∧
    (unramVal C.n (ev μ A) (ev μ B) u ≠ 0 →
      sord μ (N + 1) ((unramW C T π μ A B rg N).elemSeries C (powB C.n) (N + 1) u).1 = 0) := by
  have : Fact (Irreducible (tp μ)) := ⟨hirr⟩
  set w := unramW C T π μ A B rg N with hw
  have hden : Approx μ (N + 1) (w.elemSeries C (powB C.n) (N + 1) u).2 1 := by
    have h := approx_elem_den (C := C) (B := powB C.n) (w := w) hμm (N + 1) u
    rwa [denExcept_powB, CPolynomial.toPoly_one, map_one] at h
  have hnum : Approx μ N (w.elemSeries C (powB C.n) (N + 1) u).1 (∑ i ∈ Finset.range C.n,
      Polynomial.aeval (xPS w) (tp (lget u i)) * yPS w ^ i) := by
    have h := approx_elem_num (C := C) (B := powB C.n) (w := w) hμm (N := N) (T := N + 1) (by omega)
      (Y := yPS w) (fun k _ => by rw [yPS, PowerSeries.coeff_mk]) u
    rwa [Finset.sum_congr rfl fun i hi => by rw [lget_numPolyL_powB _ _ _ (Finset.mem_range.1 hi)]] at h
  have hx0 : PowerSeries.constantCoeff (xPS w) = ev μ A := by
    show PowerSeries.constantCoeff (PowerSeries.C (ev μ (A % μ)) + PowerSeries.C (ev μ (1 : PQ)) *
      (PowerSeries.X : PowerSeries (Kμ μ)) ^ 1) = ev μ A
    rw [map_add, PowerSeries.constantCoeff_C, map_mul, pow_one, PowerSeries.constantCoeff_X, mul_zero,
      add_zero, ev_mod hμm]
  have hy0 : PowerSeries.constantCoeff (yPS w) = ev μ B := by
    rw [yPS, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    show ev μ (lget ((rootSer μ C.n B (lget (taylorT μ T A 1 1 (N + 2))) (N + 1)).take N) 0) = ev μ B
    rw [show lget ((rootSer μ C.n B (lget (taylorT μ T A 1 1 (N + 2))) (N + 1)).take N) 0 =
      lget (rootSer μ C.n B (lget (taylorT μ T A 1 1 (N + 2))) (N + 1)) 0 by
        simp [lget, List.getD_eq_getElem?_getD, List.getElem?_take, show 0 < N by omega]]
    rw [lget_rootSer _ _ _ (by omega), rsC_zero, ev_mod hμm]
  have hval : PowerSeries.coeff 0 (∑ i ∈ Finset.range C.n,
      Polynomial.aeval (xPS w) (tp (lget u i)) * yPS w ^ i) = unramVal C.n (ev μ A) (ev μ B) u := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum, unramVal]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]; erw [constCoeff_aeval]; rw [hx0, hy0]
  refine ⟨sord_eq_of_coeff hμm hden (fun j hj => absurd hj (Nat.not_lt_zero _)) (by simp) (by omega) (by omega),
    fun h0 => le_sord_of_coeff hμm hnum (fun j hj => ?_) (by omega) (by omega),
    fun h0 => sord_eq_of_coeff hμm hnum (fun j hj => absurd hj (Nat.not_lt_zero _)) (by rw [hval]; exact h0)
      (by omega) (by omega)⟩
  obtain rfl : j = 0 := by omega
  rw [hval, h0]

/-- **The separator condition at two unramified places**, from the values there. -/
lemma sepOK_unramN {C : Curve} (T π : PQ) {μi Ai Bi μj Aj Bj : PQ} (rgi rgj : List PQ) (N : ℕ) (hN : 2 ≤ N)
    (hμi : (tp μi).Monic) (hμii : Irreducible (tp μi)) (hμj : (tp μj).Monic) (hμji : Irreducible (tp μj))
    (u : List PQ) (hvi : unramVal C.n (ev μi Ai) (ev μi Bi) u = 0)
    (hvj : unramVal C.n (ev μj Aj) (ev μj Bj) u ≠ 0) :
    sepOK C (powB C.n) (unramW C T π μi Ai Bi rgi N) (unramW C T π μj Aj Bj rgj N) u = true := by
  have hTi : ∀ (μ A B : PQ) (rg : List PQ),
      max ((unramW C T π μ A B rg N).M + 1) ((unramW C T π μ A B rg N).ys.length + 1) = N + 1 := by
    intro μ A B rg; simp [length_rootSer]
  have hli : ∀ (μ A B : PQ) (rg : List PQ), (unramW C T π μ A B rg N).ys.length = N := by
    intro μ A B rg; simp [unramW, length_rootSer]
  obtain ⟨hdi, hni, -⟩ := unram_readings (C := C) T π Ai Bi rgi N hN hμi hμii u
  obtain ⟨hdj, -, hnj⟩ := unram_readings (C := C) T π Aj Bj rgj N hN hμj hμji u
  dsimp only [sepOK]
  rw [hTi, hTi, hli, hli, hdi, hdj, hnj hvj]
  have := hni hvi
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨by omega, this⟩, by omega⟩, trivial⟩


lemma sepOK_unram {C : Curve} (T π : PQ) {μi Ai Bi μj Aj Bj : PQ} (rgi rgj : List PQ)
    (hμi : (tp μi).Monic) (hμii : Irreducible (tp μi)) (hμj : (tp μj).Monic) (hμji : Irreducible (tp μj))
    (u : List PQ) (hvi : unramVal C.n (ev μi Ai) (ev μi Bi) u = 0)
    (hvj : unramVal C.n (ev μj Aj) (ev μj Bj) u ≠ 0) :
    sepOK C (powB C.n) (unramW C T π μi Ai Bi rgi) (unramW C T π μj Aj Bj rgj) u = true :=
  sepOK_unramN T π rgi rgj 2 le_rfl hμi hμii hμj hμji u hvi hvj
end Risch.AlgC.M1
