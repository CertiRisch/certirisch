import Risch.AlgC.M1.ResDivFibre
import Risch.AlgC.M2.RB.ResDivK

/-!
# ADR 0058 part B, B3: M1's fibre residue sum without rational residues (for M2-S19K's degree 0)

`fibre_V_sum`: for a factor `π` of the remainder's denominator, `Σ_w Σ_{μ_w(θ)=0} V_w(θ) = 0`, `V_w`
the residue polynomial before reduction (`e·G(α, y₀)·t(α)`; `resPolyAt = V_w mod μ_w`). It is M1's
`fibre_res_sum` (M1e) after its `resAt_eval` step, which alone read the rational-residue hypothesis
`hres`: the rest of the argument (branch places, the bijection with the points over `π`, the power
sums of the `n`-th roots) is copied verbatim.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Polynomial

local notation "tp" => CPolynomial.toPoly

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "mC" => Polynomial.map (algebraMap ℚ Ck)

/-- The residue polynomial before reduction. -/
def vPolyAt (n : ℕ) (hw : HermW) (w : PlaceW) : PQ :=
  pC (w.e : ℚ) * gAtK w.μ w.α (w.ys.headD 0) n hw.r.c * evK w.μ w.α hw.t

/-- `fibre_V_sum` from its inputs (generalized in place, ADR 0060 S3). -/
theorem fibre_V_sum_of (F : FactorDeliverable) {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)]
    {T s t : PQ} (hT : superF inp.C = some T) (hsq : Squarefree (tp T)) (hd1 : 1 ≤ T.natDegree)
    (hbT : s * T + t * CPolynomial.derivative T = 1) (hd : inp.den ≠ 0) (hlen : inp.num.length ≤ inp.C.n)
    (R : AlgReal inp Ck L) (hirr : Irreducible R.fK) (pe : PQ × ℕ) (hpe : pe ∈ factorQ (hermOf inp.C (gOf inp)).r.d) :
    ∑ i : Fin (fibreOf F inp.C pe.1).places.length, ∑ θ ∈ rootsμ Ck (fibreOf F inp.C pe.1) i,
      evθ θ (vPolyAt inp.C.n (hermOf inp.C (gOf inp)) ((fibreOf F inp.C pe.1).places.get i)) = 0 := by
  classical
  have hn2 : 2 ≤ inp.C.n := two_le_n_of_superF hT
  set HW := hermOf inp.C (gOf inp) with hHW
  have hh := checkHerm_hermOf_of hT hsq hd1 (gOf inp) hd
  obtain ⟨hR0, -⟩ := herm_facts hh
  obtain ⟨-, -, hfac⟩ := factorQ_spec _ hR0
  obtain ⟨hπm, hπirr, -⟩ := hfac pe hpe
  have hfw := checkFibre_fibreOf_of F hT hbT pe.1 hπm hπirr
  have hV : ∀ (i : Fin (fibreOf F inp.C pe.1).places.length) (θ : Ck),
      θ ∈ rootsμ Ck (fibreOf F inp.C pe.1) i →
      evθ θ (vPolyAt inp.C.n HW ((fibreOf F inp.C pe.1).places.get i)) =
        (((fibreOf F inp.C pe.1).places.get i).e : Ck) *
          gAt (algebraMap ℚ Ck) inp.C.n (fun k => tp (lget HW.r.c k))
            (evθ θ ((fibreOf F inp.C pe.1).places.get i).α)
            (evθ θ (lget ((fibreOf F inp.C pe.1).places.get i).ys 0)) *
          (mC (tp HW.t)).eval (evθ θ ((fibreOf F inp.C pe.1).places.get i).α) := by
    intro i θ hθ
    have pc := placeCheck_get hfw i
    have hμm := monic_of_checkIrrQZ pc.μIrr
    have hθr := mem_rootsμ hfw hθ
    rw [vPolyAt, evθ_mul, evθ_mul, evθ_pC, eval_gAtK hμm hθr, eval_evK hμm hθr, headD_eq_lget,
      map_natCast]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun θ hθ => hV i θ hθ]
  set FW := fibreOf F inp.C pe.1 with hFW
  have hys : ∀ i : Fin FW.places.length, 0 < (FW.places.get i).ys.length := fun i => by
    have hmem : FW.places.get i ∈ FW.places := List.get_mem _ _
    have := (fibreOfN_prec_of F inp.C hn2 pe.1 2 le_rfl (FW.places.get i) hmem).1
    omega
  have hpt : ∀ i θ, θ ∈ rootsμ Ck FW i →
      (mC (tp pe.1)).eval (evθ θ (FW.places.get i).α) = 0 ∧
        evθ θ (lget (FW.places.get i).ys 0) ^ inp.C.n = (tCk (Ck := Ck) T).eval (evθ θ (FW.places.get i).α) := by
    intro i θ hθ
    obtain ⟨h1, h2⟩ := witness_point_of hT FW hfw i (hys i) θ (mem_rootsμ hfw hθ)
    have hπeq : FW.π = pe.1 := fibreOf_π F _ _
    rw [hπeq] at h1
    exact ⟨by rw [eval_map]; exact h1, by rw [h2, tCk, eval_map]⟩
  have hDroot : ∀ α : Ck, (mC (tp pe.1)).eval α = 0 → (mC (tp HW.r.d)).eval α = 0 := by
    intro α hα
    obtain ⟨c, hc⟩ := pi_dvd_factorQ hR0 hpe
    rw [hc, Polynomial.map_mul, eval_mul, hα, zero_mul]
  rw [Finset.sum_sigma']
  by_cases hπT : tp pe.1 ∣ tp T
  · -- branch places: `β = 0` and `c₀(α) = 0`
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_sigma] at hx
    obtain ⟨hα, hβ⟩ := hpt x.1 x.2 hx.2
    have hTα : (tCk (Ck := Ck) T).eval (evθ x.2 (FW.places.get x.1).α) = 0 := by
      obtain ⟨c, hc⟩ := hπT
      rw [tCk, hc, Polynomial.map_mul, eval_mul, hα, zero_mul]
    rw [hTα] at hβ
    have hβ0 := pow_eq_zero_iff (by omega : inp.C.n ≠ 0) |>.1 hβ
    have hgat : gAt (algebraMap ℚ Ck) inp.C.n (fun k => tp (lget HW.r.c k)) (evθ x.2 (FW.places.get x.1).α)
        (evθ x.2 (lget (FW.places.get x.1).ys 0)) = 0 := by
      rw [gAt, hβ0, Finset.sum_eq_single 0]
      · rw [pow_zero, mul_one]; exact c0_root_of hT hsq hd1 hd hlen R hirr _ (hDroot _ hα)
      · intro k _ hk; rw [zero_pow hk, mul_zero]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    rw [hgat, mul_zero, zero_mul]
  · -- unramified: the pairs `(w, θ)` are the points `(α, β)`
    have hTα : ∀ α : Ck, (mC (tp pe.1)).eval α = 0 → (tCk (Ck := Ck) T).eval α ≠ 0 := by
      intro α hα hT0
      apply hπT
      have hmin : tp pe.1 = minpoly ℚ α :=
        minpoly.eq_of_irreducible_of_monic hπirr (by rw [aeval_def, eval₂_eq_eval_map]; exact hα)
          (by show (tp pe.1).leadingCoeff = 1; rw [← CPolynomial.leadingCoeff_toPoly]; exact hπm)
      rw [hmin]
      exact minpoly.dvd ℚ α (by rw [aeval_def, eval₂_eq_eval_map]; exact hT0)
    set rπ := (mC (tp pe.1)).roots.toFinset with hrπ
    set Pts := rπ.sigma fun α => (nthRoots inp.C.n ((tCk (Ck := Ck) T).eval α)).toFinset with hPts
    set Dom := (Finset.univ : Finset (Fin FW.places.length)).sigma (rootsμ Ck FW) with hDom
    let f : (Σ _ : Fin FW.places.length, Ck) → (Σ _ : Ck, Ck) := fun x =>
      ⟨evθ x.2 (FW.places.get x.1).α, evθ x.2 (lget (FW.places.get x.1).ys 0)⟩
    have hπ0 : mC (tp pe.1) ≠ 0 := (Polynomial.map_ne_zero hπirr.ne_zero)
    have hmaps : ∀ x ∈ Dom, f x ∈ Pts := by
      intro x hx
      rw [Finset.mem_sigma] at hx
      obtain ⟨hα, hβ⟩ := hpt x.1 x.2 hx.2
      rw [Finset.mem_sigma, Multiset.mem_toFinset, mem_roots hπ0, Multiset.mem_toFinset,
        mem_nthRoots (by omega)]
      exact ⟨hα, hβ⟩
    have hsurj : ∀ y ∈ Pts, ∃ x ∈ Dom, f x = y := by
      rintro ⟨y1, y2⟩ hy
      rw [Finset.mem_sigma, Multiset.mem_toFinset, mem_roots hπ0, Multiset.mem_toFinset,
        mem_nthRoots (by omega)] at hy
      obtain ⟨i, θ, hθ, hα, hβ⟩ := exists_witness_of_point_of F hT hsq hd1 hbT R hirr pe.1 hπm hπirr y1 y2 hy.1 hy.2
      exact ⟨⟨i, θ⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, hθ⟩, Sigma.ext hα (heq_of_eq hβ)⟩
    -- the counts
    obtain ⟨hπnd, hπcard⟩ := roots_irr (Ck := Ck) hπirr
    have hcardP : Pts.card = pe.1.natDegree * inp.C.n := by
      rw [hPts, Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => inp.C.n) fun α hα => ?_]
      · rw [Finset.sum_const, smul_eq_mul, hrπ, Multiset.toFinset_card_of_nodup hπnd, hπcard]
      · rw [Multiset.mem_toFinset, mem_roots hπ0] at hα
        rw [Multiset.toFinset_card_of_nodup (nthRoots_facts (by omega) (hTα α hα)).1,
          (nthRoots_facts (by omega) (hTα α hα)).2]
    have hcardD : Dom.card = ∑ i : Fin FW.places.length, (FW.places.get i).μ.natDegree := by
      rw [hDom, Finset.card_sigma]; exact Finset.sum_congr rfl fun i _ => card_rootsμ hfw i
    have hle := Finset.card_le_card_of_surjOn f (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hsurj y hy; exact ⟨x, hx, rfl⟩)
    have hfs := fibre_sum hfw
    rw [show FW.π = pe.1 from fibreOf_π F _ _] at hfs
    have hμpos : ∀ i : Fin FW.places.length, 1 ≤ (FW.places.get i).μ.natDegree := fun i => by
      have pc := placeCheck_get hfw i
      rw [CPolynomial.natDegree_toPoly]
      exact Polynomial.natDegree_pos_iff_degree_pos.2
        (Polynomial.degree_pos_of_irreducible (irreducible_of_checkIrrQZ _ _ _ pc.μIrr))
    have hle2 : ∀ i ∈ (Finset.univ : Finset (Fin FW.places.length)),
        (FW.places.get i).μ.natDegree ≤ (FW.places.get i).e * (FW.places.get i).μ.natDegree := by
      intro i _
      have := (placeCheck_get hfw i).e_pos
      nlinarith
    have heqsum : ∑ i : Fin FW.places.length, (FW.places.get i).μ.natDegree =
        ∑ i : Fin FW.places.length, (FW.places.get i).e * (FW.places.get i).μ.natDegree := by
      have h1 := Finset.sum_le_sum hle2
      rw [hfs] at h1
      rw [hcardP, hcardD] at hle
      rw [hfs]
      have : inp.C.n * pe.1.natDegree = pe.1.natDegree * inp.C.n := mul_comm _ _
      omega
    have he1 : ∀ i : Fin FW.places.length, (FW.places.get i).e = 1 := by
      intro i
      have := (Finset.sum_eq_sum_iff_of_le hle2).1 heqsum i (Finset.mem_univ _)
      have hp := hμpos i
      have : (FW.places.get i).e * (FW.places.get i).μ.natDegree = 1 * (FW.places.get i).μ.natDegree := by
        rw [one_mul]; exact this.symm
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    have hcardle : Dom.card ≤ Pts.card := by
      rw [hcardD, hcardP, heqsum, hfs, mul_comm]
    have hinj : Set.InjOn f Dom := fun a ha b hb hab =>
      Finset.inj_on_of_surj_on_of_card_le (fun x _ => f x) hmaps
        (fun y hy => by obtain ⟨x, hx, hfx⟩ := hsurj y hy; exact ⟨x, hx, hfx⟩) hcardle ha hb hab
    rw [Finset.sum_nbij f hmaps hinj (fun y hy => by obtain ⟨x, hx, hfx⟩ := hsurj y hy; exact ⟨x, hx, hfx⟩)
      (g := fun y => gAt (algebraMap ℚ Ck) inp.C.n (fun k => tp (lget HW.r.c k)) y.1 y.2 *
        (mC (tp HW.t)).eval y.1) (fun x _ => by simp only [f, he1 x.1, Nat.cast_one, one_mul])]
    rw [hPts, Finset.sum_sigma]
    refine Finset.sum_eq_zero fun α hα => ?_
    rw [Multiset.mem_toFinset, mem_roots hπ0] at hα
    obtain ⟨hnd, -⟩ := nthRoots_facts (Ck := Ck) (by omega : 0 < inp.C.n) (hTα α hα)
    dsimp only
    rw [← Finset.sum_mul]
    convert zero_mul _
    simp only [gAt]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [← Finset.mul_sum, sum_toFinset_nodup hnd]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [c0_root_of hT hsq hd1 hd hlen R hirr α (hDroot α hα), zero_mul]
    · rw [sum_nthRoots_pow hk1 (Finset.mem_range.1 hk) (hTα α hα), mul_zero]

theorem fibre_V_sum (F : FactorDeliverable) {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)]
    (hS : superM1 inp.C = true) (hd : inp.den ≠ 0) (hlen : inp.num.length ≤ inp.C.n)
    (R : AlgReal inp Ck L) (pe : PQ × ℕ) (hpe : pe ∈ factorQ (hermOf inp.C (gOf inp)).r.d) :
    ∑ i : Fin (fibreOf F inp.C pe.1).places.length, ∑ θ ∈ rootsμ Ck (fibreOf F inp.C pe.1) i,
      evθ θ (vPolyAt inp.C.n (hermOf inp.C (gOf inp)) ((fibreOf F inp.C pe.1).places.get i)) = 0 := by
  obtain ⟨T, s, t, hT, hsq, hd1, hbez⟩ := superM1_in hS
  exact fibre_V_sum_of F hT hsq hd1 hbez hd hlen R (R.fK_irreducible hS) pe hpe

end Risch.AlgC.M1
