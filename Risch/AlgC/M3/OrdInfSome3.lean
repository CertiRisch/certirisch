import Risch.AlgC.M3.OrdInfExact3

/-!
# ADR 0060 §11as: an `ordInf` reading is exact whenever there is one

`ordInf_exact3` shows that `ordInf` *returns* the exact order once the precision is large enough. The converse
direction holds at **any** precision: `ordInf` reads `sord` of the numerator's series, whose coefficients below
`#ys` are exact (`approx_numP`), so a reading `some d` (`sord < #ys`) is the first nonzero coefficient of the true
series, and `d` is the exact order. A too-short precision can only make `ordInf` answer `none`, never a wrong
order. This is what the precision search (`precS3`) needs: it accepts a precision once every reading is present.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain Risch.AlgC.M2

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
  {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : Risch.GC.K.WSuppK K W}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- A nonzero valuation pinned between `exp (−d − 1)` (exclusive) and `exp (−d)` is `exp (−d)`. -/
lemma eq_exp_of_bounds {x : WithZero (Multiplicative ℤ)} (d : ℤ) (hx : x ≠ 0)
    (h1 : x ≤ WithZero.exp (-d)) (h2 : ¬ x ≤ WithZero.exp (-(d + 1))) : x = WithZero.exp (-d) := by
  rw [← WithZero.exp_log hx] at h1 h2 ⊢
  rw [WithZero.exp_le_exp] at h1 h2
  congr 1; omega

set_option maxHeartbeats 800000 in
/-- **A reading is exact** (any precision): if `ordInf` reads `some d` at a listed place at infinity, `d` is the
order of `vecL u / δ` there. -/
theorem ordInf_some_exact3 (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    {mcB : MaxCert K} (hmax : Risch.GC.K.BasisFacts C (powBK C.n) mcB) (hn0 : 0 < C.n)
    (i : ℕ) (hi : i < s.inf.places.length) (δ : Poly K) (hδ : tp δ ≠ 0) (u : List (Poly K))
    (hu0 : Risch.GC.K.vecL (powBK C.n) C u ≠ 0) {d : ℤ}
    (h : Risch.GC.K.ordInf C (powBK C.n) δ (s.inf.places[i]) u = some d) :
    ∀ w : Risch.GC.K.InfPlace C, Risch.GC.K.PlaceIs C.atInf (s.inf.places[i]) w.1.asIdeal →
      Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL (powBK C.n) C u / ιA (tp δ)) = WithZero.exp (-d) := by
  have pc : Risch.GC.K.PlaceCheck S C.atInf Bi pXK (s.inf.places[i]) := by
    have := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hs.fibInf).1 _ (List.getElem_mem hi))
    rwa [hs.piInf] at this
  have : Fact (Irreducible (tp (s.inf.places[i]).μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hμm : (tp (s.inf.places[i]).μ).Monic := Risch.GC.K.monic_of_lc pc.μlc
  obtain ⟨w, ε, hε, -, huniq, hbr⟩ :=
    Risch.GC.K.val_bridge_inf_of C Bi mci hs.inf s.inf hs.piInf hs.fibInf ⟨i, hi⟩
  have hε' : Risch.GC.K.IsExpansion C.atInf (s.inf.places[i]) (RingEquiv.refl _) ε := hε
  have hQeq : δ * denExcept (powBK C.n) C.n C.n = δ := by rw [Risch.GC.K.denExcept_powB, mul_one]
  have hQ : tp (δ * denExcept (powBK C.n) C.n C.n) ≠ 0 := by rw [hQeq]; exact hδ
  have hQ0 := Risch.GC.K.coeff_zero_recip _ hQ
  have hlu : ∀ i < C.n, lget (colN (u.map fun c => [c]) C.n 0) i = lget u i := by
    intro i hi
    simp only [colN, lget, mget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    cases h : u[i]? <;> simp
  have hb : (xF C) ^ (([0] : List ℤ).getD 0 0) * (Risch.GC.K.vecL (powBK C.n) C (colN (u.map fun c => [c]) C.n 0) /
      ιA (tp δ)) = Risch.GC.K.vecL (powBK C.n) C u / ιA (tp δ) := by
    rw [List.getD_cons_zero, zpow_zero, one_mul, Risch.GC.K.vecL_powB, Risch.GC.K.vecL_powB]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hlu i (Finset.mem_range.1 hi)]
  have hid := Risch.GC.K.phiInf_basis C hmax (u.map fun c => [c]) δ hδ [0] 0 hn0
  rw [hb] at hid
  have hmul : ε (Risch.GC.K.phiInf C (Risch.GC.K.vecL (powBK C.n) C u / ιA (tp δ))) *
      (ε (xF C.atInf) ^ (Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).1 *
        ε (algebraMap (Polynomial K) (FF C.atInf) (tp (recip (δ * denExcept (powBK C.n) C.n C.n)
          (δ * denExcept (powBK C.n) C.n C.n).natDegree)))) =
      HahnSeries.ofPowerSeries ℤ _ (Risch.GC.K.numP hε'
        ((Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).2.getD 0 [])) := by
    rw [← map_zpow₀, ← map_mul, ← map_mul, ← mul_assoc, hid]
    exact Risch.GC.K.eps_vecL_powB hε' _
  set Sx := (Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).1 with hSdef
  have hden := Risch.GC.K.orderTop_den hε' pc Sx _ hQ0
  set P := Risch.GC.K.numP hε' ((Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).2.getD 0 [])
  -- the reading
  set T := max ((s.inf.places[i]).M + 1) ((s.inf.places[i]).ys.length + 1)
  set ser := ((s.inf.places[i]).elemSeries C.atInf (powBK C.n) T
    ((Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).2.getD 0 [])).1
  set k := sord (s.inf.places[i]).μ (s.inf.places[i]).ys.length ser with hk
  have hread : (if k < (s.inf.places[i]).ys.length then some ((k : ℤ) - (s.inf.places[i]).e * Sx) else none) =
      some d := by
    simp only [Risch.GC.K.ordInf] at h; rw [← hSdef] at h; exact h
  have hkN : k < (s.inf.places[i]).ys.length := by
    by_contra hc; rw [if_neg hc] at hread; exact absurd hread (by simp)
  rw [if_pos hkN, Option.some.injEq] at hread
  -- the true series: zero below `k`, nonzero at `k`
  have hS := Risch.GC.K.approx_numP hμm hε' (T := T) (by omega)
    ((Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).2.getD 0 [])
  obtain ⟨h0, h1⟩ := Risch.GC.K.sord_approx hμm hS (T := (s.inf.places[i]).ys.length)
  have hPk : PowerSeries.coeff k P ≠ 0 := h1 hkN hkN
  have hordP : (HahnSeries.ofPowerSeries ℤ _ P).orderTop = ((k : ℤ) : WithTop ℤ) := by
    refine HahnSeries.orderTop_eq_of_le ?_ fun g hg => ?_
    · rw [HahnSeries.mem_support, Risch.GC.K.coeff_ofPS_nat]; exact hPk
    · rw [HahnSeries.mem_support] at hg
      by_contra hlt; push_neg at hlt
      rcases lt_or_ge g 0 with hneg | hnn
      · exact hg (Risch.GC.K.coeff_ofPS_neg P hneg)
      · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hnn
        rw [Risch.GC.K.coeff_ofPS_nat] at hg
        have hj : j < k := by exact_mod_cast hlt
        exact hg (h0 j hj (lt_trans hj hkN))
  -- the order of `b`
  have hordb : (ε (Risch.GC.K.phiInf C (Risch.GC.K.vecL (powBK C.n) C u / ιA (tp δ)))).orderTop =
      (d : WithTop ℤ) := by
    have := congrArg HahnSeries.orderTop hmul
    rw [HahnSeries.orderTop_mul, hden, hordP] at this
    cases ho : (ε (Risch.GC.K.phiInf C (Risch.GC.K.vecL (powBK C.n) C u / ιA (tp δ)))).orderTop with
    | top => rw [ho] at this; simp at this
    | coe o =>
      rw [ho, ← WithTop.coe_add, WithTop.coe_inj] at this
      rw [WithTop.coe_inj]; omega
  intro w' hw'
  rw [(huniq w').1 hw']
  have hne : Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL (powBK C.n) C u / ιA (tp δ)) ≠ 0 := by
    have hz : Risch.GC.K.vecL (powBK C.n) C u / ιA (tp δ) ≠ 0 :=
      div_ne_zero hu0 fun h0 => hδ (Risch.GC.K.algebraMap_injective C (h0.trans (map_zero _).symm))
    exact (Valuation.ne_zero_iff _).2 (by
      show Risch.GC.K.phiInf C _ ≠ 0
      exact (RingEquiv.map_ne_zero_iff _).2 hz)
  refine eq_exp_of_bounds d hne ((hbr _ _).2 (by rw [hordb]; simp)) fun hle => ?_
  have := (hbr _ _).1 hle
  rw [hordb, WithTop.coe_le_coe] at this
  omega

end Risch.AlgC.M3
