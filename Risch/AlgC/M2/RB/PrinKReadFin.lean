import Risch.AlgC.M2.RB.PrinKLin
import Risch.GC.K.PrinComplete
import Risch.AlgC.M1.PrinPrec
import Risch.AlgC.M1.PrinReadFin

/-!
# ADR 0058 part B, B3: `ordFin` is exact at a listed finite place (M2-S11K completeness)

Milestone 1's `PrinReadFin` (and `PrinPrec`'s order lemmas) over `K`, mixed: the place from
`SuppFacts` in any basis `B` (`val_bridge_of`), the reading in `powBK`. For `u` with
`vecL u = δ·z`, `δ = Π πⱼ^{aⱼ}`, `z` of exact order `d` at the place, `ordFin` returns `d` under
`precPK`'s bounds `e·aₖ + d < N′`, `e·aₖ + e ≤ N′` (`ordFin_exactK`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {S : IrrCertSystem K W}

section Orders
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {π : Poly K}
  {w : Risch.GC.K.PlaceWK K W}

omit [CharZero K] in
variable [PerfectField K] [Algebra.IsSeparable (RatFunc K) (FF C)] in
/-- `ρ(π)` has order `e` at a checked place over `π`. -/
lemma order_rhoW_piK [Fact (Irreducible (tp w.μ))] (pc : Risch.GC.K.PlaceCheck S C B π w) :
    (Risch.GC.K.rhoW w (tp π)).order = (w.e : ℕ∞) := by
  refine PowerSeries.order_eq_nat.2 ⟨fun h0 => ?_, fun i hi => ?_⟩
  · have hdvd : PowerSeries.X ^ (w.e + 1) ∣ Risch.GC.K.rhoW w (tp π) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · exact PowerSeries.X_pow_dvd_iff.1 ((Risch.GC.K.X_pow_dvd_rho_pi pc w.e).2 le_rfl) i hlt
      · exact h0
    exact absurd ((Risch.GC.K.X_pow_dvd_rho_pi pc (w.e + 1)).1 hdvd) (by omega)
  · exact PowerSeries.X_pow_dvd_iff.1 ((Risch.GC.K.X_pow_dvd_rho_pi pc w.e).2 le_rfl) i hi

omit [CharZero K] in
variable [PerfectField K] in
/-- A polynomial coprime to `π` is a unit at a checked place over `π`. -/
lemma order_rhoW_coprimeK [Fact (Irreducible (tp w.μ))] (pc : Risch.GC.K.PlaceCheck S C B π w) {p : K[X]}
    (hcop : IsCoprime p (tp π)) : (Risch.GC.K.rhoW w p).order = 0 := by
  obtain ⟨u, v, huv⟩ := hcop
  have hπ := Risch.GC.K.ev2_pi (Risch.GC.K.monic_of_lc pc.μlc) pc.α_root
  have h := congrArg (Risch.GC.K.ev2 w) huv
  simp only [Risch.GC.K.ev2, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one] at h hπ
  rw [hπ, mul_zero, add_zero] at h
  have hp : Risch.GC.K.ev2 w p ≠ 0 := fun h0 => by
    rw [Risch.GC.K.ev2] at h0; rw [h0, mul_zero] at h; exact zero_ne_one h
  refine PowerSeries.order_eq_nat.2 ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, Risch.GC.K.constantCoeff_rhoW pc.e_pos]
  exact hp

omit [CharZero K] in
variable [PerfectField K] [Algebra.IsSeparable (RatFunc K) (FF C)] in
/-- At a checked place over `πₖ`, the other `πⱼ` coprime to `πₖ`: `ρ(Π πⱼ^{aⱼ})` has order `e·aₖ`. -/
lemma order_rhoW_piPowK [Fact (Irreducible (tp w.μ))] (fins : List (Risch.GC.K.FibreWK K W)) (ex : List ℕ)
    (hex : ex.length = fins.length) (k : ℕ) (hk : k < fins.length)
    (pc : Risch.GC.K.PlaceCheck S C B fins[k].π w)
    (hcop : ∀ j : Fin fins.length, j.1 ≠ k → IsCoprime (tp fins[j].π) (tp fins[k].π)) :
    (Risch.GC.K.rhoW w (tp (piPow (fins.map (·.π)) ex))).order = ((w.e * ex.getD k 0 : ℕ) : ℕ∞) := by
  classical
  rw [Risch.GC.K.toPoly_piPow fins ex hex]
  set f : Fin fins.length → K[X] := fun j => tp fins[j].π ^ ex.getD j 0 with hf
  have hsplit := Finset.mul_prod_erase Finset.univ f (Finset.mem_univ ⟨k, hk⟩)
  rw [← hsplit, map_mul, PowerSeries.order_mul, map_pow, PowerSeries.order_pow]
  simp only [hf, Fin.getElem_fin]
  rw [order_rhoW_piK pc]
  have hR : (Risch.GC.K.rhoW w (∏ x ∈ Finset.univ.erase ⟨k, hk⟩, f x)).order = 0 :=
    order_rhoW_coprimeK pc (IsCoprime.prod_left fun j hj => (hcop j (fun h => (Finset.mem_erase.1 hj).1
      (Fin.ext h))).pow_left)
  simp only [hf, Fin.getElem_fin] at hR
  rw [hR, add_zero]
  rw [nsmul_eq_mul, mul_comm]; push_cast; rfl

end Orders

section Exact
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
  {Bi : OrderBasis K} {mci : MaxCert K} {s : Risch.GC.K.WSuppK K W}

omit [CharZero K] in
variable [PerfectField K] [Algebra.IsSeparable (RatFunc K) (FF C)] in
/-- The `π`'s of a `SuppFacts` support are pairwise coprime. -/
lemma pi_coprimeK (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (k : ℕ) (hk : k < s.fins.length)
    (j : Fin s.fins.length) (hjk : j.1 ≠ k) : IsCoprime (tp s.fins[j].π) (tp s.fins[k].π) := by
  have hn0 : 0 < C.n := by have := (hs.fin.order).valid.2; omega
  have hpi : ∀ j (hj : j < s.fins.length), (tp s.fins[j].π).Monic ∧ Irreducible (tp s.fins[j].π) := by
    intro j hj
    obtain ⟨hpl, hsum, -⟩ := Risch.GC.K.checkFibre_spec (hs.fibs _ (List.getElem_mem hj))
    obtain ⟨w, hw⟩ : ∃ w, w ∈ s.fins[j].places := by
      by_contra hno
      push Not at hno
      rw [List.eq_nil_iff_forall_not_mem.2 hno, List.map_nil, List.sum_nil] at hsum
      omega
    have pc' := Risch.GC.K.placeCheck_of (hpl w hw)
    exact ⟨Risch.GC.K.monic_of_lc pc'.πlc, S.sound _ _ pc'.πIrr⟩
  refine ((hpi j j.2).2.coprime_iff_not_dvd).2 fun hd => ?_
  have heq := Polynomial.eq_of_monic_of_associated (hpi j j.2).1 (hpi k hk).1
    ((hpi j j.2).2.associated_of_dvd (hpi k hk).2 hd)
  apply hs.dist j k j.2 hk hjk
  simp only [List.getElem?_eq_getElem j.2, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
  exact CPolynomial.toPoly_injective heq

/-- **`ordFin` is exact** at a listed finite place, under `precPK`'s bounds (mixed bases). -/
theorem ordFin_exactK (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    {mcB : MaxCert K} (hmax : Risch.GC.K.BasisFacts C (powBK C.n) mcB)
    (k : ℕ) (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length)
    (aexp : List ℕ) (hlen : aexp.length = s.fins.length) (z : FF C) (d : ℤ) (u : List (Poly K))
    (hu : Risch.GC.K.vecL (powBK C.n) C u =
      algebraMap (Polynomial K) (FF C) (tp (piPow (s.fins.map (·.π)) aexp)) * z)
    (hz : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C), Risch.GC.K.PlaceIs C (s.fins[k].places[i]) v.asIdeal →
      Risch.GC.K.Place.val C (.inl v) z = WithZero.exp (-d))
    (hb1 : ((aexp.getD k 0 * (s.fins[k].places[i]).e : ℕ) : ℤ) + d < (s.fins[k].places[i]).ys.length)
    (hb2 : aexp.getD k 0 * (s.fins[k].places[i]).e + (s.fins[k].places[i]).e ≤ (s.fins[k].places[i]).ys.length) :
    Risch.GC.K.ordFin C (powBK C.n) (piPow (s.fins.map (·.π)) aexp) (s.fins[k].places[i]) u = some d := by
  classical
  set w := s.fins[k].places[i] with hwdef
  set δ := piPow (s.fins.map (·.π)) aexp with hδ
  set A := aexp.getD k 0 with hA
  have hfw := hs.fibs _ (List.getElem_mem hk)
  have hw := (Risch.GC.K.checkFibre_spec hfw).1 w (List.getElem_mem hi)
  have pcw := Risch.GC.K.placeCheck_of hw
  have : Fact (Irreducible (tp w.μ)) := ⟨S.sound _ _ pcw.μIrr⟩
  have hμm := Risch.GC.K.monic_of_lc pcw.μlc
  obtain ⟨v, ε, hε, -, huniq, hbr⟩ := Risch.GC.K.val_bridge_of C B mc hs.fin s.fins[k] hfw ⟨i, hi⟩
  have hεw : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε := hε
  have hδo := order_rhoW_piPowK s.fins aexp hlen k hk pcw (pi_coprimeK hs k hk)
  have hzo : (ε z).orderTop = (d : WithTop ℤ) := M1.orderTop_of_val d (hz v ((huniq v).2 rfl)) (hbr z)
  have hδε : (ε (algebraMap (Polynomial K) (FF C) (tp δ))).orderTop = ((w.e * A : ℕ) : WithTop ℤ) := by
    rw [Risch.GC.K.eps_algebraMap hεw, Risch.GC.K.orderTop_ofPS hδo]; rfl
  have hnumT : (HahnSeries.ofPowerSeries ℤ (Risch.GC.K.Kμ w.μ) (Risch.GC.K.numTrue hmax hεw u)).orderTop =
      ((((w.e * A : ℕ) : ℤ) + d : ℤ) : WithTop ℤ) := by
    rw [Risch.GC.K.numTrue, Risch.GC.K.denExcept_powB, CPolynomial.toPoly_one, map_one, mul_one,
      Risch.GC.K.ofPS_sigma, show (Risch.GC.K.zOC hmax u).1 = Risch.GC.K.vecL (powBK C.n) C u from rfl, hu,
      map_mul, HahnSeries.orderTop_mul, hδε, hzo]
    norm_cast
  obtain ⟨o, ho, hoeq⟩ : ∃ o : ℕ, (Risch.GC.K.numTrue hmax hεw u).order = o ∧
      (o : ℤ) = ((w.e * A : ℕ) : ℤ) + d := by
    cases h : (Risch.GC.K.numTrue hmax hεw u).order with
    | top =>
      rw [PowerSeries.order_eq_top] at h
      rw [h, map_zero, HahnSeries.orderTop_zero] at hnumT
      exact absurd hnumT WithTop.top_ne_coe
    | coe o =>
      rw [Risch.GC.K.orderTop_ofPS h, WithTop.coe_inj] at hnumT
      exact ⟨o, rfl, hnumT⟩
  set N := w.ys.length with hN
  set T := max (w.M + 1) (N + 1) with hT
  have hb2' : w.e * A + w.e ≤ N := by rw [mul_comm]; exact hb2
  have hb1' : ((w.e * A : ℕ) : ℤ) + d < N := by rw [mul_comm]; exact hb1
  have hkN : sord w.μ N (w.elemSeries C (powBK C.n) T u).1 = o :=
    Risch.GC.K.sord_eq_of_order hμm (Risch.GC.K.approx_num hmax hμm hεw u) ho (by omega) (by omega)
  have hoD : sord w.μ T (sevalQ w.μ T (denExcept (powBK C.n) C.n C.n) (w.xs T)) = 0 := by
    rw [Risch.GC.K.denExcept_powB]
    exact Risch.GC.K.sord_eq_of_order hμm (Risch.GC.K.approx_sevalQ hμm le_rfl (1 : Poly K) (Risch.GC.K.approx_xs w T))
      (by rw [CPolynomial.toPoly_one, map_one, PowerSeries.order_one]; rfl) (by omega) (by omega)
  have hoδ : sord w.μ T (sevalQ w.μ T δ (w.xs T)) = w.e * A := by
    refine Risch.GC.K.sord_eq_of_order hμm (Risch.GC.K.approx_sevalQ hμm le_rfl δ (Risch.GC.K.approx_xs w T)) ?_
      (by rw [hT]; omega) (by rw [hT]; omega)
    exact hδo
  unfold Risch.GC.K.ordFin Risch.GC.K.finBand
  simp only [sub_zero]
  rw [show (w.elemSeries C (powBK C.n) T u).1 =
    (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) u).1 from rfl] at hkN
  rw [hoD, hoδ, hkN]
  rw [if_pos]
  · congr 1; push_cast; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    push_cast; rw [mul_comm]; omega

end Exact

end Risch.AlgC.M2
