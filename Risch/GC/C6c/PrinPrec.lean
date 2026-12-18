import Risch.GC.C6c.PrinLift

/-!
# ADR 0065 C6c-2: how the run meets `precC` (S8 `precC_liftSuppC`)

At a checked place over `π` (ramification `e`) the series of a polynomial `p ≠ 0` has order `e·v_π(p)` (`vpi_spec`:
`p = π^v·R`, `π ∤ R`, so `R` is a unit there). `precNC` is built from these exact orders, so once every place has at
least `precNC` coefficients (S7), every reading `precC` makes is the true order and every band fits.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c

open CompPoly Risch Risch.GC Polynomial
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

section Orders

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K] {W : Type} [Inhabited W] {S : IrrCertSystem K W}
  {D : Curve K} [Fact (Irreducible D.toPolyK)] {B : OrderBasis K} {π : Poly K} {w : Risch.GC.K.PlaceWK K W}

variable [Algebra.IsSeparable (RatFunc K) (FF D)] in
/-- The order of a polynomial at a checked place is `e·v_π`. -/
lemma order_rho_vpi [Fact (Irreducible (tp w.μ))] (pc : Risch.GC.K.PlaceCheck S D B π w) {p : Poly K}
    (hp : tp p ≠ 0) : (Risch.GC.K.rhoW w (tp p)).order = ((w.e * C2.vpi π p : ℕ) : ℕ∞) := by
  have hπi : Irreducible (tp π) := S.sound _ _ pc.πIrr
  have hπd : 0 < (tp π).natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hπi)
  have hp' : p ≠ 0 := fun h => hp (by rw [h, CPolynomial.toPoly_zero])
  obtain ⟨R, hR, hnd⟩ := C2.vpi_spec hπd hp'
  have hcop : IsCoprime R (tp π) := ((hπi.coprime_iff_not_dvd).2 hnd).symm
  rw [hR, map_mul, map_pow, PowerSeries.order_mul, PowerSeries.order_pow, Risch.AlgC.M2.order_rhoW_piK pc,
    Risch.AlgC.M2.order_rhoW_coprimeK pc hcop, add_zero]
  push_cast; rw [nsmul_eq_mul, mul_comm]

variable [Algebra.IsSeparable (RatFunc K) (FF D)] in
/-- The `sord` reading of a polynomial's series at a checked place, below the truncation. -/
lemma sord_vpi (hc : Risch.GC.K.checkPlaceK S D B π w = true) {p : Poly K} (hp : tp p ≠ 0) {T : ℕ}
    (hT : w.e * C2.vpi π p < T) : sord w.μ T (sevalQ w.μ T p (w.xs T)) = w.e * C2.vpi π p := by
  have pc := Risch.GC.K.placeCheck_of hc
  have : Fact (Irreducible (tp w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hμ := Risch.GC.K.monic_of_lc pc.μlc
  exact Risch.GC.K.sord_eq_of_order hμ (Risch.GC.K.approx_sevalQ hμ le_rfl p (Risch.GC.K.approx_xs w T))
    (order_rho_vpi pc hp) hT hT

end Orders

section Prec

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K] {W : Type} [Inhabited W]

lemma clearExpK_liftFN (D : Curve K) (fw : Risch.GC.K.FibreWK K W) (N : ℕ) (ds : List ℤ) :
    Risch.AlgC.M2.clearExpK (liftFN D fw N) ds = Risch.AlgC.M2.clearExpK fw ds := by
  unfold Risch.AlgC.M2.clearExpK
  rw [List.zip_map_left, List.map_map]
  congr 2
  funext wd
  simp [(liftWN_fields D wd.1 N).2.2.1]

lemma foldl_max_le_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldl max 0 :=
  (R2.foldl_max_ge l 0).2 x hx

lemma minInfP_le (m : Mults) : Risch.AlgC.M4.P6.minInfP m ≤ 0 ∧ ∀ k ∈ m.inf, Risch.AlgC.M4.P6.minInfP m ≤ k :=
  R2.foldl_min_le m.inf 0

end Prec

section PrecThm

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

/-- **C6c-2-S8 `precC_liftSuppC`** (how the run meets `precC`, as P8's `precNPK`): lifting by at least `precNC` steps
gives `precC` (the run lifts once, by the largest `precNC` over the coordinates). -/
theorem precC_liftSuppC (S : IrrCertSystem K W) [PerfectField K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δs : List ℤ} (hA : AC.checkAccept C B mc Bi mci δs = true) {Bs : OrderBasis K}
    {mcs : MaxCert K} (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (N : ℕ) (hN : precNC C B Bi δs s m ≤ N) :
    precC C B Bi δs (liftSuppC C s N) m = true := by
  obtain ⟨hs', -, -, hπ, hfinN, hinfN⟩ := liftSuppC_spec S C s hs N
  have hδeq : piPow ((liftSuppC C s N).fins.map (·.π)) (((liftSuppC C s N).fins.zip m.fin).map fun fd =>
      Risch.AlgC.M2.clearExpK fd.1 fd.2) = piPow (s.fins.map (·.π)) ((s.fins.zip m.fin).map fun fd => Risch.AlgC.M2.clearExpK fd.1 fd.2) := by
    rw [hπ, liftSuppC_fins, List.zip_map_left, List.map_map]
    congr 2
    funext fd
    simp [clearExpK_liftFN]
  set δ := piPow (s.fins.map (·.π)) ((s.fins.zip m.fin).map fun fd => Risch.AlgC.M2.clearExpK fd.1 fd.2) with hδ
  have hδ0 : tp δ ≠ 0 := Risch.GC.K.toPoly_piPow_ne_zero hs.fin s.fins hs.fibs _
  have hdA0 : tp (denExcept B C.n C.n) ≠ 0 := Risch.GC.K.toPoly_denAll_ne_zero hs.fin
  have hdI0 : tp (denExcept Bi C.n C.n) ≠ 0 :=
    Risch.GC.K.toPoly_denAll_ne_zero (C := C.atInf) (Risch.GC.K.checkMaxAt_basis (C5c.accept_checkMaxAt_inf hA))
  unfold precNC at hN
  unfold precC
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  try rw [hδeq]
  simp only [← hδ] at hN
  refine ⟨fun fd hfd wd hwd => ?_, fun wm hwm => ?_⟩
  · -- a finite place
    rw [liftSuppC_fins, List.zip_map_left] at hfd
    obtain ⟨⟨fw0, ms⟩, hfm, rfl⟩ := List.mem_map.1 hfd
    simp only [Prod.map_fst, Prod.map_snd, id_eq, liftFN, List.zip_map_left] at hwd
    obtain ⟨⟨w0, k⟩, hwk, rfl⟩ := List.mem_map.1 hwd
    simp only [Prod.map_fst, Prod.map_snd, id_eq]
    have hfw0 := (List.of_mem_zip hfm).1
    have hw0 := (List.of_mem_zip hwk).1
    have hc0 : Risch.GC.K.checkPlaceK S C B fw0.π w0 = true := by
      have h := hs.fibs fw0 hfw0
      simp only [Risch.GC.K.checkFibreK, Bool.and_eq_true, List.all_eq_true] at h
      exact (h.1.1.1 w0 hw0).1
    have hc := checkPlaceK_liftWN C hc0 N
    obtain ⟨-, -, he, -, hlen⟩ := liftWN_fields C w0 N
    set w := liftWN C w0 N
    -- the entry of `precNC`
    have hentry : ((((w0.e * (C2.vpi fw0.π (denExcept B C.n C.n) + C2.vpi fw0.π δ) : ℕ) : ℤ) + max k 0 + w0.e).toNat)
        ≤ N := by
      refine le_trans (foldl_max_le_of_mem (List.mem_append.2 (Or.inl ?_))) hN
      exact List.mem_flatMap.2 ⟨(fw0, ms), hfm, List.mem_map.2 ⟨(w0, k), hwk, rfl⟩⟩
    have hT : w.ys.length + 1 ≤ max (w.M + 1) (w.ys.length + 1) := le_max_right _ _
    have hle := Int.self_le_toNat ((((w0.e * (C2.vpi fw0.π (denExcept B C.n C.n) + C2.vpi fw0.π δ) : ℕ) : ℤ) +
      max k 0 + w0.e))
    have hD := sord_vpi hc hdA0 (T := max (w.M + 1) (w.ys.length + 1)) (by
      rw [he]; push_cast at hle; nlinarith [le_max_right k 0])
    have hd := sord_vpi hc hδ0 (T := max (w.M + 1) (w.ys.length + 1)) (by
      rw [he]; push_cast at hle; nlinarith [le_max_right k 0])
    simp only [Risch.GC.K.finBand, Bool.and_eq_true, decide_eq_true_eq]
    rw [hD, hd, he]
    push_cast at hle ⊢
    refine ⟨⟨⟨by nlinarith [le_max_right k 0], by nlinarith [le_max_right k 0]⟩, by
      nlinarith [le_max_left k 0]⟩, ⟨by nlinarith [le_max_right k 0], by nlinarith [le_max_right k 0]⟩,
      by nlinarith [le_max_right k 0]⟩
  · -- a place at infinity
    rw [liftSuppC_inf, liftFN, List.zip_map_left] at hwm
    obtain ⟨⟨w0, k⟩, hwk, rfl⟩ := List.mem_map.1 hwm
    simp only [Prod.map_fst, Prod.map_snd, id_eq]
    have hw0 := (List.of_mem_zip hwk).1
    have hk := (List.of_mem_zip hwk).2
    have hc0 : Risch.GC.K.checkPlaceK S C.atInf Bs s.inf.π w0 = true := by
      have h := hs.fibInf
      simp only [Risch.GC.K.checkFibreK, Bool.and_eq_true, List.all_eq_true] at h
      exact (h.1.1.1 w0 hw0).1
    have hc := checkPlaceK_liftWN C.atInf hc0 N
    obtain ⟨-, -, he, -, hlen⟩ := liftWN_fields C.atInf w0 N
    set w := liftWN C.atInf w0 N
    have hentry := le_trans (foldl_max_le_of_mem (List.mem_append.2 (Or.inr
      (List.mem_map.2 ⟨(w0, k), hwk, rfl⟩)))) hN
    simp only at hentry
    set M := boundC δ.natDegree m with hM
    obtain ⟨hmin0, hmink⟩ := minInfP_le m
    have hM1 : ((δ.natDegree : ℤ) - Risch.AlgC.M4.P6.minInfP m) ≤ (M : ℤ) := by
      rw [hM, boundC]; exact Int.self_le_toNat _
    have hMk := hmink k hk
    have hepos : 1 ≤ w0.e := (Risch.GC.K.placeCheck_of hc0).e_pos
    have hprod : ((M : ℤ) - δ.natDegree) ≤ (w0.e : ℤ) * ((M : ℤ) - δ.natDegree) := by
      have : (0 : ℤ) ≤ (M : ℤ) - δ.natDegree := by omega
      nlinarith
    have hπinf : s.inf.π = pXK := hs.piInf
    rw [hπinf] at hc
    have hle1 := Int.self_le_toNat (((w0.e * C2.vpi pXK (denExcept Bi C.n C.n) : ℕ) : ℤ) +
      (w0.e : ℤ) * ((M : ℤ) - δ.natDegree) + k + 1)
    have hle2 := Int.self_le_toNat ((w0.e : ℤ) * ((kMaxC C B δs M : ℤ) -
      (δ * denExcept B C.n C.n).natDegree) + k + 1)
    have hmax1 := le_trans (le_max_left _ _) hentry
    have hmax2 := le_trans (le_max_right _ _) hentry
    have hT : w.ys.length + 1 ≤ max (w.M + 1) (w.ys.length + 1) := le_max_right _ _
    have hD := sord_vpi hc hdI0 (T := max (w.M + 1) (w.ys.length + 1)) (by
      rw [he]; push_cast at hle1; omega)
    have hD' : sord w.μ (max (w.M + 1) (w.ys.length + 1))
        (w.elemSeries C.atInf Bi (max (w.M + 1) (w.ys.length + 1)) []).2 =
        w.e * C2.vpi pXK (denExcept Bi C.n C.n) := hD
    rw [hD', he]
    push_cast at hle1 hle2 ⊢
    refine ⟨⟨by omega, by omega⟩, by omega⟩

end PrecThm

end Risch.GC.C6c
