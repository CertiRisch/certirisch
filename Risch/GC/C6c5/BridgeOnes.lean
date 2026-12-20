import Risch.GC.C6c5.BridgeIncl

/-!
# ADR 0065 C6c-5, S8′ chain P4: [K1] from S10 at `K` with all-ones multiplicities

Internal, unsigned. `onesOf m` (the draft's internal definition, verbatim) keeps `m`'s shape with every entry `1`.
`redSuppC` and `checkMults` see `m` only through its shape (`redSuppC_onesOf`, `checkMults_onesOf`), so every gate
fact moves from `m` to `onesOf m`, and C6c-3b's `redSuppC_pullback_of'` at `onesOf m` gives **[K1]** `K1_ones`: the
indicator `D₁` of the support's places reduces to values `≤ 1`. `ones_named`: `D(P) ≠ 0`, zeros of a fibre's `π`,
and infinite places all have `D₁(P) = 1`; `wdivFun_ones_cases`: `D₁` takes only the values `0` and `1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c5

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain
open Risch.GC.C6c.Ord (redSuppC redFibre redP0 facZp redAll redGateC irrZp RelMap0)
open Risch.GC.C5c (Kbar divOf)
open Risch.GC.C5c.OverK (redCurveK redDivK redPlaceK)
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

/-- The all-ones multiplicities of `m`'s shape. -/
def onesOf (m : Mults) : Mults := ⟨m.fin.map (·.map fun _ => 1), m.inf.map fun _ => 1⟩

section Shape

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

lemma checkMults_onesOf (s : Risch.GC.K.WSuppK K W) (m : Mults) :
    Risch.GC.K.checkMults s (onesOf m) = Risch.GC.K.checkMults s m := by
  simp [Risch.GC.K.checkMults, onesOf, List.zip_map_right, List.all_map, Function.comp_def]

lemma flatMap_triple {α β : Type*} (L : List α) (G : α → List β) (i : α → ℕ) (j : α → ℤ) (f : ℤ → ℤ) :
    L.flatMap (fun a => (G a).map fun μk => (i a, μk, f (j a))) =
      (L.flatMap fun a => (G a).map fun μk => (i a, μk, j a)).map fun t => (t.1, t.2.1, f t.2.2) := by
  simp [List.map_flatMap, Function.comp_def]

lemma flatMap_triple' {α β : Type*} (L : List ((α × ℤ) × ℕ)) (G : (α × ℤ) × ℕ → List β) (f : ℤ → ℤ) :
    L.flatMap (fun a => (G a).map fun μk => (a.2, μk, f a.1.2)) =
      (L.flatMap fun a => (G a).map fun μk => (a.2, μk, a.1.2)).map fun t => (t.1, t.2.1, f t.2.2) :=
  flatMap_triple L G (fun a => a.2) (fun a => a.1.2) f

lemma getD_triple_fst {β : Type*} [Zero β] (l : List (ℕ × β × ℤ)) (f : ℤ → ℤ) (k : ℕ) :
    ((l.map fun t => (t.1, t.2.1, f t.2.2)).getD k (0, 0, 0)).1 = (l.getD k (0, 0, 0)).1 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> rfl

lemma getD_triple_snd {β : Type*} [Zero β] (l : List (ℕ × β × ℤ)) (f : ℤ → ℤ) (k : ℕ) :
    ((l.map fun t => (t.1, t.2.1, f t.2.2)).getD k (0, 0, 0)).2.1 = (l.getD k (0, 0, 0)).2.1 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> rfl

variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]

lemma redFibre_mapMults (n : ℕ) (mc0 : MaxCert (ZMod R.p)) (fw : Risch.GC.K.FibreWK K W) (ms : List ℤ)
    (πj : Poly (ZMod R.p)) (f : ℤ → ℤ) :
    redFibre R n mc0 fw (ms.map f) πj = ((redFibre R n mc0 fw ms πj).1, (redFibre R n mc0 fw ms πj).2.map f) := by
  simp only [redFibre, List.zip_map_right, List.zipIdx_map, List.flatMap_map, Function.comp_def, Prod.map, id]
  simp only [flatMap_triple']
  simp only [getD_triple_fst, getD_triple_snd, List.length_map, List.map_map, Function.comp_def]
  done

lemma redSuppC_onesOf (n : ℕ) (mc0 mcx : MaxCert (ZMod R.p)) (s : Risch.GC.K.WSuppK K W) (m : Mults) :
    redSuppC R n mc0 mcx s (onesOf m) = ((redSuppC R n mc0 mcx s m).1, onesOf (redSuppC R n mc0 mcx s m).2) := by
  simp only [redSuppC, onesOf, List.zip_map_right, List.flatMap_map, Prod.map, id, redFibre_mapMults,
    List.map_flatMap, List.map_map, Function.comp_def]

/-- **P4** (the design check's text): the reduced support depends on `m` only through its shape. -/
theorem redSuppC_fst_onesOf (n : ℕ) (mc0 mcx : MaxCert (ZMod R.p)) (s : Risch.GC.K.WSuppK K W) (m : Mults) :
    (redSuppC R n mc0 mcx s (onesOf m)).1 = (redSuppC R n mc0 mcx s m).1 := by
  rw [redSuppC_onesOf]

end Shape

/-! ## `wdivFun` at all-ones multiplicities -/

section WDiv

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {W' : Type} [Inhabited W'] {S : IrrCertSystem F W'}
  (D : Curve F) [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF D)]

lemma n_pos_of_irr : 0 < D.n := by
  by_contra h
  have h0 : D.n = 0 := by omega
  have h1 : D.toPolyK = 1 := by simp [Curve.toPolyK, Curve.toPoly, h0]
  exact not_irreducible_one (h1 ▸ (Fact.out : Irreducible D.toPolyK))

variable {D}

lemma mem_ones_fin {s : Risch.GC.K.WSuppK F W'} {m : Mults} (hm : Risch.GC.K.checkMults s m = true)
    {fw : Risch.GC.K.FibreWK F W'} (hfw : fw ∈ s.fins) {w : Risch.GC.K.PlaceWK F W'} (hw : w ∈ fw.places) :
    (w, (1 : ℤ)) ∈ (s.fins.zip (onesOf m).fin).flatMap fun fm => fm.1.places.zip fm.2 := by
  have hm1 : Risch.GC.K.checkMults s (onesOf m) = true := (checkMults_onesOf s m).trans hm
  obtain ⟨hl1, -, -⟩ := Risch.GC.K.checkMults_spec hm1
  obtain ⟨ms, hms⟩ := Risch.GC.C6c3b.exists_zip_of_mem hl1 hfw
  have hlen : ms.length = fw.places.length := by
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm1
    exact hm1.1.2 _ hms
  obtain ⟨y, hy⟩ := Risch.GC.C6c3b.exists_zip_of_mem hlen hw
  have hy1 : y = 1 := by
    have hms' := (List.of_mem_zip hms).2
    simp only [onesOf, List.mem_map] at hms'
    obtain ⟨l, -, rfl⟩ := hms'
    have hy' := (List.of_mem_zip hy).2
    simp only [List.mem_map] at hy'
    obtain ⟨-, -, rfl⟩ := hy'
    rfl
  exact List.mem_flatMap.2 ⟨(fw, ms), hms, hy1 ▸ hy⟩

lemma mem_ones_inf {s : Risch.GC.K.WSuppK F W'} {m : Mults} (hm : Risch.GC.K.checkMults s m = true)
    {w : Risch.GC.K.PlaceWK F W'} (hw : w ∈ s.inf.places) : (w, (1 : ℤ)) ∈ s.inf.places.zip (onesOf m).inf := by
  have hm1 : Risch.GC.K.checkMults s (onesOf m) = true := (checkMults_onesOf s m).trans hm
  obtain ⟨-, -, hl3⟩ := Risch.GC.K.checkMults_spec hm1
  obtain ⟨y, hy⟩ := Risch.GC.C6c3b.exists_zip_of_mem hl3 hw
  have hy1 : y = 1 := by
    have hy' := (List.of_mem_zip hy).2
    simp only [onesOf, List.mem_map] at hy'
    obtain ⟨-, -, rfl⟩ := hy'
    rfl
  exact hy1 ▸ hy

lemma snd_of_mem_ones_fin {s : Risch.GC.K.WSuppK F W'} {m : Mults} {x : Risch.GC.K.PlaceWK F W' × ℤ}
    (hx : x ∈ (s.fins.zip (onesOf m).fin).flatMap fun fm => fm.1.places.zip fm.2) : x.2 = 1 := by
  obtain ⟨fm, hfm, hx⟩ := List.mem_flatMap.1 hx
  have h1 := (List.of_mem_zip hfm).2
  simp only [onesOf, List.mem_map] at h1
  obtain ⟨l, -, hl⟩ := h1
  have h2 := (List.of_mem_zip hx).2
  rw [← hl] at h2
  simp only [List.mem_map] at h2
  obtain ⟨-, -, h⟩ := h2
  exact h.symm

lemma snd_of_mem_ones_inf {s : Risch.GC.K.WSuppK F W'} {m : Mults} {x : Risch.GC.K.PlaceWK F W' × ℤ}
    (hx : x ∈ s.inf.places.zip (onesOf m).inf) : x.2 = 1 := by
  have h2 := (List.of_mem_zip hx).2
  simp only [onesOf, List.mem_map] at h2
  obtain ⟨-, -, h⟩ := h2
  exact h.symm

/-- `D₁ = wdivFun (onesOf m)` takes only the values `0` and `1`. -/
theorem wdivFun_ones_cases {B : OrderBasis F} {mc : MaxCert F} {Bi : OrderBasis F} {mci : MaxCert F}
    {s : Risch.GC.K.WSuppK F W'} {m : Mults} (hs : Risch.GC.K.SuppFacts S D B mc Bi mci s)
    (hm : Risch.GC.K.checkMults s m = true) (P : Risch.GC.K.Place D) :
    Risch.GC.K.wdivFun D s (onesOf m) P = 0 ∨ Risch.GC.K.wdivFun D s (onesOf m) P = 1 := by
  classical
  have hm1 : Risch.GC.K.checkMults s (onesOf m) = true := (checkMults_onesOf s m).trans hm
  rcases P with v | w
  · by_cases h : ∃ x ∈ (s.fins.zip (onesOf m).fin).flatMap (fun fm => fm.1.places.zip fm.2),
        Risch.GC.K.PlaceIs D x.1 v.asIdeal
    · obtain ⟨x, hx, hxv⟩ := h
      right
      rw [Risch.GC.C6c3b.wdivFun_inl_of_mem D hs hm1 hx v hxv, snd_of_mem_ones_fin hx]
    · left
      push Not at h
      unfold Risch.GC.K.wdivFun
      refine List.sum_eq_zero fun t ht => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
      rw [if_neg (h x hx)]
  · by_cases h : ∃ x ∈ s.inf.places.zip (onesOf m).inf, Risch.GC.K.PlaceIs D.atInf x.1 w.1.asIdeal
    · obtain ⟨x, hx, hxv⟩ := h
      right
      rw [Risch.GC.C6c3b.wdivFun_inr_of_mem D hs hm1 hx w hxv, snd_of_mem_ones_inf hx]
    · left
      push Not at h
      unfold Risch.GC.K.wdivFun
      refine List.sum_eq_zero fun t ht => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
      rw [if_neg (h x hx)]

variable (D)

lemma ones_inr {B : OrderBasis F} {mc : MaxCert F} {Bi : OrderBasis F} {mci : MaxCert F}
    {s : Risch.GC.K.WSuppK F W'} {m : Mults} (hs : Risch.GC.K.SuppFacts S D B mc Bi mci s)
    (hm : Risch.GC.K.checkMults s m = true) (w : Risch.GC.K.InfPlace D) :
    Risch.GC.K.wdivFun D s (onesOf m) (.inr w) = 1 := by
  have hm1 : Risch.GC.K.checkMults s (onesOf m) = true := (checkMults_onesOf s m).trans hm
  obtain ⟨i, hi⟩ := Risch.GC.C6c3b.inf_named D hs w
  exact Risch.GC.C6c3b.wdivFun_inr_of_mem D hs hm1 (mem_ones_inf hm (List.get_mem _ i)) w hi

lemma ones_inl {B : OrderBasis F} {mc : MaxCert F} {Bi : OrderBasis F} {mci : MaxCert F}
    {s : Risch.GC.K.WSuppK F W'} {m : Mults} (hs : Risch.GC.K.SuppFacts S D B mc Bi mci s)
    (hm : Risch.GC.K.checkMults s m = true) {fw : Risch.GC.K.FibreWK F W'} (hfw : fw ∈ s.fins)
    {w : Risch.GC.K.PlaceWK F W'} (hw : w ∈ fw.places) (v : HeightOneSpectrum (Risch.GC.K.OC D))
    (hv : Risch.GC.K.PlaceIs D w v.asIdeal) :
    Risch.GC.K.wdivFun D s (onesOf m) (.inl v) = 1 := by
  have hm1 : Risch.GC.K.checkMults s (onesOf m) = true := (checkMults_onesOf s m).trans hm
  exact Risch.GC.C6c3b.wdivFun_inl_of_mem D hs hm1 (mem_ones_fin hm hfw hw) v hv

end WDiv

section Named

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- **P4 `ones_named`.** The support's places: `D(P) ≠ 0`, or `P` a zero of a fibre's `π`, or `P` infinite, all
give `D₁(P) = 1`. -/
theorem ones_named (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bs : OrderBasis K} {mc mcs : MaxCert K}
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (D D1 : Risch.GC.K.Divisor C)
    (hD : ⇑D = Risch.GC.K.wdivFun C s m) (hD1 : ⇑D1 = Risch.GC.K.wdivFun C s (onesOf m)) :
    (∀ P, D P ≠ 0 → D1 P = 1) ∧
    (∀ fw ∈ s.fins, ∀ (hπ : algebraMap K[X] (FF C) (CPolynomial.toPoly fw.π) ≠ 0) P,
        0 < divOf C (algebraMap K[X] (FF C) (CPolynomial.toPoly fw.π)) hπ P → D1 P = 1) ∧
    (∀ w : Risch.GC.K.InfPlace C, D1 (.inr w) = 1) := by
  classical
  have hinr : ∀ w : Risch.GC.K.InfPlace C, D1 (.inr w) = 1 := fun w => by
    rw [hD1]; exact ones_inr C hs hm w
  refine ⟨fun P hP => ?_, fun fw hfw hπ P hpos => ?_, hinr⟩
  · rcases P with v | w
    · by_contra hne
      apply hP
      rw [hD]
      refine Risch.GC.K.wdivFun_inl_zero C v fun fw hfw w hw hv => hne ?_
      rw [hD1]; exact ones_inl C hs hm hfw hw v hv
    · exact hinr w
  · rcases P with v | w
    · have hmem := Risch.GC.C6c3b.mem_of_divOf_ne v hπ hpos.ne'
      have hn := n_pos_of_irr C
      obtain ⟨-, hirr⟩ := Risch.GC.C6c3b.fibre_pi' (hs.fibs fw hfw) hn
      obtain ⟨Pf, -, hPexp, -, hcomp⟩ := Risch.GC.K.fibre_complete_of_basis B mc hs.fin fw (hs.fibs fw hfw)
      have hlies : v.asIdeal.LiesOver (Ideal.span {tp fw.π}) := by
        refine ⟨?_⟩
        have hmaxs : (Ideal.span {tp fw.π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
        refine hmaxs.eq_of_le (Ideal.comap_ne_top _ v.isPrime.ne_top) ?_
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact hmem
      obtain ⟨i, hi⟩ := hcomp v.asIdeal v.isPrime hlies
      obtain ⟨ε, hε, hvε⟩ := hPexp i
      rw [← hi] at hvε
      rw [hD1]
      exact ones_inl C hs hm hfw (List.get_mem _ i) v ⟨ε, hε, hvε⟩
    · exact hinr w

/-- **[K1] `K1_ones`.** Behind the gate at `R`: the indicator `D₁` of the support's places reduces to a divisor with
values `≤ 1` on `C̄` (from `redSuppC_pullback_of'` at `onesOf m`, every gate fact transferred from `m`; on `C₀` the
all-ones `wdivFun` of a checked support is `≤ 1`). -/
theorem K1_ones (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)
    (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hgate : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))] :
    ∃ D1 : Risch.GC.K.Divisor C, ⇑D1 = Risch.GC.K.wdivFun C s (onesOf m) ∧
      ∀ Qb : Risch.GC.K.Place (redCurveK R C), redDivK R C B Bi D1 Qb ≤ 1 := by
  obtain ⟨⟨C0, B0, mc0, Bi0, mci0, Bs0, mcs0⟩, hred⟩ :=
    Option.isSome_iff_exists.1 (Risch.GC.C6c.Ord.redAll_isSome_of_gate R hgate)
  obtain ⟨hpn, hg, hint, -, -, hcs, hm0, -⟩ := Risch.GC.C6c.Ord.gate_parts R hgate hred
  obtain ⟨hC0, hB0, hmc0, hBi0, hmci0, -, -⟩ := Risch.GC.C6c.Ord.redAll_eq_some R hred
  obtain ⟨hirr0, hsep0, -, -⟩ := Risch.GC.C6c.Ord.redInst R C B mc Bi mci δ C0 hC0 hg hpn
  haveI : Fact (Irreducible C0.toPolyK) := ⟨hirr0⟩
  haveI : Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0) := hsep0
  have hs0 := Risch.GC.K.checkSupp_facts (S := irrZp R.p) (C := C0) hcs
  obtain ⟨hint1, hint2⟩ := Risch.GC.C6c3b.int_of_intSuppC R hint
  have hlen : m.fin.length = s.fins.length := (Risch.GC.K.checkMults_spec hm).1
  have hn0 : 0 < C0.n := n_pos_of_irr C0
  have hm1 : Risch.GC.K.checkMults s (onesOf m) = true := (checkMults_onesOf s m).trans hm
  obtain ⟨D1, hD1⟩ := Risch.GC.K.wdiv_exists_of C B mc Bs mcs s (onesOf m) hs hm1
  have hs0' : Risch.GC.K.SuppFacts (irrZp R.p) C0 B0 mc0 Bs0 mcs0 (redSuppC R C0.n mc0 mcs0 s (onesOf m)).1 := by
    rw [redSuppC_fst_onesOf]; exact hs0
  have hm0' : Risch.GC.K.checkMults (redSuppC R C0.n mc0 mcs0 s (onesOf m)).1
      (redSuppC R C0.n mc0 mcs0 s (onesOf m)).2 = true := by
    rw [redSuppC_onesOf, checkMults_onesOf]; exact hm0
  obtain ⟨D0, hD0, hpb⟩ := Risch.GC.C6c3b.redSuppC_pullback_of' R hR S C hA hg s hs (onesOf m) hm1 hint1 hint2
    hC0 hB0 hmc0 hBi0 hmci0 hs0' hm0' (Risch.GC.C6c3b.redSuppC_irr R hlen hs0 hn0)
    (Risch.GC.C6c3b.redSuppC_cop R hlen hs0 hn0) D1 hD1
  refine ⟨D1, hD1, fun Qb => ?_⟩
  obtain ⟨ιF, hι, hover⟩ := Risch.GC.C6c.Ord.exists_ffRed_of_eq R.p C0 (redCurveK R C)
    (Risch.GC.C6c.Ord.redCurveK_eq_mapC R hC0)
  obtain ⟨Q, hQ⟩ := hover Qb
  rw [hpb ιF hι Qb Q hQ, hD0, redSuppC_onesOf]
  rcases wdivFun_ones_cases hs0 hm0 Q with h | h <;> rw [h] <;> norm_num

end Named

end Risch.GC.C6c5
