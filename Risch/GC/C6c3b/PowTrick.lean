import Risch.GC.C6c4.Place
import Risch.GC.C6c4.RowSame
import Risch.GC.K.SepRead

/-!
# ADR 0065 C6c-3b B1–B3: the power trick (the inclusion at a finite place, no exactness witness)

A lattice element with integral coordinates in the `K`-place `P` of a checked witness `w` reduces into the place `Q`
that a checked reduced witness names (`incl_fin`). Route 1 of the C6c-3b design: through C6c-4b's series layer,
using only its free direction (`SRp_elemSeries`, `sord_le_red`), with `C₀`'s own place check for the precision.

* **B1** `cpowL`, `zOC_cpowL`, `cpowL_mem`, `cpowL_rc`, `exists_pow_coords`: powers keep integral coordinates and
  reduce to powers (`cmul`, `vecL_cmul`, `cmul_rc`).
* **B2** `coeff_eq_zero_of_X_pow_dvd`, `sepI_of_pow`: `t^k ∣ σ(z_u)` makes the computed numerator vanish below
  `min(#ys, o + k)` (the proof of `sepI_of_mem`, to order `k`).
* **B3** `incl_fin`: `t ∣ σ(z)`, so `t^N ∣ σ(z^N)` with `N = #ys`; B2 gives `sord num ≥ N` over `K`; the layer
  carries it to `C₀`; `den_visible` on `C₀` gives `ō + 1 < N`, so `sep_mem` puts `z̄^N` in `Q`; `Q` is prime.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Polynomial
open Risch.GC.C6 (RedData PI rc rcL IL rcC rcB rcMC IC IB IMC)
open Risch.GC.C6c.Ord (redP0 redPlaceAt intPlace)
open Risch.GC.C6c.Gate (ModRed)
open Risch.AlgC (IrrCertSystem)

namespace Risch.GC.C6c3b

local notation "tp" => CPolynomial.toPoly

/-! ## B2: the numerator vanishes to order `o + k` -/

section PS

variable {Kc : Type} [Field Kc]

/-- If `a·b = c`, `t^k ∣ a` and `b` vanishes below `o`, then `c` vanishes below `o + k`. -/
lemma coeff_eq_zero_of_X_pow_dvd {a b c : PowerSeries Kc} (h : a * b = c) {k o : ℕ}
    (ha : PowerSeries.X ^ k ∣ a) (hb : ∀ j < o, PowerSeries.coeff j b = 0) :
    ∀ j < o + k, PowerSeries.coeff j c = 0 := by
  obtain ⟨a', rfl⟩ := ha
  intro j hj
  rw [← h, mul_assoc, PowerSeries.coeff_X_pow_mul']
  split_ifs with hkj
  · rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hb x.2 (by omega), mul_zero]
  · rfl

end PS

section Generic

variable {F : Type} [Field F] [DecidableEq F] {W' : Type} [Inhabited W']

/-- **B2 `sepI_of_pow`.** `sepI_of_mem` at order `k`: `t^k ∣ σ(z_u)` makes the computed numerator vanish below
`min(#ys, o + k)`, at any precision `T ≥ #ys`. No visibility hypothesis is needed. -/
lemma sepI_of_pow {C : Curve F} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF C)]
    {B : OrderBasis F} {mc : MaxCert F} {w : Risch.GC.K.PlaceWK F W'} [Fact (Irreducible (tp w.μ))]
    {ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ w.μ)} (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε)
    (hmax : Risch.GC.K.BasisFacts C B mc) (hμm : (tp w.μ).Monic) {T : ℕ} (hT : w.ys.length ≤ T)
    (u : List (Poly F)) (k : ℕ) (hk : PowerSeries.X ^ k ∣ Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax u)) :
    min w.ys.length (sord w.μ T (w.elemSeries C B T u).2 + k) ≤ sord w.μ T (w.elemSeries C B T u).1 := by
  obtain ⟨hn, hd⟩ := Risch.GC.K.elem_approx (B := B) hε hμm T hT u
  set o := sord w.μ T (w.elemSeries C B T u).2 with ho
  obtain ⟨hd0, -⟩ := Risch.GC.K.sord_approx (T := T) hμm hd
  have hoT : o ≤ T := Risch.GC.K.sord_le w.μ T _
  have hzero := coeff_eq_zero_of_X_pow_dvd (Risch.GC.K.sigma_zOC_mul hε hmax u) hk
    (fun j hj => hd0 j hj (by omega))
  by_contra hcon
  push Not at hcon
  set s := sord w.μ T (w.elemSeries C B T u).1
  have hs1 : s < w.ys.length := lt_of_lt_of_le hcon (min_le_left _ _)
  have hs2 : s < o + k := lt_of_lt_of_le hcon (min_le_right _ _)
  have hne := (Risch.GC.K.sord_spec w.μ T (w.elemSeries C B T u).1).2 (by omega)
  apply hne
  rw [← Risch.GC.K.ev_nred_eq_zero hμm, Risch.GC.K.ev_nred hμm, hn s hs1]
  exact hzero s hs2

/-! ## B1: powers in the lattice -/

/-- Coordinates of `z_u^{k+1}` (the table product `cmul`, iterated). -/
def cpowL (mc : MaxCert F) (n : ℕ) (u : List (Poly F)) : ℕ → List (Poly F)
  | 0 => u
  | k + 1 => Risch.GC.cmul mc n (cpowL mc n u k) u

lemma zOC_cpowL {C : Curve F} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF C)]
    {B : OrderBasis F} {mc : MaxCert F} (hmax : Risch.GC.K.BasisFacts C B mc) (u : List (Poly F)) (k : ℕ) :
    Risch.GC.K.zOC hmax (cpowL mc C.n u k) = Risch.GC.K.zOC hmax u ^ (k + 1) := by
  induction k with
  | zero => rw [zero_add, pow_one]; rfl
  | succ k ih =>
    rw [pow_succ, ← ih]
    apply Subtype.ext
    exact Risch.GC.K.vecL_cmul hmax _ _

end Generic

section Red

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

lemma cpowL_mem {mc : MaxCert K} (hm : Risch.GC.C6.I3 q mc.m) (n : ℕ) {u : List (Poly K)} (hu : IL q u) (k : ℕ) :
    IL q (cpowL mc n u k) := by
  induction k with
  | zero => exact hu
  | succ k ih => exact Risch.GC.C6.cmul_mem q hm n ih hu

lemma cpowL_rc {mc : MaxCert K} (hm : Risch.GC.C6.I3 q mc.m) (n : ℕ) {u : List (Poly K)} (hu : IL q u) (k : ℕ) :
    cpowL (rcMC q mc) n (rcL q u) k = rcL q (cpowL mc n u k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show Risch.GC.cmul (rcMC q mc) n (cpowL (rcMC q mc) n (rcL q u) k) (rcL q u) = _
    rw [ih]
    exact Risch.GC.C6.cmul_rc q hm n (cpowL_mem q hm n hu k) hu

end Red

section Prime

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]

/-- `redMCK` gives an integral certificate and its reduction. -/
lemma redMCK_spec {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {mc : MaxCert K} {mc0 : MaxCert (ZMod R.p)}
    (hmc0 : Risch.GC.C6.redMCK R mc = some mc0) :
    IMC (RedData.ofPrime R hR) mc ∧ mc0 = rcMC (RedData.ofPrime R hR) mc := by
  have hmcI : IMC (RedData.ofPrime R hR) mc :=
    Risch.GC.C6.IMC_of_redMCG _ (by rw [← Risch.GC.C6c.Gate.RowSameB.redMCK_eq_G R hR, hmc0]; rfl)
  refine ⟨hmcI, ?_⟩
  have h := hmc0
  rw [Risch.GC.C6c.Gate.RowSameB.redMCK_eq_G R hR, Risch.GC.C6.redMC_eq _ hmcI] at h
  exact (Option.some.inj h).symm

/-- **B1 `exists_pow_coords`.** Powers in the lattice keep integral coordinates, and reduce to powers on `C₀`. -/
theorem exists_pow_coords {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K} [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} (hmax : Risch.GC.K.BasisFacts C B mc)
    {C0 : Curve (ZMod R.p)} [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    {B0 : OrderBasis (ZMod R.p)} {mc0 : MaxCert (ZMod R.p)} (hmax0 : Risch.GC.K.BasisFacts C0 B0 mc0)
    (hC0 : Risch.GC.C6.redCK R C = some C0) (hmc0 : Risch.GC.C6.redMCK R mc = some mc0)
    (u : List (Poly K)) (hu : IL (RedData.ofPrime R hR) u) (k : ℕ) (hk : 1 ≤ k) :
    ∃ uk, IL (RedData.ofPrime R hR) uk ∧ Risch.GC.K.zOC hmax uk = Risch.GC.K.zOC hmax u ^ k ∧
      Risch.GC.K.zOC hmax0 (rcL (RedData.ofPrime R hR) uk) =
        Risch.GC.K.zOC hmax0 (rcL (RedData.ofPrime R hR) u) ^ k := by
  obtain ⟨-, rfl⟩ := Risch.GC.C6c.Gate.PlaceA.redCK_spec R hR hC0
  obtain ⟨hmcI, rfl⟩ := redMCK_spec R hR hmc0
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hm3 : Risch.GC.C6.I3 (RedData.ofPrime R hR) mc.m := hmcI.2.1
  refine ⟨cpowL mc C.n u j, cpowL_mem _ hm3 C.n hu j, zOC_cpowL hmax u j, ?_⟩
  rw [← cpowL_rc _ hm3 C.n hu j]
  exact zOC_cpowL hmax0 (rcL _ u) j

/-! ## B3: the inclusion at a finite place -/

/-- `z ∈ P^k` for the place ideal of a checked expansion reads as `t^k ∣ σ(z)`. -/
lemma X_pow_dvd_of_mem_pow {F : Type} [Field F] [DecidableEq F] {W' : Type} [Inhabited W'] {C : Curve F}
    [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF C)] {w : Risch.GC.K.PlaceWK F W'}
    [Fact (Irreducible (tp w.μ))] {ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ w.μ)}
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε) {P : Ideal (Risch.GC.K.OC C)}
    (hv : Risch.GC.K.IsPlaceValuation C ε P) (z : Risch.GC.K.OC C) (k : ℕ) :
    z ∈ P ^ k ↔ PowerSeries.X ^ k ∣ Risch.GC.K.sigmaW hε z := by
  rw [hv z k, ← Risch.GC.K.mem_comap_pow_iff, Ideal.mem_comap, Ideal.mem_span_singleton]

/-- **B3 `incl_fin`.** A lattice element with integral coordinates in the `K`-place `P` of the checked witness `w`
reduces into the place `Q` that the checked reduced witness `redPlaceAt R w μk πj` names. No exactness witness:
the precision comes from `C₀`'s own place check (`den_visible`). -/
theorem incl_fin {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) [PerfectField K] (S : IrrCertSystem K W) {C : Curve K}
    [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K}
    (hmax : Risch.GC.K.BasisFacts C B mc)
    {π : Poly K} {w : Risch.GC.K.PlaceWK K W} (hw : Risch.GC.K.checkPlaceK S C B π w = true)
    (hint : intPlace R w = true)
    {C0 : Curve (ZMod R.p)} [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    {B0 : OrderBasis (ZMod R.p)} {mc0 : MaxCert (ZMod R.p)} (hmax0 : Risch.GC.K.BasisFacts C0 B0 mc0)
    (hC0 : Risch.GC.C6.redCK R C = some C0) (hB0 : Risch.GC.C6.redBK R B = some B0)
    (hmc0 : Risch.GC.C6.redMCK R mc = some mc0)
    {μk πj : Poly (ZMod R.p)} (hm : ModRed (RedData.ofPrime R hR) w.μ μk)
    (hw0 : Risch.GC.K.checkPlaceK (Risch.GC.C6c.Ord.irrZp R.p) C0 B0 πj (redPlaceAt R w μk πj) = true)
    {P : Ideal (Risch.GC.K.OC C)} (hP : Risch.GC.K.PlaceIs C w P)
    {Q : Ideal (Risch.GC.K.OC C0)} (hQ : Risch.GC.K.PlaceIs C0 (redPlaceAt R w μk πj) Q)
    (u : List (Poly K)) (hu : IL (RedData.ofPrime R hR) u) (hmem : Risch.GC.K.zOC hmax u ∈ P) :
    Risch.GC.K.zOC hmax0 (rcL (RedData.ofPrime R hR) u) ∈ Q := by
  have pc := Risch.GC.K.placeCheck_of hw
  have pc0 := Risch.GC.K.placeCheck_of hw0
  have : Fact (Irreducible (tp w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have : Fact (Irreducible (tp (redPlaceAt R w μk πj).μ)) := ⟨(Risch.GC.C6c.Ord.irrZp R.p).sound _ _ pc0.μIrr⟩
  obtain ⟨ε, hε, hv⟩ := hP
  obtain ⟨ε0, hε0, hv0⟩ := hQ
  have hμm : (tp w.μ).Monic := hm.monic
  have hμm0 : (tp (redPlaceAt R w μk πj).μ).Monic := hm.kmonic
  set N := w.ys.length with hN
  set T := max (w.M + 1) (N + 1) with hT
  have hlen0 : (redPlaceAt R w μk πj).ys.length = N := List.length_map _
  have hT0 : max ((redPlaceAt R w μk πj).M + 1) ((redPlaceAt R w μk πj).ys.length + 1) = T := by
    rw [hlen0]; rfl
  -- `C₀`'s check: the denominator order is visible, `ō + 1 < N` (so `N ≥ 2`)
  have hvis := Risch.GC.K.den_visible hw0 (rcL (RedData.ofPrime R hR) u)
  rw [hT0, hlen0] at hvis
  obtain ⟨uN, huN, hzN, hz0N⟩ :=
    exists_pow_coords R hR hmax hmax0 hC0 hmc0 u hu N (by omega)
  -- over `K`: `t^N ∣ σ(z^N)`, so the numerator vanishes below `N`
  have hdvd : PowerSeries.X ^ N ∣ Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax uN) := by
    rw [hzN, ← X_pow_dvd_of_mem_pow hε hv]
    exact Ideal.pow_mem_pow hmem N
  have hB2 := sepI_of_pow hε hmax hμm (T := T) (by omega) uN N hdvd
  -- the layer: `sord` only grows under reduction
  obtain ⟨hnum, -⟩ := Risch.GC.C6c.Gate.SRp_elemSeries R hR C B hC0 hB0 w hint μk πj hm T uN
    (rcL (RedData.ofPrime R hR) uN) huN (fun j => Risch.GC.C6.lget_rcL _ uN j)
  have hle := Risch.GC.C6c.Gate.sord_le_red hm T hnum
  -- over `C₀`: the denominator series does not depend on the element
  have hvisN : sord μk T ((redPlaceAt R w μk πj).elemSeries C0 B0 T (rcL (RedData.ofPrime R hR) uN)).2 + 1 <
      N := by
    have := Risch.GC.K.den_visible hw0 (rcL (RedData.ofPrime R hR) uN)
    rw [hT0, hlen0] at this
    exact this
  have hmem0 := Risch.GC.K.sep_mem hε0 hmax0 hμm0 (T := T) (by rw [hlen0]; omega)
    (rcL (RedData.ofPrime R hR) uN) (by rw [hlen0]; exact hvisN)
    (show sord μk T ((redPlaceAt R w μk πj).elemSeries C0 B0 T (rcL (RedData.ofPrime R hR) uN)).1 >
      sord μk T ((redPlaceAt R w μk πj).elemSeries C0 B0 T (rcL (RedData.ofPrime R hR) uN)).2 by omega)
  rw [hz0N] at hmem0
  have hz : Risch.GC.K.zOC hmax0 (rcL (RedData.ofPrime R hR) u) ∈ Risch.GC.K.placeW hε0 :=
    have hpr : (Risch.GC.K.placeW hε0).IsPrime := Risch.GC.K.placeIdeal_isPrime _ _ _
    hpr.mem_of_pow_mem N hmem0
  have h1 := (X_pow_dvd_of_mem_pow hε0 hv0 (Risch.GC.K.zOC hmax0 (rcL (RedData.ofPrime R hR) u)) 1).2
  rw [pow_one, pow_one] at h1
  apply h1
  rw [Risch.GC.K.mem_placeIdeal_iff, ← PowerSeries.X_dvd_iff] at hz
  exact hz

end Prime

end Risch.GC.C6c3b
