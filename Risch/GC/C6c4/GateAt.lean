import Risch.GC.C6c4.RowSame
import Risch.GC.C6c4.FibreAlg
import Risch.GC.C6c4.GateAtList

/-!
# ADR 0065 C6c-4b L4: the per-prime gate and its cofiniteness

Signed statement draft v1 (2026-12-18, sha256 `2e7882e2664a5e94…`; ADR 0065 §28.25), texts verbatim.
-/


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Gate

open CompPoly Risch Risch.GC Risch.AlgC Polynomial
open Risch.GC.C6 (RedData PI rc rcL rPoly IL rcC rcB rcMC IC IB IMC)
open Risch.GC.K (DegOnePrime DegOnePrimeSystem PlaceWK FibreWK WSuppK checkPlaceK)
open Risch.GC.C6c.Ord

local notation "tp" => CPolynomial.toPoly

/-! ## L4 the per-prime gate and its cofiniteness (items 0–4, 10–17) -/

section Gate

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- **L4-D1 `FibreAt`.** The prime-dependent facts about one fibre (`C`, `B`: the curve and basis the fibre is
checked against: `C`, `B` for a finite fibre, `C.atInf`, `Bi` for the fibre at infinity): every place's `μ̄` is
squarefree; its two exactness witnesses (`PlaceBez`) and every separator row's numerator witness at `wj` are
integral; the spanning coefficients of L3-6 exist with integral coefficients. -/
def FibreAt (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K) (fw : FibreWK K W) : Prop :=
  (∀ w ∈ fw.places, Squarefree (tp (redP0 R w.μ)) ∧ PlaceBez R C B w ∧
    ∀ l < w.μ.natDegree, ∃ a : Fin (w.μ.natDegree / fw.π.natDegree) → Poly K, (∀ i, intP R (a i) = true) ∧
      tp w.μ ∣ X ^ l - ∑ i, (tp (a i)).comp (tp w.α) * X ^ (i : ℕ)) ∧
  ∀ ab ∈ (Risch.GC.K.fibrePairs fw.places.length).zip fw.sep,
    BezR R (fw.places.getD ab.1.2 default).μ
      (max ((fw.places.getD ab.1.2 default).M + 1) ((fw.places.getD ab.1.2 default).ys.length + 1))
      ((fw.places.getD ab.1.2 default).elemSeries C B
        (max ((fw.places.getD ab.1.2 default).M + 1) ((fw.places.getD ab.1.2 default).ys.length + 1)) ab.2).1

/-- **L4-D2 `GateAt` (amended, §28.27 (A)).** As signed, plus `goodS` (the support pair's good reduction,
`goodInfCK`), and `inf` on the support's pair: `FibreAt R C.atInf Bs s.inf`. `good` stays on the accepted pair. -/
structure GateAt (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K)
    (Bi : OrderBasis K) (mci : MaxCert K) (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : WSuppK K W) :
    Prop where
  p2 : R.p ≠ 2
  pn : C.n % R.p ≠ 0
  good : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true
  goodS : goodInfCK R C Bs mcs = true
  lcu : ∀ a ∈ C.low, a ≠ 0 → R.res (tp a).leadingCoeff ≠ 0
  int : intSuppC R s = true
  sqπ : ∀ fw ∈ s.fins, Squarefree (tp (redP0 R fw.π))
  copπ : ∀ i j, i < j → j < s.fins.length →
    IsCoprime (tp (redP0 R (s.fins.getD i default).π)) (tp (redP0 R (s.fins.getD j default).π))
  fins : ∀ fw ∈ s.fins, FibreAt R C B fw
  inf : FibreAt R C.atInf Bs s.inf

/-! ### Helpers for `redGate_of_at` (fork D1; untrusted, proofs only) -/

namespace GateD

theorem head_lget {F : Type} [Field F] [DecidableEq F] (l : List (Poly F)) : l.head! = lget l 0 := by
  cases l <;> rfl

theorem monic_of_lc {F : Type} [Field F] [DecidableEq F] {a : Poly F} (h : a.leadingCoeff = 1) : (tp a).Monic := by
  rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, h]

theorem natDegree_pos_of_irr {F : Type} [Field F] [DecidableEq F] {a : Poly F} (h : Irreducible (tp a)) :
    0 < a.natDegree := by
  rw [CPolynomial.natDegree_toPoly]
  exact Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible h)

theorem tp_dvd {F : Type} [Field F] [DecidableEq F] {a b : Poly F} (h : a ∣ b) : tp a ∣ tp b := by
  simpa [CPolynomial.ringEquiv_apply] using map_dvd (CPolynomial.ringEquiv (R := F)) h

theorem getD_of_getElem? {α : Type*} [Inhabited α] {l : List α} {i : ℕ} {x : α} (h : l[i]? = some x) :
    l.getD i default = x := by
  rw [List.getD_eq_getElem?_getD, h, Option.getD_some]

theorem zip_getElem?_fst {α β : Type*} {l : List α} {l' : List β} {i : ℕ} {x : α × β}
    (h : (l.zip l')[i]? = some x) : l[i]? = some x.1 := by
  rw [List.getElem?_zip_eq_some] at h
  exact h.1

theorem lt_of_getElem? {α : Type*} {l : List α} {i : ℕ} {x : α} (h : l[i]? = some x) : i < l.length := by
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 h
  exact hi

section Prime

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

theorem intPlace_μα {w : PlaceWK K W} (h : intPlace R w = true) : intP R w.μ = true ∧ intP R w.α = true := by
  unfold intPlace at h
  rw [List.all_eq_true] at h
  exact ⟨h _ (by simp), h _ (by simp)⟩

theorem red_monic {a : Poly K} (ha : a ∈ PI (RedData.ofPrime R hR)) (h : a.leadingCoeff = 1) :
    (redP0 R a).leadingCoeff = 1 ∧ (redP0 R a).natDegree = a.natDegree := by
  rw [redP0_eq R hR ha]
  have hlc : (tp a).leadingCoeff = 1 := by rw [← CPolynomial.leadingCoeff_toPoly, h]
  have hρ : (RedData.ofPrime R hR).ρ (tp a).leadingCoeff ≠ 0 := by
    rw [hlc, (RedData.ofPrime R hR).ρ_one]; exact one_ne_zero
  have hd := Risch.GC.C6.natDegree_rc_eq (RedData.ofPrime R hR) hρ
  refine ⟨?_, hd⟩
  rw [CPolynomial.leadingCoeff_toPoly, Polynomial.leadingCoeff, ← CPolynomial.natDegree_toPoly, hd,
    CPolynomial.natDegree_toPoly, Risch.GC.C6.tp_rc, Risch.GC.C6.coeff_rPoly, ← Polynomial.leadingCoeff, hlc,
    (RedData.ofPrime R hR).ρ_one]

theorem modRed_of {μ : Poly K} {μk : Poly (ZMod R.p)} {L : List (Poly (ZMod R.p))}
    (hμ : μ ∈ PI (RedData.ofPrime R hR)) (hlc : μ.leadingCoeff = 1) (hk : μk.leadingCoeff = 1) (hmem : μk ∈ L)
    (hprod : L.prod = redP0 R μ) : ModRed (RedData.ofPrime R hR) μ μk :=
  ⟨hμ, monic_of_lc hlc, monic_of_lc hk, by
    rw [← redP0_eq R hR hμ, ← hprod]; exact tp_dvd (List.dvd_prod hmem)⟩

/-- The `K`-level root conjunct, reduced (through `SRp` at the modulus `μ̄` itself). -/
theorem root_red {μ π α : Poly K} (hμ : μ ∈ PI (RedData.ofPrime R hR)) (hlc : μ.leadingCoeff = 1)
    (hπ : π ∈ PI (RedData.ofPrime R hR)) (hα : α ∈ PI (RedData.ofPrime R hR))
    (h : nred μ (sevalQ μ 1 π [α]).head! = 0) :
    tp (redP0 R μ) ∣ (tp (redP0 R π)).comp (tp (redP0 R α)) := by
  rw [redP0_eq R hR hμ, redP0_eq R hR hπ, redP0_eq R hR hα]
  have hm1 := (red_monic R hR hμ hlc).1
  rw [redP0_eq R hR hμ] at hm1
  have hm : ModRed (RedData.ofPrime R hR) μ (rc (RedData.ofPrime R hR) μ) :=
    ⟨hμ, monic_of_lc hlc, monic_of_lc hm1, dvd_refl _⟩
  have hx : SRp (RedData.ofPrime R hR) (rc (RedData.ofPrime R hR) μ) [α] [rc (RedData.ofPrime R hR) α] := by
    have := SRp_rcL (q := RedData.ofPrime R hR) (rc (RedData.ofPrime R hR) μ) (u := [α])
      (fun x hx => by simp only [List.mem_singleton] at hx; exact hx ▸ hα)
    simpa [Risch.GC.C6.rcL] using this
  have hs := SRp_sevalQ hm 1 hπ hx 0
  have h0 := nred_zero_red hm hs.1 hs.2 (by rw [← head_lget]; exact h)
  exact (sevalQ_one_head _ _ _ (monic_of_lc hm1)).1 (by rw [head_lget]; exact h0)

end Prime

/-- What a checked place gives (the conjuncts used here). -/
theorem placeFacts {S : IrrCertSystem K W} {C : Curve K} {B : OrderBasis K} {π : Poly K} {w : PlaceWK K W}
    (h : checkPlaceK S C B π w = true) :
    π.leadingCoeff = 1 ∧ w.μ.leadingCoeff = 1 ∧ Irreducible (tp π) ∧ Irreducible (tp w.μ) ∧
      nred w.μ (sevalQ w.μ 1 π [w.α]).head! = 0 := by
  unfold checkPlaceK at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hπ, hμ, hπc, hμc, -, hroot, -⟩ := h
  exact ⟨hπ, hμ, S.sound _ _ hπc, S.sound _ _ hμc, hroot⟩

end GateD

namespace GateD

section Fibre

variable (R : DegOnePrime K) [Fact R.p.Prime]

/-- `redFibre`'s list of reduced places `(K-place index, μk, multiplicity)`. -/
def plOf (fw : FibreWK K W) (ms : List ℤ) (πj : Poly (ZMod R.p)) : List (ℕ × Poly (ZMod R.p) × ℤ) :=
  ((fw.places.zip ms).zipIdx).flatMap fun pr =>
    ((facZp R.p (redP0 R pr.1.1.μ)).filter fun μk =>
      nred μk (sevalQ μk 1 πj [redP0 R pr.1.1.α]).head! == 0).map fun μk => (pr.2, μk, pr.1.2)

theorem redFibre_eq (n : ℕ) (mc0 : MaxCert (ZMod R.p)) (fw : FibreWK K W) (ms : List ℤ) (πj : Poly (ZMod R.p)) :
    redFibre R n mc0 fw ms πj =
      (⟨πj, (plOf R fw ms πj).map fun a => redPlaceAt R (fw.places.getD a.1 default) a.2.1 πj,
        (Risch.GC.K.fibrePairs (plOf R fw ms πj).length).map fun ab =>
          if ((plOf R fw ms πj).getD ab.1 (0, 0, 0)).1 = ((plOf R fw ms πj).getD ab.2 (0, 0, 0)).1 then
            Risch.AlgC.M2.polyAtCoords n mc0 ((plOf R fw ms πj).getD ab.1 (0, 0, 0)).2.1
              ((fw.places.getD ((plOf R fw ms πj).getD ab.1 (0, 0, 0)).1 default).resgen.map (redP0 R))
          else (fw.sep.getD ((Risch.GC.K.fibrePairs fw.places.length).idxOf
            (((plOf R fw ms πj).getD ab.1 (0, 0, 0)).1, ((plOf R fw ms πj).getD ab.2 (0, 0, 0)).1)) []).map
              (redP0 R)⟩,
        (plOf R fw ms πj).map (·.2.2)) := rfl

theorem mem_plOf {fw : FibreWK K W} {ms : List ℤ} {πj : Poly (ZMod R.p)} {a : ℕ × Poly (ZMod R.p) × ℤ}
    (ha : a ∈ plOf R fw ms πj) :
    ∃ w, fw.places[a.1]? = some w ∧ a.2.1 ∈ facZp R.p (redP0 R w.μ) ∧
      nred a.2.1 (sevalQ a.2.1 1 πj [redP0 R w.α]).head! = 0 := by
  obtain ⟨b, hb, hm, -⟩ := mem_pl (l := fw.places.zip ms) (F := fun b => (facZp R.p (redP0 R b.1.μ)).filter
    fun μk => nred μk (sevalQ μk 1 πj [redP0 R b.1.α]).head! == 0) (d := fun b => b.2) ha
  rw [List.mem_filter, beq_iff_eq] at hm
  exact ⟨b.1, zip_getElem?_fst hb, hm.1, hm.2⟩

theorem pairwise_plOf (fw : FibreWK K W) (ms : List ℤ) (πj : Poly (ZMod R.p))
    (hnd : ∀ w ∈ fw.places, (facZp R.p (redP0 R w.μ)).Nodup) :
    (plOf R fw ms πj).Pairwise (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 ≠ b.2.1)) := by
  unfold plOf
  exact pairwise_pl (fw.places.zip ms) (fun b => (facZp R.p (redP0 R b.1.μ)).filter fun μk =>
      nred μk (sevalQ μk 1 πj [redP0 R b.1.α]).head! == 0) (fun b => b.2)
    fun b hb => (hnd b.1 (List.of_mem_zip hb).1).filter _

variable {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

include hR in
theorem isFac_place {S : IrrCertSystem K W} {C : Curve K} {B : OrderBasis K} {π : Poly K} {w : PlaceWK K W}
    (hc : checkPlaceK S C B π w = true) (hw : intPlace R w = true) (hsq : Squarefree (tp (redP0 R w.μ))) :
    IsFac (redP0 R w.μ) (facZp R.p (redP0 R w.μ)) := by
  obtain ⟨-, hμlc, -, hμirr, -⟩ := placeFacts hc
  have hμ := (intP_iff R hR _).1 (intPlace_μα R hw).1
  obtain ⟨h1, h2⟩ := red_monic R hR hμ hμlc
  exact facZp_spec R.p _ h1 (by rw [h2]; exact natDegree_pos_of_irr hμirr) hsq

/-- Everything a reduced place of `plOf` needs. -/
theorem plOf_place {S : IrrCertSystem K W} {C : Curve K} {B : OrderBasis K} {fw : FibreWK K W} {ms : List ℤ}
    {πj : Poly (ZMod R.p)} (hc : ∀ w ∈ fw.places, checkPlaceK S C B fw.π w = true)
    (hpl : ∀ w ∈ fw.places, intPlace R w = true) (hsq : ∀ w ∈ fw.places, Squarefree (tp (redP0 R w.μ)))
    {a : ℕ × Poly (ZMod R.p) × ℤ} (ha : a ∈ plOf R fw ms πj) :
    ∃ w, fw.places[a.1]? = some w ∧ w ∈ fw.places ∧ ModRed (RedData.ofPrime R hR) w.μ a.2.1 ∧
      a.2.1.leadingCoeff = 1 ∧ Irreducible (tp a.2.1) ∧ tp a.2.1 ∣ tp (redP0 R w.μ) ∧
      nred a.2.1 (sevalQ a.2.1 1 πj [redP0 R w.α]).head! = 0 := by
  obtain ⟨w, hw, hmem, hroot⟩ := mem_plOf R ha
  have hwm : w ∈ fw.places := List.mem_of_getElem? hw
  have hF := isFac_place R hR (hc w hwm) (hpl w hwm) (hsq w hwm)
  obtain ⟨hk1, hkirr⟩ := hF.2.2 _ hmem
  obtain ⟨-, hμlc, -, -, -⟩ := placeFacts (hc w hwm)
  have hμ := (intP_iff R hR _).1 (intPlace_μα R (hpl w hwm)).1
  exact ⟨w, hw, hwm, modRed_of R hR hμ hμlc hk1 hmem hF.1, hk1, hkirr, tp_dvd (hF.1 ▸ List.dvd_prod hmem), hroot⟩

end Fibre

end GateD

namespace GateD

section FibreCheck

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

theorem getD_map_lt {α β : Type*} [Inhabited β] (l : List α) (g : α → β) (d : α) {i : ℕ} (hi : i < l.length) :
    (l.map g).getD i default = g (l.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]

include hR in
/-- The block sum of one `K`-place (items 8–9): `Σ_{μk over πj} deg μk / deg πj = deg μ / deg π`. -/
theorem block_sum {S : IrrCertSystem K W} {C : Curve K} {B : OrderBasis K} {fw : FibreWK K W} {w : PlaceWK K W}
    (hc : checkPlaceK S C B fw.π w = true) (hdvdK : w.μ.natDegree % fw.π.natDegree = 0)
    (hw : intPlace R w = true) (hπint : intP R fw.π = true) (hsq : Squarefree (tp (redP0 R w.μ)))
    (hspan : ∀ l < w.μ.natDegree, ∃ a : Fin (w.μ.natDegree / fw.π.natDegree) → Poly K,
      (∀ i, intP R (a i) = true) ∧ tp w.μ ∣ X ^ l - ∑ i, (tp (a i)).comp (tp w.α) * X ^ (i : ℕ))
    {Lp : List (Poly (ZMod R.p))} (hLp : IsFac (redP0 R fw.π) Lp) {πj : Poly (ZMod R.p)} (hπj : πj ∈ Lp) :
    (((facZp R.p (redP0 R w.μ)).filter fun μk => nred μk (sevalQ μk 1 πj [redP0 R w.α]).head! == 0).map
      fun c => c.natDegree / πj.natDegree).sum = w.μ.natDegree / fw.π.natDegree := by
  obtain ⟨hπlc, hμlc, hπirr, hμirr, hroot⟩ := placeFacts hc
  have hμ := (intP_iff R hR _).1 (intPlace_μα R hw).1
  have hα := (intP_iff R hR _).1 (intPlace_μα R hw).2
  have hπ := (intP_iff R hR _).1 hπint
  have hF := isFac_place R hR hc hw hsq
  obtain ⟨hj1, hjirr⟩ := hLp.2.2 πj hπj
  have hdpos := natDegree_pos_of_irr hjirr
  set f := w.μ.natDegree / fw.π.natDegree
  have hsum := fibreSum (redP0 R w.μ) (redP0 R fw.π) (redP0 R w.α) _ Lp f hF hLp
    (root_red R hR hμ hμlc hπ hα hroot)
    (by rw [(red_monic R hR hμ hμlc).2, (red_monic R hR hπ hπlc).2]
        exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvdK)).symm)
    (fun l hl => by
      rw [(red_monic R hR hμ hμlc).2] at hl
      obtain ⟨a, ha, hd⟩ := hspan l hl
      refine ⟨fun i => tp (rc (RedData.ofPrime R hR) (a i)), ?_⟩
      rw [redP0_eq R hR hμ, redP0_eq R hR hα]
      exact span_red _ w.μ w.α hμ (monic_of_lc hμlc) hα l a (fun i => (intP_iff R hR _).1 (ha i)) hd)
    πj hπj
  apply Nat.eq_of_mul_eq_mul_right hdpos
  rw [show (((facZp R.p (redP0 R w.μ)).filter fun μk => nred μk (sevalQ μk 1 πj [redP0 R w.α]).head! == 0).map
      fun c => c.natDegree / πj.natDegree) = ((((facZp R.p (redP0 R w.μ)).filter fun μk =>
        nred μk (sevalQ μk 1 πj [redP0 R w.α]).head! == 0).map fun c => c.natDegree).map (· / πj.natDegree)) by
      rw [List.map_map]; rfl, sum_div_mul, hsum]
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨c, hc', rfl⟩ := hx
  rw [List.mem_filter, beq_iff_eq] at hc'
  have hcF := hF.2.2 c hc'.1
  exact deg_dvd_of_over c πj _ hcF.2 hjirr hj1 ((sevalQ_one_head _ _ _ (monic_of_lc hcF.1)).1 hc'.2)

include hR in
/-- **The reduced fibre passes `checkFibreK irrZp`** (items 6–12, for one `K`-fibre and one factor `πj`). -/
theorem checkFibre_red (S : IrrCertSystem K W) (Cc : Curve K) [Fact (Irreducible Cc.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF Cc)] {Bc : OrderBasis K} {mcc : MaxCert K}
    (hmax : Risch.GC.K.BasisFacts Cc Bc mcc) {C0 : Curve (ZMod R.p)} {B0 : OrderBasis (ZMod R.p)}
    {mc0 : MaxCert (ZMod R.p)} (hC0 : Risch.GC.C6.redCK R Cc = some C0) (hB0 : Risch.GC.C6.redBK R Bc = some B0)
    (hmc0 : Risch.GC.C6.redMCK R mcc = some mc0) (hn0 : C0.n = Cc.n) (fw : FibreWK K W)
    (hfw : Risch.GC.K.checkFibreK S Cc Bc fw = true) (hπint : intP R fw.π = true)
    (hpl : ∀ w ∈ fw.places, intPlace R w = true) (hsep : ∀ u ∈ fw.sep, ∀ x ∈ u, intP R x = true)
    (hFA : FibreAt R Cc Bc fw) (ms : List ℤ) (hms : fw.places.length ≤ ms.length) {Lp : List (Poly (ZMod R.p))}
    (hLp : IsFac (redP0 R fw.π) Lp) {πj : Poly (ZMod R.p)} (hπj : πj ∈ Lp) (n : ℕ) (hn : n = Cc.n) :
    Risch.GC.K.checkFibreK (irrZp R.p) C0 B0 (redFibre R n mc0 fw ms πj).1 = true := by
  have hK := hfw
  rw [checkFibreK_eq] at hK
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hK
  obtain ⟨⟨⟨hK1, hK2⟩, hK3⟩, hK4⟩ := hK
  have hc : ∀ w ∈ fw.places, checkPlaceK S Cc Bc fw.π w = true := fun w hw => (hK1 w hw).1
  have hsq : ∀ w ∈ fw.places, Squarefree (tp (redP0 R w.μ)) := fun w hw => (hFA.1 w hw).1
  obtain ⟨hj1, hjirr⟩ := hLp.2.2 πj hπj
  have hnd : ∀ w ∈ fw.places, (facZp R.p (redP0 R w.μ)).Nodup := fun w hw =>
    (isFac_place R hR (hc w hw) (hpl w hw) (hsq w hw)).2.1
  have hpw := pairwise_plOf R fw ms πj hnd
  rw [checkFibreK_eq, redFibre_eq]
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.length_map]
  refine ⟨⟨⟨fun x hx => ?_, ?_⟩, by simp⟩, ?_⟩
  · -- every reduced place checks, and `deg πj ∣ deg μk`
    rw [List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨w, hw, hwm, hmr, hk1, hkirr, hkd, hroot⟩ := plOf_place R hR hc hpl hsq ha
    rw [getD_of_getElem? hw]
    refine ⟨checkPlaceK_red R hR S Cc Bc fw.π w (hc w hwm) hC0 hB0 (hpl w hwm) a.2.1 πj hk1 hkirr hkd hj1 hjirr
      hroot (hFA.1 w hwm).2.1, Nat.mod_eq_zero_of_dvd ?_⟩
    exact deg_dvd_of_over _ πj _ hkirr hjirr hj1 ((sevalQ_one_head _ _ _ (monic_of_lc hk1)).1 hroot)
  · -- the sum conjunct
    rw [List.map_map, hn0, ← hK2]
    have e1 : (fw.places.map fun w => w.e * (w.μ.natDegree / fw.π.natDegree)) =
        (fw.places.zip ms).map ((fun w : PlaceWK K W => w.e * (w.μ.natDegree / fw.π.natDegree)) ∘ Prod.fst) := by
      rw [← List.map_map, List.map_fst_zip hms]
    rw [e1]
    unfold plOf
    rw [sum_pl (fw.places.zip ms) (fun b => (facZp R.p (redP0 R b.1.μ)).filter fun μk =>
      nred μk (sevalQ μk 1 πj [redP0 R b.1.α]).head! == 0) (fun b => b.2) _
      ((fun w : PlaceWK K W => w.e * (w.μ.natDegree / fw.π.natDegree)) ∘ Prod.fst)]
    intro b hb i hi
    have hb1 : b.1 ∈ fw.places := (List.of_mem_zip hb).1
    simp only [Function.comp_apply, getD_of_getElem? (zip_getElem?_fst hi)]
    dsimp only [redPlaceAt]
    rw [List.sum_map_mul_left]
    congr 1
    exact block_sum R hR (hc _ hb1) (hK1 _ hb1).2 (hpl _ hb1) hπint (hsq _ hb1) (hFA.1 _ hb1).2.2 hLp hπj
  · -- the separator rows
    rw [zip_map_self]
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
    rw [mem_fibrePairs] at hab
    obtain ⟨hab, hb⟩ := hab
    have ha' : a < (plOf R fw ms πj).length := by omega
    dsimp only
    rw [getD_map_lt _ _ (0, 0, 0) ha', getD_map_lt _ _ (0, 0, 0) hb]
    have hA : (plOf R fw ms πj).getD a (0, 0, 0) ∈ plOf R fw ms πj := by
      rw [List.getD_eq_getElem _ _ ha']; exact List.getElem_mem _
    have hB : (plOf R fw ms πj).getD b (0, 0, 0) ∈ plOf R fw ms πj := by
      rw [List.getD_eq_getElem _ _ hb]; exact List.getElem_mem _
    have hrel := List.pairwise_iff_getElem.1 hpw a b ha' hb hab
    rw [← List.getD_eq_getElem _ (0, 0, 0) ha', ← List.getD_eq_getElem _ (0, 0, 0) hb] at hrel
    generalize (plOf R fw ms πj).getD a (0, 0, 0) = A at hA hrel ⊢
    generalize (plOf R fw ms πj).getD b (0, 0, 0) = Bq at hB hrel ⊢
    obtain ⟨wA, hwA, hwAm, hmA, -, hAirr, -, -⟩ := plOf_place R hR hc hpl hsq hA
    obtain ⟨wB, hwB, hwBm, hmB, -, hBirr, -, -⟩ := plOf_place R hR hc hpl hsq hB
    by_cases heq : A.1 = Bq.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true heq), ← heq, getD_of_getElem? hwA, hn]
      have hne : A.2.1 ≠ Bq.2.1 := by
        rcases hrel with h | h
        · omega
        · exact h.2
      rw [heq] at hwA
      rw [hwA] at hwB
      cases (Option.some_inj.1 hwB)
      exact sepRow_red_same R hR S Cc hmax fw.π wA (hc wA hwAm) hC0 hB0 hmc0 (hpl wA hwAm) A.2.1 Bq.2.1 πj
        hmA hmB hAirr hBirr hne (hFA.1 wA hwAm).2.1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false heq), getD_of_getElem? hwA, getD_of_getElem? hwB]
      have hlt : A.1 < Bq.1 := by
        rcases hrel with h | h
        · exact h
        · exact absurd h.1 heq
      have hmemP : (A.1, Bq.1) ∈ Risch.GC.K.fibrePairs fw.places.length :=
        mem_fibrePairs.2 ⟨hlt, lt_of_getElem? hwB⟩
      have hidx := List.idxOf_lt_length_iff.2 hmemP
      have hidx' : (Risch.GC.K.fibrePairs fw.places.length).idxOf (A.1, Bq.1) < fw.sep.length := hK3 ▸ hidx
      have hzip : ((A.1, Bq.1), fw.sep.getD ((Risch.GC.K.fibrePairs fw.places.length).idxOf (A.1, Bq.1)) []) ∈
          (Risch.GC.K.fibrePairs fw.places.length).zip fw.sep := by
        rw [List.mem_iff_getElem]
        refine ⟨(Risch.GC.K.fibrePairs fw.places.length).idxOf (A.1, Bq.1), by simp [hidx, hidx'], ?_⟩
        rw [List.getElem_zip, List.getElem_idxOf, List.getD_eq_getElem _ _ hidx']
      have hrow := hK4 _ hzip
      have hbn := hFA.2 _ hzip
      dsimp only at hrow hbn
      rw [getD_of_getElem? hwA, getD_of_getElem? hwB] at hrow
      rw [getD_of_getElem? hwB] at hbn
      have hu : fw.sep.getD ((Risch.GC.K.fibrePairs fw.places.length).idxOf (A.1, Bq.1)) [] ∈ fw.sep := by
        rw [List.getD_eq_getElem _ _ hidx']; exact List.getElem_mem _
      exact sepRow_red_diff R hR Cc Bc hC0 hB0 wA wB (hpl wA hwAm) (hpl wB hwBm) _ (hsep _ hu) A.2.1 Bq.2.1 πj
        hmA hmB hAirr hBirr hrow (hFA.1 wA hwAm).2.1 (hFA.1 wB hwBm).2.1 hbn

end FibreCheck

end GateD

namespace GateD

theorem zip_map_map {α β γ : Type*} (l : List α) (f : α → β) (g : α → γ) :
    (l.map f).zip (l.map g) = l.map fun x => (f x, g x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem sum_comm' {α β M : Type*} [AddCommMonoid M] (L1 : List α) (L2 : List β) (f : α → β → M) :
    (L1.map fun x => (L2.map fun y => f x y).sum).sum = (L2.map fun y => (L1.map fun x => f x y).sum).sum := by
  induction L1 with
  | nil => simp
  | cons a l ih => simp [ih, List.sum_map_add]

theorem sum_flatMap_id {α M : Type*} [AddCommMonoid M] (f : α → List M) :
    ∀ l : List α, (l.flatMap f).sum = (l.map fun a => (f a).sum).sum
  | [] => by simp
  | a :: l => by simp [List.flatMap_cons, sum_flatMap_id f l]

theorem natDegree_fac {F : Type} [Field F] [DecidableEq F] {m : Poly F} {L : List (Poly F)} (hL : IsFac m L) :
    (L.map fun c => c.natDegree).sum = m.natDegree := by
  have hp : tp m = ((L.map fun c => tp c : List F[X]) : Multiset F[X]).prod := by
    rw [Multiset.prod_coe, ← hL.1]
    have := map_list_prod (CPolynomial.ringEquiv (R := F)) L
    rw [CPolynomial.ringEquiv_apply] at this
    rw [this]
    exact congrArg List.prod (List.map_congr_left fun c _ => CPolynomial.ringEquiv_apply c)
  rw [CPolynomial.natDegree_toPoly, hp, Polynomial.natDegree_multiset_prod_of_monic]
  · simp [List.map_map, Function.comp_def, CPolynomial.natDegree_toPoly]
  · intro f hf
    simp only [Multiset.mem_coe, List.mem_map] at hf
    obtain ⟨c, hc, rfl⟩ := hf
    exact monic_of_lc (hL.2.2 c hc).1

theorem isFac_X {F : Type} [Field F] [DecidableEq F] : IsFac (pXK : Poly F) [pXK] := by
  refine ⟨by simp, List.nodup_singleton _, fun g hg => ?_⟩
  rw [List.mem_singleton] at hg
  subst hg
  have hX : tp (pXK : Poly F) = X := by rw [Risch.GC.pXK, CPolynomial.X_toPoly]
  refine ⟨?_, by rw [hX]; exact Polynomial.irreducible_X⟩
  rw [CPolynomial.leadingCoeff_toPoly, hX, Polynomial.leadingCoeff_X]

section Deg

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

theorem redFibre_len (n : ℕ) (mc0 : MaxCert (ZMod R.p)) (fw : FibreWK K W) (ms : List ℤ) (πj : Poly (ZMod R.p)) :
    (redFibre R n mc0 fw ms πj).2.length = (redFibre R n mc0 fw ms πj).1.places.length := by
  rw [redFibre_eq]; simp

include hR in
/-- **`deg D̄` over one `K`-fibre** (item 16): the reduced fibres over the factors `πj` of `π̄` carry the
`K`-fibre's degree (each `μk` lies over exactly one `πj`, L3-3). -/
theorem deg_red_fibre {S : IrrCertSystem K W} {C : Curve K} {B : OrderBasis K} (n : ℕ) (mc0 : MaxCert (ZMod R.p))
    (fw : FibreWK K W) (ms : List ℤ) (hc : ∀ w ∈ fw.places, checkPlaceK S C B fw.π w = true)
    (hpl : ∀ w ∈ fw.places, intPlace R w = true) (hπint : intP R fw.π = true)
    (hsq : ∀ w ∈ fw.places, Squarefree (tp (redP0 R w.μ))) {Lp : List (Poly (ZMod R.p))}
    (hLp : IsFac (redP0 R fw.π) Lp) :
    (Lp.map fun πj => (((redFibre R n mc0 fw ms πj).1.places.zip (redFibre R n mc0 fw ms πj).2).map
      fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum).sum =
      ((fw.places.zip ms).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum := by
  have e : ∀ πj, (((redFibre R n mc0 fw ms πj).1.places.zip (redFibre R n mc0 fw ms πj).2).map
      fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum = ((fw.places.zip ms).map fun b =>
        (((facZp R.p (redP0 R b.1.μ)).filter fun μk => nred μk (sevalQ μk 1 πj [redP0 R b.1.α]).head! == 0).map
          fun c => b.2 * (c.natDegree : ℤ)).sum).sum := by
    intro πj
    rw [redFibre_eq]
    dsimp only
    rw [zip_map_map, List.map_map]
    unfold plOf
    exact sum_pl (fw.places.zip ms) (fun b => (facZp R.p (redP0 R b.1.μ)).filter fun μk =>
      nred μk (sevalQ μk 1 πj [redP0 R b.1.α]).head! == 0) (fun b => b.2) _ _ fun b hb i hi => rfl
  simp only [e]
  rw [sum_comm']
  congr 1
  refine List.map_congr_left fun b hb => ?_
  have hb1 : b.1 ∈ fw.places := (List.of_mem_zip hb).1
  obtain ⟨hπlc, hμlc, hπirr, hμirr, hroot⟩ := placeFacts (hc _ hb1)
  have hμ := (intP_iff R hR _).1 (intPlace_μα R (hpl _ hb1)).1
  have hα := (intP_iff R hR _).1 (intPlace_μα R (hpl _ hb1)).2
  have hπ := (intP_iff R hR _).1 hπint
  have hF := isFac_place R hR (hc _ hb1) (hpl _ hb1) (hsq _ hb1)
  have hr := root_red R hR hμ hμlc hπ hα hroot
  simp only [List.sum_map_mul_left]
  rw [sum_filter_swap Lp hLp.2.1
    (fun μk πj => nred μk (sevalQ μk 1 πj [redP0 R b.1.α]).head! == 0) (fun c => (c.natDegree : ℤ))]
  · rw [← (red_monic R hR hμ hμlc).2, ← natDegree_fac hF]
    push_cast [List.map_map]
    rfl
  · intro x hx
    have hxF := hF.2.2 x hx
    have hxr : tp x ∣ (tp (redP0 R fw.π)).comp (tp (redP0 R b.1.α)) :=
      (tp_dvd (hF.1 ▸ List.dvd_prod hx)).trans hr
    obtain ⟨y, hy, hu⟩ := over_unique _ _ x Lp hLp hxF.2 hxr
    refine ⟨y, ⟨hy.1, ?_⟩, fun z hz => hu z ⟨hz.1, ?_⟩⟩
    · rw [beq_iff_eq, sevalQ_one_head _ _ _ (monic_of_lc hxF.1)]; exact hy.2
    · have := hz.2
      rw [beq_iff_eq, sevalQ_one_head _ _ _ (monic_of_lc hxF.1)] at this; exact this

end Deg

end GateD

namespace GateD

theorem fibre_pi {S : IrrCertSystem K W} {Cc : Curve K} {Bc : OrderBasis K} {fw : FibreWK K W}
    (h : Risch.GC.K.checkFibreK S Cc Bc fw = true) (hn : 0 < Cc.n) :
    fw.π.leadingCoeff = 1 ∧ Irreducible (tp fw.π) := by
  rw [checkFibreK_eq] at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := h
  cases hp : fw.places with
  | nil => rw [hp] at h2; simp at h2; omega
  | cons w l =>
    obtain ⟨hπ, -, hπirr, -, -⟩ := placeFacts (h1 w (by rw [hp]; exact List.mem_cons_self ..)).1
    exact ⟨hπ, hπirr⟩

section Good

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

theorem redCK_eq (C : Curve K) : Risch.GC.C6.redCK R C = Risch.GC.C6.redCG (RedData.ofPrime R hR) C := by
  have hf : Risch.GC.C6.redRatK R = Risch.GC.C6.redRatG (RedData.ofPrime R hR) := rfl
  have hP : Risch.GC.C6.redPK R = Risch.GC.C6.redPG (RedData.ofPrime R hR) := by
    funext a; simp only [Risch.GC.C6.redPK, Risch.GC.C6.redPG, hf]
  have hL : Risch.GC.C6.redLK R = Risch.GC.C6.redLG (RedData.ofPrime R hR) := by
    funext l; simp only [Risch.GC.C6.redLK, Risch.GC.C6.redLG, hP]
  simp only [Risch.GC.C6.redCK, Risch.GC.C6.redCG, hL]

/-- What good reduction gives: the five reductions are C6's `rc` forms, `C` is integral, and the reduced data are
accepted. -/
theorem good_eq {C : Curve K} {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hg : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) :
    IC (RedData.ofPrime R hR) C ∧ Risch.GC.C6.redCK R C = some (rcC (RedData.ofPrime R hR) C) ∧
      Risch.GC.C6.redBK R B = some (rcB (RedData.ofPrime R hR) B) ∧
      Risch.GC.C6.redMCK R mc = some (rcMC (RedData.ofPrime R hR) mc) ∧
      Risch.GC.C6.redBK R Bi = some (rcB (RedData.ofPrime R hR) Bi) ∧
      Risch.GC.C6.redMCK R mci = some (rcMC (RedData.ofPrime R hR) mci) ∧
      AC.checkAccept (rcC (RedData.ofPrime R hR) C) (rcB (RedData.ofPrime R hR) B)
        (rcMC (RedData.ofPrime R hR) mc) (rcB (RedData.ofPrime R hR) Bi) (rcMC (RedData.ofPrime R hR) mci) δ = true := by
  have hf : Risch.GC.C6.redRatK R = Risch.GC.C6.redRatG (RedData.ofPrime R hR) := rfl
  have hP : Risch.GC.C6.redPK R = Risch.GC.C6.redPG (RedData.ofPrime R hR) := by
    funext a; simp only [Risch.GC.C6.redPK, Risch.GC.C6.redPG, hf]
  have hL : Risch.GC.C6.redLK R = Risch.GC.C6.redLG (RedData.ofPrime R hR) := by
    funext l; simp only [Risch.GC.C6.redLK, Risch.GC.C6.redLG, hP]
  have hM : Risch.GC.C6.redMK R = Risch.GC.C6.redMG (RedData.ofPrime R hR) := by
    funext m; simp only [Risch.GC.C6.redMK, Risch.GC.C6.redMG, hL]
  have hM3 : Risch.GC.C6.redM3K R = Risch.GC.C6.redM3G (RedData.ofPrime R hR) := by
    funext m; simp only [Risch.GC.C6.redM3K, Risch.GC.C6.redM3G, hM]
  have hB : ∀ B, Risch.GC.C6.redBK R B = Risch.GC.C6.redBG (RedData.ofPrime R hR) B := fun B => by
    simp only [Risch.GC.C6.redBK, Risch.GC.C6.redBG, hL, hM]
  have hMC : ∀ c, Risch.GC.C6.redMCK R c = Risch.GC.C6.redMCG (RedData.ofPrime R hR) c := fun c => by
    simp only [Risch.GC.C6.redMCK, Risch.GC.C6.redMCG, hL, hM, hM3, hP]
  rw [Risch.GC.C6.goodRedCK_eq_G R hR] at hg
  unfold Risch.GC.C6.goodRedCG at hg
  rw [redCK_eq R hR, hB, hMC, hB, hMC]
  rcases h1 : Risch.GC.C6.redCG (RedData.ofPrime R hR) C with _ | C0
  · rw [h1] at hg; exact absurd hg (by simp)
  rcases h2 : Risch.GC.C6.redBG (RedData.ofPrime R hR) B with _ | B0
  · rw [h1, h2] at hg; exact absurd hg (by simp)
  rcases h3 : Risch.GC.C6.redMCG (RedData.ofPrime R hR) mc with _ | mc0
  · rw [h1, h2, h3] at hg; exact absurd hg (by simp)
  rcases h4 : Risch.GC.C6.redBG (RedData.ofPrime R hR) Bi with _ | Bi0
  · rw [h1, h2, h3, h4] at hg; exact absurd hg (by simp)
  rcases h5 : Risch.GC.C6.redMCG (RedData.ofPrime R hR) mci with _ | mci0
  · rw [h1, h2, h3, h4, h5] at hg; exact absurd hg (by simp)
  rw [h1, h2, h3, h4, h5] at hg
  have hIC := Risch.GC.C6.IC_of_redCG (RedData.ofPrime R hR) (by rw [h1]; rfl)
  have e1 := (Risch.GC.C6.redC_eq _ hIC).symm.trans h1
  have e2 := (Risch.GC.C6.redB_eq _ (Risch.GC.C6.IB_of_redBG (RedData.ofPrime R hR) (by rw [h2]; rfl))).symm.trans h2
  have e3 := (Risch.GC.C6.redMC_eq _ (Risch.GC.C6.IMC_of_redMCG (RedData.ofPrime R hR) (by rw [h3]; rfl))).symm.trans h3
  have e4 := (Risch.GC.C6.redB_eq _ (Risch.GC.C6.IB_of_redBG (RedData.ofPrime R hR) (by rw [h4]; rfl))).symm.trans h4
  have e5 := (Risch.GC.C6.redMC_eq _ (Risch.GC.C6.IMC_of_redMCG (RedData.ofPrime R hR) (by rw [h5]; rfl))).symm.trans h5
  rw [Option.some_inj] at e1 e2 e3 e4 e5
  subst e1 e2 e3 e4 e5
  exact ⟨hIC, rfl, rfl, rfl, rfl, rfl, hg⟩

end Good

end GateD

/-- What the support pair's good reduction gives (helper for `redGate_of_at`): `Bs`, `mcs` reduce to their `rc`
forms, and the reduced pair passes `checkMaxAt` on the reduced curve's `atInf`. -/
theorem goodInf_eq (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K}
    {Bs : OrderBasis K} {mcs : MaxCert K} (hIC : IC (RedData.ofPrime R hR) C)
    (hg : goodInfCK R C Bs mcs = true) :
    Risch.GC.C6.redBK R Bs = some (rcB (RedData.ofPrime R hR) Bs) ∧
      Risch.GC.C6.redMCK R mcs = some (rcMC (RedData.ofPrime R hR) mcs) ∧
      Risch.GC.checkMaxAt (rcC (RedData.ofPrime R hR) C).atInf (rcB (RedData.ofPrime R hR) Bs)
        (rcMC (RedData.ofPrime R hR) mcs) = true := by
  have hf : Risch.GC.C6.redRatK R = Risch.GC.C6.redRatG (RedData.ofPrime R hR) := rfl
  have hP : Risch.GC.C6.redPK R = Risch.GC.C6.redPG (RedData.ofPrime R hR) := by
    funext a; simp only [Risch.GC.C6.redPK, Risch.GC.C6.redPG, hf]
  have hL : Risch.GC.C6.redLK R = Risch.GC.C6.redLG (RedData.ofPrime R hR) := by
    funext l; simp only [Risch.GC.C6.redLK, Risch.GC.C6.redLG, hP]
  have hM : Risch.GC.C6.redMK R = Risch.GC.C6.redMG (RedData.ofPrime R hR) := by
    funext m; simp only [Risch.GC.C6.redMK, Risch.GC.C6.redMG, hL]
  have hM3 : Risch.GC.C6.redM3K R = Risch.GC.C6.redM3G (RedData.ofPrime R hR) := by
    funext m; simp only [Risch.GC.C6.redM3K, Risch.GC.C6.redM3G, hM]
  have hB : ∀ B, Risch.GC.C6.redBK R B = Risch.GC.C6.redBG (RedData.ofPrime R hR) B := fun B => by
    simp only [Risch.GC.C6.redBK, Risch.GC.C6.redBG, hL, hM]
  have hMC : ∀ c, Risch.GC.C6.redMCK R c = Risch.GC.C6.redMCG (RedData.ofPrime R hR) c := fun c => by
    simp only [Risch.GC.C6.redMCK, Risch.GC.C6.redMCG, hL, hM, hM3, hP]
  have hC : Risch.GC.C6.redCK R C = some (rcC (RedData.ofPrime R hR) C) := by
    rw [Risch.GC.C6c.Gate.GateD.redCK_eq R hR, Risch.GC.C6.redC_eq _ hIC]
  unfold goodInfCK at hg
  rw [hC, hB, hMC] at hg
  rcases h4 : Risch.GC.C6.redBG (RedData.ofPrime R hR) Bs with _ | Bs0
  · rw [h4] at hg; exact absurd hg (by simp)
  rcases h5 : Risch.GC.C6.redMCG (RedData.ofPrime R hR) mcs with _ | mcs0
  · rw [h4, h5] at hg; exact absurd hg (by simp)
  rw [h4, h5] at hg
  have e4 := (Risch.GC.C6.redB_eq _ (Risch.GC.C6.IB_of_redBG (RedData.ofPrime R hR) (by rw [h4]; rfl))).symm.trans h4
  have e5 := (Risch.GC.C6.redMC_eq _ (Risch.GC.C6.IMC_of_redMCG (RedData.ofPrime R hR) (by rw [h5]; rfl))).symm.trans h5
  rw [Option.some_inj] at e4 e5
  subst e4 e5
  exact ⟨by rw [hB, h4], by rw [hMC, h5], hg⟩

/-- **L4-1 `redGate_of_at` (amended, §28.27 (A)).** `hs` on the support's pair. -/
theorem redGate_of_at (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)
    (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : Risch.AlgC.M2.degWK s m = 0) (hone : mc.one.length ≤ C.n)
    (hat : GateAt R C B mc Bi mci Bs mcs δ s) :
    redGateC R C B mc Bi mci Bs mcs δ s m = true := by
  obtain ⟨hIC, hC, hB, hmc, hBi, hmci, hacc⟩ := Risch.GC.C6c.Gate.GateD.good_eq R hR hat.good
  obtain ⟨hBs, hmcs, hmaxi⟩ := goodInf_eq R hR hIC hat.goodS
  set q := RedData.ofPrime R hR with hq
  have hn : 0 < C.n := Risch.GC.C5b.OverK.n_pos_of_accept hA
  -- the support's integrality, the multiplicities' shape
  have hint := hat.int
  unfold intSuppC at hint
  simp only [List.all_eq_true, List.mem_append, List.mem_singleton, Bool.and_eq_true] at hint
  have hmK := hm
  simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hmK
  obtain ⟨⟨hmlen, hmfib⟩, hminf⟩ := hmK
  -- the fibre at infinity's curve
  have hlcu : Risch.GC.C6.LcUnit q C := hat.lcu
  have hCinf : Risch.GC.C6.redCK R C.atInf = some (rcC q C).atInf := by
    rw [Risch.GC.C6c.Gate.GateD.redCK_eq R hR, Risch.GC.C6.atInf_rc q hlcu, Risch.GC.C6.redC_eq q (Risch.GC.C6.IC_atInf q hIC)]
  have hredAll : redAll R C B mc Bi mci Bs mcs =
      some (rcC q C, rcB q B, rcMC q mc, rcB q Bi, rcMC q mci, rcB q Bs, rcMC q mcs) := by
    simp only [redAll, hC, hB, hmc, hBi, hmci, hBs, hmcs]; rfl
  -- facts per finite fibre
  have hfin : ∀ fw ∈ s.fins, IsFac (redP0 R fw.π) (facZp R.p (redP0 R fw.π)) := fun fw hfw => by
    obtain ⟨hπ1, hπirr⟩ := Risch.GC.C6c.Gate.GateD.fibre_pi (hs.fibs fw hfw) hn
    have hπ := (intP_iff R hR _).1 (hint fw (Or.inl hfw)).1.1
    obtain ⟨h1, h2⟩ := Risch.GC.C6c.Gate.GateD.red_monic R hR hπ hπ1
    exact facZp_spec R.p _ h1 (by rw [h2]; exact Risch.GC.C6c.Gate.GateD.natDegree_pos_of_irr hπirr) (hat.sqπ fw hfw)
  have hpi : redP0 R s.inf.π = pXK := by
    rw [hs.piInf, redP0_eq R hR (by simpa using Risch.GC.C6.X_mem q 1)]
    simpa using Risch.GC.C6.rc_X q 1
  have hLX : IsFac (redP0 R s.inf.π) [pXK] := by rw [hpi]; exact Risch.GC.C6c.Gate.GateD.isFac_X
  have hcK : ∀ {Cc : Curve K} {Bc : OrderBasis K} {fw : FibreWK K W}, Risch.GC.K.checkFibreK S Cc Bc fw = true →
      ∀ w ∈ fw.places, checkPlaceK S Cc Bc fw.π w = true := fun {Cc Bc fw} h w hw => by
    rw [checkFibreK_eq] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact (h.1.1.1 w hw).1
  unfold redGateC
  rw [hredAll]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨hat.p2, hat.pn⟩, hat.good⟩, hat.int⟩, ?_⟩
  set fs := (s.fins.zip m.fin).flatMap fun fm =>
    (facZp R.p (redP0 R fm.1.π)).map fun πj => redFibre R (rcC q C).n (rcMC q mc) fm.1 fm.2 πj with hfs
  have hs1 : (redSuppC R (rcC q C).n (rcMC q mc) (rcMC q mcs) s m).1.fins = fs.map Prod.fst := rfl
  have hs2 : (redSuppC R (rcC q C).n (rcMC q mc) (rcMC q mcs) s m).1.inf =
      (redFibre R (rcC q C).n (rcMC q mcs) s.inf m.inf pXK).1 := rfl
  have hm1 : (redSuppC R (rcC q C).n (rcMC q mc) (rcMC q mcs) s m).2.fin = fs.map Prod.snd := rfl
  have hm2 : (redSuppC R (rcC q C).n (rcMC q mc) (rcMC q mcs) s m).2.inf =
      (redFibre R (rcC q C).n (rcMC q mcs) s.inf m.inf pXK).2 := rfl
  have hmemfs : ∀ x ∈ fs, ∃ fm ∈ s.fins.zip m.fin, ∃ πj ∈ facZp R.p (redP0 R fm.1.π),
      x = redFibre R (rcC q C).n (rcMC q mc) fm.1 fm.2 πj := fun x hx => by
    rw [hfs, List.mem_flatMap] at hx
    obtain ⟨fm, hfm, hx⟩ := hx
    rw [List.mem_map] at hx
    obtain ⟨πj, hπj, rfl⟩ := hx
    exact ⟨fm, hfm, πj, hπj, rfl⟩
  have hfm_len : ∀ fm ∈ s.fins.zip m.fin, fm.1.places.length ≤ fm.2.length := fun fm hfm =>
    (hmfib fm hfm).ge
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · -- `mc0.one` is short
    simpa [rcMC, rcC] using hone
  · -- the reduced support checks
    have hacc' := hacc
    unfold AC.checkAccept at hacc'
    simp only [Bool.and_eq_true] at hacc'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmax, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hacc'
    simp only [Risch.GC.K.checkSuppK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
      bne_iff_ne, ne_eq, List.mem_range]
    refine ⟨⟨⟨⟨⟨hmax, hmaxi⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · -- finite fibres
      intro x hx
      rw [hs1, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨fm, hfm, πj, hπj, rfl⟩ := hmemfs y hy
      have hfw : fm.1 ∈ s.fins := (List.of_mem_zip hfm).1
      have hi := hint fm.1 (Or.inl hfw)
      exact Risch.GC.C6c.Gate.GateD.checkFibre_red R hR S C hs.fin hC hB hmc rfl fm.1 (hs.fibs _ hfw) hi.1.1
        hi.1.2
        hi.2
        (hat.fins _ hfw) fm.2 (hfm_len fm hfm) (hfin _ hfw) hπj _ rfl
    · -- the fibre at infinity
      rw [hs2]
      have hi := hint s.inf (Or.inr rfl)
      exact Risch.GC.C6c.Gate.GateD.checkFibre_red R hR S C.atInf hs.inf hCinf hBs hmcs rfl s.inf hs.fibInf hi.1.1
        hi.1.2
        hi.2
        hat.inf m.inf hminf.ge hLX (List.mem_singleton_self _) _ rfl
    · rw [hs2, Risch.GC.C6c.Gate.GateD.redFibre_eq]
    · -- distinct fibre polynomials
      have hps : (fs.map Prod.fst).map (·.π) = (s.fins.zip m.fin).flatMap fun fm => facZp R.p (redP0 R fm.1.π) := by
        rw [hfs, List.map_map, List.map_flatMap]
        congr 1
        funext fm
        rw [List.map_map]
        exact (List.map_congr_left fun πj _ => rfl).trans (List.map_id _)
      have hnd : ((s.fins.zip m.fin).flatMap fun fm => facZp R.p (redP0 R fm.1.π)).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun fm hfm => (hfin _ (List.of_mem_zip hfm).1).2.1, ?_⟩
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij g hgi hgj
        rw [List.getElem_zip] at hgi hgj
        have hjl : j < s.fins.length := by simp [List.length_zip] at hj; omega
        have hil : i < s.fins.length := by omega
        have hcop := hat.copπ i j hij hjl
        rw [List.getD_eq_getElem _ _ hil, List.getD_eq_getElem _ _ hjl] at hcop
        have hFi := hfin _ (List.getElem_mem hil)
        have hFj := hfin _ (List.getElem_mem hjl)
        exact (hFi.2.2 g hgi).2.not_isUnit (hcop.isUnit_of_dvd' (Risch.GC.C6c.Gate.GateD.tp_dvd (hFi.1 ▸ List.dvd_prod hgi))
          (Risch.GC.C6c.Gate.GateD.tp_dvd (hFj.1 ▸ List.dvd_prod hgj)))
      rw [hs1, hps]
      intro i hi j hj
      by_cases hij : i = j
      · exact Or.inl hij
      · refine Or.inr fun he => hij ?_
        unfold lget at he
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at he
        exact (hnd.getElem_inj_iff).1 he
  · -- the multiplicities are shaped
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨⟨by rw [hs1, hm1]; simp, ?_⟩, by rw [hs2, hm2]; exact Risch.GC.C6c.Gate.GateD.redFibre_len R _ _ _ _ _⟩
    rw [hs1, hm1, Risch.GC.C6c.Gate.GateD.zip_map_map]
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨fm, -, πj, -, rfl⟩ := hmemfs y hy
    exact Risch.GC.C6c.Gate.GateD.redFibre_len R _ _ _ _ _
  · -- `deg D̄ = deg D = 0`
    rw [← hdeg]
    unfold Risch.AlgC.M2.degWK Risch.GC.K.degEK
    rw [hs1, hm1, hs2, hm2, Risch.GC.C6c.Gate.GateD.zip_map_map, List.flatMap_map]
    congr 1
    · rw [Risch.GC.C6c.Gate.GateD.sum_flatMap_id, Risch.GC.C6c.Gate.GateD.sum_flatMap_id, hfs, Risch.GC.C6c.Gate.GateD.sum_flatMap']
      congr 1
      refine List.map_congr_left fun fm hfm => ?_
      have hfw : fm.1 ∈ s.fins := (List.of_mem_zip hfm).1
      have hi := hint fm.1 (Or.inl hfw)
      rw [List.map_map]
      exact Risch.GC.C6c.Gate.GateD.deg_red_fibre R hR _ _ fm.1 fm.2 (hcK (hs.fibs _ hfw)) hi.1.2
        hi.1.1 (fun w hw => ((hat.fins _ hfw).1 w hw).1) (hfin _ hfw)
    · have hi := hint s.inf (Or.inr rfl)
      have := Risch.GC.C6c.Gate.GateD.deg_red_fibre R hR (rcC q C).n (rcMC q mcs) s.inf m.inf (hcK hs.fibInf)
        hi.1.2 hi.1.1 (fun w hw => (hat.inf.1 w hw).1) hLX
      simpa using this

end Gate

end Risch.GC.C6c.Gate
