import Risch.AlgC.M2.RB.OrdK
import Risch.AlgC.M1.OrdRedGeo
import Risch.G5.K.RedCard
import Risch.G5.K.RedOverPl
import Risch.G5.K.OCEquiv
import Risch.G5.K.WFibre2
import Risch.GC.K.Fibre

/-!
# ADR 0058 part B, B3: `ordRedK`'s points over places (milestone 1's `OrdRedGeo` over `K`)

Milestone 1's `OrdRedGeo.lean` with `ℚ → 𝕂` replaced by an embedding `σ : K →+* 𝕂`: a point of
`C` over `𝕂` whose `x` is a root (through `σ`) of a checked fibre's `π` lies over a listed place
(`exists_listed_of_ptK`); a fibre's points are counted place by place (`sum_deg_mu_eq_cardK`); so an
unramified fibre has every `e = 1` (`e_eq_one_unramK`) and a branch fibre one place with `e = n`,
`deg μ = deg π` (`single_ramK`). Part A's `G5.K` layer supplies the `K` place theory
(`overPl_iff_root_ofσ`, `overPl_card_ofσ`, `overPl_atMostOneσ`, `evPtσ`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K IsDedekindDomain

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (σ : K →+* PadicAlgCl p) (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- The roots of an irreducible `q` through `σ` are distinct, `deg q` of them. -/
lemma roots_irrσ {q : Poly K} (hq : Irreducible (CPolynomial.toPoly q)) :
    ((CPolynomial.toPoly q).map σ).roots.Nodup ∧
      ((CPolynomial.toPoly q).map σ).roots.card = q.natDegree := by
  have hsep : ((CPolynomial.toPoly q).map σ).Separable := hq.separable.map
  refine ⟨nodup_roots hsep, ?_⟩
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map, CPolynomial.natDegree_toPoly]

/-- `α(θ)` is a root of `π` at a root `θ` of `μ` (a checked place). -/
lemma pi_alpha_rootσ {B : OrderBasis K} {π : Poly K} {w : PlaceWK K W}
    (pc : Risch.GC.K.PlaceCheck (S := S) C B π w) (θ : 𝕂)
    (hθ : (CPolynomial.toPoly w.μ).eval₂ σ θ = 0) :
    (CPolynomial.toPoly π).eval₂ σ ((CPolynomial.toPoly w.α).eval₂ σ θ) = 0 := by
  have h := congrArg (embAtσ σ w.μ θ hθ) (Risch.GC.K.ev2_pi (Risch.GC.K.monic_of_lc pc.μlc) pc.α_root)
  rw [map_zero, Risch.GC.K.ev2, Polynomial.hom_eval₂, embAt_compσ, embAt_evσ] at h
  exact h

open Classical in
/-- The roots of `π` in `𝕂`, through `σ`. -/
noncomputable def rootsπK (fw : FibreWK K W) : Finset 𝕂 :=
  (((CPolynomial.toPoly fw.π).map σ).roots).toFinset

/-- **Point to place.** -/
theorem exists_place_of_ptK (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (ξ η : 𝕂)
    (hon : η ^ C.n = (CPolynomial.toPoly f).eval₂ σ ξ) (m : K[X]) (hm0 : m ≠ 0)
    (hmξ : m.eval₂ σ ξ = 0) :
    ∃ v : HeightOneSpectrum (Risch.GC.K.OC C), OverPlσ σ C f (.inl v) (some (ξ, η)) ∧
      RingHom.ker (evPtσ C f hf gw hgw σ ξ η hon) = v.asIdeal := by
  classical
  set φ := evPtσ C f hf gw hgw σ ξ η hon with hφ
  have hprime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hne : RingHom.ker φ ≠ ⊥ := by
    intro h
    have hmem : algebraMap K[X] (Risch.GC.K.OC C) m ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, evPtσ_algebraMap]; exact hmξ
    rw [h, Ideal.mem_bot] at hmem
    have hinj : Function.Injective (algebraMap K[X] (Risch.GC.K.OC C)) :=
      (FaithfulSMul.algebraMap_injective K[X] (Risch.GC.K.OC C))
    exact hm0 (hinj (by rw [hmem, map_zero]))
  set v : HeightOneSpectrum (Risch.GC.K.OC C) := ⟨RingHom.ker φ, hprime, hne⟩
  refine ⟨v, ?_, rfl⟩
  rw [overPl_inl_iffσ]
  refine ⟨?_, fun z b hz hv => ?_⟩
  · rw [hon, toKKσ, eval_map]
  · set g : Risch.GC.K.OC C := ⟨z, mem_OC_of_inRK (C := C) hz⟩
    have hgv : g ∈ v.asIdeal := by
      have := (v.valuation_lt_one_iff_mem (K := FF C) g).1
      exact this hv
    have h0 : φ g = 0 := hgv
    rw [evPt_inRσ C f hf gw hgw σ ξ η hon g b hz] at h0
    exact h0

/-- **A point over a fibre lies over a listed place.** -/
theorem exists_listed_of_ptK (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (B : OrderBasis K) (mc : MaxCert K)
    (hB : Risch.GC.K.BasisFacts C B mc) (fw : FibreWK K W) (hfw : checkFibreK S C B fw = true)
    (hπi : Irreducible (CPolynomial.toPoly fw.π)) (ξ η : 𝕂)
    (hon : η ^ C.n = (CPolynomial.toPoly f).eval₂ σ ξ)
    (hπ : (CPolynomial.toPoly fw.π).eval₂ σ ξ = 0) :
    ∃ i : Fin fw.places.length, ∃ v : HeightOneSpectrum (Risch.GC.K.OC C),
      Risch.GC.K.PlaceIs C (fw.places.get i) v.asIdeal ∧ OverPlσ σ C f (.inl v) (some (ξ, η)) := by
  classical
  obtain ⟨v, hov, hker⟩ := exists_place_of_ptK σ C f hf gw hgw ξ η hon _ hπi.ne_zero hπ
  have hπv : algebraMap K[X] (Risch.GC.K.OC C) (CPolynomial.toPoly fw.π) ∈ v.asIdeal := by
    rw [← hker, RingHom.mem_ker, evPtσ_algebraMap]; exact hπ
  have hlies : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) := by
    constructor
    have hmax : (Ideal.span {CPolynomial.toPoly fw.π}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hπi
    refine (hmax.eq_of_le (Ideal.IsPrime.under K[X] v.asIdeal).ne_top ?_)
    rw [Ideal.span_singleton_le_iff_mem]
    exact hπv
  obtain ⟨P, -, hP, -, hcomp⟩ := fibre_complete_of_basis B mc hB fw hfw
  obtain ⟨i, hi⟩ := hcomp v.asIdeal v.isPrime hlies
  obtain ⟨ε, hε, hval⟩ := hP i
  exact ⟨i, v, ⟨ε, hε, hi ▸ hval⟩, hov⟩

/-! ### The points over a fibre -/

open Classical in
/-- The points `(ξ, η)` of `C` over `𝕂` with `π(ξ) = 0`. -/
noncomputable def ptsOverK (fw : FibreWK K W) (f : Poly K) : Finset (G5.PtK 𝕂) :=
  (rootsπK σ fw).biUnion fun ξ =>
    ((nthRoots C.n ((CPolynomial.toPoly f).eval₂ σ ξ)).toFinset).image fun η => some (ξ, η)

lemma mem_ptsOverK (fw : FibreWK K W) (hπ0 : CPolynomial.toPoly fw.π ≠ 0) (f : Poly K) (hn : 0 < C.n)
    (P : G5.PtK 𝕂) :
    P ∈ ptsOverK σ C fw f ↔ ∃ ξ η : 𝕂, P = some (ξ, η) ∧ (CPolynomial.toPoly fw.π).eval₂ σ ξ = 0 ∧
      η ^ C.n = (CPolynomial.toPoly f).eval₂ σ ξ := by
  classical
  have hm : (CPolynomial.toPoly fw.π).map σ ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 hπ0
  constructor
  · intro h
    obtain ⟨ξ, hξ, hP⟩ := Finset.mem_biUnion.1 h
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 hP
    rw [rootsπK, Multiset.mem_toFinset, mem_roots hm, IsRoot, eval_map] at hξ
    rw [Multiset.mem_toFinset, mem_nthRoots hn] at hη
    exact ⟨ξ, η, rfl, hξ, hη⟩
  · rintro ⟨ξ, η, rfl, hξ, hη⟩
    refine Finset.mem_biUnion.2 ⟨ξ, ?_, Finset.mem_image.2 ⟨η, ?_, rfl⟩⟩
    · rw [rootsπK, Multiset.mem_toFinset, mem_roots hm, IsRoot, eval_map]; exact hξ
    · rw [Multiset.mem_toFinset, mem_nthRoots hn]; exact hη

lemma card_rootsπK (fw : FibreWK K W) (hπi : Irreducible (CPolynomial.toPoly fw.π)) :
    (rootsπK σ fw).card = fw.π.natDegree := by
  classical
  have := roots_irrσ σ hπi
  rw [rootsπK]
  convert Multiset.toFinset_card_of_nodup this.1 using 1
  exact this.2.symm

/-- Over an unramified fibre (`π`, `f` coprime) there are `n·deg π` points. -/
lemma card_ptsOver_unramK (fw : FibreWK K W) (hπi : Irreducible (CPolynomial.toPoly fw.π)) (f : Poly K)
    (hn : 0 < C.n) (hcop : IsCoprime (CPolynomial.toPoly fw.π) (CPolynomial.toPoly f)) :
    (ptsOverK σ C fw f).card = C.n * fw.π.natDegree := by
  classical
  rw [ptsOverK, Finset.card_biUnion]
  · have hc : ∀ ξ ∈ rootsπK σ fw,
        ((((nthRoots C.n ((CPolynomial.toPoly f).eval₂ σ ξ)).toFinset).image fun η =>
          (some (ξ, η) : G5.PtK 𝕂))).card = C.n := by
      intro ξ hξ
      have hm : (CPolynomial.toPoly fw.π).map σ ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 hπi.ne_zero
      rw [rootsπK, Multiset.mem_toFinset, mem_roots hm, IsRoot, eval_map] at hξ
      have hf0 : (CPolynomial.toPoly f).eval₂ σ ξ ≠ 0 := by
        intro h0
        obtain ⟨a, b, hab⟩ := hcop
        have := congrArg (fun q : K[X] => q.eval₂ σ ξ) hab
        simp only [eval₂_add, eval₂_mul, hξ, h0, mul_zero, add_zero, eval₂_one] at this
        exact zero_ne_one this
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h),
        Multiset.toFinset_card_of_nodup (Risch.AlgC.M1.nthRoots_facts hn hf0).1,
        (Risch.AlgC.M1.nthRoots_facts hn hf0).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm, card_rootsπK σ fw hπi]
  · intro ξ _ ξ' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P h1 h2
    obtain ⟨η, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨η', -, h⟩ := Finset.mem_image.1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact hne h.1.symm

/-- Each listed place of a checked fibre is a height-one prime. -/
lemma exists_place_listedK (B : OrderBasis K) (mc : MaxCert K) (hB : Risch.GC.K.BasisFacts C B mc)
    (fw : FibreWK K W) (hfw : checkFibreK S C B fw = true) (hπ0 : CPolynomial.toPoly fw.π ≠ 0)
    (i : Fin fw.places.length) :
    ∃ v : HeightOneSpectrum (Risch.GC.K.OC C), Risch.GC.K.PlaceIs C (fw.places.get i) v.asIdeal := by
  obtain ⟨P, -, hP, hfacts, -⟩ := fibre_complete_of_basis B mc hB fw hfw
  obtain ⟨hmax, hlies, -, -⟩ := hfacts i
  have hne : P i ≠ ⊥ := by
    intro h
    have hl := hlies.over
    rw [h] at hl
    have : (Ideal.span {CPolynomial.toPoly fw.π} : Ideal K[X]) = ⊥ := by
      rw [hl]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective K[X] (Risch.GC.K.OC C))
    rw [Ideal.span_singleton_eq_bot] at this
    exact hπ0 this
  obtain ⟨ε, hε, hval⟩ := hP i
  exact ⟨⟨P i, hmax.isPrime, hne⟩, ε, hε, hval⟩

/-- **The fibre's points, place by place:** `Σᵢ deg μᵢ = #{points over π}`. -/
theorem sum_deg_mu_eq_cardK (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (fw : FibreWK K W) (hfw : fw ∈ s.fins)
    (hπi : Irreducible (CPolynomial.toPoly fw.π)) (hn : 0 < C.n)
    (hgcd : Nat.gcd C.n f.natDegree = 1) :
    ∑ i : Fin fw.places.length, (fw.places.get i).μ.natDegree = (ptsOverK σ C fw f).card := by
  classical
  have hfib := hs.fibs fw hfw
  choose v hv using exists_place_listedK C B mc hs.fin fw hfib hπi.ne_zero
  have hfin : ∀ i, {P : G5.PtK 𝕂 | OverPlσ σ C f (.inl (v i)) P}.Finite := fun i =>
    (overPl_card_ofσ σ C f hf gw hgw B mc Bi mci s hs fw hfw _ (List.get_mem _ _) (v i) (hv i)).1
  set T : Fin fw.places.length → Finset (G5.PtK 𝕂) := fun i => (hfin i).toFinset with hT
  have hcardT : ∀ i, (T i).card = (fw.places.get i).μ.natDegree := fun i => by
    rw [hT, ← Set.ncard_eq_toFinset_card _ (hfin i)]
    exact (overPl_card_ofσ σ C f hf gw hgw B mc Bi mci s hs fw hfw _ (List.get_mem _ _) (v i) (hv i)).2
  have huniq : ∀ i (u : HeightOneSpectrum (Risch.GC.K.OC C)),
      Risch.GC.K.PlaceIs C (fw.places.get i) u.asIdeal → u = v i :=
    fun i u hu => HeightOneSpectrum.ext (placeIs_eq_of_check_of hs.fin hs.span
      ((checkFibre_spec hfib).1 _ (List.get_mem _ _)) hu (hv i))
  have hsub : ∀ i, T i ⊆ ptsOverK σ C fw f := by
    intro i P hP
    rw [hT, Set.Finite.mem_toFinset] at hP
    rw [mem_ptsOverK σ C fw hπi.ne_zero f hn]
    obtain ⟨θ, hθ, rfl⟩ := (overPl_iff_root_ofσ σ C f hf gw hgw B mc Bi mci s hs fw hfw _
      (List.get_mem _ _) (v i) (hv i) P).1 hP
    refine ⟨_, _, rfl, ?_, ((overPl_inl_iffσ C σ (v i) _ _).1 hP).1.trans ?_⟩
    · exact pi_alpha_rootσ σ C (Risch.GC.K.placeCheck_of ((checkFibre_spec hfib).1 _ (List.get_mem _ _))) θ hθ
    · rw [toKKσ, eval_map]
  have hcover : ptsOverK σ C fw f ⊆ Finset.univ.biUnion T := by
    intro P hP
    obtain ⟨ξ, η, rfl, hπ, hη⟩ := (mem_ptsOverK σ C fw hπi.ne_zero f hn P).1 hP
    obtain ⟨i, u, hu, hov⟩ := exists_listed_of_ptK σ C f hf gw hgw B mc hs.fin fw hfib hπi ξ η hη hπ
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
    rw [hT, Set.Finite.mem_toFinset, ← huniq i u hu]
    exact hov
  have hdisj : ((Finset.univ : Finset (Fin fw.places.length)) : Set (Fin fw.places.length)).PairwiseDisjoint T := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro P h1 h2
    rw [hT, Set.Finite.mem_toFinset] at h1 h2
    have := overPl_atMostOneσ C hf gw hgw σ hgcd _ _ P h1 h2
    have hvv : v i = v j := Sum.inl.inj this
    obtain ⟨Pf, hinj, hPf, -, -⟩ := fibre_complete_of_basis B mc hs.fin fw hfib
    have hi : (v i).asIdeal = Pf i := by
      obtain ⟨ε, hε, hval⟩ := hPf i
      exact placeIs_eq_of_check_of hs.fin hs.span ((checkFibre_spec hfib).1 _ (List.get_mem _ _))
        (hv i) ⟨ε, hε, hval⟩
    have hj : (v j).asIdeal = Pf j := by
      obtain ⟨ε, hε, hval⟩ := hPf j
      exact placeIs_eq_of_check_of hs.fin hs.span ((checkFibre_spec hfib).1 _ (List.get_mem _ _))
        (hv j) ⟨ε, hε, hval⟩
    exact hij (hinj (by rw [← hi, ← hj, hvv]))
  have heq : ptsOverK σ C fw f = Finset.univ.biUnion T :=
    le_antisymm hcover (Finset.biUnion_subset.2 fun i _ => hsub i)
  rw [heq, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun i _ => (hcardT i).symm

/-- Over a branch fibre (`π ∣ f`) there are `deg π` points, `(ξ, 0)`. -/
lemma card_ptsOver_ramK (fw : FibreWK K W) (hπi : Irreducible (CPolynomial.toPoly fw.π)) (f : Poly K)
    (hn : 0 < C.n) (hdvd : CPolynomial.toPoly fw.π ∣ CPolynomial.toPoly f) :
    (ptsOverK σ C fw f).card = fw.π.natDegree := by
  classical
  rw [ptsOverK, Finset.card_biUnion]
  · have hc : ∀ ξ ∈ rootsπK σ fw,
        ((((nthRoots C.n ((CPolynomial.toPoly f).eval₂ σ ξ)).toFinset).image fun η =>
          (some (ξ, η) : G5.PtK 𝕂))).card = 1 := by
      intro ξ hξ
      have hm : (CPolynomial.toPoly fw.π).map σ ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 hπi.ne_zero
      rw [rootsπK, Multiset.mem_toFinset, mem_roots hm, IsRoot, eval_map] at hξ
      have hf0 : (CPolynomial.toPoly f).eval₂ σ ξ = 0 := by
        obtain ⟨c, hc⟩ := hdvd
        rw [hc, eval₂_mul, hξ, zero_mul]
      rw [hf0, nthRoots_zero_right, Multiset.toFinset_replicate, if_neg (by omega),
        Finset.image_singleton, Finset.card_singleton]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one, card_rootsπK σ fw hπi]
  · intro ξ _ ξ' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P h1 h2
    obtain ⟨η, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨η', -, h⟩ := Finset.mem_image.1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact hne h.1.symm

/-- **The fibre sum:** `Σᵢ eᵢ · deg μᵢ = n · deg π`. -/
lemma fibre_sumK (B : OrderBasis K) (fw : FibreWK K W) (hfib : checkFibreK S C B fw = true) :
    ∑ i : Fin fw.places.length, (fw.places.get i).e * (fw.places.get i).μ.natDegree =
      C.n * fw.π.natDegree := by
  have h2 := (checkFibre_spec hfib).2.1
  have hdvd : ∀ w ∈ fw.places, fw.π.natDegree ∣ w.μ.natDegree := by
    intro w hw
    simp only [checkFibreK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hfib
    exact Nat.dvd_of_mod_eq_zero (hfib.1.1.1 w hw).2
  rw [← h2, ← Fin.sum_univ_fun_getElem fw.places
    (fun w : PlaceWK K W => w.e * (w.μ.natDegree / fw.π.natDegree)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Nat.div_mul_cancel (hdvd _ (List.getElem_mem _))]
  rfl

section Ram

variable (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
  (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
  (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
  (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (fw : FibreWK K W) (hfw : fw ∈ s.fins)
  (hπi : Irreducible (CPolynomial.toPoly fw.π)) (hn : 0 < C.n) (hgcd : Nat.gcd C.n f.natDegree = 1)
include σ hf hgw hs hfw hπi hn hgcd

omit σ hf hgw hs hfw hπi hn hgcd in
lemma one_le_deg_muK (B : OrderBasis K) (fw : FibreWK K W) (hfib : checkFibreK S C B fw = true)
    (i : Fin fw.places.length) : 1 ≤ (fw.places.get i).μ.natDegree := by
  have pc := Risch.GC.K.placeCheck_of ((checkFibre_spec hfib).1 (fw.places.get i) (List.get_mem fw.places i))
  have hirr := S.sound _ _ pc.μIrr
  have := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
  rw [CPolynomial.natDegree_toPoly]; exact this

omit σ hf hgw hs hfw hπi hn hgcd in
lemma one_le_eK (B : OrderBasis K) (fw : FibreWK K W) (hfib : checkFibreK S C B fw = true)
    (i : Fin fw.places.length) : 1 ≤ (fw.places.get i).e :=
  (Risch.GC.K.placeCheck_of ((checkFibre_spec hfib).1 (fw.places.get i) (List.get_mem fw.places i))).e_pos

/-- **Unramified fibres:** every listed place has `e = 1`. -/
theorem e_eq_one_unramK (hcop : IsCoprime (CPolynomial.toPoly fw.π) (CPolynomial.toPoly f)) :
    ∀ i : Fin fw.places.length, (fw.places.get i).e = 1 := by
  have hfib := hs.fibs fw hfw
  have h1 := sum_deg_mu_eq_cardK σ C f hf gw hgw B mc Bi mci s hs fw hfw hπi hn hgcd
  rw [card_ptsOver_unramK σ C fw hπi f hn hcop] at h1
  have h2 := fibre_sumK C B fw hfib
  intro i
  by_contra hne
  have hlt : ∑ j : Fin fw.places.length, (fw.places.get j).μ.natDegree <
      ∑ j : Fin fw.places.length, (fw.places.get j).e * (fw.places.get j).μ.natDegree := by
    refine Finset.sum_lt_sum (fun j _ => Nat.le_mul_of_pos_left _ (one_le_eK C B fw hfib j))
      ⟨i, Finset.mem_univ _, ?_⟩
    have he := one_le_eK C B fw hfib i
    have hd := one_le_deg_muK C B fw hfib i
    have : 2 ≤ (fw.places.get i).e := by omega
    nlinarith
  omega

/-- **Branch fibres:** one listed place, with `e = n` and `deg μ = deg π`. -/
theorem single_ramK (hdvd : CPolynomial.toPoly fw.π ∣ CPolynomial.toPoly f) :
    fw.places.length = 1 ∧ ∀ i : Fin fw.places.length,
      (fw.places.get i).e = C.n ∧ (fw.places.get i).μ.natDegree = fw.π.natDegree := by
  have hfib := hs.fibs fw hfw
  have h1 := sum_deg_mu_eq_cardK σ C f hf gw hgw B mc Bi mci s hs fw hfw hπi hn hgcd
  rw [card_ptsOver_ramK σ C fw hπi f hn hdvd] at h1
  have h2 := fibre_sumK C B fw hfib
  have hdiv : ∀ i : Fin fw.places.length, fw.π.natDegree ∣ (fw.places.get i).μ.natDegree := by
    intro i
    simp only [checkFibreK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hfib
    exact Nat.dvd_of_mod_eq_zero (hfib.1.1.1 _ (List.get_mem _ _)).2
  have hge : ∀ i : Fin fw.places.length, fw.π.natDegree ≤ (fw.places.get i).μ.natDegree :=
    fun i => Nat.le_of_dvd (one_le_deg_muK C B fw (hs.fibs fw hfw) i) (hdiv i)
  have hπpos : 1 ≤ fw.π.natDegree := by
    have := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hπi)
    rw [CPolynomial.natDegree_toPoly]; exact this
  have hlen : fw.places.length ≤ 1 := by
    have : fw.places.length * fw.π.natDegree ≤ fw.π.natDegree := by
      calc fw.places.length * fw.π.natDegree
          = ∑ _i : Fin fw.places.length, fw.π.natDegree := by simp
        _ ≤ ∑ i : Fin fw.places.length, (fw.places.get i).μ.natDegree := Finset.sum_le_sum fun i _ => hge i
        _ = fw.π.natDegree := h1
    nlinarith
  have hpos : 0 < fw.places.length := by
    by_contra h0
    have : fw.places.length = 0 := by omega
    have h2' := h2
    rw [Finset.sum_eq_zero (fun i _ => absurd i.2 (by omega))] at h2'
    have : 0 < C.n * fw.π.natDegree := Nat.mul_pos hn hπpos
    omega
  have hl1 : fw.places.length = 1 := by omega
  refine ⟨hl1, fun i => ?_⟩
  have hsum1 : ∀ (g : Fin fw.places.length → ℕ), ∑ j, g j = g i := fun g => by
    rw [Finset.sum_eq_single i (fun j _ hj => absurd (Fin.ext (by omega)) hj) (by simp)]
  rw [hsum1] at h1 h2
  refine ⟨?_, h1⟩
  rw [h1] at h2
  exact Nat.eq_of_mul_eq_mul_right hπpos h2

end Ram

end Risch.AlgC.M2
