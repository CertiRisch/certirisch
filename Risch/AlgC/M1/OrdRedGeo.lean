import Risch.AlgC.M1.OrdRedRows
import Risch.G5.RedCard
import Risch.G5.RedBridge
import Risch.GCInt.EmbedFib
import Risch.AlgC.M1.ResDivFibre

/-!
# ADR 0054 `ordRed`: points over places

* `exists_place_of_pt`: an algebraic point of `C` over `𝕂` lies over the place given by the kernel of
  evaluation at it.
-/

namespace Risch.AlgC.M1

open Polynomial CompPoly Risch.GC Risch.G5 IsDedekindDomain

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- **Point to place.** An algebraic point `(ξ, η)` of `C` lies over a (finite) place: the kernel of
evaluation at it. -/
theorem exists_place_of_pt (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (ξ η : 𝕂)
    (hon : η ^ C.n = aeval ξ (CPolynomial.toPoly f)) (hξ : IsAlgebraic ℚ ξ) :
    ∃ v : HeightOneSpectrum (OC C), OverPl (p := p) C f (.inl v) (some (ξ, η)) ∧
      RingHom.ker (evPt C f hf gw hgw ξ η hon) = v.asIdeal := by
  classical
  set φ := evPt C f hf gw hgw ξ η hon with hφ
  have hprime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  -- nonzero: the minimal polynomial of `ξ`
  obtain ⟨m, hm0, hmξ⟩ := hξ
  have hne : RingHom.ker φ ≠ ⊥ := by
    intro h
    have hmem : algebraMap ℚ[X] (OC C) m ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, evPt_algebraMap]; exact hmξ
    rw [h, Ideal.mem_bot] at hmem
    have hinj : Function.Injective (algebraMap ℚ[X] (OC C)) :=
      (FaithfulSMul.algebraMap_injective ℚ[X] (OC C))
    exact hm0 (hinj (by rw [hmem, map_zero]))
  set v : HeightOneSpectrum (OC C) := ⟨RingHom.ker φ, hprime, hne⟩
  refine ⟨v, ?_, rfl⟩
  rw [overPl_inl_iff]
  refine ⟨?_, fun z b hz hv => ?_⟩
  · rw [hon, aeval_def, toKK, eval_map]
  · set g : OC C := ⟨z, mem_OC_of_inR (C := C) hz⟩
    have hgv : g ∈ v.asIdeal := by
      have := (v.valuation_lt_one_iff_mem (K := FF C) g).1
      exact this hv
    have h0 : φ g = 0 := hgv
    rw [evPt_inR C f hf gw hgw ξ η hon g b hz] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [aeval_def, toKK, eval_map]

/-- **A point over a fibre lies over a listed place.** An algebraic point `(ξ, η)` of `C` with
`π(ξ) = 0`, `π` the polynomial of a checked fibre, lies over one of the fibre's places. -/
theorem exists_listed_of_pt (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (B : OrderBasis) (mc : MaxCert)
    (hB : BasisFacts C B mc) (fw : FibreW) (hfw : checkFibre C B fw = true)
    (hπi : Irreducible (CPolynomial.toPoly fw.π)) (ξ η : 𝕂)
    (hon : η ^ C.n = aeval ξ (CPolynomial.toPoly f)) (hπ : aeval ξ (CPolynomial.toPoly fw.π) = 0) :
    ∃ i : Fin fw.places.length, ∃ v : HeightOneSpectrum (OC C),
      PlaceIs C (fw.places.get i) v.asIdeal ∧ OverPl (p := p) C f (.inl v) (some (ξ, η)) := by
  classical
  have hξ : IsAlgebraic ℚ ξ := ⟨_, hπi.ne_zero, hπ⟩
  obtain ⟨v, hov, hker⟩ := exists_place_of_pt C f hf gw hgw ξ η hon hξ
  -- `v` lies over `π`
  have hπv : algebraMap ℚ[X] (OC C) (CPolynomial.toPoly fw.π) ∈ v.asIdeal := by
    rw [← hker, RingHom.mem_ker, evPt_algebraMap]; exact hπ
  have hlies : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) := by
    constructor
    have hmax : (Ideal.span {CPolynomial.toPoly fw.π}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hπi
    refine (hmax.eq_of_le (Ideal.IsPrime.under ℚ[X] v.asIdeal).ne_top ?_)
    rw [Ideal.span_singleton_le_iff_mem]
    exact hπv
  obtain ⟨P, -, hP, -, hcomp⟩ := fibre_complete_of_basis B mc hB fw hfw
  obtain ⟨i, hi⟩ := hcomp v.asIdeal v.isPrime hlies
  obtain ⟨ε, hε, hval⟩ := hP i
  exact ⟨i, v, ⟨ε, hε, hi ▸ hval⟩, hov⟩

/-! ### The points over a fibre -/

open Classical in
/-- The points `(ξ, η)` of `C` over `𝕂` with `π(ξ) = 0`. -/
noncomputable def ptsOver (fw : FibreW) (f : PQ) : Finset (PtK 𝕂) :=
  (Risch.GCInt.rootsπ 𝕂 fw).biUnion fun ξ =>
    ((nthRoots C.n (aeval ξ (CPolynomial.toPoly f))).toFinset).image fun η => some (ξ, η)

lemma mem_ptsOver (fw : FibreW) (hπ0 : CPolynomial.toPoly fw.π ≠ 0) (f : PQ) (hn : 0 < C.n)
    (P : PtK 𝕂) :
    P ∈ ptsOver C fw f ↔ ∃ ξ η : 𝕂, P = some (ξ, η) ∧ aeval ξ (CPolynomial.toPoly fw.π) = 0 ∧
      η ^ C.n = aeval ξ (CPolynomial.toPoly f) := by
  classical
  have hm : (CPolynomial.toPoly fw.π).map (algebraMap ℚ 𝕂) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ 𝕂).injective).2 hπ0
  constructor
  · intro h
    obtain ⟨ξ, hξ, hP⟩ := Finset.mem_biUnion.1 h
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 hP
    rw [Risch.GCInt.rootsπ, Multiset.mem_toFinset, mem_roots hm, IsRoot, eval_map, ← aeval_def] at hξ
    rw [Multiset.mem_toFinset, mem_nthRoots hn] at hη
    exact ⟨ξ, η, rfl, hξ, hη⟩
  · rintro ⟨ξ, η, rfl, hξ, hη⟩
    refine Finset.mem_biUnion.2 ⟨ξ, ?_, Finset.mem_image.2 ⟨η, ?_, rfl⟩⟩
    · rw [Risch.GCInt.rootsπ, Multiset.mem_toFinset, mem_roots hm, IsRoot, eval_map, ← aeval_def]
      exact hξ
    · rw [Multiset.mem_toFinset, mem_nthRoots hn]; exact hη

/-- Over an unramified fibre (`π`, `f` coprime) there are `n·deg π` points. -/
lemma card_ptsOver_unram (fw : FibreW) (hπi : Irreducible (CPolynomial.toPoly fw.π)) (f : PQ)
    (hn : 0 < C.n) (hcop : IsCoprime (CPolynomial.toPoly fw.π) (CPolynomial.toPoly f)) :
    (ptsOver (p := p) C fw f).card = C.n * fw.π.natDegree := by
  classical
  rw [ptsOver, Finset.card_biUnion]
  · have hc : ∀ ξ ∈ Risch.GCInt.rootsπ 𝕂 fw,
        ((((nthRoots C.n (aeval ξ (CPolynomial.toPoly f))).toFinset).image fun η =>
          (some (ξ, η) : PtK 𝕂))).card = C.n := by
      intro ξ hξ
      have hm : (CPolynomial.toPoly fw.π).map (algebraMap ℚ 𝕂) ≠ 0 :=
        (Polynomial.map_ne_zero_iff (algebraMap ℚ 𝕂).injective).2 hπi.ne_zero
      rw [Risch.GCInt.rootsπ, Multiset.mem_toFinset, mem_roots hm, IsRoot, eval_map, ← aeval_def] at hξ
      have hf0 : aeval ξ (CPolynomial.toPoly f) ≠ 0 := by
        intro h0
        obtain ⟨a, b, hab⟩ := hcop
        have := congrArg (aeval ξ) hab
        rw [map_add, map_mul, map_mul, hξ, h0, mul_zero, mul_zero, add_zero, map_one] at this
        exact zero_ne_one this
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h),
        Multiset.toFinset_card_of_nodup (Risch.AlgC.M1.nthRoots_facts hn hf0).1,
        (Risch.AlgC.M1.nthRoots_facts hn hf0).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    -- the roots of `π` in `𝕂`
    have := Risch.AlgC.M1.roots_irr (Ck := 𝕂) hπi
    rw [Risch.GCInt.rootsπ]
    convert Multiset.toFinset_card_of_nodup this.1 using 1
    · exact this.2.symm
  · intro ξ _ ξ' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P h1 h2
    obtain ⟨η, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨η', -, h⟩ := Finset.mem_image.1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact hne h.1.symm

/-- Each listed place of a checked fibre is a height-one prime. -/
lemma exists_place_listed (B : OrderBasis) (mc : MaxCert) (hB : BasisFacts C B mc) (fw : FibreW)
    (hfw : checkFibre C B fw = true) (hπ0 : CPolynomial.toPoly fw.π ≠ 0) (i : Fin fw.places.length) :
    ∃ v : HeightOneSpectrum (OC C), PlaceIs C (fw.places.get i) v.asIdeal := by
  obtain ⟨P, -, hP, hfacts, -⟩ := fibre_complete_of_basis B mc hB fw hfw
  obtain ⟨hmax, hlies, -, -⟩ := hfacts i
  have hne : P i ≠ ⊥ := by
    intro h
    have hl := hlies.over
    rw [h] at hl
    have : (Ideal.span {CPolynomial.toPoly fw.π} : Ideal ℚ[X]) = ⊥ := by
      rw [hl]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective ℚ[X] (OC C))
    rw [Ideal.span_singleton_eq_bot] at this
    exact hπ0 this
  obtain ⟨ε, hε, hval⟩ := hP i
  exact ⟨⟨P i, hmax.isPrime, hne⟩, ε, hε, hval⟩

/-- **The fibre's points, place by place:** `Σᵢ deg μᵢ = #{points over π}`. -/
theorem sum_deg_mu_eq_card (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : SuppFacts C B mc Bi mci s) (fw : FibreW) (hfw : fw ∈ s.fins)
    (hπi : Irreducible (CPolynomial.toPoly fw.π)) (hn : 0 < C.n)
    (hgcd : Nat.gcd C.n f.natDegree = 1) :
    ∑ i : Fin fw.places.length, (fw.places.get i).μ.natDegree = (ptsOver (p := p) C fw f).card := by
  classical
  have hfib := hs.fibs fw hfw
  choose v hv using exists_place_listed C B mc hs.fin fw hfib hπi.ne_zero
  -- the points over each listed place, as finsets
  have hfin : ∀ i, {P : PtK 𝕂 | OverPl (p := p) C f (.inl (v i)) P}.Finite := fun i =>
    (overPl_card_of C f hf gw hgw B mc Bi mci s hs fw hfw _ (List.get_mem _ _) (v i) (hv i)).1
  set S : Fin fw.places.length → Finset (PtK 𝕂) := fun i => (hfin i).toFinset with hS
  have hcardS : ∀ i, (S i).card = (fw.places.get i).μ.natDegree := fun i => by
    rw [hS, ← Set.ncard_eq_toFinset_card _ (hfin i)]
    exact (overPl_card_of C f hf gw hgw B mc Bi mci s hs fw hfw _ (List.get_mem _ _) (v i) (hv i)).2
  -- the ideal of a listed place is determined by the witness
  have huniq : ∀ i (u : HeightOneSpectrum (OC C)), PlaceIs C (fw.places.get i) u.asIdeal → u = v i :=
    fun i u hu => HeightOneSpectrum.ext (placeIs_eq_of_check_of hs.fin hs.span
      ((checkFibre_spec hfib).1 _ (List.get_mem _ _)) hu (hv i))
  have hsub : ∀ i, S i ⊆ ptsOver (p := p) C fw f := by
    intro i P hP
    rw [hS, Set.Finite.mem_toFinset] at hP
    rw [mem_ptsOver C fw hπi.ne_zero f hn]
    obtain ⟨θ, hθ, rfl⟩ := (overPl_iff_root_of C f hf gw hgw B mc Bi mci s hs fw hfw _
      (List.get_mem _ _) (v i) (hv i) P).1 hP
    refine ⟨_, _, rfl, ?_, ((overPl_inl_iff C (v i) _ _).1 hP).1.trans ?_⟩
    · have hθm : θ ∈ Risch.GCInt.rootsμ 𝕂 fw i := by
        have := (placeCheck_of ((checkFibre_spec hfib).1 (fw.places.get i) (List.get_mem fw.places i))).μIrr
        have hm : (CPolynomial.toPoly (fw.places.get i).μ).map (algebraMap ℚ 𝕂) ≠ 0 :=
          ((monic_of_checkIrrQZ this).map _).ne_zero
        rw [Risch.GCInt.rootsμ, Multiset.mem_toFinset, mem_roots hm, IsRoot, eval_map, ← aeval_def]
        exact hθ
      have := Risch.GCInt.π_α_root hfib i ⟨θ, hθm⟩
      rw [aeval_def, aeval_def]; exact this
    · rw [toKK, eval_map, ← aeval_def]
  have hcover : ptsOver (p := p) C fw f ⊆ Finset.univ.biUnion S := by
    intro P hP
    obtain ⟨ξ, η, rfl, hπ, hη⟩ := (mem_ptsOver C fw hπi.ne_zero f hn P).1 hP
    obtain ⟨i, u, hu, hov⟩ := exists_listed_of_pt C f hf gw hgw B mc hs.fin fw hfib hπi ξ η hη hπ
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
    rw [hS, Set.Finite.mem_toFinset, ← huniq i u hu]
    exact hov
  have hdisj : ((Finset.univ : Finset (Fin fw.places.length)) : Set (Fin fw.places.length)).PairwiseDisjoint S := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro P h1 h2
    rw [hS, Set.Finite.mem_toFinset] at h1 h2
    have := overPl_atMostOne C hf gw hgw hgcd _ _ P h1 h2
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
  have heq : ptsOver (p := p) C fw f = Finset.univ.biUnion S :=
    le_antisymm hcover (Finset.biUnion_subset.2 fun i _ => hsub i)
  rw [heq, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun i _ => (hcardS i).symm

/-- Over a branch fibre (`π ∣ f`) there are `deg π` points, `(ξ, 0)`. -/
lemma card_ptsOver_ram (fw : FibreW) (hπi : Irreducible (CPolynomial.toPoly fw.π)) (f : PQ)
    (hn : 0 < C.n) (hdvd : CPolynomial.toPoly fw.π ∣ CPolynomial.toPoly f) :
    (ptsOver (p := p) C fw f).card = fw.π.natDegree := by
  classical
  rw [ptsOver, Finset.card_biUnion]
  · have hc : ∀ ξ ∈ Risch.GCInt.rootsπ 𝕂 fw,
        ((((nthRoots C.n (aeval ξ (CPolynomial.toPoly f))).toFinset).image fun η =>
          (some (ξ, η) : PtK 𝕂))).card = 1 := by
      intro ξ hξ
      have hm : (CPolynomial.toPoly fw.π).map (algebraMap ℚ 𝕂) ≠ 0 :=
        (Polynomial.map_ne_zero_iff (algebraMap ℚ 𝕂).injective).2 hπi.ne_zero
      rw [Risch.GCInt.rootsπ, Multiset.mem_toFinset, mem_roots hm, IsRoot, eval_map, ← aeval_def] at hξ
      have hf0 : aeval ξ (CPolynomial.toPoly f) = 0 := by
        obtain ⟨c, hc⟩ := hdvd
        rw [hc, map_mul, hξ, zero_mul]
      rw [hf0, nthRoots_zero_right, Multiset.toFinset_replicate, if_neg (by omega),
        Finset.image_singleton, Finset.card_singleton]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one]
    have := Risch.AlgC.M1.roots_irr (Ck := 𝕂) hπi
    rw [Risch.GCInt.rootsπ]
    convert Multiset.toFinset_card_of_nodup this.1 using 1
    exact this.2.symm
  · intro ξ _ ξ' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P h1 h2
    obtain ⟨η, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨η', -, h⟩ := Finset.mem_image.1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact hne h.1.symm

section Ram

variable (f : PQ) (hf : superF C = some f) (gw : GoodW)
  (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
  (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
  (hs : SuppFacts C B mc Bi mci s) (fw : FibreW) (hfw : fw ∈ s.fins)
  (hπi : Irreducible (CPolynomial.toPoly fw.π)) (hn : 0 < C.n) (hgcd : Nat.gcd C.n f.natDegree = 1)
include hf hgw hs hfw hπi hn hgcd

omit hf hgw hs hfw hπi hn hgcd in
lemma one_le_deg_mu (B : OrderBasis) (fw : FibreW) (hfib : checkFibre C B fw = true)
    (i : Fin fw.places.length) : 1 ≤ (fw.places.get i).μ.natDegree := by
  have pc := placeCheck_of ((checkFibre_spec hfib).1 (fw.places.get i) (List.get_mem fw.places i))
  have hirr := irreducible_of_checkIrrQZ _ _ _ pc.μIrr
  have := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
  rw [CPolynomial.natDegree_toPoly]; exact this

omit hf hgw hs hfw hπi hn hgcd in
lemma one_le_e (B : OrderBasis) (fw : FibreW) (hfib : checkFibre C B fw = true)
    (i : Fin fw.places.length) : 1 ≤ (fw.places.get i).e :=
  (placeCheck_of ((checkFibre_spec hfib).1 (fw.places.get i) (List.get_mem fw.places i))).e_pos

/-- **Unramified fibres:** every listed place has `e = 1`. -/
theorem e_eq_one_unram (hcop : IsCoprime (CPolynomial.toPoly fw.π) (CPolynomial.toPoly f)) :
    ∀ i : Fin fw.places.length, (fw.places.get i).e = 1 := by
  have hfib := hs.fibs fw hfw
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := sum_deg_mu_eq_card (p := 2) C f hf gw hgw B mc Bi mci s hs fw hfw hπi hn hgcd
  rw [card_ptsOver_unram (p := 2) C fw hπi f hn hcop] at h1
  have h2 := Risch.GCInt.fibre_sum hfib
  intro i
  by_contra hne
  have hlt : ∑ j : Fin fw.places.length, (fw.places.get j).μ.natDegree <
      ∑ j : Fin fw.places.length, (fw.places.get j).e * (fw.places.get j).μ.natDegree := by
    refine Finset.sum_lt_sum (fun j _ => Nat.le_mul_of_pos_left _ (one_le_e C B fw hfib j))
      ⟨i, Finset.mem_univ _, ?_⟩
    have he := one_le_e C B fw hfib i
    have hd := one_le_deg_mu C B fw hfib i
    have : 2 ≤ (fw.places.get i).e := by omega
    nlinarith
  omega

/-- **Branch fibres:** one listed place, with `e = n` and `deg μ = deg π`. -/
theorem single_ram (hdvd : CPolynomial.toPoly fw.π ∣ CPolynomial.toPoly f) :
    fw.places.length = 1 ∧ ∀ i : Fin fw.places.length,
      (fw.places.get i).e = C.n ∧ (fw.places.get i).μ.natDegree = fw.π.natDegree := by
  have hfib := hs.fibs fw hfw
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := sum_deg_mu_eq_card (p := 2) C f hf gw hgw B mc Bi mci s hs fw hfw hπi hn hgcd
  rw [card_ptsOver_ram (p := 2) C fw hπi f hn hdvd] at h1
  have h2 := Risch.GCInt.fibre_sum hfib
  -- every `deg μᵢ` is a positive multiple of `deg π`
  have hdiv : ∀ i : Fin fw.places.length, fw.π.natDegree ∣ (fw.places.get i).μ.natDegree := by
    intro i
    simp only [checkFibre, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hfib
    exact Nat.dvd_of_mod_eq_zero (hfib.1.1.1 _ (List.get_mem _ _)).2
  have hge : ∀ i : Fin fw.places.length, fw.π.natDegree ≤ (fw.places.get i).μ.natDegree :=
    fun i => Nat.le_of_dvd (one_le_deg_mu C B fw (hs.fibs fw hfw) i) (hdiv i)
  have hπpos : 1 ≤ fw.π.natDegree := by
    have := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hπi)
    rw [CPolynomial.natDegree_toPoly]; exact this
  -- at most one place
  have hlen : fw.places.length ≤ 1 := by
    have : fw.places.length * fw.π.natDegree ≤ fw.π.natDegree := by
      calc fw.places.length * fw.π.natDegree
          = ∑ _i : Fin fw.places.length, fw.π.natDegree := by simp
        _ ≤ ∑ i : Fin fw.places.length, (fw.places.get i).μ.natDegree := Finset.sum_le_sum fun i _ => hge i
        _ = fw.π.natDegree := h1
    nlinarith
  -- at least one: the fibre sum is positive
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

end Risch.AlgC.M1
