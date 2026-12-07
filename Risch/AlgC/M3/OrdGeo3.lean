import Risch.AlgC.M2.RB.OrdKGeo

/-!
# ADR 0060 stage S5a: milestone 2's fibre counts without `gcd(n, d) = 1` (`OrdKGeo` on K1)

`sum_deg_mu_eq_cardK`, `e_eq_one_unramK` and `single_ramK` took `gcd(n, deg f) = 1` only through
`overPl_atMostOneσ`, whose `gcd` is used at the point at infinity alone; the fibre counts read it at points over
affine places. `overPl_atMostOne_inlσ` is its affine branch, and the three lemmas follow verbatim without `gcd`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K IsDedekindDomain Risch.AlgC.M2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (σ : K →+* PadicAlgCl p) (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- **At most one affine place over a point** (no `gcd`): `overPl_atMostOneσ`'s affine branch. -/
lemma overPl_atMostOne_inlσ (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (σ : K →+* PadicAlgCl p)
    (v₁ v₂ : HeightOneSpectrum (Risch.GC.K.OC C)) (P : G5.PtK 𝕂)
    (h₁ : OverPlσ σ C f (.inl v₁) P) (h₂ : OverPlσ σ C f (.inl v₂) P) : v₁ = v₂ := by
  cases P with
  | none => exact (show False from h₁).elim
  | some pt =>
    obtain ⟨ξ, η⟩ := pt
    apply HeightOneSpectrum.ext
    rw [overPl_inl_eqσ C hf gw hgw σ v₁ ξ η h₁, overPl_inl_eqσ C hf gw hgw σ v₂ ξ η h₂]

/-- **The fibre's points, place by place:** `Σᵢ deg μᵢ = #{points over π}`. -/
theorem sum_deg_mu_eq_card3 (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (fw : FibreWK K W) (hfw : fw ∈ s.fins)
    (hπi : Irreducible (CPolynomial.toPoly fw.π)) (hn : 0 < C.n) :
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
    have hvv : v i = v j := overPl_atMostOne_inlσ C f hf gw hgw σ _ _ P h1 h2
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


section Ram

variable (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
  (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
  (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
  (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (fw : FibreWK K W) (hfw : fw ∈ s.fins)
  (hπi : Irreducible (CPolynomial.toPoly fw.π)) (hn : 0 < C.n)
include σ hf hgw hs hfw hπi hn

omit σ hf hgw hs hfw hπi hn in
lemma one_le_deg_mu3 (B : OrderBasis K) (fw : FibreWK K W) (hfib : checkFibreK S C B fw = true)
    (i : Fin fw.places.length) : 1 ≤ (fw.places.get i).μ.natDegree := by
  have pc := Risch.GC.K.placeCheck_of ((checkFibre_spec hfib).1 (fw.places.get i) (List.get_mem fw.places i))
  have hirr := S.sound _ _ pc.μIrr
  have := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
  rw [CPolynomial.natDegree_toPoly]; exact this

omit σ hf hgw hs hfw hπi hn in
lemma one_le_e3 (B : OrderBasis K) (fw : FibreWK K W) (hfib : checkFibreK S C B fw = true)
    (i : Fin fw.places.length) : 1 ≤ (fw.places.get i).e :=
  (Risch.GC.K.placeCheck_of ((checkFibre_spec hfib).1 (fw.places.get i) (List.get_mem fw.places i))).e_pos

/-- **Unramified fibres:** every listed place has `e = 1`. -/
theorem e_eq_one_unram3 (hcop : IsCoprime (CPolynomial.toPoly fw.π) (CPolynomial.toPoly f)) :
    ∀ i : Fin fw.places.length, (fw.places.get i).e = 1 := by
  have hfib := hs.fibs fw hfw
  have h1 := sum_deg_mu_eq_card3 σ C f hf gw hgw B mc Bi mci s hs fw hfw hπi hn
  rw [card_ptsOver_unramK σ C fw hπi f hn hcop] at h1
  have h2 := fibre_sumK C B fw hfib
  intro i
  by_contra hne
  have hlt : ∑ j : Fin fw.places.length, (fw.places.get j).μ.natDegree <
      ∑ j : Fin fw.places.length, (fw.places.get j).e * (fw.places.get j).μ.natDegree := by
    refine Finset.sum_lt_sum (fun j _ => Nat.le_mul_of_pos_left _ (one_le_e3 C B fw hfib j))
      ⟨i, Finset.mem_univ _, ?_⟩
    have he := one_le_e3 C B fw hfib i
    have hd := one_le_deg_mu3 C B fw hfib i
    have : 2 ≤ (fw.places.get i).e := by omega
    nlinarith
  omega

/-- **Branch fibres:** one listed place, with `e = n` and `deg μ = deg π`. -/
theorem single_ram3 (hdvd : CPolynomial.toPoly fw.π ∣ CPolynomial.toPoly f) :
    fw.places.length = 1 ∧ ∀ i : Fin fw.places.length,
      (fw.places.get i).e = C.n ∧ (fw.places.get i).μ.natDegree = fw.π.natDegree := by
  have hfib := hs.fibs fw hfw
  have h1 := sum_deg_mu_eq_card3 σ C f hf gw hgw B mc Bi mci s hs fw hfw hπi hn
  rw [card_ptsOver_ramK σ C fw hπi f hn hdvd] at h1
  have h2 := fibre_sumK C B fw hfib
  have hdiv : ∀ i : Fin fw.places.length, fw.π.natDegree ∣ (fw.places.get i).μ.natDegree := by
    intro i
    simp only [checkFibreK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hfib
    exact Nat.dvd_of_mod_eq_zero (hfib.1.1.1 _ (List.get_mem _ _)).2
  have hge : ∀ i : Fin fw.places.length, fw.π.natDegree ≤ (fw.places.get i).μ.natDegree :=
    fun i => Nat.le_of_dvd (one_le_deg_mu3 C B fw (hs.fibs fw hfw) i) (hdiv i)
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

end Risch.AlgC.M3
