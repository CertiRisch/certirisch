import Risch.G5.RedCard

/-!
# G5c milestone 2 (C2g): D-S3c, `deg red = deg` on witnessed divisors (signed off)

* `inf_e_eq_n`: a listed place at infinity has ramification `e = n` (`gcd(n, deg f) = 1`): its
  expansion gives `ord(x) = −e` there (`val_bridge_inf`), and `log v_w(x) = n` (`log_vInf_xF`).
* `inf_places_length`, `inf_deg_mu`: exactly one place is listed at infinity, and its `deg μ = 1`
  (`checkFibre`'s `Σ e·deg μ = n`).
* `redDiv_deg` (D-S3c, statement verbatim): `deg red D = degE + Σ_∞ mult·deg μ`; the finite listed
  places count `deg μ` points each (`overPl_card`), the infinite place one point.
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

section Inf

omit hp in
lemma orderTop_inv_laurent {K : Type} [Field K] (a : LaurentSeries K) (ha : a ≠ 0) (e : ℤ)
    (h : a.orderTop = e) : (a⁻¹).orderTop = ((-e : ℤ) : WithTop ℤ) := by
  have h1 : (a * a⁻¹).orderTop = 0 := by
    rw [mul_inv_cancel₀ ha, ← HahnSeries.single_zero_one, HahnSeries.orderTop_single one_ne_zero]; rfl
  rw [HahnSeries.orderTop_mul, h] at h1
  revert h1
  generalize (a⁻¹).orderTop = o
  intro h1
  cases o with
  | top => rw [WithTop.add_top] at h1; exact absurd h1 WithTop.top_ne_zero
  | coe o =>
    rw [← WithTop.coe_add] at h1
    have : e + o = 0 := WithTop.coe_eq_zero.1 h1
    congr 1; omega



end Inf

section InfOf

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
  (hgcd : Nat.gcd C.n f.natDegree = 1)
  {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {s : WSupp}
  (hs : SuppFacts C B mc Bi mci s)
include hf gw hgw hgcd hs

/-- **A listed place at infinity has `e = n`.** -/
theorem inf_e_eq_n_of (i : ℕ) (hi : i < s.inf.places.length) : (s.inf.places[i]).e = C.n := by
  have hBi_basis := hs.inf
  have hfi := hs.fibInf
  have hπ := hs.piInf
  set wi := s.inf.places.get ⟨i, hi⟩ with hwi
  obtain ⟨w, ε, hε, -, -, hbr⟩ := val_bridge_inf_of C Bi mci hBi_basis s.inf hπ hfi ⟨i, hi⟩
  have pc : PlaceCheck C.atInf Bi s.inf.π wi := placeCheck_of ((checkFibre_spec hfi).1 _ (List.get_mem _ _))
  haveI : Fact (Irreducible (CPolynomial.toPoly wi.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hX : CPolynomial.toPoly s.inf.π = X := by rw [hπ, pX, CPolynomial.X_toPoly]
  have hdvd := X_pow_dvd_rho_pi pc
  rw [hX] at hdvd
  have hord : (rhoW wi X).order = (wi.e : ℕ∞) := by
    rw [PowerSeries.order_eq_nat]
    refine ⟨fun h0 => ?_, fun j hj => PowerSeries.X_pow_dvd_iff.1 ((hdvd wi.e).2 le_rfl) j hj⟩
    have : PowerSeries.X ^ (wi.e + 1) ∣ rhoW wi X := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro j hj
      rcases Nat.lt_or_ge j wi.e with h | h
      · exact PowerSeries.X_pow_dvd_iff.1 ((hdvd wi.e).2 le_rfl) j h
      · rw [show j = wi.e by omega]; exact h0
    have := (hdvd (wi.e + 1)).1 this; omega
  have hεt : (ε (algebraMap ℚ[X] (FF C.atInf) X)).orderTop = ((wi.e : ℕ) : ℤ) := by
    rw [eps_algebraMap hε, orderTop_ofPS hord]
  have hne : ε (algebraMap ℚ[X] (FF C.atInf) X) ≠ 0 := by
    intro h0; rw [h0, HahnSeries.orderTop_zero] at hεt; exact WithTop.top_ne_coe hεt
  have hxt : xF C.atInf = algebraMap ℚ[X] (FF C.atInf) X := by
    rw [xF_atInf_eq, ← IsScalarTower.algebraMap_apply]
  have hinv : (ε (phiInf C (xF C))).orderTop = ((-((wi.e : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    rw [phiInf_xF, map_inv₀, hxt]
    exact orderTop_inv_laurent _ hne _ hεt
  have hval : ∀ k : ℤ, Place.val C (.inr w) (xF C) ≤ WithZero.exp k ↔ (wi.e : ℤ) ≤ k := by
    intro k
    rw [hbr, hinv, WithTop.coe_le_coe]; omega
  have hV0 : Place.val C (.inr w) (xF C) ≠ 0 := by
    rw [← vInf_apply]; exact vInf_xF_ne_zero C w
  set L := WithZero.log (Place.val C (.inr w) (xF C))
  have hVL : Place.val C (.inr w) (xF C) = WithZero.exp L := (WithZero.exp_log hV0).symm
  have h1 := (hval L).1 (le_of_eq hVL)
  have h2 : ¬ (wi.e : ℤ) ≤ L - 1 := fun h => by
    have := (hval (L - 1)).2 h
    rw [hVL, WithZero.exp_le_exp] at this; omega
  have hLe : L = wi.e := by omega
  have hLn : L = C.n := by
    rw [show L = WithZero.log (vInf C w (xF C)) from rfl, log_vInf_xF C f hf hgcd gw hgw w]
  have : (wi.e : ℤ) = C.n := by rw [← hLe, hLn]
  exact_mod_cast this

/-- **Exactly one place is listed at infinity.** -/
theorem inf_places_length_of : s.inf.places.length = 1 := by
  have hBi_basis := hs.inf
  have hfi := hs.fibInf
  have hπ := hs.piInf
  obtain ⟨winf⟩ := exists_infPlace' C
  obtain ⟨i₀, hi₀, -⟩ := inf_listed_of C hs winf
  by_contra hne
  have h2 : 1 < s.inf.places.length := by omega
  -- two listed places name the one infinite place
  have hname : ∀ (i : ℕ) (hi : i < s.inf.places.length),
      PlaceIs C.atInf (s.inf.places.get ⟨i, hi⟩) winf.1.asIdeal := by
    intro i hi
    obtain ⟨w, ε, -, -, huniq, -⟩ := val_bridge_inf_of C Bi mci hBi_basis s.inf hπ hfi ⟨i, hi⟩
    rw [infPlace_unique C f hf hgcd gw hgw winf w]
    exact (huniq w).2 rfl
  exact placeIs_inj (hBi_basis) s.inf hfi (i := ⟨0, by omega⟩) (i' := ⟨1, h2⟩)
    (fun h => by simp [Fin.ext_iff] at h) (hname 0 (by omega)) (hname 1 h2)

/-- **The listed place at infinity has `deg μ = 1`.** -/
theorem inf_deg_mu_of (i : ℕ) (hi : i < s.inf.places.length) : (s.inf.places[i]).μ.natDegree = 1 := by
  have hfi := hs.fibInf
  have hπ := hs.piInf
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  have hlen := inf_places_length_of C f hf gw hgw hgcd hs
  obtain ⟨w₀, hw₀⟩ := List.length_eq_one_iff.1 hlen
  have hi0 : i = 0 := by omega
  subst hi0
  have hsum := (checkFibre_spec hfi).2.1
  rw [hw₀] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  have he := inf_e_eq_n_of C f hf gw hgw hgcd hs 0 hi
  simp only [hw₀, List.getElem_cons_zero] at he ⊢
  have hπd : s.inf.π.natDegree = 1 := by
    rw [hπ, pX, CPolynomial.natDegree_toPoly, CPolynomial.X_toPoly, natDegree_X]
  rw [hπd, Nat.div_one, he] at hsum
  have : C.atInf.n = C.n := rfl
  rw [this] at hsum
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < C.n) (hsum.trans (mul_one C.n).symm)
  exact this

end InfOf

section InfW

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
  (hgcd : Nat.gcd C.n f.natDegree = 1)
  {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {s : WSupp}
  (hs : checkSupp C B mc Bi mci s = true)
include hf gw hgw hgcd hs

/-- **A listed place at infinity has `e = n`.** -/
theorem inf_e_eq_n (i : ℕ) (hi : i < s.inf.places.length) : (s.inf.places[i]).e = C.n := by
  apply inf_e_eq_n_of (hs := checkSupp_facts C hs) <;> assumption

/-- **Exactly one place is listed at infinity.** -/
theorem inf_places_length : s.inf.places.length = 1 := by
  apply inf_places_length_of (hs := checkSupp_facts C hs) <;> assumption

/-- **The listed place at infinity has `deg μ = 1`.** -/
theorem inf_deg_mu (i : ℕ) (hi : i < s.inf.places.length) : (s.inf.places[i]).μ.natDegree = 1 := by
  apply inf_deg_mu_of (hs := checkSupp_facts C hs) <;> assumption

end InfW

/-- **D-S3c.** `deg red = deg` on witnessed divisors: the degree of the reduction is `Σ mult·deg μ`
over the listed places (`degE` at the finite ones; at infinity each listed place counts `deg μ`, which
is `1` when `gcd(n, deg f) = 1`). -/
theorem redDiv_deg_of (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (m : Mults)
    (hs : SuppFacts C B mc Bi mci s) (hm : checkMults s m = true)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) :
    degK (redDiv (p := p) C f D) =
      degE s m + ((s.inf.places.zip m.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum := by
  classical
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  have hB_basis := hs.fin
  have hB_span := hs.span
  have hBi_basis := hs.inf
  have hfib := hs.fibs
  have hfi := hs.fibInf
  have hπ := hs.piInf
  have hdist := hs.dist
  have hmax := hB_basis
  obtain ⟨-, -, hl3⟩ := checkMults_spec hm
  -- the places named by the listed finite witnesses
  have hnamed : ∀ x : LPlace s, ∃ v : HeightOneSpectrum (OC C),
      PlaceIs C (s.fins[x.1].places[x.2]) v.asIdeal ∧
        ∀ v' : HeightOneSpectrum (OC C), PlaceIs C (s.fins[x.1].places[x.2]) v'.asIdeal → v' = v := by
    intro x
    obtain ⟨v, -, -, -, huniq, -, -⟩ := fibre_place B mc hmax s.fins[x.1] (hfib _ (List.getElem_mem _)) x.2
    exact ⟨v, (huniq v).2 rfl, fun v' h => (huniq v').1 h⟩
  choose nm hnm huniq using hnamed
  have hinj : ∀ x y : LPlace s, nm x = nm y → x = y := by
    rintro ⟨k, i⟩ ⟨k', i'⟩ hxy
    by_cases hk : k = k'
    · subst hk
      by_contra hne
      have hii : i ≠ i' := fun h => hne (by rw [h])
      exact placeIs_inj hmax s.fins[k] (hfib _ (List.getElem_mem _)) hii (hnm ⟨k, i⟩)
        (hxy ▸ hnm ⟨k, i'⟩)
    · exfalso
      have hne : s.fins[k].π ≠ s.fins[k'].π := by
        have := hdist k k' k.2 k'.2 (fun h => hk (Fin.ext h))
        simpa [List.getElem?_eq_getElem k.2, List.getElem?_eq_getElem k'.2] using this
      haveI := (nm ⟨k, i⟩).isPrime
      exact placeIs_disjoint (hfib _ (List.getElem_mem _)) (hfib _ (List.getElem_mem _)) hne
        (List.getElem_mem _) (List.getElem_mem _) (hnm ⟨k, i⟩) (hxy ▸ hnm ⟨k', i'⟩)
  obtain ⟨winf⟩ := exists_infPlace' C
  set V : Finset (Place C) := (Finset.univ.image fun x => (Sum.inl (nm x) : Place C)) ∪ {Sum.inr winf}
  have hsupp : D.support ⊆ V := by
    intro v hv
    rw [Finsupp.mem_support_iff] at hv
    rcases v with v | w
    · by_contra hnot
      apply hv
      rw [hD]
      refine wdivFun_inl_zero C v fun fw hfw w hw hPl => hnot ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hfw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
      have := huniq ⟨⟨k, hk⟩, ⟨i, hi⟩⟩ v hPl
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨⟨k, hk⟩, ⟨i, hi⟩⟩, Finset.mem_univ _,
        by rw [this]⟩)
    · rw [infPlace_unique C f hf hgcd gw hgw w winf]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  rw [degK_redDiv, Finsupp.sum, Finset.sum_subset hsupp (fun v _ hv => by
    rw [Finsupp.notMem_support_iff.1 hv, zero_mul])]
  rw [Finset.sum_union (by
    rw [Finset.disjoint_singleton_right, Finset.mem_image]
    rintro ⟨x, -, h⟩; exact Sum.inl_ne_inr h), Finset.sum_singleton,
    Finset.sum_image (fun x _ y _ h => hinj x y (Sum.inl_injective h))]
  -- the finite places
  have hfin : ∀ x : LPlace s, D (Sum.inl (nm x)) *
      ({P | OverPl (p := p) C f (Sum.inl (nm x)) P}.ncard : ℤ) =
        multAt s m x * ((s.fins[x.1].places[x.2]).μ.natDegree : ℤ) := by
    intro x
    rw [hD, wdivFun_inl_of C hs hm x.1 x.1.2 x.2 x.2.2 (nm x) (hnm x),
      (overPl_card_of C f hf gw hgw B mc Bi mci s hs s.fins[x.1] (List.getElem_mem _)
        (s.fins[x.1].places[x.2]) (List.getElem_mem _) (nm x) (hnm x)).2]
    rfl
  rw [Finset.sum_congr rfl fun x _ => hfin x, ← degE_eq_sum s m hm]
  congr 1
  -- the infinite place
  have hlen := inf_places_length_of C f hf gw hgw hgcd hs
  obtain ⟨w₀, hw₀⟩ := List.length_eq_one_iff.1 hlen
  obtain ⟨k₀, hk₀⟩ := List.length_eq_one_iff.1 (hl3.trans hlen)
  have hPl : PlaceIs C.atInf (s.inf.places[0]'(by omega)) winf.1.asIdeal := by
    obtain ⟨w, ε, -, -, huq, -⟩ := val_bridge_inf_of C Bi mci hBi_basis s.inf hπ hfi ⟨0, by omega⟩
    rw [infPlace_unique C f hf hgcd gw hgw winf w]
    exact (huq w).2 rfl
  have hμ := inf_deg_mu_of C f hf gw hgw hgcd hs 0 (by omega)
  rw [hD, wdivFun_inr_of C hs hm 0 (by omega) winf hPl, overPl_card_inf, hk₀]
  simp only [hw₀, List.getElem_cons_zero] at hμ
  simp [hw₀, hμ]

theorem redDiv_deg (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (m : Mults)
    (hs : checkSupp C B mc Bi mci s = true) (hm : checkMults s m = true)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) :
    degK (redDiv (p := p) C f D) =
      degE s m + ((s.inf.places.zip m.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum := by
  classical
  apply redDiv_deg_of (hs := checkSupp_facts C hs) <;> assumption

end Risch.G5
