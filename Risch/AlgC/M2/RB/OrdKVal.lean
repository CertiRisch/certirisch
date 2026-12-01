import Risch.AlgC.M2.RB.OrdKGeoRed
import Risch.AlgC.M1.OrdRedVal
import Risch.G5.K.RedPrincipal2
import Risch.G5.K.RedDeg
import Risch.G5.K.RedInfVal
import Risch.G5.K.S5Psi
import Risch.GC.K.G3b

/-!
# ADR 0058 part B, B3: the reduced divisor at reduced points over `K` (milestone 1's `OrdRedVal`)

Through `σ₀ : K →+* ℚ_[p]` (`R.Realizes σ₀`), for a support with `SuppFacts` and `SepRedK`:
* `exists_lift_ptσ`: a reduced point over a root of `π̄` is the reduction of a point over `π`;
* `pi_monic_irrK`: the fibre polynomials are monic irreducible;
* `redDiv_at_redK`, `redDiv_offK`, `redDiv_noneK`: `redDivσ σ₀ C f D` at the reduction of a listed
  point is its multiplicity, `0` at affine points off the fibres, and the multiplicity at infinity at
  `∞`. Milestone 1's `superM1 C` is replaced by what its proofs read: `gcd(n, deg f) = 1`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

section

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

include hR

/-- **Exhaustion.** A reduced point over a root of `π̄` lifts to a point over a root of `π`. -/
theorem exists_lift_ptσ (n : ℕ) (hn : 0 < n) (f : Poly K) (hfi : polyIntK R f = true) (π : Poly K)
    (hπm : (CPolynomial.toPoly π).Monic) (hπi : polyIntK R π = true) (x y : 𝓀[𝕂])
    (hx : (redPolyσ σ₀ (CPolynomial.toPoly π)).eval x = 0)
    (hy : y ^ n = (redPolyσ σ₀ (CPolynomial.toPoly f)).eval x) :
    ∃ ξ η : 𝕂, (CPolynomial.toPoly π).eval₂ (embσ σ₀) ξ = 0 ∧
      η ^ n = (CPolynomial.toPoly f).eval₂ (embσ σ₀) ξ ∧
      Risch.JacK.rd ξ = x ∧ Risch.JacK.rd η = y := by
  classical
  set G := toKKσ (embσ σ₀) (CPolynomial.toPoly π) with hG
  have hGm : G.Monic := hπm.map _
  have hGi : Risch.JacK.IntPoly G := intPoly_toKKσ σ₀ _ (qInt_toPolyσ R hR _ hπi)
  have hGr : ∀ ξ ∈ G.roots, ‖ξ‖ ≤ 1 := fun ξ hξ => by
    rw [mem_roots hGm.ne_zero, IsRoot, hG, toKKσ, eval_map] at hξ
    exact norm_le_one_of_rootσ R hR _ hπm hπi ξ hξ
  have hxr : x ∈ (Risch.JacK.redP G).roots := by
    have hne : Risch.JacK.redP G ≠ 0 := by
      rw [Risch.AlgC.M1.redP_prod G hGm hGi hGr]
      exact (monic_multiset_prod_of_monic _ _ fun ξ _ => monic_X_sub_C _).ne_zero
    rw [mem_roots hne, IsRoot]
    exact hx
  rw [Risch.AlgC.M1.roots_redP G hGm hGi hGr] at hxr
  obtain ⟨ξ, hξ, rfl⟩ := Multiset.mem_map.1 hxr
  have hξ0 : (CPolynomial.toPoly π).eval₂ (embσ σ₀) ξ = 0 := by
    rw [mem_roots hGm.ne_zero, IsRoot, hG, toKKσ, eval_map] at hξ; exact hξ
  have hξ1 := hGr ξ hξ
  set c := (CPolynomial.toPoly f).eval₂ (embσ σ₀) ξ with hc
  have hc1 : ‖c‖ ≤ 1 := norm_eval₂_le_oneσ R hR f hfi ξ hξ1
  obtain ⟨hHi, hHr⟩ := Risch.AlgC.M1.redP_X_pow_sub_C n hn c hc1
  have hHm : (X ^ n - C c : 𝕂[X]).Monic := monic_X_pow_sub_C c (by omega)
  have hHr' : ∀ r ∈ (X ^ n - C c : 𝕂[X]).roots, ‖r‖ ≤ 1 := fun r hr => by
    rw [mem_roots hHm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
    by_contra h
    push Not at h
    have : 1 < ‖r‖ ^ n := one_lt_pow₀ h (by omega)
    rw [← norm_pow, hr] at this
    linarith
  have hyr : y ∈ (Risch.JacK.redP (X ^ n - C c : 𝕂[X])).roots := by
    rw [hHr, mem_roots (monic_X_pow_sub_C _ (by omega)).ne_zero, IsRoot, eval_sub, eval_pow, eval_X,
      eval_C, hc, rd_aevalσ R hR f hfi ξ hξ1, hy, sub_self]
  rw [Risch.AlgC.M1.roots_redP _ hHm hHi hHr'] at hyr
  obtain ⟨η, hη, rfl⟩ := Multiset.mem_map.1 hyr
  rw [mem_roots hHm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hη
  exact ⟨ξ, η, hξ0, hη, rfl, rfl⟩

end

/-- The fibre polynomials of a checked support are monic and irreducible. -/
lemma pi_monic_irrK (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 1 ≤ C.n)
    {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} (s : WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (fw : FibreWK K W) (hfw : fw ∈ s.fins) :
    (CPolynomial.toPoly fw.π).Monic ∧ Irreducible (CPolynomial.toPoly fw.π) := by
  obtain ⟨hpl, hsum, -⟩ := checkFibre_spec (hs.fibs _ hfw)
  obtain ⟨w, hw⟩ : ∃ w, w ∈ fw.places := by
    by_contra hno
    push Not at hno
    rw [List.eq_nil_iff_forall_not_mem.2 hno, List.map_nil, List.sum_nil] at hsum
    omega
  have pc' := Risch.GC.K.placeCheck_of (hpl w hw)
  exact ⟨Risch.GC.K.monic_of_lc pc'.πlc, S.sound _ _ pc'.πIrr⟩

section Val

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

open Classical in
/-- A point over a listed place lies over its fibre's `π`. -/
lemma pt_of_overPlK (σ : K →+* PadicAlgCl p) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f)
    (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (fw : FibreWK K W) (hfw : fw ∈ s.fins)
    (j : Fin fw.places.length)
    (v : IsDedekindDomain.HeightOneSpectrum (Risch.GC.K.OC C))
    (hv : Risch.GC.K.PlaceIs C (fw.places.get j) v.asIdeal)
    (P : G5.PtK 𝕂) (hP : OverPlσ σ C f (.inl v) P) :
    ∃ ξ η : 𝕂, P = some (ξ, η) ∧ (CPolynomial.toPoly fw.π).eval₂ σ ξ = 0 ∧
      η ^ C.n = (CPolynomial.toPoly f).eval₂ σ ξ := by
  have hfib := hs.fibs fw hfw
  obtain ⟨θ, hθ, rfl⟩ := (overPl_iff_root_ofσ σ C f hf gw hgw B mc Bi mci s hs fw hfw _
    (List.get_mem _ _) v hv P).1 hP
  refine ⟨_, _, rfl, ?_, ((overPl_inl_iffσ C σ v _ _).1 hP).1.trans ?_⟩
  · exact pi_alpha_rootσ σ C (Risch.GC.K.placeCheck_of ((checkFibre_spec hfib).1 _ (List.get_mem _ _))) θ hθ
  · rw [toKKσ, eval_map]

lemma ptsRed_inrσ (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (w : Risch.GC.K.InfPlace C) (Q : G5.PtK 𝓀[𝕂]) :
    ptsRedσ σ₀ C f (.inr w) Q = if Q = none then 1 else 0 := by
  classical
  have hset : {P : G5.PtK 𝕂 | OverPlσ (embσ σ₀) C f (.inr w) P} = {none} := by
    ext P; rcases P with _ | ⟨ξ, η⟩ <;> simp [OverPlσ]
  have hfin : {P : G5.PtK 𝕂 | OverPlσ (embσ σ₀) C f (.inr w) P}.Finite := by
    rw [hset]; exact Set.finite_singleton _
  rw [ptsRedσ, dif_pos hfin]
  have hT : hfin.toFinset = {none} := by
    ext P; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]; rw [hset]; rfl
  rw [hT, Finset.sum_singleton, Finsupp.single_apply]
  simp only [G5.redPt]
  split_ifs <;> simp_all [eq_comm]

end Val

section Red

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

include hR

open Classical in
/-- **The reduced divisor at the reduction of a listed point** is the place's multiplicity. -/
theorem redDiv_at_redK (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1) (gw : GoodWK K)
    (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hsep : SepRedK R σ₀ s f)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (k : Fin s.fins.length)
    (j : Fin (s.fins[(k : ℕ)]).places.length)
    (v : IsDedekindDomain.HeightOneSpectrum (Risch.GC.K.OC C))
    (hv : Risch.GC.K.PlaceIs C ((s.fins[(k : ℕ)]).places.get j) v.asIdeal) (P : G5.PtK 𝕂)
    (hP : OverPlσ (embσ σ₀) C f (.inl v) P) :
    redDivσ σ₀ C f D (G5.redPt P) = (m.fin.getD k []).getD j 0 := by
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨hmod, hfi, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hn : 0 < C.n := by have := two_le_n_of_superFK hf; omega
  have hnK : ((C.n : ℕ) : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hπm : ∀ k' : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k' : ℕ)]).π).Monic :=
    fun k' => (pi_monic_irrK C hn s hsF _ (List.getElem_mem k'.2)).1
  have hπi : ∀ k' : Fin s.fins.length, polyIntK R (s.fins[(k' : ℕ)]).π = true :=
    fun k' => hsep.1 _ (List.getElem_mem k'.2)
  obtain ⟨ξ, η, rfl, hπ, hη⟩ := pt_of_overPlK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _
    (List.getElem_mem k.2) j v hv P hP
  have hξ1 := (red_pt_factsσ R hR C.n hn f hfi _ (hπm k) (hπi k) ξ η hπ hη).1
  have hred : G5.redPt (some (ξ, η)) = some (Risch.JacK.rd ξ, Risch.JacK.rd η) := by
    simp [G5.redPt, hξ1]
  have key : ∀ (u : Risch.GC.K.Place C) (P' : G5.PtK 𝕂), D u ≠ 0 → OverPlσ (embσ σ₀) C f u P' →
      G5.redPt P' = G5.redPt (some (ξ, η)) → u = .inl v ∧ P' = some (ξ, η) := by
    intro u P' hDu hP' hrP
    rcases u with u | w
    · have hne : Risch.GC.K.wdivFun C s m (.inl u) ≠ 0 := by rw [← hD]; exact hDu
      have hex : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w u.asIdeal := by
        by_contra hno
        push Not at hno
        exact hne (Risch.GC.K.wdivFun_inl_zero C u fun fw hfw w hw hPl => hno fw hfw w hw hPl)
      obtain ⟨fw, hfw, w, hw, hPl⟩ := hex
      obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hfw
      obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hw
      obtain ⟨ξ', η', rfl, hπ', hη'⟩ := pt_of_overPlK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw
        ⟨j', hj'⟩ u hPl P' hP'
      have hξ1' := (red_pt_factsσ R hR C.n hn f hfi _ (hπm ⟨k', hk'⟩) (hπi ⟨k', hk'⟩) ξ' η' hπ' hη').1
      have hred' : G5.redPt (some (ξ', η')) = some (Risch.JacK.rd ξ', Risch.JacK.rd η') := by
        simp [G5.redPt, hξ1']
      rw [hred, hred'] at hrP
      simp only [Option.some.injEq, Prod.mk.injEq] at hrP
      obtain ⟨-, rfl, rfl⟩ := red_injK R hR C.n hn hnK s f hfi hsep hπm ⟨k', hk'⟩ k ξ' η' ξ η hπ' hη'
        hπ hη hrP.1 hrP.2
      refine ⟨?_, rfl⟩
      exact overPl_atMostOneσ C hf gw hgw (embσ σ₀) hgcd _ _ _ hP' hP
    · exfalso
      rcases P' with _ | ⟨ξ', η'⟩
      · rw [hred] at hrP; exact absurd hrP (by simp [G5.redPt])
      · exact hP'
  have hDv : D (.inl v) = (m.fin.getD k []).getD j 0 := by
    rw [hD]; exact Risch.GC.K.wdivFun_inl_of C hsF hm k k.2 j j.2 v hv
  rw [redDiv_applyσ σ₀ C f D _ (insert (.inl v) D.support) (Finset.subset_insert _ _),
    Finset.sum_eq_single (.inl v)]
  · by_cases h0 : D (.inl v) = 0
    · rw [h0, zero_mul, ← hDv, h0]
    · rw [ptsRed_applyσ σ₀ C f _ (overPl_finiteσ C hf gw hgw (embσ σ₀) _), hDv]
      have hc : ((overPl_finiteσ C hf gw hgw (embσ σ₀) (.inl v)).toFinset.filter
          fun P' => G5.redPt P' = G5.redPt (some (ξ, η))) = {some (ξ, η)} := by
        ext P'
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact (key _ _ h0 h1 h2).2
        · rintro rfl; exact ⟨hP, rfl⟩
      rw [hc, Finset.card_singleton, Nat.cast_one, mul_one]
  · intro u _ hu
    by_cases hDu : D u = 0
    · rw [hDu, zero_mul]
    · rw [ptsRed_applyσ σ₀ C f _ (overPl_finiteσ C hf gw hgw (embσ σ₀) _)]
      have : ((overPl_finiteσ C hf gw hgw (embσ σ₀) u).toFinset.filter
          fun P' => G5.redPt P' = G5.redPt (some (ξ, η))) = ∅ := by
        ext P'
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
          Finset.notMem_empty, iff_false, not_and]
        intro h1 h2
        exact hu (key _ _ hDu h1 h2).1
      rw [this, Finset.card_empty, Nat.cast_zero, mul_zero]
  · intro h0; exact absurd (Finset.mem_insert_self _ _) h0

open Classical in
/-- **Away from the fibres** the reduced divisor vanishes at affine points. -/
theorem redDiv_offK (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hsep : SepRedK R σ₀ s f)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (x y : 𝓀[𝕂])
    (hx : ∀ k : Fin s.fins.length,
      (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x ≠ 0) :
    redDivσ σ₀ C f D (some (x, y)) = 0 := by
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨-, hfi, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hn : 0 < C.n := by have := two_le_n_of_superFK hf; omega
  rw [redDiv_applyσ σ₀ C f D _ D.support subset_rfl]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [ptsRed_applyσ σ₀ C f _ (overPl_finiteσ C hf gw hgw (embσ σ₀) _)]
  have : ((overPl_finiteσ C hf gw hgw (embσ σ₀) u).toFinset.filter
      fun P' => G5.redPt P' = some (x, y)) = ∅ := by
    ext P'
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
      Finset.notMem_empty, iff_false, not_and]
    intro hP' hr
    rcases u with u | w
    · have hne : Risch.GC.K.wdivFun C s m (.inl u) ≠ 0 := by rw [← hD]; exact Finsupp.mem_support_iff.1 hu
      have hex : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w u.asIdeal := by
        by_contra hno
        push Not at hno
        exact hne (Risch.GC.K.wdivFun_inl_zero C u fun fw hfw w hw hPl => hno fw hfw w hw hPl)
      obtain ⟨fw, hfw, w, hw, hPl⟩ := hex
      obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hfw
      obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hw
      obtain ⟨ξ', η', rfl, hπ', hη'⟩ := pt_of_overPlK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw
        ⟨j', hj'⟩ u hPl P' hP'
      obtain ⟨hξ1', -, hroot, -⟩ := red_pt_factsσ R hR C.n hn f hfi _
        (pi_monic_irrK C (by omega) s hsF _ hfw).1 (hsep.1 _ hfw) ξ' η' hπ' hη'
      simp only [G5.redPt, hξ1', if_true, Option.some.injEq, Prod.mk.injEq] at hr
      exact hx ⟨k', hk'⟩ (hr.1 ▸ hroot)
    · rcases P' with _ | ⟨ξ', η'⟩
      · simp [G5.redPt] at hr
      · exact hP'
  rw [this, Finset.card_empty, Nat.cast_zero, mul_zero]

open Classical in
/-- **At `∞`** the reduced divisor is the multiplicity at infinity. -/
theorem redDiv_noneK (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1) (gw : GoodWK K)
    (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hsep : SepRedK R σ₀ s f) (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    redDivσ σ₀ C f D none = m.inf.getD 0 0 := by
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨-, hfi, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hn : 0 < C.n := by have := two_le_n_of_superFK hf; omega
  obtain ⟨w₀⟩ := exists_infPlace_ofK hsF (by omega)
  have hDw : D (.inr w₀) = m.inf.getD 0 0 := by
    obtain ⟨i, hi, hPl⟩ := Risch.GC.K.inf_listed_of C hsF w₀
    have hlen := inf_places_length_of C f hf gw hgw hgcd hsF
    have hi0 : i = 0 := by omega
    subst hi0
    rw [hD]; exact Risch.GC.K.wdivFun_inr_of C hsF hm 0 hi w₀ hPl
  rw [redDiv_applyσ σ₀ C f D _ (insert (.inr w₀) D.support) (Finset.subset_insert _ _),
    Finset.sum_eq_single (.inr w₀)]
  · rw [ptsRed_inrσ σ₀ C f w₀, if_pos rfl, mul_one, hDw]
  · intro u hu hne
    rcases u with u | w
    · by_cases hDu : D (.inl u) = 0
      · rw [hDu, zero_mul]
      · rw [ptsRed_applyσ σ₀ C f _ (overPl_finiteσ C hf gw hgw (embσ σ₀) _)]
        have : ((overPl_finiteσ C hf gw hgw (embσ σ₀) (.inl u)).toFinset.filter
            fun P' => G5.redPt P' = (none : G5.PtK 𝓀[𝕂])) = ∅ := by
          ext P'
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
            Finset.notMem_empty, iff_false, not_and]
          intro hP' hr
          have hne' : Risch.GC.K.wdivFun C s m (.inl u) ≠ 0 := by rw [← hD]; exact hDu
          have hex : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w u.asIdeal := by
            by_contra hno
            push Not at hno
            exact hne' (Risch.GC.K.wdivFun_inl_zero C u fun fw hfw w hw hPl => hno fw hfw w hw hPl)
          obtain ⟨fw, hfw, w, hw, hPl⟩ := hex
          obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hfw
          obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hw
          obtain ⟨ξ', η', rfl, hπ', hη'⟩ := pt_of_overPlK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF _ hfw
            ⟨j', hj'⟩ u hPl P' hP'
          have hξ1' := (red_pt_factsσ R hR C.n hn f hfi _ (pi_monic_irrK C (by omega) s hsF _ hfw).1
            (hsep.1 _ hfw) ξ' η' hπ' hη').1
          simp [G5.redPt, hξ1'] at hr
        rw [this, Finset.card_empty, Nat.cast_zero, mul_zero]
    · exact absurd (by rw [infPlace_uniqueK C f hf hgcd gw hgw w w₀]) hne
  · intro h0; exact absurd (Finset.mem_insert_self _ _) h0

end Red

end Risch.AlgC.M2
