import Risch.G5.K.S1Deg
import Risch.G5.K.RouteBDefs
import Risch.G5.Base.Kprime5

/-!
# K0-3 step 5: ADR 0038 G5-S1 over `K`: Theorem K′ (K0-G1)

Appendix D's K0-G1 `kprime5K`, the signed text, proved. `main`'s route over `K` at the service prime
`R = D.atPrime c.p n` (`checkK5K`/`discRank5K` read the service there), with the embedding
`σ₀ : K →+* ℚ_[R.p]` the service's (`DegOnePrimeSystem.realizes`; proof-internal, as Appendix D.2
says: no statement quantifies over a ring map). Lemma S′ (`lemmaS5_ofσ`) gives `ψ = Q(x, y)` with
`Q ≡ (x − x_A)^{Nd}`; on sheet `0` `ψ₀ = W^N·h` (`sheet0_div_ofσ`, `unit_split`); one tiny-Abel disc
per holomorphic differential (`disc5`); the residue step (`res_sheetσ`), the rank (`rank5σ`), so
`W = t^d` (`disc_kernel5`): every place of `E` is `A` (`all_at_base_ofσ`), against `notDA`.
`intPS_inv_of_unit`, `res5`, `disc_kernel5`, `unit_split`, `disc5`, `disc5_hyp` (over `ℚ_p`, `ℤ_p`) are
reused; `main`'s `all_at_base` (`checkMax` form) is not reached by (a).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Risch.GCInt CompPoly IsDedekindDomain Polynomial
open Risch.AlgC (IrrCertSystem)
open Risch.G5 (IntPS liftZ map_liftZ mem_max_iff norm_ι holoIdx mem_holoIdx)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

/-- The rank hypothesis of `disc_kernel5` from `leftInvPK` (`rank_of_leftInvPσ`, `taylorRow_specσ`). -/
lemma rank5σ (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
    (n : ℕ) (hn : 1 ≤ n) (f : Poly K) (xA yA : K) (hy : yA ≠ 0)
    (Y₀ Yinv : PowerSeries ℚ_[R.p]) (hY : Y₀ ^ n = shiftQpσ σ₀ f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = σ₀ yA) (hYi : Y₀ * Yinv = 1)
    (L : List (List K)) (d : ℕ) (hL : leftInvPK R L (taylorMK n f xA yA d) d = true)
    (x : Fin d → ℚ_[R.p]) (hx : ∀ k, ‖x k‖ ≤ 1) (hxu : ∃ k, ‖x k‖ = 1) :
    ∃ j : Fin (holoIdx n f.natDegree).length, ‖∑ k : Fin d, PowerSeries.coeff (k : ℕ)
      (shHomσ σ₀ xA ((X : K[X]) ^ (holoIdx n f.natDegree)[j].1) *
        Yinv ^ (holoIdx n f.natDegree)[j].2) * x k‖ = 1 := by
  set M := taylorMK n f xA yA d with hM
  have hMlen : M.length = (holoIdx n f.natDegree).length := by rw [hM, taylorMK, List.length_map]
  obtain ⟨j, hj⟩ := rank_of_leftInvPσ R hR L M d hL x hx hxu
  refine ⟨Fin.cast hMlen j, ?_⟩
  rw [← hj]
  refine congrArg norm (Finset.sum_congr rfl fun k _ => congrArg (· * x k) ?_)
  have hMj : M[j] = taylorRowK n f xA yA d (holoIdx n f.natDegree)[(Fin.cast hMlen j : ℕ)] := by
    simp [hM, taylorMK]
  rw [hMj]
  exact (taylorRow_specσ σ₀ n hn f xA yA hy Y₀ Yinv hY hY0 hYi d _ _ k k.2).symm

/-- If every place of `E` lies over `x_A` and in `A`'s disc, `E` is supported on `A`, which
`notDA` refutes (`disc_place_base_ofσ`, `notDA_contraK`). -/
lemma all_at_base_ofσ (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ₀) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hp : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (hB : Risch.GC.K.BasisFacts C B mc) (s : WSuppK K W)
    (E : Mults) (hE : Risch.GC.K.checkMults s E = true) (A : ℕ × ℕ) (hA1 : A.1 < s.fins.length)
    (hA2 : A.2 < s.fins[A.1].places.length) (hfwA : checkFibreK S C B s.fins[A.1] = true)
    (xA yA : K) (hyA : pUnitK R yA = true)
    (hπA : CPolynomial.toPoly s.fins[A.1].π = X - Polynomial.C xA)
    (hdA : (s.fins[A.1].places.get ⟨A.2, hA2⟩).μ.natDegree = 1)
    (hratA : ratPtK (s.fins[A.1].places.get ⟨A.2, hA2⟩) = (xA, yA))
    (hdist : ∀ i j, i < s.fins.length → j < s.fins.length → i ≠ j →
      (s.fins[i]?.map (·.π)).getD 0 ≠ (s.fins[j]?.map (·.π)).getD 0)
    (hdiscE : ∀ x : LPlaceK s, multAtK s E x ≠ 0 → inDiscK R xA yA s.fins[x.1].places[x.2] = true)
    (hπall : ∀ x : LPlaceK s, multAtK s E x ≠ 0 →
      CPolynomial.toPoly s.fins[x.1].π = X - Polynomial.C xA)
    (hDA : G5.notDA E A = true) : False := by
  refine notDA_contraK s E hE A (fun x hx => ?_) hDA
  have hπx := hπall x hx
  have hk1 : (x.1 : ℕ) = A.1 := by
    by_contra hne
    have := hdist x.1 A.1 x.1.2 hA1 hne
    simp only [List.getElem?_eq_getElem x.1.2, List.getElem?_eq_getElem hA1, Option.map_some,
      Option.getD_some] at this
    exact this (CPolynomial.toPoly_injective (hπx.trans hπA.symm))
  obtain ⟨⟨k, hk⟩, ⟨i, hi⟩⟩ := x
  simp only at hk1 hπx hx ⊢
  subst hk1
  have hdx := hdiscE ⟨⟨A.1, hk⟩, ⟨i, hi⟩⟩ hx
  have := disc_place_base_ofσ R hR C f hf gw hp B mc hB s.fins[A.1] hfwA xA yA hyA hπA
    ⟨A.2, hA2⟩ hdA hratA ⟨i, hi⟩ (by rw [List.get_eq_getElem]; exact hdx)
  simp only [Fin.mk.injEq] at this
  rw [this]

/-- `res_stepσ` with `qk_degK`'s degree bound, on the coordinates `b` of `Q`. -/
lemma res_sheetσ {p : ℕ} [Fact p.Prime] (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1) (ζ : ℚ_[p])
    (hζ : IsPrimitiveRoot ζ C.n) (xA : K) (Y₀ Yinv : PowerSeries ℚ_[p])
    (hY : Y₀ ^ C.n = shiftQpσ σ₀ f xA) (hYi : Y₀ * Yinv = 1) (Q : K[X][X]) (Kc : ℕ) (hK : 1 ≤ Kc)
    (hsheet : ∀ r, 0 < r → r < C.n → ∀ i < Kc, PowerSeries.coeff i
      (sheetHomσ C σ₀ f hf xA (PowerSeries.C (ζ ^ r) * Y₀)
        (branch_powσ C σ₀ f xA Y₀ hY _
          (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]))
        (AdjoinRoot.mk C.toPoly Q)) = 0)
    (w : Risch.GC.K.InfPlace C)
    (hzv : Risch.GC.K.Place.val C (.inr w) (toFFK C (AdjoinRoot.mk C.toPoly Q)) ≤
      Risch.GC.K.Place.val C (.inr w) (xF C) ^ Kc)
    (i j : ℕ) (hj : j < C.n) (hij : C.n * i + C.n + 1 ≤ j * f.natDegree) (k : ℕ) (hk : 1 ≤ k)
    (b : Fin C.n → K[X])
    (hS0 : sheetHomσ C σ₀ f hf xA Y₀ hY (AdjoinRoot.mk C.toPoly Q) = sheetExpσ σ₀ xA Y₀ b) :
    PowerSeries.coeff (k * Kc - 1) (shHomσ σ₀ xA ((X : K[X]) ^ i) * Yinv ^ j *
      (sheetExpσ σ₀ xA Y₀ b - PowerSeries.X ^ Kc) ^ k) = 0 := by
  rw [← hS0]
  exact res_stepσ C σ₀ f hf ζ hζ xA Y₀ Yinv hY hYi Q Kc hK hsheet i j hj k hk
    (qk_degK C f hf hgcd w Q xA Kc hzv k i j hj hij)

/-- The service prime at `p`: it is `D.find (p − 1) n`, prime, and realized by an embedding. -/
lemma atPrime_realizesK (D : DegOnePrimeSystem K) {p n : ℕ} {R : DegOnePrime K}
    (hR : D.atPrime p n = some R) :
    ∃ (_ : Fact R.p.Prime), R.p = p ∧ ∃ σ₀ : K →+* ℚ_[R.p], R.Realizes σ₀ := by
  simp only [DegOnePrimeSystem.atPrime] at hR
  split_ifs at hR with hpp
  obtain rfl := Option.some.inj hR
  exact ⟨⟨D.prime _ _⟩, by simpa using hpp, D.realizes _ _⟩

set_option maxHeartbeats 800000 in
/-- **G5-S1 (Theorem K′) over `K`, route (b).** If the disc and rank checks pass, no positive
multiple of `X = E − d·A` is principal. -/
theorem kprime5_ofK (D : DegOnePrimeSystem K) (inp : TorInput5K K W) [Fact (Irreducible inp.C.toPolyK)]
    (c : KCert5K K W)
    (hs' : Risch.GC.K.SuppFacts S inp.C inp.B inp.mc inp.Bi inp.mci
      (extSK (Risch.GC.K.repS inp.s c.rep) c.ext))
    (h : discRank5RestK D inp c = true) (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ (Y : Risch.GC.K.Divisor inp.C) (a : FF inp.C),
      ⇑Y = (fun P => (N : ℤ) * Risch.GC.K.wdivFun inp.C (extSK (Risch.GC.K.repS inp.s c.rep) c.ext)
        (G5.xMults c.E c.A (degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E)) P) ∧
        Risch.GC.K.PrincipalRel inp.C Y 0 a := by
  classical
  rintro ⟨Y, φ, hY, hφ⟩
  unfold discRank5RestK at h
  rcases hfC : Risch.GC.K.superF inp.C with _ | f
  · rw [hfC] at h; exact absurd h (by simp)
  rcases hRc : D.atPrime c.p inp.C.n with _ | R
  · rw [hfC, hRc] at h; exact absurd h (by simp)
  rw [hfC, hRc] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hgcd, hp⟩, hA⟩, hE⟩, hdisc⟩, hd⟩, hDA⟩, hL⟩ := h
  -- the service prime and its embedding (proof-internal)
  obtain ⟨hRpr, -, σ₀, hR⟩ := atPrime_realizesK D hRc
  have hsupp := hs'
  -- Lemma S′
  obtain ⟨c₀, b, hc₀, hb, hbint, hb0, hb1⟩ :=
    lemmaS5_ofσ inp c f hfC hsupp hgcd R hR hp hA hE hdisc hd hDA N hN Y φ hY hφ
  -- the prime
  have hp' := hp
  simp only [goodRed5K, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp'
  obtain ⟨⟨⟨⟨⟨⟨hp2, hmod⟩, -⟩, -⟩, -⟩, -⟩, hgw⟩ := hp'
  have hpr : R.p.Prime := Fact.out
  have hn : 2 ≤ inp.C.n := two_le_n_of_superFK hfC
  have hdf : 1 ≤ f.natDegree := by
    by_contra h0
    rw [show f.natDegree = 0 by omega, Nat.gcd_zero_right] at hgcd
    omega
  -- `E`'s checks
  obtain ⟨hE0l, hEinf, hE0, hdiscE⟩ := discAll_specK hE hdisc
  have hEi : ∀ x ∈ c.E.inf, 0 ≤ x := fun x hx => (hEinf x hx).ge
  -- the base point
  obtain ⟨hA1, hA2, hμ1, he1, hpi, hpu⟩ := baseOK_boundsK inp R hA
  have hw' := baseW_eqK inp c hA1 hA2
  set xA := (ratPtK (baseWK inp c)).1 with hxAdef
  set yA := (ratPtK (baseWK inp c)).2 with hyAdef
  set s' := extSK (Risch.GC.K.repS inp.s c.rep) c.ext with hs'
  have hB := hsupp.fin
  have hfib := hsupp.fibs
  have hdist := hsupp.dist
  have hmax := hB
  have hfwA : checkFibreK S inp.C inp.B s'.fins[c.A.1] = true := hfib _ (List.getElem_mem hA1)
  obtain ⟨vA, εA, hεA, -, huniq, -, -⟩ :=
    Risch.GC.K.fibre_place inp.B inp.mc hmax s'.fins[c.A.1] hfwA ⟨c.A.2, hA2⟩
  have hvA : Risch.GC.K.PlaceIs inp.C s'.fins[c.A.1].places[c.A.2] vA.asIdeal := (huniq vA).2 rfl
  have pcA : Risch.GC.K.PlaceCheck S inp.C inp.B s'.fins[c.A.1].π s'.fins[c.A.1].places[c.A.2] :=
    (placeCheck_of_supp_ofK inp.C inp.B inp.mc inp.Bi inp.mci s' hsupp _ (List.getElem_mem hA1) _
      (List.getElem_mem hA2)).2.2
  have : Fact (Irreducible (CPolynomial.toPoly s'.fins[c.A.1].places[c.A.2].μ)) :=
    ⟨S.sound _ _ pcA.μIrr⟩
  have hfy : yA ^ inp.C.n = (CPolynomial.toPoly f).eval xA := by
    rw [hxAdef, hyAdef, hw']; exact ratPt_eqK hεA f hfC pcA hμ1
  have hπA : CPolynomial.toPoly s'.fins[c.A.1].π = X - Polynomial.C xA := by
    rw [pi_baseK pcA hμ1, hxAdef, hw']
  have hratA : ratPtK (s'.fins[c.A.1].places.get ⟨c.A.2, hA2⟩) = (xA, yA) := by
    rw [hxAdef, hyAdef, hw']; rfl
  have hyA1 : ‖σ₀ yA‖ = 1 := by
    rw [← norm_embσ]; exact norm_eq_one_of_pUnitσ R hR _ hpu
  have hy0 : yA ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at hyA1; exact zero_ne_one hyA1
  have hxA1 : ‖σ₀ xA‖ ≤ 1 := norm_rat_le_one_of_pIntσ R hR _ hpi
  obtain ⟨Y₀, hY₀, hY₀0⟩ := exists_Y0σ σ₀ inp.C f xA yA hy0 (by omega) hfy
  have hY₀c : PowerSeries.constantCoeff Y₀ ≠ 0 := by rw [hY₀0]; exact (map_ne_zero σ₀).2 hy0
  set Yinv := Y₀⁻¹ with hYinvdef
  have hYi : Y₀ * Yinv = 1 := PowerSeries.mul_inv_cancel _ hY₀c
  obtain ⟨ζ, hζ⟩ := G5.exists_primitiveRoot_padic (p := R.p) inp.C.n (by omega) hmod
  have hζq : IsPrimitiveRoot (algebraMap ℤ_[R.p] ℚ_[R.p] ζ) inp.C.n :=
    hζ.map_of_injective (FaithfulSMul.algebraMap_injective _ _)
  -- `ψ`, `z = ψ/c₀`
  set Kc := N * (degEK s' c.E).toNat with hKdef
  set t := xF inp.C - algebraMap (RatFunc K) (FF inp.C) (RatFunc.C xA) with htdef
  set ψ := t ^ Kc * φ with hψdef
  set z := ψ * algebraMap (RatFunc K) (FF inp.C) (RatFunc.C c₀⁻¹) with hzdef
  have hvz : ∀ v, Risch.GC.K.Place.val inp.C (.inl v) z = Risch.GC.K.Place.val inp.C (.inl v) ψ := by
    intro v
    change v.valuation (FF inp.C) (ψ * _) = v.valuation (FF inp.C) ψ
    rw [map_mul]
    change _ * Risch.GC.K.Place.val inp.C (.inl v) _ = _
    rw [val_inl_ratCastK inp.C v _ (inv_ne_zero hc₀), mul_one]
  have hvzw : ∀ w, Risch.GC.K.Place.val inp.C (.inr w) z = Risch.GC.K.Place.val inp.C (.inr w) ψ := by
    intro w
    rw [← vInf_applyK, ← vInf_applyK, hzdef, map_mul, vInf_applyK inp.C w (algebraMap _ _ _),
      val_inr_ratCastK inp.C w _ (inv_ne_zero hc₀), mul_one]
  -- `Q` with `toFFK Q = z`
  set Q : K[X][X] := ∑ j : Fin inp.C.n, Polynomial.C (b j) * X ^ (j : ℕ) with hQdef
  have hcoords : coordsK inp.C Q = b := coords_ofFnK inp.C f hfC b
  have hQz : toFFK inp.C (AdjoinRoot.mk inp.C.toPoly Q) = z := by
    have h1 := inR_coordsK inp.C f hfC Q
    rw [hcoords] at h1
    rw [InRK] at h1 hb
    rw [h1, ← hb]
  -- sheet expansions
  have hS0 : sheetHomσ inp.C σ₀ f hfC xA Y₀ hY₀ (AdjoinRoot.mk inp.C.toPoly Q) =
      sheetExpσ σ₀ xA Y₀ b := by
    rw [← sheetExp_coordsσ, hcoords]
  obtain ⟨-, hY₀int, hSint⟩ := intPS_sheetExpσ R hR inp.C f hfC c.gw hp xA yA hpu Y₀ hY₀ hY₀0 b hbint
  have hval0 : ∀ v : HeightOneSpectrum (Risch.GC.K.OC inp.C), Risch.GC.K.Place.val inp.C (.inl v) z ≤
      WithZero.exp (-((N : ℤ) * Risch.GC.K.wdivFun inp.C s' c.E (.inl v))) := fun v => by
    rw [hvz]; exact psi_val_le_ofK inp c hsupp R hA hE hE0l hEi hd N Y φ hY hφ v
  -- sheet `0`: `W`
  obtain ⟨W', hWd, hWdeg, hWdiv, hWX⟩ := sheet0_div_ofσ R hR inp.C f hfC c.gw hp inp.B inp.mc inp.Bi
    inp.mci s' hsupp c.E hE hE0 xA yA hpu hdiscE Y₀ hY₀ hY₀0 b hbint z hb N hval0 hSint
  have hWnat : W'.natDegree = (degEK s' c.E).toNat := by
    have : ((W'.natDegree : ℕ) : ℤ) = ((degEK s' c.E).toNat : ℤ) := by
      rw [hWdeg, Int.toNat_of_nonneg (by omega)]
    exact_mod_cast this
  have hKW : N * W'.natDegree = Kc := by rw [hWnat]
  have hsmall0 : ∀ k, PowerSeries.coeff k (liftZ _ hSint - PowerSeries.X ^ (N * W'.natDegree)) ∈
      IsLocalRing.maximalIdeal ℤ_[R.p] := by
    intro k
    rw [mem_max_iff, ← norm_ι, ← PowerSeries.coeff_map, map_sub, map_liftZ, map_pow,
      PowerSeries.map_X, hKW]
    exact sheet_sub_smallσ R hR xA hxA1 Y₀ hY₀int b Kc hb0 hb1 (by omega) k
  obtain ⟨hU, hUinv, G₁, hUU, hSU, hG₁⟩ := G5.unit_split (liftZ _ hSint) W' hWd N hWdiv hsmall0
  -- `Y⁻¹` is integral
  have hYinvint : IntPS Yinv := G5.intPS_inv_of_unit Y₀ Yinv hY₀int (by rw [hY₀0]; exact hyA1) hYi
  -- the discs, one per row of the holomorphic basis
  set rows := holoIdx inp.C.n f.natDegree with hrows
  set ω : Fin rows.length → PowerSeries ℚ_[R.p] := fun j =>
    shHomσ σ₀ xA ((X : K[X]) ^ rows[j].1) * Yinv ^ rows[j].2 with hωdef
  have hωint : ∀ j, IntPS (ω j) := by
    intro j
    refine G5.IntPS.mul (shHom_intσ σ₀ _ (fun i => ?_) _ hxA1) (hYinvint.pow _)
    rw [coeff_X_pow]; split_ifs <;> simp
  let δ : Fin rows.length → Risch.Jac.Padic.Disc R.p := fun j => G5.disc5 (ω j) W' N hU hUinv G₁
  have hδ : ∀ j, (δ j).Hyp := fun j =>
    G5.disc5_hyp (ω j) (hωint j) W' hWd N (liftZ _ hSint) hU hUinv G₁ hUU hSU hG₁
  -- the residue hypotheses
  have hsheet : ∀ r, 0 < r → r < inp.C.n → ∀ i < Kc, PowerSeries.coeff i
      (sheetHomσ inp.C σ₀ f hfC xA (PowerSeries.C (algebraMap ℤ_[R.p] ℚ_[R.p] ζ ^ r) * Y₀)
        (branch_powσ inp.C σ₀ f xA Y₀ hY₀ _
          (by rw [← pow_mul, mul_comm, pow_mul, hζq.pow_eq_one, one_pow]))
        (AdjoinRoot.mk inp.C.toPoly Q)) = 0 := by
    intro r hr0 hr i hi
    rw [← sheetExp_coordsσ, hcoords]
    have hun : (algebraMap ℤ_[R.p] ℚ_[R.p] ζ ^ r) ^ inp.C.n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζq.pow_eq_one, one_pow]
    have hu1 : algebraMap ℤ_[R.p] ℚ_[R.p] ζ ^ r ≠ 1 := by
      intro h1
      have := Nat.le_of_dvd hr0 ((hζq.pow_eq_one_iff_dvd r).1 h1)
      omega
    refine sheet_vanish_ofσ inp.C f hfC c.gw hgw inp.B inp.mc hB s'.fins[c.A.1] hfwA xA yA hπA
      ⟨c.A.2, hA2⟩ hμ1 hratA vA hvA σ₀ hyA1 Y₀ hY₀ hY₀0 _ hun hu1 b z hb Kc ?_ i hi
    intro v hv hx
    rw [hvz]
    exact psi_val_sisterK inp xA Kc φ v
      (phi_val_le_one_ofK inp c hsupp hE hE0l hEi hA1 hA2 vA hvA N Y φ hY hφ v hv) hx
  obtain ⟨w⟩ := exists_infPlace_ofK hsupp (by omega)
  have hzv : Risch.GC.K.Place.val inp.C (.inr w) (toFFK inp.C (AdjoinRoot.mk inp.C.toPoly Q)) ≤
      Risch.GC.K.Place.val inp.C (.inr w) (xF inp.C) ^ Kc := by
    rw [hQz, hvzw, psi_val_inf_ofK inp c hsupp hE hEinf N Y φ hY hφ xA Kc w]
  have hW1 : 1 ≤ W'.natDegree := by rw [hWnat]; omega
  have hKpos : 1 ≤ Kc := by rw [← hKW]; exact Nat.mul_pos hN hW1
  have hres : ∀ j k, 1 ≤ k →
      Risch.Jac.Padic.res ((δ j).D ^ k) ((δ j).ω * (δ j).B ^ k) = 0 := by
    intro j k hk
    have hmem : (rows[j].1, rows[j].2) ∈ holoIdx inp.C.n f.natDegree := List.getElem_mem j.2
    obtain ⟨hj1, hjn, hij⟩ := mem_holoIdx hmem
    exact G5.res5 (ω j) W' N Kc hKW hKpos hU hUinv G₁ _ hSint hG₁ k hk
      (res_sheetσ σ₀ inp.C f hfC hgcd _ hζq xA Y₀ Yinv hY₀ hYi Q Kc hKpos hsheet w hzv rows[j].1
        rows[j].2 hjn hij k hk b hS0)
  -- the rank
  have hrank : ∀ x : Fin W'.natDegree → ℚ_[R.p], (∀ k, ‖x k‖ ≤ 1) → (∃ k, ‖x k‖ = 1) →
      ∃ j, ‖∑ k : Fin W'.natDegree, PowerSeries.coeff (k : ℕ) (δ j).ω * x k‖ = 1 :=
    rank5σ R hR inp.C.n (by omega) f xA yA hy0 Y₀ Yinv hY₀ hY₀0 hYi c.L W'.natDegree
      (by rw [hWnat]; exact hL)
  -- `W = t^d`
  have hWX' := G5.disc_kernel5 (p := R.p) (by exact hp2) δ hδ (fun j => rfl)
    (G5.dist_of_isDist hWd) rfl hN (fun j => rfl) (fun j => rfl) hres hrank
  have hπall := hWX hWX'
  -- so every place of `E` is `A`
  exact all_at_base_ofσ R hR inp.C f hfC c.gw hp inp.B inp.mc hB s' c.E hE c.A hA1 hA2 hfwA xA yA
    hpu hπA hμ1 hratA hdist hdiscE hπall hDA

section Statements

variable (S : IrrCertSystem K W) (D : DegOnePrimeSystem K)
variable (inp : TorInput5K K W) [Fact (Irreducible inp.C.toPolyK)]

/-- **K0-G1 (G5-S1, Theorem K′, over `K`).** -/
theorem kprime5K (c : KCert5K K W) (h : discRank5K S D inp c = true) (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ (Y : Risch.GC.K.Divisor inp.C) (a : FF inp.C),
      ⇑Y = (fun P => (N : ℤ) * Risch.GC.K.wdivFun inp.C (extSK (Risch.GC.K.repS inp.s c.rep) c.ext)
        (G5.xMults c.E c.A (degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E)) P) ∧
        Risch.GC.K.PrincipalRel inp.C Y 0 a := by
  have h' := h
  rw [discRank5K_eq_restK, Bool.and_eq_true] at h'
  exact kprime5_ofK (S := S) D inp c (Risch.GC.K.checkSupp_facts _ h'.1) h'.2 N hN

end Statements

end Risch.G5.K
