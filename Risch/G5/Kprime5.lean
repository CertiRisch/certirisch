import Risch.G5.S1Deg
import Risch.G5.RouteBDefs

/-!
# ADR 0038 G5-S1: Theorem K′ (single disc, superelliptic)

`kprime5`, the signed-off statement, proved verbatim. If `N·X = div φ` (`X = E − d·A`), Lemma S′
(`lemmaS5`) gives `ψ = (x − x_A)^{Nd}·φ/c₀ = Q(x, y)` with `Q ≡ (x − x_A)^{Nd} (mod p)`. On sheet `0`,
`ψ₀ = W^N·h` (`sheet0_div`, `unit_split`) with `W = Π π_w(x_A + t)^{E(w)}` distinguished of degree
`d`, `h` a unit and `ψ₀ − t^{Nd} = p·G₁`: one tiny-Abel disc per holomorphic differential
`xⁱ y^{−j} dx` (`disc5`). The residue step (`res_step`, with `qk_deg` from infinity and the sheets
`r ≠ 0` from `sheet_vanish`) gives tiny Abel's hypotheses, `leftInvP` the rank
(`rank_of_leftInvP`, `taylorRow_spec`), so `W = t^d` (`disc_kernel5`): every place of `E` lies over
`x_A` in `A`'s disc, so is `A` (`disc_place_base`), contradicting `E ≠ d·A` (`notDA`).
-/

namespace Risch.G5

open Risch.GC Risch.GCInt CompPoly IsDedekindDomain Polynomial

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

/-- An integral series with unit constant term has an integral inverse. -/
lemma intPS_inv_of_unit {p : ℕ} [Fact p.Prime] (Y₀ Yinv : PowerSeries ℚ_[p]) (hY₀int : IntPS Y₀)
    (hY₀1 : ‖PowerSeries.constantCoeff Y₀‖ = 1) (hYi : Y₀ * Yinv = 1) : IntPS Yinv := by
  have hUu : IsUnit (liftZ Y₀ hY₀int) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      liftZ, PowerSeries.coeff_mk, PadicInt.isUnit_iff]
    change ‖((toZp _ _ : ℤ_[p]) : ℚ_[p])‖ = 1
    rw [coe_toZp, PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hY₀1
  set mU : PowerSeries ℚ_[p] := PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (↑hUu.unit⁻¹) with hmU
  have h1 : Y₀ * mU = 1 := by
    have := congrArg (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])) (IsUnit.mul_val_inv hUu)
    rwa [map_mul, map_liftZ, map_one] at this
  have : Yinv = mU := by
    calc Yinv = Yinv * (Y₀ * mU) := by rw [h1, mul_one]
      _ = (Y₀ * Yinv) * mU := by ring
      _ = mU := by rw [hYi, one_mul]
  rw [this, hmU]; exact intPS_map _

/-- The rank hypothesis of `disc_kernel5` from `leftInvP` (`rank_of_leftInvP`, `taylorRow_spec`). -/
lemma rank5 {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (f : PQ) (xA yA : ℚ) (hy : yA ≠ 0)
    (Y₀ Yinv : PowerSeries ℚ_[p]) (hY : Y₀ ^ n = shiftQp p f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p])) (hYi : Y₀ * Yinv = 1)
    (L : List (List ℚ)) (d : ℕ) (hL : leftInvP p L (taylorM n f xA yA d) d = true)
    (x : Fin d → ℚ_[p]) (hx : ∀ k, ‖x k‖ ≤ 1) (hxu : ∃ k, ‖x k‖ = 1) :
    ∃ j : Fin (holoIdx n f.natDegree).length, ‖∑ k : Fin d, PowerSeries.coeff (k : ℕ)
      (shHom xA ((X : ℚ[X]) ^ (holoIdx n f.natDegree)[j].1) *
        Yinv ^ (holoIdx n f.natDegree)[j].2) * x k‖ = 1 := by
  set M := taylorM n f xA yA d with hM
  have hMlen : M.length = (holoIdx n f.natDegree).length := by rw [hM, taylorM, List.length_map]
  obtain ⟨j, hj⟩ := rank_of_leftInvP L M d hL x hx hxu
  refine ⟨Fin.cast hMlen j, ?_⟩
  rw [← hj]
  refine congrArg norm (Finset.sum_congr rfl fun k _ => congrArg (· * x k) ?_)
  have hMj : M[j] = taylorRow n f xA yA d (holoIdx n f.natDegree)[(Fin.cast hMlen j : ℕ)] := by
    simp [hM, taylorM]
  rw [hMj]
  exact (taylorRow_spec n hn f xA yA hy Y₀ Yinv hY hY0 hYi d _ _ k k.2).symm

/-- If every place of `E` lies over `x_A` and in `A`'s disc, `E` is supported on `A`, which
`notDA` refutes (`disc_place_base`, `notDA_contra`). -/
lemma all_at_base_of {p : ℕ} [Fact p.Prime] (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (hB : BasisFacts C B mc) (s : WSupp) (E : Mults)
    (hE : checkMults s E = true) (A : ℕ × ℕ) (hA1 : A.1 < s.fins.length)
    (hA2 : A.2 < s.fins[A.1].places.length) (hfwA : checkFibre C B s.fins[A.1] = true)
    (xA yA : ℚ) (hyA : pUnit p yA = true)
    (hπA : CPolynomial.toPoly s.fins[A.1].π = X - Polynomial.C xA)
    (hdA : (s.fins[A.1].places.get ⟨A.2, hA2⟩).μ.natDegree = 1)
    (hratA : ratPt (s.fins[A.1].places.get ⟨A.2, hA2⟩) = (xA, yA))
    (hdist : ∀ i j, i < s.fins.length → j < s.fins.length → i ≠ j →
      (s.fins[i]?.map (·.π)).getD 0 ≠ (s.fins[j]?.map (·.π)).getD 0)
    (hdiscE : ∀ x : LPlace s, multAt s E x ≠ 0 → inDisc p xA yA s.fins[x.1].places[x.2] = true)
    (hπall : ∀ x : LPlace s, multAt s E x ≠ 0 →
      CPolynomial.toPoly s.fins[x.1].π = X - Polynomial.C xA)
    (hDA : notDA E A = true) : False := by
  refine notDA_contra s E hE A (fun x hx => ?_) hDA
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
  have := disc_place_base_of C f hf gw hp B mc hB s.fins[A.1] hfwA xA yA hyA hπA
    ⟨A.2, hA2⟩ hdA hratA ⟨i, hi⟩ (by rw [List.get_eq_getElem]; exact hdx)
  simp only [Fin.mk.injEq] at this
  rw [this]

lemma all_at_base {p : ℕ} [Fact p.Prime] (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (s : WSupp) (E : Mults)
    (hE : checkMults s E = true) (A : ℕ × ℕ) (hA1 : A.1 < s.fins.length)
    (hA2 : A.2 < s.fins[A.1].places.length) (hfwA : checkFibre C B s.fins[A.1] = true)
    (xA yA : ℚ) (hyA : pUnit p yA = true)
    (hπA : CPolynomial.toPoly s.fins[A.1].π = X - Polynomial.C xA)
    (hdA : (s.fins[A.1].places.get ⟨A.2, hA2⟩).μ.natDegree = 1)
    (hratA : ratPt (s.fins[A.1].places.get ⟨A.2, hA2⟩) = (xA, yA))
    (hdist : ∀ i j, i < s.fins.length → j < s.fins.length → i ≠ j →
      (s.fins[i]?.map (·.π)).getD 0 ≠ (s.fins[j]?.map (·.π)).getD 0)
    (hdiscE : ∀ x : LPlace s, multAt s E x ≠ 0 → inDisc p xA yA s.fins[x.1].places[x.2] = true)
    (hπall : ∀ x : LPlace s, multAt s E x ≠ 0 →
      CPolynomial.toPoly s.fins[x.1].π = X - Polynomial.C xA)
    (hDA : notDA E A = true) : False := by
  classical
  exact all_at_base_of (hB := checkMaxAt_basis (checkMaxAt_of_checkMax hB)) (p := p) (C := C) (f := f) (hf := hf) (gw := gw) (hp := hp) (B := B) (mc := mc) (s := s) (E := E) (hE := hE) (A := A) (hA1 := hA1) (hA2 := hA2) (hfwA := hfwA) (xA := xA) (yA := yA) (hyA := hyA) (hπA := hπA) (hdA := hdA) (hratA := hratA) (hdist := hdist) (hdiscE := hdiscE) (hπall := hπall) (hDA := hDA)

/-- A tiny-Abel residue of `disc5` from the coefficient of `ω·(S − t^K)^k`
(`S − t^K = p·G₁`, `res_X_pow`). -/
lemma res5 {p : ℕ} [Fact p.Prime] (ω : PowerSeries ℚ_[p]) (W : ℤ_[p][X]) (N K : ℕ)
    (hKW : N * W.natDegree = K) (hKpos : 1 ≤ K) (hU hUinv G₁ : PowerSeries ℤ_[p])
    (S : PowerSeries ℚ_[p]) (hSint : IntPS S)
    (hG₁ : liftZ S hSint - PowerSeries.X ^ (N * W.natDegree) = PowerSeries.C (p : ℤ_[p]) * G₁)
    (k : ℕ) (hk : 1 ≤ k) (hstep : PowerSeries.coeff (k * K - 1) (ω * (S - PowerSeries.X ^ K) ^ k) = 0) :
    Risch.Jac.Padic.res ((disc5 ω W N hU hUinv G₁).D ^ k)
      ((disc5 ω W N hU hUinv G₁).ω * (disc5 ω W N hU hUinv G₁).B ^ k) = 0 := by
  have hD : (disc5 ω W N hU hUinv G₁).D ^ k = (X : ℤ_[p][X]) ^ (k * K) := by
    show ((X ^ W.natDegree) ^ N) ^ k = _
    rw [← pow_mul, ← pow_mul, ← hKW]; ring_nf
  rw [hD, Risch.JacK.res_X_pow _ (Nat.mul_le_mul hk hKpos)]
  -- `p^k B^k = (S − t^K)^k`
  have hpB : PowerSeries.C ((p : ℚ_[p]) ^ k) * (disc5 ω W N hU hUinv G₁).B ^ k =
      (S - PowerSeries.X ^ K) ^ k := by
    have := congrArg (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])) hG₁
    rw [map_sub, map_liftZ, map_pow, PowerSeries.map_X, map_mul, PowerSeries.map_C, hKW] at this
    show _ * PowerSeries.map _ G₁ ^ k = _
    rw [this, mul_pow, ← map_pow]
    simp
  have hp0 : ((p : ℚ_[p]) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have : PowerSeries.coeff (k * K - 1) ((disc5 ω W N hU hUinv G₁).ω * (disc5 ω W N hU hUinv G₁).B ^ k) =
      ((p : ℚ_[p]) ^ k)⁻¹ * PowerSeries.coeff (k * K - 1) ((disc5 ω W N hU hUinv G₁).ω *
        (PowerSeries.C ((p : ℚ_[p]) ^ k) * (disc5 ω W N hU hUinv G₁).B ^ k)) := by
    rw [mul_left_comm (disc5 ω W N hU hUinv G₁).ω, PowerSeries.coeff_C_mul, inv_mul_cancel_left₀ hp0]
  rw [this, hpB]
  show _ * PowerSeries.coeff (k * K - 1) (ω * _) = 0
  rw [hstep, mul_zero]

/-- `res_step` with `qk_deg`'s degree bound, on the coordinates `b` of `Q`. -/
lemma res_sheet {p : ℕ} [Fact p.Prime] (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1) (ζ : ℚ_[p])
    (hζ : IsPrimitiveRoot ζ C.n) (xA : ℚ) (Y₀ Yinv : PowerSeries ℚ_[p])
    (hY : Y₀ ^ C.n = shiftQp p f xA) (hYi : Y₀ * Yinv = 1) (Q : ℚ[X][X]) (K : ℕ) (hK : 1 ≤ K)
    (hsheet : ∀ r, 0 < r → r < C.n → ∀ i < K, PowerSeries.coeff i
      (sheetHom C f hf xA (PowerSeries.C (ζ ^ r) * Y₀)
        (branch_pow C f xA Y₀ hY _ (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]))
        (AdjoinRoot.mk C.toPoly Q)) = 0)
    (w : InfPlace C)
    (hzv : Place.val C (.inr w) (toFF C (AdjoinRoot.mk C.toPoly Q)) ≤ Place.val C (.inr w) (xF C) ^ K)
    (i j : ℕ) (hj : j < C.n) (hij : C.n * i + C.n + 1 ≤ j * f.natDegree) (k : ℕ) (hk : 1 ≤ k)
    (b : Fin C.n → ℚ[X]) (hS0 : sheetHom C f hf xA Y₀ hY (AdjoinRoot.mk C.toPoly Q) = sheetExp xA Y₀ b) :
    PowerSeries.coeff (k * K - 1) (shHom xA ((X : ℚ[X]) ^ i) * Yinv ^ j *
      (sheetExp xA Y₀ b - PowerSeries.X ^ K) ^ k) = 0 := by
  rw [← hS0]
  exact res_step C f hf ζ hζ xA Y₀ Yinv hY hYi Q K hK hsheet i j hj k hk
    (qk_deg C f hf hgcd w Q xA K hzv k i j hj hij)

/-- **G5-S1 (Theorem K′, single disc, superelliptic).** If the disc and rank checks pass, no
positive multiple of `X = E − d·A` is principal. -/
theorem kprime5_of (c : KCert5)
    (hs' : SuppFacts inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext))
    (h : discRank5Rest inp c = true) (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ (Y : Divisor inp.C) (a : FF inp.C),
      ⇑Y = (fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
        (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P) ∧ PrincipalRel inp.C Y 0 a := by
  classical
  rintro ⟨Y, φ, hY, hφ⟩
  unfold discRank5Rest at h
  rcases hfC : superF inp.C with _ | f
  · rw [hfC] at h; exact absurd h (by simp)
  rw [hfC] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hgcd, hp⟩, hA⟩, hE⟩, hdisc⟩, hd⟩, hDA⟩, hL⟩ := h
  have hsupp := hs'
  -- Lemma S′
  obtain ⟨c₀, b, hc₀, hb, hbint, hb0, hb1⟩ :=
    lemmaS5_of inp c f hfC hsupp hgcd hp hA hE hdisc hd hDA N hN Y φ hY hφ
  -- the prime
  have hp' := hp
  simp only [goodRed5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hp'
  obtain ⟨⟨⟨⟨⟨⟨⟨hpr, hp2⟩, hmod⟩, -⟩, -⟩, -⟩, -⟩, hgw⟩ := hp'
  have : Fact c.p.Prime := ⟨hpr⟩
  have hn : 2 ≤ inp.C.n := two_le_n_of_superF hfC
  have hdf : 1 ≤ f.natDegree := by
    by_contra h0
    rw [show f.natDegree = 0 by omega, Nat.gcd_zero_right] at hgcd
    omega
  have hpn0 : ¬ c.p ∣ inp.C.n := by
    intro hdv
    have hle := Nat.le_of_dvd (by omega) hdv
    rcases Nat.lt_or_ge c.p inp.C.n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; exact hpr.one_lt.ne' hmod
    · have : c.p = inp.C.n := le_antisymm hle hge
      rw [this, Nat.mod_self] at hmod; exact absurd hmod (by omega)
  have hnU : IsUnit ((inp.C.n : ℕ) : ℤ_[c.p]) := by
    rw [PadicInt.isUnit_iff]
    have h1 := PadicInt.norm_le_one (inp.C.n : ℤ_[c.p])
    have h2 : ¬ ‖((inp.C.n : ℤ) : ℤ_[c.p])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; exact_mod_cast hpn0
    push_cast at h2
    exact le_antisymm h1 (not_lt.1 h2)
  -- `E`'s checks
  obtain ⟨hE0l, hEinf, hE0, hdiscE⟩ := discAll_spec hE hdisc
  have hEi : ∀ x ∈ c.E.inf, 0 ≤ x := fun x hx => (hEinf x hx).ge
  -- the base point
  obtain ⟨hA1, hA2, hμ1, he1, hpi, hpu⟩ := baseOK_bounds inp hA
  have hw' := baseW_eq inp c hA1 hA2
  set xA := (ratPt (baseW inp c)).1 with hxAdef
  set yA := (ratPt (baseW inp c)).2 with hyAdef
  set s' := extS (repS inp.s c.rep) c.ext with hs'
  have hB := hsupp.fin
  have hfib := hsupp.fibs
  have hdist := hsupp.dist
  have hmax := hB
  have hfwA : checkFibre inp.C inp.B s'.fins[c.A.1] = true := hfib _ (List.getElem_mem hA1)
  obtain ⟨vA, εA, hεA, -, huniq, -, -⟩ := fibre_place inp.B inp.mc hmax s'.fins[c.A.1] hfwA ⟨c.A.2, hA2⟩
  have hvA : PlaceIs inp.C s'.fins[c.A.1].places[c.A.2] vA.asIdeal := (huniq vA).2 rfl
  have pcA : PlaceCheck inp.C inp.B s'.fins[c.A.1].π s'.fins[c.A.1].places[c.A.2] :=
    (placeCheck_of_supp_of inp.C inp.B inp.mc inp.Bi inp.mci s' hsupp _ (List.getElem_mem hA1) _
      (List.getElem_mem hA2)).2.2
  have : Fact (Irreducible (CPolynomial.toPoly s'.fins[c.A.1].places[c.A.2].μ)) :=
    ⟨irreducible_of_checkIrrQZ _ _ _ pcA.μIrr⟩
  have hfy : yA ^ inp.C.n = (CPolynomial.toPoly f).eval xA := by
    rw [hxAdef, hyAdef, hw']; exact ratPt_eq hεA f hfC pcA hμ1
  have hπA : CPolynomial.toPoly s'.fins[c.A.1].π = X - Polynomial.C xA := by
    rw [pi_base pcA hμ1, hxAdef, hw']
  have hyA1 : ‖((yA : ℚ) : ℚ_[c.p])‖ = 1 := by
    rw [← norm_algebraMap_rat (p := c.p)]; exact norm_eq_one_of_pUnit _ hpu
  have hy0 : yA ≠ 0 := by
    intro h0; rw [h0, Rat.cast_zero, norm_zero] at hyA1; exact zero_ne_one hyA1
  have hxA1 : ‖((xA : ℚ) : ℚ_[c.p])‖ ≤ 1 := norm_rat_le_one_of_pInt _ hpi
  obtain ⟨Y₀, hY₀, hY₀0⟩ := exists_Y0 (p := c.p) inp.C f xA yA hy0 (by omega) hfy
  have hY₀c : PowerSeries.constantCoeff Y₀ ≠ 0 := by rw [hY₀0]; exact_mod_cast hy0
  set Yinv := Y₀⁻¹ with hYinvdef
  have hYi : Y₀ * Yinv = 1 := PowerSeries.mul_inv_cancel _ hY₀c
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_padic (p := c.p) inp.C.n (by omega) hmod
  have hζq : IsPrimitiveRoot (algebraMap ℤ_[c.p] ℚ_[c.p] ζ) inp.C.n :=
    hζ.map_of_injective (FaithfulSMul.algebraMap_injective _ _)
  -- `ψ`, `z = ψ/c₀`
  set K := N * (degE s' c.E).toNat with hKdef
  set t := xF inp.C - algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C xA) with htdef
  set ψ := t ^ K * φ with hψdef
  set z := ψ * algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C c₀⁻¹) with hzdef
  have hvz : ∀ v, Place.val inp.C (.inl v) z = Place.val inp.C (.inl v) ψ := by
    intro v
    change v.valuation (FF inp.C) (ψ * _) = v.valuation (FF inp.C) ψ
    rw [map_mul]
    change _ * Place.val inp.C (.inl v) _ = _
    rw [val_inl_ratCast inp.C v _ (inv_ne_zero hc₀), mul_one]
  have hvzw : ∀ w, Place.val inp.C (.inr w) z = Place.val inp.C (.inr w) ψ := by
    intro w
    rw [← vInf_apply, ← vInf_apply, hzdef, map_mul, vInf_apply inp.C w (algebraMap _ _ _),
      val_inr_ratCast inp.C w _ (inv_ne_zero hc₀), mul_one]
  -- `Q` with `toFF Q = z`
  set Q : ℚ[X][X] := ∑ j : Fin inp.C.n, Polynomial.C (b j) * X ^ (j : ℕ) with hQdef
  have hcoords : coords inp.C Q = b := coords_ofFn inp.C f hfC b
  have hQz : toFF inp.C (AdjoinRoot.mk inp.C.toPoly Q) = z := by
    have h1 := inR_coords inp.C f hfC Q
    rw [hcoords] at h1
    rw [InR] at h1 hb
    rw [h1, ← hb]
  -- sheet expansions
  have hS0 : sheetHom inp.C f hfC xA Y₀ hY₀ (AdjoinRoot.mk inp.C.toPoly Q) = sheetExp xA Y₀ b := by
    rw [← sheetExp_coords, hcoords]
  obtain ⟨-, hY₀int, hSint⟩ := intPS_sheetExp inp.C f hfC c.gw hp xA yA hpu Y₀ hY₀ hY₀0 b hbint
  have hval0 : ∀ v : HeightOneSpectrum (OC inp.C), Place.val inp.C (.inl v) z ≤
      WithZero.exp (-((N : ℤ) * wdivFun inp.C s' c.E (.inl v))) := fun v => by
    rw [hvz]; exact psi_val_le_of inp c hsupp hA hE hE0l hEi hd N Y φ hY hφ v
  -- sheet `0`: `W`
  obtain ⟨W, hWd, hWdeg, hWdiv, hWX⟩ := sheet0_div_of inp.C f hfC c.gw hp inp.B inp.mc inp.Bi inp.mci s'
    hsupp c.E hE hE0 xA yA hpu hdiscE Y₀ hY₀ hY₀0 b hbint z hb N hval0 hSint
  have hWnat : W.natDegree = (degE s' c.E).toNat := by
    have : ((W.natDegree : ℕ) : ℤ) = ((degE s' c.E).toNat : ℤ) := by
      rw [hWdeg, Int.toNat_of_nonneg (by omega)]
    exact_mod_cast this
  have hKW : N * W.natDegree = K := by rw [hWnat]
  have hsmall0 : ∀ k, PowerSeries.coeff k (liftZ _ hSint - PowerSeries.X ^ (N * W.natDegree)) ∈
      IsLocalRing.maximalIdeal ℤ_[c.p] := by
    intro k
    rw [mem_max_iff, ← norm_ι, ← PowerSeries.coeff_map, map_sub, map_liftZ, map_pow,
      PowerSeries.map_X, hKW]
    exact sheet_sub_small xA hxA1 Y₀ hY₀int b K hb0 hb1 (by omega) k
  obtain ⟨hU, hUinv, G₁, hUU, hSU, hG₁⟩ := unit_split (liftZ _ hSint) W hWd N hWdiv hsmall0
  -- `Y⁻¹` is integral
  have hYinvint : IntPS Yinv := intPS_inv_of_unit Y₀ Yinv hY₀int (by rw [hY₀0]; exact hyA1) hYi
  -- the discs, one per row of the holomorphic basis
  set rows := holoIdx inp.C.n f.natDegree with hrows
  set ω : Fin rows.length → PowerSeries ℚ_[c.p] := fun j =>
    shHom xA ((X : ℚ[X]) ^ rows[j].1) * Yinv ^ rows[j].2 with hωdef
  have hωint : ∀ j, IntPS (ω j) := by
    intro j
    refine IntPS.mul (shHom_int _ (fun i => ?_) _ hxA1) (hYinvint.pow _)
    rw [coeff_X_pow]; split_ifs <;> simp
  let δ : Fin rows.length → Risch.Jac.Padic.Disc c.p := fun j => disc5 (ω j) W N hU hUinv G₁
  have hδ : ∀ j, (δ j).Hyp := fun j =>
    disc5_hyp (ω j) (hωint j) W hWd N (liftZ _ hSint) hU hUinv G₁ hUU hSU hG₁
  -- the residue hypotheses
  have hsheet : ∀ r, 0 < r → r < inp.C.n → ∀ i < K, PowerSeries.coeff i
      (sheetHom inp.C f hfC xA (PowerSeries.C (algebraMap ℤ_[c.p] ℚ_[c.p] ζ ^ r) * Y₀)
        (branch_pow inp.C f xA Y₀ hY₀ _ (by rw [← pow_mul, mul_comm, pow_mul, hζq.pow_eq_one, one_pow]))
        (AdjoinRoot.mk inp.C.toPoly Q)) = 0 := by
    intro r hr0 hr i hi
    rw [← sheetExp_coords, hcoords]
    have hun : (algebraMap ℤ_[c.p] ℚ_[c.p] ζ ^ r) ^ inp.C.n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζq.pow_eq_one, one_pow]
    have hu1 : algebraMap ℤ_[c.p] ℚ_[c.p] ζ ^ r ≠ 1 := by
      intro h1
      have := Nat.le_of_dvd hr0 ((hζq.pow_eq_one_iff_dvd r).1 h1)
      omega
    have hratA : ratPt (s'.fins[c.A.1].places.get ⟨c.A.2, hA2⟩) = (xA, yA) := by
      rw [hxAdef, hyAdef, hw']; rfl
    refine sheet_vanish_of inp.C f hfC c.gw hgw inp.B inp.mc hB s'.fins[c.A.1] hfwA xA yA hπA
      ⟨c.A.2, hA2⟩ hμ1 hratA vA hvA hyA1 Y₀ hY₀ hY₀0 _ hun hu1 b z hb K ?_ i hi
    intro v hv hx
    rw [hvz]
    exact psi_val_sister inp xA K φ v
      (phi_val_le_one_of inp c hsupp hE hE0l hEi hA1 hA2 vA hvA N Y φ hY hφ v hv) hx
  obtain ⟨w⟩ := exists_infPlace_of hsupp (by omega)
  have hzv : Place.val inp.C (.inr w) (toFF inp.C (AdjoinRoot.mk inp.C.toPoly Q)) ≤
      Place.val inp.C (.inr w) (xF inp.C) ^ K := by
    rw [hQz, hvzw, psi_val_inf_of inp c hsupp hE hEinf N Y φ hY hφ xA K w]
  have hW1 : 1 ≤ W.natDegree := by rw [hWnat]; omega
  have hKpos : 1 ≤ K := by rw [← hKW]; exact Nat.mul_pos hN hW1
  have hres : ∀ j k, 1 ≤ k →
      Risch.Jac.Padic.res ((δ j).D ^ k) ((δ j).ω * (δ j).B ^ k) = 0 := by
    intro j k hk
    have hmem : (rows[j].1, rows[j].2) ∈ holoIdx inp.C.n f.natDegree := List.getElem_mem j.2
    obtain ⟨hj1, hjn, hij⟩ := mem_holoIdx hmem
    exact res5 (ω j) W N K hKW hKpos hU hUinv G₁ _ hSint hG₁ k hk
      (res_sheet inp.C f hfC hgcd _ hζq xA Y₀ Yinv hY₀ hYi Q K hKpos hsheet w hzv rows[j].1 rows[j].2
        hjn hij k hk b hS0)
  -- the rank
  have hrank : ∀ x : Fin W.natDegree → ℚ_[c.p], (∀ k, ‖x k‖ ≤ 1) → (∃ k, ‖x k‖ = 1) →
      ∃ j, ‖∑ k : Fin W.natDegree, PowerSeries.coeff (k : ℕ) (δ j).ω * x k‖ = 1 :=
    rank5 inp.C.n (by omega) f xA yA hy0 Y₀ Yinv hY₀ hY₀0 hYi c.L W.natDegree (by rw [hWnat]; exact hL)
  -- `W = t^d`
  have hWX' := disc_kernel5 (p := c.p) (by exact hp2) δ hδ (fun j => rfl) (dist_of_isDist hWd) rfl hN
    (fun j => rfl) (fun j => rfl) hres hrank
  have hπall := hWX hWX'
  -- so every place of `E` is `A`
  have hratA : ratPt (s'.fins[c.A.1].places.get ⟨c.A.2, hA2⟩) = (xA, yA) := by
    rw [hxAdef, hyAdef, hw']; rfl
  exact all_at_base_of inp.C f hfC c.gw hp inp.B inp.mc hB s' c.E hE c.A hA1 hA2 hfwA xA yA hpu hπA hμ1
    hratA hdist hdiscE hπall hDA

theorem kprime5 (c : KCert5) (h : discRank5 inp c = true) (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ (Y : Divisor inp.C) (a : FF inp.C),
      ⇑Y = (fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
        (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P) ∧ PrincipalRel inp.C Y 0 a := by
  have h' := h
  rw [discRank5_eq_rest, Bool.and_eq_true] at h'
  exact kprime5_of inp c (checkSupp_facts _ h'.1) h'.2 N hN

end Risch.G5
