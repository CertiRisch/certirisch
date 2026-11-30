import Risch.G5.WFibre2
import Risch.G5.CompleteDefs
import Risch.G5.RiemPlace
import Risch.G5.DiscRoots

/-!
# Milestone W (W5, ADR 0038 amendment G): the assembly of `WitnessExt`

Proof-internal helpers for G-S5 and `witnessExt_holds_of`: G-S5's conclusion from G-S5's
hypotheses together with G-S2 (`hS2`) and G-S4 (`hS4`) as hypotheses (W2 and W4 are proved on
another branch).

* `exists_fibrePoly`, `fibrePoly_unique`: every finite place lies over exactly one monic irreducible
  `π` (the monic generator of `v ∩ ℚ[x]`).
* `coprime_of_redA`: the `π` of a place all of whose points reduce to `Ā` (`ȳ_A ≠ 0`) is coprime to
  `f` (else `y ∈ v`, so every point over `v` has `η = 0`).
* `exists_placeList`: the places over an irreducible `π`, as a duplicate-free list.
* `checkSupp_iff`: `checkSupp` read as properties (the converse of `checkSupp_spec`, with the
  distinctness of the fibre polynomials as `List.Nodup`).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

section Fib

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

/-- Every finite place lies over a monic irreducible `π`. -/
lemma exists_fibrePoly (v : HeightOneSpectrum (OC C)) :
    ∃ π : PQ, (CPolynomial.toPoly π).Monic ∧ Irreducible (CPolynomial.toPoly π) ∧
      v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) := by
  classical
  set q : Ideal ℚ[X] := Ideal.under ℚ[X] v.asIdeal with hqdef
  obtain ⟨x, hxv, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have hq : q ≠ ⊥ :=
    Ideal.under_ne_bot_of_integral_mem hx0 hxv (Algebra.IsIntegral.isIntegral x)
  have : q.IsPrime := Ideal.IsPrime.under ℚ[X] v.asIdeal
  set g := Submodule.IsPrincipal.generator q
  have hg : Prime g := Submodule.IsPrincipal.prime_generator_of_isPrime q hq
  have hm : (normalize g).Monic := monic_normalize hg.ne_zero
  have hmi : Irreducible (normalize g) := (associated_normalize g).irreducible hg.irreducible
  obtain ⟨π, hπ⟩ := (CPolynomial.ringEquiv (R := ℚ)).surjective (normalize g)
  rw [CPolynomial.ringEquiv_apply] at hπ
  refine ⟨π, hπ ▸ hm, hπ ▸ hmi, (Ideal.liesOver_iff _ _).2 ?_⟩
  rw [hπ, Ideal.span_singleton_eq_span_singleton.2 (associated_normalize g).symm]
  exact Submodule.IsPrincipal.span_singleton_generator q

omit [Fact (Irreducible C.toPolyK)] in
/-- A place lies over at most one monic `π`. -/
lemma fibrePoly_unique {v : HeightOneSpectrum (OC C)} {π π' : PQ}
    (hm : (CPolynomial.toPoly π).Monic) (hm' : (CPolynomial.toPoly π').Monic)
    (h : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}))
    (h' : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π'})) : π = π' := by
  have e := ((Ideal.liesOver_iff _ _).1 h).trans ((Ideal.liesOver_iff _ _).1 h').symm
  exact CPolynomial.toPoly_injective
    (eq_of_monic_of_associated hm hm' (Ideal.span_singleton_eq_span_singleton.1 e))

/-- The places over an irreducible `π`, each once. -/
lemma exists_placeList {π : PQ} (hπ : Irreducible (CPolynomial.toPoly π)) :
    ∃ L : List (HeightOneSpectrum (OC C)), L.Nodup ∧
      ∀ v, v ∈ L ↔ v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) := by
  classical
  have : (Ideal.span {CPolynomial.toPoly π}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hπ
  set S : Set (HeightOneSpectrum (OC C)) :=
    {v | v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})}
  let φ : S → (Ideal.span {CPolynomial.toPoly π}).primesOver (OC C) := fun v =>
    ⟨v.1.asIdeal, v.1.isPrime, v.2⟩
  have hφ : Function.Injective φ := fun a b hab =>
    Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val hab))
  have : Finite S := Finite.of_injective φ hφ
  have hS : S.Finite := Set.toFinite S
  exact ⟨hS.toFinset.toList, Finset.nodup_toList _, fun v => by simp [S]⟩

end Fib

section Coprime

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)

include hf gw hgw in
/-- **The fibre polynomial of a place reducing into `Ā` is coprime to `f`**: else `f(x) ∈ v`, so
`y ∈ v`, and a point over `v` (`exists_overPl`) has `η = 0`, reducing to `(x̄, 0) ≠ Ā` as `y_A` is a
`p`-unit. -/
lemma coprime_of_redA {xA yA : ℚ} (hyA : pUnit p yA = true) (v : HeightOneSpectrum (OC C))
    (hV : ∀ P, OverPl (p := p) C f (.inl v) P → redPt P = ptBar (p := p) xA yA) {π : PQ}
    (hπ : Irreducible (CPolynomial.toPoly π))
    (hL : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})) :
    IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f) := by
  rw [hπ.coprime_iff_not_dvd]
  intro hd
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  obtain ⟨P, hP⟩ := exists_overPl (p := p) C hf gw hgw (.inl v)
  rcases P with _ | ⟨ξ, η⟩
  · exact hP.elim
  have hfv : algebraMap ℚ[X] (OC C) (CPolynomial.toPoly f) ∈ v.asIdeal := by
    have : CPolynomial.toPoly f ∈ Ideal.under ℚ[X] v.asIdeal := by
      rw [← hL.over]; exact Ideal.mem_span_singleton.2 hd
    exact this
  let yO : OC C := ⟨yF C, isIntegral_yF C⟩
  have hy : yO ^ C.n = algebraMap ℚ[X] (OC C) (CPolynomial.toPoly f) := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    exact yF_pow_n C hf
  have hyv : yO ∈ v.asIdeal := v.isPrime.mem_of_pow_mem _ (hy ▸ hfv)
  have hη : η = 0 := by
    have h := hP.2 (yF C) (yB C.n) (inR_y C hn) (by
      show v.valuation (FF C) (algebraMap (OC C) (FF C) yO) < 1
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hyv)
    have h' : evK (p := p) (yB C.n) ξ η = 0 := h
    rwa [evK_yB hn] at h'
  have hred := hV _ hP
  subst hη
  have h1 := norm_eq_one_of_pUnit (p := p) yA hyA
  simp only [redPt, ptBar] at hred
  split_ifs at hred with hξ
  · simp only [Option.some.injEq, Prod.mk.injEq] at hred
    have h2 : Risch.JacK.rd (algebraMap ℚ 𝕂 yA) = 0 := by rw [← hred.2, rd_zero]
    rw [Risch.JacK.rd_eq_zero_iff h1.le, h1] at h2
    exact lt_irrefl _ h2

end Coprime

section Supp

/-- **`checkSupp` read as properties** (`checkSupp_spec` and its converse; the distinct fibre
polynomials as `List.Nodup`). -/
lemma checkSupp_iff (C : Curve) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (s : WSupp) :
    checkSupp C B mc Bi mci s = true ↔
      checkMax C B mc = true ∧ checkMaxAt C.atInf Bi mci = true ∧
      (∀ fw ∈ s.fins, checkFibre C B fw = true) ∧ checkFibre C.atInf Bi s.inf = true ∧
      s.inf.π = pX ∧ (s.fins.map (·.π)).Nodup := by
  have hnd : (s.fins.map (·.π)).Nodup ↔ ∀ i < (s.fins.map (·.π)).length,
      ∀ j < (s.fins.map (·.π)).length, i = j ∨ lget (s.fins.map (·.π)) i ≠ lget (s.fins.map (·.π)) j := by
    constructor
    · intro h i hi j hj
      by_cases hij : i = j
      · exact Or.inl hij
      · right
        simp only [lget, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
        exact fun e => hij ((h.getElem_inj_iff).1 e)
    · intro h
      rw [List.nodup_iff_injective_get]
      intro a b hab
      rcases h a a.2 b b.2 with e | e
      · exact Fin.ext e
      · exfalso; apply e
        simp only [lget, List.getD_eq_getElem _ _ a.2, List.getD_eq_getElem _ _ b.2]
        simpa using hab
  simp only [checkSupp, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, ne_eq, hnd, and_assoc]

/-- `checkSupp_iff` for support facts (route (b)): `SuppFacts` read as properties. -/
lemma suppFacts_iff (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) :
    SuppFacts C B mc Bi mci s ↔
      BasisFacts C B mc ∧ B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule ∧
      BasisFacts C.atInf Bi mci ∧ (∀ fw ∈ s.fins, checkFibre C B fw = true) ∧
      checkFibre C.atInf Bi s.inf = true ∧ s.inf.π = pX ∧ (s.fins.map (·.π)).Nodup := by
  have e : ∀ i (hi : i < s.fins.length), (s.fins[i]?.map (·.π)).getD 0 = s.fins[i].π := by
    intro i hi; simp [List.getElem?_eq_getElem hi]
  constructor
  · intro h
    refine ⟨h.fin, h.span, h.inf, h.fibs, h.fibInf, h.piInf, ?_⟩
    rw [List.nodup_iff_injective_get]
    intro a b hab
    by_contra hne
    have ha : (a : ℕ) < s.fins.length := by simpa using a.2
    have hb : (b : ℕ) < s.fins.length := by simpa using b.2
    apply h.dist a b ha hb (fun e' => hne (Fin.ext e'))
    rw [e _ ha, e _ hb]; simpa using hab
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, h2, h3, h4, h5, h6, fun i j hi hj hij => ?_⟩
    rw [e i hi, e j hj]
    intro heq
    exact hij ((h7.getElem_inj_iff (i := i) (j := j) (hi := by simpa using hi)
      (hj := by simpa using hj)).1 (by simpa using heq))
end Supp

section Assembly

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
  (B : OrderBasis) (mc : MaxCert)

-- `hgcd` and `hyA` are in G-S5's signed text; this assembly does not use them (`hS4` carries the rest).
set_option linter.unusedVariables false in
include hf gw hgw in
/-- **G-S5 (W5) from G-S2 and G-S4.** G-S5's conclusion (amendment F's `hWit`, verbatim) from G-S5's
hypotheses and G-S2 (`hS2`), G-S4 (`hS4`) as hypotheses. Each `v ∈ V` lies over one monic irreducible
`π_v` (`exists_fibrePoly`), coprime to `f` (`coprime_of_redA`). In each old fibre, the witnesses of
`V`-places are replaced by G-S4's (G-S3b `checkFibre_rep`); each `π_v` not among the old fibres gets
a new fibre listing every place over it once, G-S4's witnesses for `V`-places and G-S2's for the
others (G-S3 `exists_fibreW`). -/
theorem witnessExt_holds_of (hgcd : Nat.gcd C.n f.natDegree = 1) (Bi : OrderBasis) (mci : MaxCert)
    (xA yA : ℚ) (hyA : yA ≠ 0) (hA : yA ^ C.n = (CPolynomial.toPoly f).eval xA)
    (hS2 : checkMax C B mc = true → ∀ (π : PQ), (CPolynomial.toPoly π).Monic → Irreducible (CPolynomial.toPoly π) →
      IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f) →
      ∀ (v : HeightOneSpectrum (OC C)), v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
      ∀ (N₀ : ℕ),
      ∃ w : PlaceW, checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧ N₀ ≤ w.ys.length)
    (hS4 : checkMax C B mc = true → ∀ (p : ℕ) [Fact p.Prime] (gw' : GoodW), goodRed5 p C.n f gw' = true → ∀ (xA yA : ℚ),
      yA ^ C.n = (CPolynomial.toPoly f).eval xA → pInt p xA = true → pUnit p yA = true →
      ∀ (v : HeightOneSpectrum (OC C)),
      (∀ P, OverPl (p := p) C f (.inl v) P → redPt P = ptBar (p := p) xA yA) →
      ∀ (π : PQ), (CPolynomial.toPoly π).Monic → Irreducible (CPolynomial.toPoly π) →
      v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) → ∀ (N₀ : ℕ),
      ∃ w : PlaceW, checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧
        N₀ ≤ w.ys.length ∧ inDisc p xA yA w = true ∧
        (OverPl (p := p) C f (.inl v)
            (some (algebraMap ℚ (PadicAlgCl p) xA, algebraMap ℚ (PadicAlgCl p) yA)) →
          w.μ.natDegree = 1 ∧ ratPt w = (xA, yA))) :
    ∀ (p : ℕ) [Fact p.Prime], ∀ gw' : GoodW, goodRed5 p C.n f gw' = true →
      pInt p xA = true → pUnit p yA = true →
      WitnessExt (p := p) C f B mc Bi mci xA yA := by
  classical
  intro p _ gw' hgood hxA hyA' s hs V hV
  obtain ⟨hB, hBi, hfins, hinf, hinfπ, hnd⟩ := (checkSupp_iff C B mc Bi mci s).1 hs
  have hmax := checkMaxAt_basis (checkMaxAt_of_checkMax hB)
  -- G-S4's witnesses, as a function
  have h4 : ∀ (π : PQ) (v : HeightOneSpectrum (OC C)), ∃ w : PlaceW,
      (CPolynomial.toPoly π).Monic → Irreducible (CPolynomial.toPoly π) →
      v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) → v ∈ V →
      checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧ inDisc p xA yA w = true ∧
      (OverPl (p := p) C f (.inl v)
          (some (algebraMap ℚ (PadicAlgCl p) xA, algebraMap ℚ (PadicAlgCl p) yA)) →
        w.μ.natDegree = 1 ∧ ratPt w = (xA, yA)) := by
    intro π v
    by_cases h : (CPolynomial.toPoly π).Monic ∧ Irreducible (CPolynomial.toPoly π) ∧
        v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧ v ∈ V
    · obtain ⟨w, h1, h2, h3, -, h5, h6⟩ :=
        hS4 hB p gw' hgood xA yA hA hxA hyA' v (hV v h.2.2.2) π h.1 h.2.1 h.2.2.1 0
      exact ⟨w, fun _ _ _ _ => ⟨h1, h2, h3, h5, h6⟩⟩
    · exact ⟨default, fun a b c d => absurd ⟨a, b, c, d⟩ h⟩
  choose W4 hW4 using h4
  -- G-S2's witnesses, as a function
  have h2 : ∀ (π : PQ) (v : HeightOneSpectrum (OC C)), ∃ w : PlaceW,
      (CPolynomial.toPoly π).Monic → Irreducible (CPolynomial.toPoly π) →
      IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f) →
      v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
      checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal := by
    intro π v
    by_cases h : (CPolynomial.toPoly π).Monic ∧ Irreducible (CPolynomial.toPoly π) ∧
        IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f) ∧
        v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})
    · obtain ⟨w, h1, h2, -, -⟩ := hS2 hB π h.1 h.2.1 h.2.2.1 v h.2.2.2 0
      exact ⟨w, fun _ _ _ _ => ⟨h1, h2⟩⟩
    · exact ⟨default, fun a b c d => absurd ⟨a, b, c, d⟩ h⟩
  choose W2 hW2 using h2
  -- the fibre polynomials
  choose πv hπv using fun v : HeightOneSpectrum (OC C) => exists_fibrePoly (C := C) v
  have hcop : ∀ v ∈ V, IsCoprime (CPolynomial.toPoly (πv v)) (CPolynomial.toPoly f) :=
    fun v hv => coprime_of_redA C hf gw hgw hyA' v (hV v hv) (hπv v).2.1 (hπv v).2.2
  -- the places over each `π`
  have hL : ∀ π : PQ, ∃ L : List (HeightOneSpectrum (OC C)), Irreducible (CPolynomial.toPoly π) →
      L.Nodup ∧ ∀ v, v ∈ L ↔ v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) := by
    intro π
    by_cases h : Irreducible (CPolynomial.toPoly π)
    · obtain ⟨L, hL⟩ := exists_placeList (C := C) h
      exact ⟨L, fun _ => hL⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose L hLs using hL
  -- old fibres: the witnesses of `V`-places replaced
  let g : PQ → PlaceW → PlaceW := fun π w =>
    if h : ∃ v ∈ V, PlaceIs C w v.asIdeal then W4 π h.choose else w
  have hg : ∀ (π : PQ) (w : PlaceW) (v : HeightOneSpectrum (OC C)), v ∈ V →
      checkPlace C B π w = true → PlaceIs C w v.asIdeal → g π w = W4 π v := by
    intro π w v hv hw hP
    simp only [g]
    split_ifs with h
    · rw [HeightOneSpectrum.ext (placeIs_eq_of_check hB hw h.choose_spec.2 hP)]
    · exact absurd ⟨v, hv, hP⟩ h
  let r : SRep := ⟨s.fins.map fun fw => some (fw.places.map (g fw.π)), none⟩
  have hrep : (repS s r).fins =
      s.fins.map fun fw => (⟨fw.π, fw.places.map (g fw.π), fw.sep⟩ : FibreW) := by
    apply List.ext_getElem (by simp [repS])
    intro i h1 h2
    have hi : i < s.fins.length := by simpa [repS] using h1
    simp [repS, r, List.getElem_mapIdx, List.getElem?_eq_getElem hi, repFibre]
  -- new fibres: the `π_v` not among the old fibres
  set ps := s.fins.map (·.π) with hps
  let NP : Finset PQ := (V.image πv).filter (· ∉ ps)
  have hNP : ∀ π ∈ NP, ∃ v ∈ V, πv v = π := by
    intro π hπ
    obtain ⟨h1, -⟩ := Finset.mem_filter.1 hπ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h1
    exact ⟨v, hv, rfl⟩
  let Wt : PQ → HeightOneSpectrum (OC C) → PlaceW := fun π v => if v ∈ V then W4 π v else W2 π v
  have hWt : ∀ (π : PQ) (v : HeightOneSpectrum (OC C)), (CPolynomial.toPoly π).Monic →
      Irreducible (CPolynomial.toPoly π) → IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f) →
      v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
      checkPlace C B π (Wt π v) = true ∧ PlaceIs C (Wt π v) v.asIdeal := by
    intro π v hm hi hc hl
    by_cases hv : v ∈ V
    · simp only [Wt, hv, ↓reduceIte]
      exact ⟨(hW4 π v hm hi hl hv).1, (hW4 π v hm hi hl hv).2.1⟩
    · simp only [Wt, hv, ↓reduceIte]
      exact hW2 π v hm hi hc hl
  have hsep : ∀ π : PQ, ∃ sep : List (List PQ),
      π ∈ NP → checkFibre C B ⟨π, (L π).map (Wt π), sep⟩ = true := by
    intro π
    by_cases hπ : π ∈ NP
    · obtain ⟨v0, hv0, rfl⟩ := hNP π hπ
      obtain ⟨hm, hi, -⟩ := hπv v0
      have hc := hcop v0 hv0
      obtain ⟨hnd, hmem⟩ := hLs (πv v0) hi
      obtain ⟨sep, hsep⟩ := exists_fibreW C f hf gw hgw B mc hB (πv v0) hm hi hc
        ((L (πv v0)).map (Wt (πv v0))) (fun w hw => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
          exact (hWt _ v hm hi hc ((hmem v).1 hv)).1) (fun v hv => by
          obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 ((hmem v).2 hv)
          refine ⟨⟨k, by simpa using hk⟩, ?_, ?_⟩
          · simp only [List.get_eq_getElem, List.getElem_map, hkv]
            exact (hWt _ v hm hi hc hv).2
          · intro j hj
            simp only [List.get_eq_getElem, List.getElem_map] at hj
            have hj' : j.1 < (L (πv v0)).length := by simpa using j.2
            have hlj := (hmem _).1 (List.getElem_mem hj')
            obtain ⟨hcj, hpj⟩ := hWt _ _ hm hi hc hlj
            have he : (L (πv v0))[j.1] = v :=
              HeightOneSpectrum.ext (placeIs_eq_of_check hB hcj hpj hj)
            apply Fin.ext
            simp only
            exact (hnd.getElem_inj_iff).1 (he.trans hkv.symm))
      exact ⟨sep, fun _ => hsep⟩
    · exact ⟨[], fun h => absurd h hπ⟩
  choose sepF hsepF using hsep
  let ext : List FibreW := NP.toList.map fun π => ⟨π, (L π).map (Wt π), sepF π⟩
  have hlen : (repS s r).fins.length = s.fins.length := by simp [repS]
  -- every `v ∈ V` is listed, with G-S4's witness
  have hkey : ∀ v ∈ V, ∃ i j, i < (extS (repS s r) ext).fins.length ∧
      j < ((extS (repS s r) ext).fins.getD i default).places.length ∧
      ((extS (repS s r) ext).fins.getD i default).places.getD j default = W4 (πv v) v := by
    intro v hv
    by_cases hold : πv v ∈ ps
    · obtain ⟨k, hk, hkπ⟩ := List.mem_iff_getElem.1 hold
      have hk' : k < s.fins.length := by simpa [ps] using hk
      set fw := s.fins[k] with hfwdef
      have hfwπ : fw.π = πv v := by simpa [ps] using hkπ
      have hfw := hfins fw (List.getElem_mem hk')
      obtain ⟨P, -, hPe, -, hall⟩ := fibre_complete C B mc hB fw hfw
      obtain ⟨i, hi⟩ := hall v.asIdeal v.isPrime (by rw [hfwπ]; exact (hπv v).2.2)
      have hPl : PlaceIs C (fw.places.get i) v.asIdeal := by rw [hi]; exact hPe i
      have hwc : checkPlace C B fw.π (fw.places.get i) = true :=
        (checkFibre_spec hfw).1 _ (List.get_mem _ _)
      have hgi := hg fw.π (fw.places.get i) v hv hwc hPl
      have hfk : (extS (repS s r) ext).fins.getD k default =
          ⟨fw.π, fw.places.map (g fw.π), fw.sep⟩ := by
        simp only [extS]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)]
        simp only [hrep, List.getElem_map, fw]
      refine ⟨k, i.1, by simp [extS]; omega, by rw [hfk]; simp, ?_⟩
      rw [hfk]
      simp only
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
      rw [← hfwπ]
      exact hgi
    · have hnp : πv v ∈ NP := Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hv, hold⟩
      obtain ⟨m, hm, hmπ⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hnp)
      have hm' : m < NP.card := by simpa using hm
      obtain ⟨hnd, hmem⟩ := hLs (πv v) (hπv v).2.1
      obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.1 ((hmem v).2 (hπv v).2.2)
      have hfm : (extS (repS s r) ext).fins.getD (s.fins.length + m) default =
          ⟨πv v, (L (πv v)).map (Wt (πv v)), sepF (πv v)⟩ := by
        simp only [extS]
        rw [List.getD_eq_getElem _ _ (by simp [ext, hlen, Finset.length_toList]; omega),
          List.getElem_append_right (by omega)]
        simp only [ext, List.getElem_map, hlen, Nat.add_sub_cancel_left, hmπ]
      refine ⟨s.fins.length + m, j, by simp [extS, ext, hlen, Finset.length_toList]; omega, by rw [hfm]; simpa using hj, ?_⟩
      rw [hfm]
      simp only
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, hjv]
      simp only [Wt, hv, ↓reduceIte]
  refine ⟨r, ext, ?_, fun v hv => ?_, fun v hv hA' => ?_⟩
  · -- `checkSupp` of the assembled support
    rw [checkSupp_iff]
    refine ⟨hB, hBi, fun fw hfw => ?_, hinf, hinfπ, ?_⟩
    · rcases List.mem_append.1 hfw with hfw | hfw
      · rw [hrep] at hfw
        obtain ⟨fw0, hfw0, rfl⟩ := List.mem_map.1 hfw
        refine checkFibre_rep C f hf gw hgw B mc hB fw0 (hfins fw0 hfw0) _ (by simp)
          fun i hi => ?_
        simp only [List.getElem_map]
        have hi' : i < fw0.places.length := by simpa using hi
        have hw := (checkFibre_spec (hfins fw0 hfw0)).1 _ (List.getElem_mem hi')
        by_cases hV' : ∃ v ∈ V, PlaceIs C fw0.places[i] v.asIdeal
        · obtain ⟨v, hv, hPl⟩ := hV'
          rw [hg _ _ v hv hw hPl]
          have pc := placeCheck_of hw
          have hm := monic_of_checkIrrQZ pc.πIrr
          have hir := irreducible_of_checkIrrQZ _ _ _ pc.πIrr
          have hlo := (placeIs_facts hmax hw hPl).2.1
          obtain ⟨h1, h2, -⟩ := hW4 fw0.π v hm hir hlo hv
          refine ⟨h1, fun Q hQ => ?_⟩
          rw [placeIs_eq_of_check hB hw hQ hPl]
          exact h2
        · have : g fw0.π fw0.places[i] = fw0.places[i] := by simp only [g, hV', ↓reduceDIte]
          rw [this]
          exact ⟨hw, fun _ h => h⟩
      · obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hfw
        exact hsepF π (Finset.mem_toList.1 hπ)
    · have hmapext : ext.map (·.π) = NP.toList := by
        simp only [ext, List.map_map]
        exact List.map_id'' (fun _ => rfl) _
      simp only [extS, List.map_append, repS_map_π, hmapext]
      refine List.Nodup.append hnd (Finset.nodup_toList _) ?_
      intro a ha hb
      exact (Finset.mem_filter.1 (Finset.mem_toList.1 hb)).2 ha
  · -- every `v ∈ V` is listed, passing `inDisc`
    obtain ⟨i, j, -, -, he⟩ := hkey v hv
    obtain ⟨hm, hir, hlo⟩ := hπv v
    obtain ⟨-, h2, -, h4, -⟩ := hW4 (πv v) v hm hir hlo hv
    exact ⟨i, j, he ▸ h2, he ▸ h4⟩
  · -- `A`'s place: a rational witness at `(x_A, y_A)`
    obtain ⟨i, j, hi, hj, he⟩ := hkey v hv
    obtain ⟨hm, hir, hlo⟩ := hπv v
    obtain ⟨-, h2, h3, -, h5⟩ := hW4 (πv v) v hm hir hlo hv
    obtain ⟨h6, h7⟩ := h5 hA'
    exact ⟨i, j, hi, hj, he ▸ h2, he ▸ h6, he ▸ h3, he ▸ h7⟩

/-- `WitnessExt` on support facts (route (b), restated): `SuppFacts` in place of `checkSupp`, for the
given support and for the extended one; the listing clauses are verbatim. -/
def WitnessExtF {p : ℕ} [Fact p.Prime] (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (B : OrderBasis) (mc : MaxCert)
    (Bi : OrderBasis) (mci : MaxCert) (xA yA : ℚ) : Prop :=
  ∀ s : WSupp, SuppFacts C B mc Bi mci s →
  ∀ V : Finset (HeightOneSpectrum (OC C)),
    (∀ v ∈ V, ∀ P, OverPl (p := p) C f (.inl v) P → redPt P = ptBar (p := p) xA yA) →
  ∃ (r : SRep) (ext : List FibreW),
    SuppFacts C B mc Bi mci (extS (repS s r) ext) ∧
    (∀ v ∈ V, ∃ i j,
      PlaceIs C (((extS (repS s r) ext).fins.getD i default).places.getD j default) v.asIdeal ∧
      inDisc p xA yA (((extS (repS s r) ext).fins.getD i default).places.getD j default) = true) ∧
    (∀ v ∈ V, OverPl (p := p) C f (.inl v) (some (algebraMap ℚ (PadicAlgCl p) xA, algebraMap ℚ (PadicAlgCl p) yA)) →
      ∃ i j, i < (extS (repS s r) ext).fins.length ∧
        j < (((extS (repS s r) ext).fins.getD i default).places).length ∧
        PlaceIs C (((extS (repS s r) ext).fins.getD i default).places.getD j default) v.asIdeal ∧
        (((extS (repS s r) ext).fins.getD i default).places.getD j default).μ.natDegree = 1 ∧
        (((extS (repS s r) ext).fins.getD i default).places.getD j default).e = 1 ∧
        ratPt (((extS (repS s r) ext).fins.getD i default).places.getD j default) = (xA, yA))

include hf gw hgw in
theorem witnessExt_holds_F (hgcd : Nat.gcd C.n f.natDegree = 1) (Bi : OrderBasis) (mci : MaxCert)
    (xA yA : ℚ) (hyA : yA ≠ 0) (hA : yA ^ C.n = (CPolynomial.toPoly f).eval xA)
    (hS2 : BasisFacts C B mc → B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule → ∀ (π : PQ), (CPolynomial.toPoly π).Monic → Irreducible (CPolynomial.toPoly π) →
      IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f) →
      ∀ (v : HeightOneSpectrum (OC C)), v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
      ∀ (N₀ : ℕ),
      ∃ w : PlaceW, checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧ N₀ ≤ w.ys.length)
    (hS4 : BasisFacts C B mc → B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule → ∀ (p : ℕ) [Fact p.Prime] (gw' : GoodW), goodRed5 p C.n f gw' = true → ∀ (xA yA : ℚ),
      yA ^ C.n = (CPolynomial.toPoly f).eval xA → pInt p xA = true → pUnit p yA = true →
      ∀ (v : HeightOneSpectrum (OC C)),
      (∀ P, OverPl (p := p) C f (.inl v) P → redPt P = ptBar (p := p) xA yA) →
      ∀ (π : PQ), (CPolynomial.toPoly π).Monic → Irreducible (CPolynomial.toPoly π) →
      v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) → ∀ (N₀ : ℕ),
      ∃ w : PlaceW, checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧
        N₀ ≤ w.ys.length ∧ inDisc p xA yA w = true ∧
        (OverPl (p := p) C f (.inl v)
            (some (algebraMap ℚ (PadicAlgCl p) xA, algebraMap ℚ (PadicAlgCl p) yA)) →
          w.μ.natDegree = 1 ∧ ratPt w = (xA, yA))) :
    ∀ (p : ℕ) [Fact p.Prime], ∀ gw' : GoodW, goodRed5 p C.n f gw' = true →
      pInt p xA = true → pUnit p yA = true →
      WitnessExtF (p := p) C f B mc Bi mci xA yA := by
  classical
  intro p _ gw' hgood hxA hyA' s hs V hV
  obtain ⟨hB, hspan, hBi, hfins, hinf, hinfπ, hnd⟩ := (suppFacts_iff C B mc Bi mci s).1 hs
  have hmax := hB
  -- G-S4's witnesses, as a function
  have h4 : ∀ (π : PQ) (v : HeightOneSpectrum (OC C)), ∃ w : PlaceW,
      (CPolynomial.toPoly π).Monic → Irreducible (CPolynomial.toPoly π) →
      v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) → v ∈ V →
      checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧ inDisc p xA yA w = true ∧
      (OverPl (p := p) C f (.inl v)
          (some (algebraMap ℚ (PadicAlgCl p) xA, algebraMap ℚ (PadicAlgCl p) yA)) →
        w.μ.natDegree = 1 ∧ ratPt w = (xA, yA)) := by
    intro π v
    by_cases h : (CPolynomial.toPoly π).Monic ∧ Irreducible (CPolynomial.toPoly π) ∧
        v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧ v ∈ V
    · obtain ⟨w, h1, h2, h3, -, h5, h6⟩ :=
        hS4 hB hspan p gw' hgood xA yA hA hxA hyA' v (hV v h.2.2.2) π h.1 h.2.1 h.2.2.1 0
      exact ⟨w, fun _ _ _ _ => ⟨h1, h2, h3, h5, h6⟩⟩
    · exact ⟨default, fun a b c d => absurd ⟨a, b, c, d⟩ h⟩
  choose W4 hW4 using h4
  -- G-S2's witnesses, as a function
  have h2 : ∀ (π : PQ) (v : HeightOneSpectrum (OC C)), ∃ w : PlaceW,
      (CPolynomial.toPoly π).Monic → Irreducible (CPolynomial.toPoly π) →
      IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f) →
      v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
      checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal := by
    intro π v
    by_cases h : (CPolynomial.toPoly π).Monic ∧ Irreducible (CPolynomial.toPoly π) ∧
        IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f) ∧
        v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})
    · obtain ⟨w, h1, h2, -, -⟩ := hS2 hB hspan π h.1 h.2.1 h.2.2.1 v h.2.2.2 0
      exact ⟨w, fun _ _ _ _ => ⟨h1, h2⟩⟩
    · exact ⟨default, fun a b c d => absurd ⟨a, b, c, d⟩ h⟩
  choose W2 hW2 using h2
  -- the fibre polynomials
  choose πv hπv using fun v : HeightOneSpectrum (OC C) => exists_fibrePoly (C := C) v
  have hcop : ∀ v ∈ V, IsCoprime (CPolynomial.toPoly (πv v)) (CPolynomial.toPoly f) :=
    fun v hv => coprime_of_redA C hf gw hgw hyA' v (hV v hv) (hπv v).2.1 (hπv v).2.2
  -- the places over each `π`
  have hL : ∀ π : PQ, ∃ L : List (HeightOneSpectrum (OC C)), Irreducible (CPolynomial.toPoly π) →
      L.Nodup ∧ ∀ v, v ∈ L ↔ v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) := by
    intro π
    by_cases h : Irreducible (CPolynomial.toPoly π)
    · obtain ⟨L, hL⟩ := exists_placeList (C := C) h
      exact ⟨L, fun _ => hL⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose L hLs using hL
  -- old fibres: the witnesses of `V`-places replaced
  let g : PQ → PlaceW → PlaceW := fun π w =>
    if h : ∃ v ∈ V, PlaceIs C w v.asIdeal then W4 π h.choose else w
  have hg : ∀ (π : PQ) (w : PlaceW) (v : HeightOneSpectrum (OC C)), v ∈ V →
      checkPlace C B π w = true → PlaceIs C w v.asIdeal → g π w = W4 π v := by
    intro π w v hv hw hP
    simp only [g]
    split_ifs with h
    · rw [HeightOneSpectrum.ext (placeIs_eq_of_check_of hB hspan hw h.choose_spec.2 hP)]
    · exact absurd ⟨v, hv, hP⟩ h
  let r : SRep := ⟨s.fins.map fun fw => some (fw.places.map (g fw.π)), none⟩
  have hrep : (repS s r).fins =
      s.fins.map fun fw => (⟨fw.π, fw.places.map (g fw.π), fw.sep⟩ : FibreW) := by
    apply List.ext_getElem (by simp [repS])
    intro i h1 h2
    have hi : i < s.fins.length := by simpa [repS] using h1
    simp [repS, r, List.getElem_mapIdx, List.getElem?_eq_getElem hi, repFibre]
  -- new fibres: the `π_v` not among the old fibres
  set ps := s.fins.map (·.π) with hps
  let NP : Finset PQ := (V.image πv).filter (· ∉ ps)
  have hNP : ∀ π ∈ NP, ∃ v ∈ V, πv v = π := by
    intro π hπ
    obtain ⟨h1, -⟩ := Finset.mem_filter.1 hπ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h1
    exact ⟨v, hv, rfl⟩
  let Wt : PQ → HeightOneSpectrum (OC C) → PlaceW := fun π v => if v ∈ V then W4 π v else W2 π v
  have hWt : ∀ (π : PQ) (v : HeightOneSpectrum (OC C)), (CPolynomial.toPoly π).Monic →
      Irreducible (CPolynomial.toPoly π) → IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f) →
      v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
      checkPlace C B π (Wt π v) = true ∧ PlaceIs C (Wt π v) v.asIdeal := by
    intro π v hm hi hc hl
    by_cases hv : v ∈ V
    · simp only [Wt, hv, ↓reduceIte]
      exact ⟨(hW4 π v hm hi hl hv).1, (hW4 π v hm hi hl hv).2.1⟩
    · simp only [Wt, hv, ↓reduceIte]
      exact hW2 π v hm hi hc hl
  have hsep : ∀ π : PQ, ∃ sep : List (List PQ),
      π ∈ NP → checkFibre C B ⟨π, (L π).map (Wt π), sep⟩ = true := by
    intro π
    by_cases hπ : π ∈ NP
    · obtain ⟨v0, hv0, rfl⟩ := hNP π hπ
      obtain ⟨hm, hi, -⟩ := hπv v0
      have hc := hcop v0 hv0
      obtain ⟨hnd, hmem⟩ := hLs (πv v0) hi
      obtain ⟨sep, hsep⟩ := exists_fibreW_of C f hf gw hgw B mc hB hspan (πv v0) hm hi hc
        ((L (πv v0)).map (Wt (πv v0))) (fun w hw => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
          exact (hWt _ v hm hi hc ((hmem v).1 hv)).1) (fun v hv => by
          obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 ((hmem v).2 hv)
          refine ⟨⟨k, by simpa using hk⟩, ?_, ?_⟩
          · simp only [List.get_eq_getElem, List.getElem_map, hkv]
            exact (hWt _ v hm hi hc hv).2
          · intro j hj
            simp only [List.get_eq_getElem, List.getElem_map] at hj
            have hj' : j.1 < (L (πv v0)).length := by simpa using j.2
            have hlj := (hmem _).1 (List.getElem_mem hj')
            obtain ⟨hcj, hpj⟩ := hWt _ _ hm hi hc hlj
            have he : (L (πv v0))[j.1] = v :=
              HeightOneSpectrum.ext (placeIs_eq_of_check_of hB hspan hcj hpj hj)
            apply Fin.ext
            simp only
            exact (hnd.getElem_inj_iff).1 (he.trans hkv.symm))
      exact ⟨sep, fun _ => hsep⟩
    · exact ⟨[], fun h => absurd h hπ⟩
  choose sepF hsepF using hsep
  let ext : List FibreW := NP.toList.map fun π => ⟨π, (L π).map (Wt π), sepF π⟩
  have hlen : (repS s r).fins.length = s.fins.length := by simp [repS]
  -- every `v ∈ V` is listed, with G-S4's witness
  have hkey : ∀ v ∈ V, ∃ i j, i < (extS (repS s r) ext).fins.length ∧
      j < ((extS (repS s r) ext).fins.getD i default).places.length ∧
      ((extS (repS s r) ext).fins.getD i default).places.getD j default = W4 (πv v) v := by
    intro v hv
    by_cases hold : πv v ∈ ps
    · obtain ⟨k, hk, hkπ⟩ := List.mem_iff_getElem.1 hold
      have hk' : k < s.fins.length := by simpa [ps] using hk
      set fw := s.fins[k] with hfwdef
      have hfwπ : fw.π = πv v := by simpa [ps] using hkπ
      have hfw := hfins fw (List.getElem_mem hk')
      obtain ⟨P, -, hPe, -, hall⟩ := fibre_complete_of_basis B mc hB fw hfw
      obtain ⟨i, hi⟩ := hall v.asIdeal v.isPrime (by rw [hfwπ]; exact (hπv v).2.2)
      have hPl : PlaceIs C (fw.places.get i) v.asIdeal := by rw [hi]; exact hPe i
      have hwc : checkPlace C B fw.π (fw.places.get i) = true :=
        (checkFibre_spec hfw).1 _ (List.get_mem _ _)
      have hgi := hg fw.π (fw.places.get i) v hv hwc hPl
      have hfk : (extS (repS s r) ext).fins.getD k default =
          ⟨fw.π, fw.places.map (g fw.π), fw.sep⟩ := by
        simp only [extS]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)]
        simp only [hrep, List.getElem_map, fw]
      refine ⟨k, i.1, by simp [extS]; omega, by rw [hfk]; simp, ?_⟩
      rw [hfk]
      simp only
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
      rw [← hfwπ]
      exact hgi
    · have hnp : πv v ∈ NP := Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hv, hold⟩
      obtain ⟨m, hm, hmπ⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hnp)
      have hm' : m < NP.card := by simpa using hm
      obtain ⟨hnd, hmem⟩ := hLs (πv v) (hπv v).2.1
      obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.1 ((hmem v).2 (hπv v).2.2)
      have hfm : (extS (repS s r) ext).fins.getD (s.fins.length + m) default =
          ⟨πv v, (L (πv v)).map (Wt (πv v)), sepF (πv v)⟩ := by
        simp only [extS]
        rw [List.getD_eq_getElem _ _ (by simp [ext, hlen, Finset.length_toList]; omega),
          List.getElem_append_right (by omega)]
        simp only [ext, List.getElem_map, hlen, Nat.add_sub_cancel_left, hmπ]
      refine ⟨s.fins.length + m, j, by simp [extS, ext, hlen, Finset.length_toList]; omega, by rw [hfm]; simpa using hj, ?_⟩
      rw [hfm]
      simp only
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, hjv]
      simp only [Wt, hv, ↓reduceIte]
  refine ⟨r, ext, ?_, fun v hv => ?_, fun v hv hA' => ?_⟩
  · -- `checkSupp` of the assembled support
    rw [suppFacts_iff]
    refine ⟨hB, hspan, hBi, fun fw hfw => ?_, hinf, hinfπ, ?_⟩
    · rcases List.mem_append.1 hfw with hfw | hfw
      · rw [hrep] at hfw
        obtain ⟨fw0, hfw0, rfl⟩ := List.mem_map.1 hfw
        refine checkFibre_rep_of C f hf gw hgw B mc hB fw0 (hfins fw0 hfw0) _ (by simp)
          fun i hi => ?_
        simp only [List.getElem_map]
        have hi' : i < fw0.places.length := by simpa using hi
        have hw := (checkFibre_spec (hfins fw0 hfw0)).1 _ (List.getElem_mem hi')
        by_cases hV' : ∃ v ∈ V, PlaceIs C fw0.places[i] v.asIdeal
        · obtain ⟨v, hv, hPl⟩ := hV'
          rw [hg _ _ v hv hw hPl]
          have pc := placeCheck_of hw
          have hm := monic_of_checkIrrQZ pc.πIrr
          have hir := irreducible_of_checkIrrQZ _ _ _ pc.πIrr
          have hlo := (placeIs_facts hmax hw hPl).2.1
          obtain ⟨h1, h2, -⟩ := hW4 fw0.π v hm hir hlo hv
          refine ⟨h1, fun Q hQ => ?_⟩
          rw [placeIs_eq_of_check_of hB hspan hw hQ hPl]
          exact h2
        · have : g fw0.π fw0.places[i] = fw0.places[i] := by simp only [g, hV', ↓reduceDIte]
          rw [this]
          exact ⟨hw, fun _ h => h⟩
      · obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hfw
        exact hsepF π (Finset.mem_toList.1 hπ)
    · have hmapext : ext.map (·.π) = NP.toList := by
        simp only [ext, List.map_map]
        exact List.map_id'' (fun _ => rfl) _
      simp only [extS, List.map_append, repS_map_π, hmapext]
      refine List.Nodup.append hnd (Finset.nodup_toList _) ?_
      intro a ha hb
      exact (Finset.mem_filter.1 (Finset.mem_toList.1 hb)).2 ha
  · -- every `v ∈ V` is listed, passing `inDisc`
    obtain ⟨i, j, -, -, he⟩ := hkey v hv
    obtain ⟨hm, hir, hlo⟩ := hπv v
    obtain ⟨-, h2, -, h4, -⟩ := hW4 (πv v) v hm hir hlo hv
    exact ⟨i, j, he ▸ h2, he ▸ h4⟩
  · -- `A`'s place: a rational witness at `(x_A, y_A)`
    obtain ⟨i, j, hi, hj, he⟩ := hkey v hv
    obtain ⟨hm, hir, hlo⟩ := hπv v
    obtain ⟨-, h2, h3, -, h5⟩ := hW4 (πv v) v hm hir hlo hv
    obtain ⟨h6, h7⟩ := h5 hA'
    exact ⟨i, j, hi, hj, he ▸ h2, he ▸ h6, he ▸ h3, he ▸ h7⟩

end Assembly

end Risch.G5
