import Risch.AlgC.F2.Basic

/-!
# ADR 0056 stage F2c: a good shift exists below the bound (F2-S2, F2-S2b; GCL Theorem 8.18)

Over an algebraic closure `E` of `L`, `Norm(a(z − sα))` maps to `Π_θ a^{ψ θ}(z − s·θ)`, whose roots
are `β + s·θ` (`β` a root of `a^{ψ θ}`). They are distinct within one `θ` (`a` squarefree), and a
collision between `θ ≠ θ'` forces `(s : E) = (β' − β)/(θ − θ')`. So at most `d²·(d·n)²` values are
bad among `s = 0, …, shiftBound a` (`d²·(d·n)² + 1` values), and one is good. `sqfreeQ T = true` iff
`T` is squarefree (`sqfreeQ_iff`, by `normXgcd_fst_toPoly`).
-/

namespace Risch.AlgC.F2

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Polynomial

local notation "tp" => CPolynomial.toPoly

/-- **`sqfreeQ` decides squarefreeness** over `ℚ`. -/
lemma sqfreeQ_iff (T : PQ) : M1.sqfreeQ T = true ↔ Squarefree (tp T) := by
  rw [M1.sqfreeQ, beq_iff_eq, ← PerfectField.separable_iff_squarefree, Polynomial.separable_def,
    ← CPolynomial.toPoly_injective.eq_iff, CPolynomial.normXgcd_fst_toPoly,
    CPolynomial.derivative_toPoly, CPolynomial.toPoly_one, normalize_eq_one,
    EuclideanDomain.gcd_isUnit_iff]

variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

/-- The search finds a good shift when one exists in its range. -/
lemma findShiftFrom_spec (a : Poly (NF P)) :
    ∀ fuel s0, (∃ s ≤ fuel, goodShift a (s0 + s) = true) →
      ∃ t, findShiftFrom a fuel s0 = some t ∧ goodShift a t = true
  | 0, s0, ⟨s, hs, hg⟩ => by
    obtain rfl : s = 0 := by omega
    rw [Nat.add_zero] at hg
    exact ⟨s0, by simp [findShiftFrom, hg], hg⟩
  | fuel + 1, s0, ⟨s, hs, hg⟩ => by
    by_cases h0 : goodShift a s0 = true
    · exact ⟨s0, by simp [findShiftFrom, h0], h0⟩
    · rcases Nat.eq_zero_or_pos s with rfl | hpos
      · exact absurd hg (by simpa using h0)
      · obtain ⟨t, ht, hgt⟩ := findShiftFrom_spec a fuel (s0 + 1) ⟨s - 1, by omega, by
          rw [show s0 + 1 + (s - 1) = s0 + s by omega]; exact hg⟩
        exact ⟨t, by simp [findShiftFrom, h0, ht], hgt⟩

local notation "ι" => algebraMap ℚ (LF P)

/-- An algebraic closure of `L`. -/
abbrev EF (P : CompPoly.Extension.ExtensionParams ℚ) : Type := AlgebraicClosure (LF P)

/-- `NF P → E` through `φ θ`. -/
noncomputable def ψ {θ : LF P} (h : θ ∈ rts P) : NF P →+* EF P := (algebraMap (LF P) (EF P)).comp (φ h)

lemma map_normQ_shift (a : Poly (NF P)) (s : ℚ) :
    (tp (normQ (shiftNF s a))).map (algebraMap ℚ (EF P)) =
      ((rts P).attach.map fun θ => ((tp a).map (ψ θ.2)).comp
        (Polynomial.X - Polynomial.C ((s : EF P) * algebraMap (LF P) (EF P) θ.1))).prod := by
  have hq : algebraMap ℚ (EF P) = (algebraMap (LF P) (EF P)).comp ι := Subsingleton.elim _ _
  rw [hq, ← Polynomial.map_map, normQ_map_eq_prod, Polynomial.map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun θ _ => ?_
  simp only [Function.comp_apply, map_shiftNF, Polynomial.map_comp, Polynomial.map_map, ψ,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_mul, map_ratCast]
  congr 2
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, eq_ratCast ι s, map_ratCast]

/-- **F2-S2 (a good shift exists below the bound; GCL Theorem 8.18, p. 382).** -/
theorem exists_good_shift (a : Poly (NF P)) (ha : a.leadingCoeff = 1) (hsq : Squarefree (tp a)) :
    ∃ s ≤ shiftBound a, M1.sqfreeQ (normQ (shiftNF (s : ℚ) a)) = true := by
  classical
  set n := a.natDegree with hn
  have hmon : (tp a).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact ha
  have hsep : (tp a).Separable := PerfectField.separable_iff_squarefree.2 hsq
  set f : {θ // θ ∈ rts P} → (EF P)[X] := fun θ => (tp a).map (ψ θ.2) with hf
  have hfmon : ∀ θ, (f θ).Monic := fun θ => hmon.map _
  have hfdeg : ∀ θ, (f θ).natDegree = n := fun θ => by
    rw [hf, Polynomial.natDegree_map, hn, CPolynomial.natDegree_toPoly]
  have hfroots : ∀ θ, (f θ).roots.card = n := fun θ => by
    rw [← (IsAlgClosed.splits (f θ)).natDegree_eq_card_roots, hfdeg]
  have hfnodup : ∀ θ, (f θ).roots.Nodup := fun θ =>
    Polynomial.nodup_roots ((Polynomial.separable_map _).2 hsep)
  set j := algebraMap (LF P) (EF P) with hj
  let rE : Finset (EF P) := ((rts P).map j).toFinset
  let Rall : Multiset (EF P) := (rts P).attach.bind fun θ => (f θ).roots
  let RE : Finset (EF P) := Rall.toFinset
  let T := rE ×ˢ rE ×ˢ RE ×ˢ RE
  let g : EF P × EF P × EF P × EF P → EF P := fun q => (q.2.2.2 - q.2.2.1) / (q.1 - q.2.1)
  let G := T.image g
  have hrE : rE.card ≤ P.d :=
    (Multiset.toFinset_card_le _).trans (by rw [Multiset.card_map, card_rts])
  have hRE : RE.card ≤ P.d * n := by
    refine (Multiset.toFinset_card_le _).trans (le_of_eq ?_)
    have hm : Multiset.map (Multiset.card ∘ fun θ => (f θ).roots) (rts P).attach =
        Multiset.map (fun _ => n) (rts P).attach := Multiset.map_congr rfl fun θ _ => hfroots θ
    rw [Multiset.card_bind, hm, Multiset.map_const',
      Multiset.sum_replicate, Multiset.card_attach, card_rts, smul_eq_mul]
  have hG : G.card ≤ shiftBound a := by
    refine Finset.card_image_le.trans ?_
    simp only [T, Finset.card_product, shiftBound]
    calc rE.card * (rE.card * (RE.card * RE.card)) ≤ P.d * (P.d * ((P.d * n) * (P.d * n))) := by gcongr
      _ = P.d ^ 2 * (P.d * a.natDegree) ^ 2 := by rw [hn]; ring
  let S := (Finset.range (shiftBound a + 1)).image (Nat.cast : ℕ → EF P)
  have hS : S.card = shiftBound a + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  obtain ⟨x, hxS, hxG⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := G) (t := S) (by omega)
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hxS
  refine ⟨s, Nat.lt_succ_iff.1 (Finset.mem_range.1 hs), ?_⟩
  rw [sqfreeQ_iff, ← PerfectField.separable_iff_squarefree, ← Polynomial.separable_map (algebraMap ℚ (EF P)),
    map_normQ_shift]
  set c : {θ // θ ∈ rts P} → EF P := fun θ => (s : EF P) * j θ.1 with hc
  have hcomp : ∀ θ, (f θ).comp (Polynomial.X - Polynomial.C (c θ)) ≠ 0 := fun θ =>
    ((hfmon θ).comp_X_sub_C _).ne_zero
  have hroots : ∀ θ, ((f θ).comp (Polynomial.X - Polynomial.C (c θ))).roots = (f θ).roots.map (· + c θ) := by
    intro θ
    have hX : (Polynomial.X - Polynomial.C (c θ) : (EF P)[X]) =
        Polynomial.C 1 * Polynomial.X + Polynomial.C (-c θ) := by
      rw [Polynomial.C_1, one_mul, Polynomial.C_neg, sub_eq_add_neg]
    rw [hX, Polynomial.roots_comp_C_mul_X_add_C _ _ _ isUnit_one]
    congr 1; funext x; rw [Ring.inverse_one, one_mul, sub_neg_eq_add]
  have h0 : (0 : (EF P)[X]) ∉ (rts P).attach.map fun θ => (f θ).comp (Polynomial.X - Polynomial.C (c θ)) := by
    simp only [Multiset.mem_map, not_exists, not_and]; exact fun θ _ h => hcomp θ h
  have hQ : ((rts P).attach.map fun θ => (f θ).comp (Polynomial.X - Polynomial.C (c θ))).prod ≠ 0 :=
    Multiset.prod_ne_zero h0
  show ((rts P).attach.map fun θ => (f θ).comp (Polynomial.X - Polynomial.C (c θ))).prod.Separable
  rw [← Polynomial.nodup_roots_iff_of_splits hQ (IsAlgClosed.splits _), Polynomial.roots_multiset_prod _ h0,
    Multiset.bind_map]
  simp only [hroots]
  refine Multiset.nodup_bind.2 ⟨fun θ _ => (hfnodup θ).map (add_left_injective _), ?_⟩
  refine (Multiset.nodup_attach.2 nodup_rts).pairwise fun θ _ θ' _ hne => ?_
  refine Multiset.disjoint_left.2 fun {x} hx hx' => ?_
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨β', hβ', hxe⟩ := Multiset.mem_map.1 hx'
  have hjne : j θ.1 ≠ j θ'.1 := fun h => hne (Subtype.ext (j.injective h))
  have hsub : j θ.1 - j θ'.1 ≠ 0 := sub_ne_zero.2 hjne
  have hs : (s : EF P) = g (j θ.1, j θ'.1, β, β') := by
    simp only [g]
    rw [eq_div_iff hsub]
    simp only [hc] at hxe
    linear_combination (-1 : EF P) * hxe
  refine hxG (hs ▸ Finset.mem_image.2 ⟨(j θ.1, j θ'.1, β, β'), ?_, rfl⟩)
  simp only [T, rE, RE, Rall, Finset.mem_product, Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_bind]
  exact ⟨⟨θ.1, θ.2, rfl⟩, ⟨θ'.1, θ'.2, rfl⟩, ⟨θ, Multiset.mem_attach _ _, hβ⟩, ⟨θ', Multiset.mem_attach _ _, hβ'⟩⟩

/-- **F2-S2b (the search finds one).** -/
theorem findShift_spec (a : Poly (NF P)) (ha : a.leadingCoeff = 1) (hsq : Squarefree (tp a)) :
    M1.sqfreeQ (normQ (shiftNF (findShift a (shiftBound a) : ℚ) a)) = true := by
  obtain ⟨s, hs, hg⟩ := exists_good_shift a ha hsq
  obtain ⟨t, ht, hgt⟩ := findShiftFrom_spec a (shiftBound a) 0 ⟨s, hs, by rw [Nat.zero_add]; exact hg⟩
  rw [findShift, ht, Option.getD_some]
  exact hgt

end Risch.AlgC.F2
