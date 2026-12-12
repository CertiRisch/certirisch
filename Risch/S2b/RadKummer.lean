import Risch.S2b.Kummer
import Risch.S2b.Rad

/-!
# ADR 0064 N1.1: N1-S2 (C-S5 for a tower of radicals) and the linear disjointness of constants

* `linIndep_const_sub` (Kolchin's lemma, minimal-support form): constants of `L` linearly independent
  over a subfield containing the constants of a differential subfield `M` stay independent over `M`.
  It carries `HypRad`'s degree clause (independence over `κ'(F)` in `C`) to the level field.
-/

namespace Risch.S2b

open scoped Differential
open Finset

section Kolchin

variable {L : Type*} [Field L] [Differential L]

/-- **Linear disjointness of constants (minimal support).** Let `M` be a subfield of `L` closed under
the derivation, whose constants lie in a subfield `Kc`, and `y` constants of `L` linearly independent
over `Kc`. Then `y` is linearly independent over `M`. -/
theorem linIndep_const_sub (M : Subfield L) (hM : ∀ x ∈ M, x′ ∈ M) (Kc : Subfield L)
    (hKc : ∀ x ∈ M, x′ = 0 → x ∈ Kc) {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → L)
    (hy : ∀ i, (y i)′ = 0)
    (hli : ∀ c : ι → L, (∀ i, c i ∈ Kc) → ∑ i, c i * y i = 0 → ∀ i, c i = 0) :
    ∀ g : ι → L, (∀ i, g i ∈ M) → ∑ i, g i * y i = 0 → ∀ i, g i = 0 := by
  classical
  suffices key : ∀ (n : ℕ) (g : ι → L), (univ.filter (fun i => g i ≠ 0)).card ≤ n →
      (∀ i, g i ∈ M) → ∑ i, g i * y i = 0 → ∀ i, g i = 0 from
    fun g hg hs => key _ g le_rfl hg hs
  intro n
  induction n with
  | zero =>
    intro g hc _ _ i
    by_contra hi
    have : i ∈ univ.filter (fun i => g i ≠ 0) := by simp [hi]
    rw [Nat.le_zero, card_eq_zero] at hc
    rw [hc] at this; simp at this
  | succ n ih =>
    intro g hc hg hs
    by_contra hne
    push_neg at hne
    obtain ⟨i₀, hi₀⟩ := hne
    set h : ι → L := fun i => g i * (g i₀)⁻¹ with hhdef
    have hhM : ∀ i, h i ∈ M := fun i => M.mul_mem (hg i) (M.inv_mem (hg i₀))
    have hh0 : h i₀ = 1 := by simp [hhdef, hi₀]
    have hhs : ∑ i, h i * y i = 0 := by
      have : ∑ i, h i * y i = (g i₀)⁻¹ * ∑ i, g i * y i := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; simp only [hhdef]; ring
      rw [this, hs, mul_zero]
    -- differentiate
    have hd : ∑ i, (h i)′ * y i = 0 := by
      have : (∑ i, h i * y i)′ = ∑ i, (h i)′ * y i := by
        rw [map_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Derivation.leibniz, hy i, smul_zero, zero_add, smul_eq_mul, mul_comm]
      rw [← this, hhs, map_zero]
    -- the derivative has smaller support
    have hsupp : (univ.filter (fun i => (h i)′ ≠ 0)).card ≤ n := by
      have hsub : univ.filter (fun i => (h i)′ ≠ 0) ⊆ (univ.filter (fun i => g i ≠ 0)).erase i₀ := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        refine mem_erase.mpr ⟨fun he => ?_, ?_⟩
        · subst he; rw [hh0, Derivation.map_one_eq_zero] at hi; exact hi rfl
        · simp only [mem_filter, mem_univ, true_and]
          intro hg0; apply hi; simp [hhdef, hg0]
      have hmem : i₀ ∈ univ.filter (fun i => g i ≠ 0) := by simp [hi₀]
      calc (univ.filter (fun i => (h i)′ ≠ 0)).card
          ≤ ((univ.filter (fun i => g i ≠ 0)).erase i₀).card := card_le_card hsub
        _ = (univ.filter (fun i => g i ≠ 0)).card - 1 := card_erase_of_mem hmem
        _ ≤ n := by omega
    have hd0 := ih (fun i => (h i)′) hsupp (fun i => hM _ (hhM i)) hd
    -- so `h` has constant entries in `M`, hence in `Kc`
    have hK : ∀ i, h i ∈ Kc := fun i => hKc _ (hhM i) (hd0 i)
    have := hli h hK hhs i₀
    rw [hh0] at this
    exact one_ne_zero this

end Kolchin

end Risch.S2b

namespace Risch.S2b

open scoped Differential
open Polynomial Finset

section Span

variable {F₀ F : Type*} [Field F₀] [Field F] [Algebra F₀ F]

/-- A power `x^a` lies in the span of `x^i`, `i < d`, when `x^d ∈ F₀`. -/
theorem pow_mem_span_pow (x : F) (d : ℕ) (hd : 0 < d) (w : F₀) (hx : x ^ d = algebraMap F₀ F w) :
    ∀ a : ℕ, x ^ a ∈ Submodule.span F₀ (Set.range fun i : Fin d => x ^ (i : ℕ)) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases ha : a < d
    · exact Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
    · have : x ^ a = w • x ^ (a - d) := by
        rw [Algebra.smul_def, ← hx, ← pow_add]; congr 1; omega
      rw [this]
      exact Submodule.smul_mem _ _ (ih _ (by omega))

/-- **Spanning.** Every element of `F₀⟮x⟯` is an `F₀`-combination of `x^i`, `i < d`, when
`x^d ∈ F₀` (`d > 0`). -/
theorem mem_span_pow_of_mem_adjoin (x : F) (d : ℕ) (hd : 0 < d) (w : F₀)
    (hx : x ^ d = algebraMap F₀ F w) {y : F} (hy : y ∈ IntermediateField.adjoin F₀ {x}) :
    y ∈ Submodule.span F₀ (Set.range fun i : Fin d => x ^ (i : ℕ)) := by
  have hint : IsIntegral F₀ x := ⟨X ^ d - C w, monic_X_pow_sub_C w hd.ne', by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hx, sub_self]⟩
  have hy' : y ∈ (IntermediateField.adjoin F₀ {x}).toSubalgebra := hy
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨P, rfl⟩ := hy'
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (pow_mem_span_pow x d hd w hx a)

end Span

section Cyc

variable {F₀ F : Type*} [Field F₀] [Field F] [Algebra F₀ F]

/-- The index `(q, r) ↦ r + p·q`, `Fin m × Fin p ≃ Fin (p·m)`. -/
def idxPM (p m : ℕ) : Fin m × Fin p ≃ Fin (p * m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m p))

theorem idxPM_val (p m : ℕ) (x : Fin m × Fin p) : (idxPM p m x : ℕ) = x.2 + p * x.1 := by
  simp [idxPM, finProdFinEquiv_apply_val]

theorem sum_idxPM {M : Type*} [AddCommMonoid M] (p m : ℕ) (G : Fin (p * m) → M) :
    ∑ i, G i = ∑ r : Fin p, ∑ q : Fin m, G (idxPM p m (q, r)) := by
  rw [← Fintype.sum_equiv (idxPM p m) (fun x => G (idxPM p m x)) G (fun x => rfl),
    Fintype.sum_prod_type, Finset.sum_comm]

/-- **Independence over `E = F₀⟮θ^p⟯`** of `θ^r`, `r < p`, from independence of `θ^i`, `i < p·m`,
over `F₀` (with `θ^{p·m} ∈ F₀`). -/
theorem linIndep_pow_over_adjoin (θ : F) (p m : ℕ) (hm : 0 < m) (w : F₀)
    (hθ : θ ^ (p * m) = algebraMap F₀ F w)
    (hli : LinearIndependent F₀ (fun i : Fin (p * m) => θ ^ (i : ℕ))) :
    LinearIndependent (IntermediateField.adjoin F₀ {θ ^ p}) (fun r : Fin p => θ ^ (r : ℕ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc r₀
  have hδ : (θ ^ p) ^ m = algebraMap F₀ F w := by rw [← pow_mul]; exact hθ
  have hspan : ∀ r, ∃ a : Fin m → F₀, ∑ q, a q • (θ ^ p) ^ (q : ℕ) = (c r : F) := fun r =>
    (Submodule.mem_span_range_iff_exists_fun F₀).mp
      (mem_span_pow_of_mem_adjoin (θ ^ p) m hm w hδ (c r).2)
  choose a ha using hspan
  have hsum : ∑ i : Fin (p * m), (fun i => a ((idxPM p m).symm i).2 ((idxPM p m).symm i).1) i •
      θ ^ (i : ℕ) = 0 := by
    rw [sum_idxPM]
    simp only [Equiv.symm_apply_apply]
    rw [← hc]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, ← ha r, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [idxPM_val, Algebra.smul_def, Algebra.smul_def, mul_assoc, ← pow_mul, ← pow_add, add_comm]
  have h0 := Fintype.linearIndependent_iff.mp hli _ hsum
  apply Subtype.ext
  rw [← ha r₀]
  refine (Finset.sum_eq_zero fun q _ => ?_).trans (ZeroMemClass.coe_zero _).symm
  have := h0 (idxPM p m (q, r₀))
  simp only [Equiv.symm_apply_apply] at this
  rw [this, zero_smul]

/-- **No `p`-th root of `θ^p` in `E = F₀⟮θ^p⟯`** (`p` prime), from independence of `θ^r`, `r < p`,
over `E`: the minimal polynomial of `θ` over `E` divides `X^p − θ^p` and has degree `≥ p`. -/
theorem no_root_of_linIndep {E : Type*} [Field E] [Algebra E F] (θ : F) (p : ℕ) (hp : p.Prime)
    (δ : E) (hδ : θ ^ p = algebraMap E F δ)
    (hli : LinearIndependent E (fun r : Fin p => θ ^ (r : ℕ))) : ∀ b : E, b ^ p ≠ δ := by
  classical
  have hint : IsIntegral E θ := ⟨X ^ p - C δ, monic_X_pow_sub_C δ hp.ne_zero, by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hδ, sub_self]⟩
  have hdvd : minpoly E θ ∣ X ^ p - C δ := minpoly.dvd E θ (by
    rw [map_sub, map_pow, aeval_X, aeval_C, hδ, sub_self])
  have hdeg : p ≤ (minpoly E θ).natDegree := by
    by_contra hlt
    push Not at hlt
    have h0 : aeval θ (minpoly E θ) = 0 := minpoly.aeval E θ
    rw [aeval_eq_sum_range' hlt] at h0
    have hz := Fintype.linearIndependent_iff.mp hli (fun r => (minpoly E θ).coeff r) (by
      rw [← h0, Finset.sum_range])
    apply minpoly.ne_zero hint
    ext i
    by_cases hi : i < p
    · exact hz ⟨i, hi⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_zero]
  have heq : X ^ p - C δ = minpoly E θ :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (monic_X_pow_sub_C δ hp.ne_zero) hdvd
      (by rw [natDegree_X_pow_sub_C]; exact hdeg)
  have hirr : Irreducible (X ^ p - C δ) := heq ▸ minpoly.irreducible hint
  exact (X_pow_sub_C_irreducible_iff_of_prime hp).mp hirr

end Cyc

section CycElem

/-- **One cyclic generator (C-S5 for any order `n`).** Over a differential field `F₀`, a constant
`θ ∈ F` (`F` finite over `F₀`) with `θⁿ ∈ F₀` and `1, θ, …, θⁿ⁻¹` linearly independent over `F₀`:
`Σ θⁱ·fᵢ` has an elementary integral (new constants allowed) iff every `fᵢ` does. By strong
induction on `n`: for a prime `p ∣ n`, C-S5 at the top step `F₀⟮θ^p⟯ ⊂ F` (`no_root_of_linIndep`),
then the induction hypothesis over `F₀ ⊂ F₀⟮θ^p⟯`. -/
theorem kummer_cyc_elem_iff : ∀ (n : ℕ), 0 < n → ∀ {F₀ F : Type} [Field F₀] [CharZero F₀]
    [Differential F₀] [Field F] [Differential F] [Algebra F₀ F] [DifferentialAlgebra F₀ F]
    [FiniteDimensional F₀ F] (θ : F) (w : F₀), θ ^ n = algebraMap F₀ F w → θ′ = 0 →
    LinearIndependent F₀ (fun i : Fin n => θ ^ (i : ℕ)) → ∀ fs : Fin n → F₀,
    (HasElementaryIntegralAnyConstants F (∑ i : Fin n, θ ^ (i : ℕ) * algebraMap F₀ F (fs i)) ↔
      ∀ i, HasElementaryIntegralAnyConstants F₀ (fs i)) := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih hn F₀ F _ _ _ _ _ _ _ _ θ w hθ hθ' hli fs
  by_cases h1 : n = 1
  · subst h1
    simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul]
    constructor
    · intro h i
      obtain ⟨TF⟩ := nonempty_tower_of_finite F₀ F
      rw [Subsingleton.elim i 0]
      exact anyConstants_descend TF h
    · intro h
      exact anyConstants_map (algebraMap F₀ F)
        (fun x => (DifferentialAlgebra.deriv_algebraMap x).symm) (h 0)
  obtain ⟨p, m, hp, hm0, hmn, rfl⟩ : ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ m < n ∧ n = p * m := by
    have hp : n.minFac.Prime := Nat.minFac_prime h1
    have hnpm : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
    have hp2 : 2 ≤ n.minFac := hp.two_le
    have hm0 : 0 < n / n.minFac := by
      rcases Nat.eq_zero_or_pos (n / n.minFac) with h0 | h0
      · rw [h0, mul_zero] at hnpm; omega
      · exact h0
    refine ⟨n.minFac, n / n.minFac, hp, hm0, ?_, hnpm⟩
    calc n / n.minFac < 2 * (n / n.minFac) := by omega
      _ ≤ n.minFac * (n / n.minFac) := Nat.mul_le_mul_right _ hp2
      _ = n := hnpm.symm
  -- the intermediate field `E = F₀⟮θ^p⟯`
  set E := IntermediateField.adjoin F₀ {θ ^ p} with hEdef
  have hδE : θ ^ p ∈ E := IntermediateField.subset_adjoin F₀ _ rfl
  set δ : E := ⟨θ ^ p, hδE⟩ with hδdef
  have hδF : algebraMap E F δ = θ ^ p := rfl
  have hδm : δ ^ m = algebraMap F₀ E w := by
    apply Subtype.ext
    change (θ ^ p) ^ m = algebraMap F₀ F w
    rw [← pow_mul]; exact hθ
  have hδ' : δ′ = 0 := by
    apply (algebraMap E F).injective
    rw [← DifferentialAlgebra.deriv_algebraMap, hδF, map_zero]
    simp [Derivation.leibniz_pow, hθ']
  -- independence of `δ^q` over `F₀`, inside `E`
  have hliE : LinearIndependent F₀ (fun q : Fin m => δ ^ (q : ℕ)) := by
    apply LinearIndependent.of_comp (E.val.toLinearMap.restrictScalars F₀)
    have := hli.comp (fun q : Fin m => (⟨p * q, Nat.mul_lt_mul_of_pos_left q.isLt hp.pos⟩ :
      Fin (p * m))) (fun a b hab => by
        simp only [Fin.mk.injEq] at hab
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos hab))
    convert this using 1
    funext q
    simp [δ, pow_mul]
  -- independence of `θ^r` over `E`, and no `p`-th root of `δ` in `E`
  have hliθ := linIndep_pow_over_adjoin θ p m hm0 w hθ hli
  have hirr := no_root_of_linIndep θ p hp δ hδF.symm hliθ
  -- the parts over `E`
  set g : Fin p → E := fun r => ∑ q : Fin m, δ ^ (q : ℕ) * algebraMap F₀ E (fs (idxPM p m (q, r)))
    with hgdef
  have hsplit : ∑ i : Fin (p * m), θ ^ (i : ℕ) * algebraMap F₀ F (fs i) =
      ∑ r : Fin p, θ ^ (r : ℕ) * algebraMap E F (g r) := by
    rw [sum_idxPM]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hgdef, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, map_pow, hδF, ← IsScalarTower.algebraMap_apply, idxPM_val, ← mul_assoc,
      ← pow_mul, ← pow_add, add_comm]
  rw [hsplit, kummer_elem_iff p hp δ hδ' hirr θ hδF.symm hθ' g]
  constructor
  · intro h i
    obtain ⟨⟨q, r⟩, rfl⟩ := (idxPM p m).surjective i
    exact (ih m hmn hm0 δ w hδm hδ' hliE (fun q => fs (idxPM p m (q, r)))).mp (h r) q
  · intro h r
    exact (ih m hmn hm0 δ w hδm hδ' hliE (fun q => fs (idxPM p m (q, r)))).mpr fun q => h _

end CycElem

section Box

/-- The radical monomial `Π θ_g^{e_g}`. -/
def radMono {F : Type*} [CommMonoid F] (θs : List F) (e : List ℕ) : F :=
  ((θs.zip e).map fun te => te.1 ^ te.2).prod

theorem radMono_cons {F : Type*} [CommMonoid F] (θ : F) (θs : List F) (i : ℕ) (e : List ℕ) :
    radMono (θ :: θs) (i :: e) = θ ^ i * radMono θs e := by
  simp [radMono]

theorem radMono_nil_left {F : Type*} [CommMonoid F] (e : List ℕ) : radMono ([] : List F) e = 1 := by
  simp [radMono]

theorem mem_boxIdx_cons {n : ℕ} {ns : List ℕ} {e : List ℕ} :
    e ∈ boxIdx (n :: ns) ↔ ∃ i < n, ∃ e' ∈ boxIdx ns, e = i :: e' := by
  simp only [boxIdx, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, e', he', rfl⟩; exact ⟨i, hi, e', he', rfl⟩
  · rintro ⟨i, hi, e', he', rfl⟩; exact ⟨i, hi, e', he', rfl⟩

theorem boxIdx_nodup : ∀ ns : List ℕ, (boxIdx ns).Nodup
  | [] => List.nodup_singleton _
  | n :: ns => by
    simp only [boxIdx]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (boxIdx_nodup ns).map (fun a b h => List.cons_injective h), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range)
    intro a b _ _ hab
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, hy⟩
    exact hab (List.cons.inj hy).1.symm

end Box

section BoxSum

open Classical in
theorem toFinset_boxIdx_cons (n : ℕ) (ns : List ℕ) :
    (boxIdx (n :: ns)).toFinset =
      (Finset.range n ×ˢ (boxIdx ns).toFinset).image (fun p => p.1 :: p.2) := by
  ext e
  simp only [List.mem_toFinset, mem_boxIdx_cons, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, hi, e', he', rfl⟩; exact ⟨i, e', ⟨hi, he'⟩, rfl⟩
  · rintro ⟨i, e', ⟨hi, he'⟩, rfl⟩; exact ⟨i, hi, e', he', rfl⟩

open Classical in
theorem sum_boxIdx_cons {M : Type*} [AddCommMonoid M] (n : ℕ) (ns : List ℕ) (g : List ℕ → M) :
    ∑ e ∈ (boxIdx (n :: ns)).toFinset, g e =
      ∑ i ∈ Finset.range n, ∑ e' ∈ (boxIdx ns).toFinset, g (i :: e') := by
  rw [toFinset_boxIdx_cons, Finset.sum_image, Finset.sum_product]
  rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
  simp only [List.cons.injEq] at h
  rw [h.1, h.2]

theorem zeros_mem_boxIdx : ∀ ns : List ℕ, (∀ n ∈ ns, 0 < n) → List.replicate ns.length 0 ∈ boxIdx ns
  | [], _ => List.mem_singleton_self _
  | n :: ns, h => by
    rw [List.length_cons, List.replicate_succ, mem_boxIdx_cons]
    exact ⟨0, h n (List.mem_cons_self ..), _,
      zeros_mem_boxIdx ns (fun m hm => h m (List.mem_cons_of_mem _ hm)), rfl⟩

theorem radMono_replicate_zero {F : Type*} [CommMonoid F] : ∀ (θs : List F) (k : ℕ),
    radMono θs (List.replicate k 0) = 1
  | [], _ => radMono_nil_left _
  | _ :: _, 0 => by simp [radMono]
  | θ :: θs, k + 1 => by
    rw [List.replicate_succ, radMono_cons, pow_zero, one_mul, radMono_replicate_zero θs k]

end BoxSum

section Gens

open Classical

/-- Linear independence over `F₀` of `v` on a finite set of exponent vectors, in sum form. -/
def LinIndepOn (F₀ : Type*) {F : Type*} [Field F₀] [Field F] [Algebra F₀ F]
    (s : Finset (List ℕ)) (v : List ℕ → F) : Prop :=
  ∀ c : List ℕ → F₀, ∑ e ∈ s, c e • v e = 0 → ∀ e ∈ s, c e = 0

/-- **Several cyclic generators (N1-S2's core, list form).** By induction on the generators: the
first generator's field `E = F₀⟮θ₁⟯`, the induction hypothesis over `E ⊂ F` for the others, and the
one-generator lemma over `F₀ ⊂ E`. -/
theorem kummer_gens_elem_iff (ns : List ℕ) : ∀ {F₀ F : Type} [Field F₀] [CharZero F₀]
    [Differential F₀] [Field F] [Differential F] [Algebra F₀ F] [DifferentialAlgebra F₀ F]
    [FiniteDimensional F₀ F] (θs : List F) (ws : List F₀), θs.length = ns.length →
    ws.length = ns.length → (∀ n ∈ ns, 0 < n) →
    (∀ i < ns.length, θs.getD i 0 ^ ns.getD i 0 = algebraMap F₀ F (ws.getD i 0)) →
    (∀ θ ∈ θs, θ′ = 0) → LinIndepOn F₀ (boxIdx ns).toFinset (radMono θs) →
    ∀ fs : List ℕ → F₀,
    (HasElementaryIntegralAnyConstants F
        (∑ e ∈ (boxIdx ns).toFinset, radMono θs e * algebraMap F₀ F (fs e)) ↔
      ∀ e ∈ boxIdx ns, HasElementaryIntegralAnyConstants F₀ (fs e)) := by
  induction ns with
  | nil =>
    intro F₀ F _ _ _ _ _ _ _ _ θs ws hθl _ _ _ _ _ fs
    rw [List.length_eq_zero_iff.mp hθl]
    have hb : (boxIdx ([] : List ℕ)).toFinset = {[]} := rfl
    rw [hb, Finset.sum_singleton, radMono_nil_left, one_mul]
    simp only [boxIdx, List.mem_singleton, forall_eq]
    constructor
    · intro h
      obtain ⟨TF⟩ := nonempty_tower_of_finite F₀ F
      exact anyConstants_descend TF h
    · intro h
      exact anyConstants_map (algebraMap F₀ F)
        (fun x => (DifferentialAlgebra.deriv_algebraMap x).symm) h
  | cons n ns ih =>
    intro F₀ F _ _ _ _ _ _ _ _ θs ws hθl hwl hpos hpow h0 hli fs
    cases θs with
    | nil => simp at hθl
    | cons θ θs' =>
    cases ws with
    | nil => simp at hwl
    | cons w ws' =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hθl hwl
    have hn : 0 < n := hpos n (List.mem_cons_self ..)
    have hpos' : ∀ m ∈ ns, 0 < m := fun m hm => hpos m (List.mem_cons_of_mem _ hm)
    have hθ : θ ^ n = algebraMap F₀ F w := hpow 0 (by simp)
    have hpow' : ∀ i < ns.length, θs'.getD i 0 ^ ns.getD i 0 = algebraMap F₀ F (ws'.getD i 0) :=
      fun i hi => hpow (i + 1) (by simp; omega)
    have hθ' : θ′ = 0 := h0 θ (List.mem_cons_self ..)
    have h0' : ∀ t ∈ θs', t′ = 0 := fun t ht => h0 t (List.mem_cons_of_mem _ ht)
    -- `E = F₀⟮θ⟯`
    set E := IntermediateField.adjoin F₀ {θ} with hEdef
    have hθE : θ ∈ E := IntermediateField.subset_adjoin F₀ _ rfl
    set θE : E := ⟨θ, hθE⟩ with hθEdef
    have hθEF : algebraMap E F θE = θ := rfl
    have hθEn : θE ^ n = algebraMap F₀ E w := by
      apply Subtype.ext; change θ ^ n = algebraMap F₀ F w; exact hθ
    have hθE' : θE′ = 0 := by
      apply (algebraMap E F).injective
      rw [← DifferentialAlgebra.deriv_algebraMap, hθEF, map_zero, hθ']
    set z := List.replicate ns.length 0 with hzdef
    have hz : z ∈ boxIdx ns := zeros_mem_boxIdx ns hpos'
    have hmz : radMono θs' z = 1 := radMono_replicate_zero θs' _
    -- (A) the powers of `θ` are independent over `F₀`
    have hliθE : LinearIndependent F₀ (fun i : Fin n => θE ^ (i : ℕ)) := by
      apply LinearIndependent.of_comp (E.val.toLinearMap.restrictScalars F₀)
      rw [Fintype.linearIndependent_iff]
      intro c' hc' i
      have hc'' : ∑ i : Fin n, c' i • θ ^ (i : ℕ) = 0 := by simpa using hc'
      set cN : ℕ → F₀ := fun i => if h : i < n then c' ⟨i, h⟩ else 0 with hcN
      set c : List ℕ → F₀ := fun e => if e.tail = z then cN e.headI else 0 with hc
      have hsum : ∑ e ∈ (boxIdx (n :: ns)).toFinset, c e • radMono (θ :: θs') e = 0 := by
        rw [sum_boxIdx_cons]
        have hin : ∀ j ∈ Finset.range n, ∑ e' ∈ (boxIdx ns).toFinset,
            c (j :: e') • radMono (θ :: θs') (j :: e') = cN j • θ ^ j := by
          intro j _
          rw [Finset.sum_eq_single z]
          · simp only [hc, List.tail_cons, List.headI_cons, if_true, radMono_cons, hmz, mul_one]
          · intro b _ hb
            simp only [hc, List.tail_cons, hb, if_false, zero_smul]
          · intro hz'; exact absurd (List.mem_toFinset.mpr hz) hz'
        rw [Finset.sum_congr rfl hin, ← Fin.sum_univ_eq_sum_range (fun j => cN j • θ ^ j)]
        rw [← hc'']
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hcN, j.isLt, dite_true, Fin.eta]
      have := hli c hsum (i :: z) (List.mem_toFinset.mpr (mem_boxIdx_cons.mpr ⟨i, i.isLt, z, hz, rfl⟩))
      simp only [hc, hcN, List.tail_cons, List.headI_cons, if_true] at this
      have key : (if h : (i : ℕ) < n then c' ⟨i, h⟩ else 0) = c' i := by simp
      rw [← key]
      convert this using 2
      simp [i.isLt]
    -- (B) the other monomials are independent over `E`
    have hliE : LinIndepOn E (boxIdx ns).toFinset (radMono θs') := by
      intro cE hcE e' he'
      have hspan : ∀ e', ∃ a : Fin n → F₀, ∑ i, a i • θ ^ (i : ℕ) = (cE e' : F) := fun e' =>
        (Submodule.mem_span_range_iff_exists_fun F₀).mp
          (mem_span_pow_of_mem_adjoin θ n hn w hθ (cE e').2)
      choose a ha using hspan
      set aN : List ℕ → ℕ → F₀ := fun e j => if h : j < n then a e ⟨j, h⟩ else 0 with haN
      have ha' : ∀ e', ∑ j ∈ Finset.range n, aN e' j • θ ^ j = (cE e' : F) := by
        intro e'
        rw [← ha e', ← Fin.sum_univ_eq_sum_range (fun j => aN e' j • θ ^ j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [haN, j.isLt, dite_true, Fin.eta]
      set c : List ℕ → F₀ := fun e => aN e.tail e.headI with hc
      have hsum : ∑ e ∈ (boxIdx (n :: ns)).toFinset, c e • radMono (θ :: θs') e = 0 := by
        rw [sum_boxIdx_cons, Finset.sum_comm]
        have hcE' : ∑ e'' ∈ (boxIdx ns).toFinset, (cE e'' : F) * radMono θs' e'' = 0 := by
          rw [← hcE]
          refine Finset.sum_congr rfl fun e'' _ => ?_
          rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        rw [← hcE']
        refine Finset.sum_congr rfl fun e'' _ => ?_
        rw [← ha' e'', Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hc, List.tail_cons, List.headI_cons, radMono_cons, Algebra.smul_def, mul_assoc]
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero, ← ha' e']
      refine Finset.sum_eq_zero fun j hj => ?_
      have := hli c hsum (j :: e') (List.mem_toFinset.mpr
        (mem_boxIdx_cons.mpr ⟨j, Finset.mem_range.mp hj, e', List.mem_toFinset.mp he', rfl⟩))
      simp only [hc, List.tail_cons, List.headI_cons] at this
      rw [this, zero_smul]
    -- (C) the decomposition
    set h : List ℕ → E := fun e' =>
      ∑ i : Fin n, θE ^ (i : ℕ) * algebraMap F₀ E (fs (i :: e')) with hhdef
    have hdec : ∑ e ∈ (boxIdx (n :: ns)).toFinset, radMono (θ :: θs') e * algebraMap F₀ F (fs e) =
        ∑ e' ∈ (boxIdx ns).toFinset, radMono θs' e' * algebraMap E F (h e') := by
      rw [sum_boxIdx_cons, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e' _ => ?_
      simp only [hhdef]
      rw [Fin.sum_univ_eq_sum_range (fun j => θE ^ j * algebraMap F₀ E (fs (j :: e'))),
        map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [radMono_cons, map_mul, map_pow, hθEF, ← IsScalarTower.algebraMap_apply]
      ring
    -- (D) the induction hypothesis over `E ⊂ F`, (E) the one-generator lemma over `F₀ ⊂ E`
    rw [hdec, ih θs' (ws'.map (algebraMap F₀ E)) hθl (by simp [hwl]) hpos'
      (fun i hi => by
        rw [hpow' i hi, IsScalarTower.algebraMap_apply F₀ E F]
        congr 1
        by_cases hi' : i < ws'.length
        · simp [List.getD_eq_getElem?_getD, hi']
        · simp [List.getD_eq_getElem?_getD, hi'])
      h0' hliE h]
    constructor
    · intro hh e he
      obtain ⟨i, hi, e', he', rfl⟩ := mem_boxIdx_cons.mp he
      exact (kummer_cyc_elem_iff n hn θE w hθEn hθE' hliθE (fun i => fs (i :: e'))).mp
        (hh e' he') ⟨i, hi⟩
    · intro hh e' he'
      exact (kummer_cyc_elem_iff n hn θE w hθEn hθE' hliθE (fun i => fs (i :: e'))).mpr
        fun i => hh _ (mem_boxIdx_cons.mpr ⟨i, i.isLt, e', he', rfl⟩)

end Gens

section Signed

open Classical

theorem mem_boxIdx_length : ∀ {ns : List ℕ} {e : List ℕ}, e ∈ boxIdx ns → e.length = ns.length
  | [], e, he => by simp [boxIdx] at he; subst he; rfl
  | n :: ns, e, he => by
    obtain ⟨i, -, e', he', rfl⟩ := mem_boxIdx_cons.mp he
    simp [mem_boxIdx_length he']

/-- The signed monomial (over `List.finRange`) is `radMono` of `List.ofFn θ`. -/
theorem finRange_mono_eq {F : Type*} [CommMonoid F] : ∀ (e : List ℕ) {k : ℕ} (θ : Fin k → F),
    e.length = k → ((List.finRange k).map fun g => θ g ^ e.getD g 0).prod = radMono (List.ofFn θ) e
  | [], k, θ, he => by subst he; simp [radMono]
  | a :: e, 0, θ, he => by simp at he
  | a :: e, k + 1, θ, he => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.ofFn_succ, radMono_cons,
      List.map_map]
    congr 1
    have := finRange_mono_eq e (fun g => θ g.succ) (by simpa using he)
    rw [← this]
    congr 1

/-- **N1-S2 (C-S5 for a tower of radicals; signed off 2026-12-11).** Over a differential field `F₀`
with constants `θ_g ∈ F`, `θ_g^{n_g} = w_g ∈ F₀`, whose monomials `θ^e` (`e ∈ Π [0, n_g)`) are
linearly independent over `F₀`: `f = Σ_e θ^e·f_e` has an elementary integral (new constants allowed)
iff every `f_e` does. -/
theorem kummer_tower_elem_iff {F₀ : Type} [Field F₀] [CharZero F₀] [Differential F₀]
    {F : Type} [Field F] [Differential F] [Algebra F₀ F] [DifferentialAlgebra F₀ F]
    [FiniteDimensional F₀ F] (ns : List ℕ) (hns : ∀ n ∈ ns, 2 ≤ n) (θ : Fin ns.length → F)
    (w : Fin ns.length → F₀) (hθ : ∀ g, θ g ^ ns.get g = algebraMap F₀ F (w g))
    (hθ' : ∀ g, (θ g)′ = 0)
    (hli : LinearIndependent F₀ (fun e : {e // e ∈ boxIdx ns} =>
      ((List.finRange ns.length).map fun g => θ g ^ e.1.getD g 0).prod))
    (fs : List ℕ → F₀) :
    HasElementaryIntegralAnyConstants F ((boxIdx ns).map (fun e =>
        ((List.finRange ns.length).map fun g => θ g ^ e.getD g 0).prod * algebraMap F₀ F (fs e))).sum ↔
      ∀ e ∈ boxIdx ns, HasElementaryIntegralAnyConstants F₀ (fs e) := by
  have hmono : ∀ e ∈ boxIdx ns, ((List.finRange ns.length).map fun g => θ g ^ e.getD g 0).prod =
      radMono (List.ofFn θ) e := fun e he => finRange_mono_eq e θ (mem_boxIdx_length he)
  have hsum : ((boxIdx ns).map (fun e =>
      ((List.finRange ns.length).map fun g => θ g ^ e.getD g 0).prod * algebraMap F₀ F (fs e))).sum =
      ∑ e ∈ (boxIdx ns).toFinset, radMono (List.ofFn θ) e * algebraMap F₀ F (fs e) := by
    rw [List.sum_toFinset _ (boxIdx_nodup ns)]
    congr 1
    refine List.map_congr_left fun e he => ?_
    rw [hmono e he]
  rw [hsum]
  refine kummer_gens_elem_iff ns (List.ofFn θ) (List.ofFn w) (by simp) (by simp)
    (fun n hn => by have := hns n hn; omega) (fun i hi => ?_) (fun t ht => ?_) ?_ fs
  · have := hθ ⟨i, hi⟩
    simp only [List.getD_eq_getElem?_getD, List.length_ofFn, hi,
      List.getElem?_eq_getElem] at this ⊢
    simpa using this
  · obtain ⟨g, rfl⟩ := List.mem_ofFn.mp ht
    exact hθ' g
  · intro c hc e he
    have hli' := Fintype.linearIndependent_iff.mp hli (fun e => c e.1) (by
      rw [← hc, ← Finset.sum_coe_sort (boxIdx ns).toFinset]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun e => (List.mem_toFinset).symm)) _ _
        (fun x => ?_)
      simp only [Equiv.subtypeEquivRight_apply_coe]
      rw [hmono x.1 x.2])
    exact hli' ⟨e, List.mem_toFinset.mp he⟩

end Signed

end Risch.S2b
