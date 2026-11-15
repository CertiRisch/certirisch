import Risch.JacK.TraceComplete
import Risch.JacK.Producer
import Risch.JacK.Remark13
import Risch.JacK.HenselSqrt
import Risch.JacK.KcheckPattern

/-!
# ADR 0027 K6 (F9): `kprod`'s witnesses pass `kcheck` at large enough precision

`kcheck_kprod`: for a valid reduced `X` of degree `1 ≤ deg u ≤ g ≤ 3`, `g < p`, good reduction,
and the disc pattern through `σ`, there is `k₀` such that at every embedding `e = (p, s, k, s_k)`
with `k ≥ k₀` agreeing with `σ`, `kcheck P e X (kprod P e X) = true`.
-/

open Polynomial Valued

namespace Risch.JacK

open Risch Risch.Tor Risch.Jac Risch.Hyp CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

section Cen

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

/-- **The producer's centres** for `ū_fin = (x − c₀)^{j₀}`. -/
lemma kprodCen_eq {ub : Poly (ZMod p)} {c0 : ZMod p} {j0 : ℕ}
    (hub : tp ub = (X - C c0) ^ j0) (hj : 1 ≤ j0) :
    ((List.range p).map fun c : ℕ => (c, multAt ((c : ℕ) : ZMod p) ub.natDegree ub)).filter
      (fun cn => decide (1 ≤ cn.2)) = [(c0.val, j0)] := by
  have hdeg : ub.natDegree = j0 := by
    rw [CPolynomial.natDegree_toPoly, hub, natDegree_pow, natDegree_X_sub_C, mul_one]
  have hmult : ∀ c : ZMod p, multAt c ub.natDegree ub = if c = c0 then j0 else 0 := by
    intro c
    have hm : rootMultiplicity c (tp ub) = if c = c0 then j0 else 0 := by
      rw [hub]
      split_ifs with h
      · rw [h, rootMultiplicity_X_sub_C_pow]
      · refine rootMultiplicity_eq_zero ?_
        rw [IsRoot, eval_pow, eval_sub, eval_X, eval_C]
        exact pow_ne_zero _ (sub_ne_zero.2 h)
    rw [multAt_spec c _ ub (by rw [hm, hdeg]; split_ifs <;> omega), hm]
  rw [List.filter_map]
  have hf : (List.range p).filter
      ((fun cn : ℕ × ℕ => decide (1 ≤ cn.2)) ∘
        fun c : ℕ => (c, multAt ((c : ℕ) : ZMod p) ub.natDegree ub)) =
      (List.range p).filter (fun c => decide (c = c0.val)) := by
    refine List.filter_congr fun c hc => ?_
    have hc' := List.mem_range.1 hc
    simp only [Function.comp_apply, hmult]
    have : ((c : ZMod p) = c0) ↔ c = c0.val := by
      constructor
      · intro h; rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt hc']
      · intro h; rw [h, ZMod.natCast_zmod_val]
    by_cases h : c = c0.val
    · rw [if_pos (this.2 h)]; simp [h]; omega
    · rw [if_neg (fun h' => h (this.1 h'))]; simp [h]
  rw [hf, List.filter_eq, List.count_eq_one_of_mem List.nodup_range
    (List.mem_range.2 (ZMod.val_lt c0))]
  simp [hmult]

lemma kprodCen_nil {ub : Poly (ZMod p)} (hub : tp ub = 1) :
    ((List.range p).map fun c : ℕ => (c, multAt ((c : ℕ) : ZMod p) ub.natDegree ub)).filter
      (fun cn => decide (1 ≤ cn.2)) = [] := by
  have hdeg : ub.natDegree = 0 := by rw [CPolynomial.natDegree_toPoly, hub, natDegree_one]
  rw [List.filter_eq_nil_iff]
  intro cn hcn
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hcn
  simp [hdeg, multAt]

end Cen

lemma exists_threshold {ι : Type*} (P : ι → ℕ → Prop) :
    ∀ L : List ι, (∀ i ∈ L, ∃ K, ∀ k, K ≤ k → P i k) → ∃ K, ∀ i ∈ L, ∀ k, K ≤ k → P i k
  | [], _ => ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | a :: L, h => by
    obtain ⟨Ka, ha⟩ := h a (List.mem_cons_self ..)
    obtain ⟨K, hK⟩ := exists_threshold P L fun i hi => h i (List.mem_cons_of_mem _ hi)
    refine ⟨max Ka K, fun i hi k hk => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ha k (le_of_max_le_left hk)
    · exact hK i hi k (le_of_max_le_right hk)

lemma qPoly_coeffs {d : ℚ} [Fact (¬ IsSquare d)] (q : Poly (QF d)) :
    qPoly d ((coeffs q).map fun z => (z.re, z.im)) = q := by
  apply CPolynomial.toPoly_injective
  refine Polynomial.ext fun j => ?_
  rw [qPoly, tp_ofList, List.map_map, ← CPolynomial.coeff_toPoly, ← coeffs_getD,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (coeffs q)[j]? with
  | none => rfl
  | some x => rfl

lemma flatMap_val {p : ℕ} [NeZero p] (l : List (ZMod p)) :
    List.flatMap (fun a : ℕ => [(a : ZMod p)]) (l.map ZMod.val) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

section Main

variable {d : ℚ} [Fact (¬ IsSquare d)] {p : ℕ} [hp : Fact (Nat.Prime p)]

local notation "𝕂" => PadicAlgCl p

theorem kcheck_kprod {P : Lvl 0} (hp2 : p ≠ 2) (σ : QF d →+* 𝕂) {X : MP (QF d)}
    (hXv : X.Valid (polyQF d P)) (hXg : X.u.natDegree ≤ genus P) (hX1 : 1 ≤ X.u.natDegree)
    (hodd : Odd (pdeg P)) (hg3 : genus P ≤ 3) (hgp : genus P < p) (hgood : GoodRed p P)
    (hpat : K1Pattern (polyCl σ (polyQF d P)) (polyCl σ X.u) (polyCl σ X.v)) :
    ∃ k0 : ℕ, ∀ (s k : ℕ) (sk : ℤ), k0 ≤ k → EmbAgrees σ ⟨p, s, k, sk⟩ (ratMP X) →
      @kcheck P d _ ⟨p, s, k, sk⟩ hp X (@kprod P d _ ⟨p, s, k, sk⟩ hp X) = true := by
  classical
  have hvalid := (valid_iff _ _).1 hXv
  set U := polyCl σ X.u with hUdef
  have hU : U.Monic := hvalid.1.map σ
  -- the chosen reduced finite part and the producer's data computed from it
  let ubs : Poly (ZMod p) := Classical.epsilon fun ub : Poly (ZMod p) =>
    (tp ub).map (zmodK (p := p)) = finRed U
  let cenS := ((List.range p).map fun c : ℕ =>
    (c, multAt ((c : ℕ) : ZMod p) ubs.natDegree ubs)).filter (fun cn => decide (1 ≤ cn.2))
  let aS := freeRes p cenS
  let MS := cenS.length + genus P
  let qS := (bezout1 ((CPolynomial.X - CPolynomial.C (((aS : ℚ)) : QF d)) ^ MS) X.u).1 % X.u
  let TS : ℕ → QF d := fun i =>
    tr X.u (X.v * wpoly cenS i * qPoly d ((coeffs qS).map fun z => (z.re, z.im)))
  let vch : ℕ → ℤ := fun i => if h : ∃ v : ℤ, ‖σ (X.u.coeff i)‖ = (p : ℝ) ^ (-v) then
    Classical.choose h else 0
  let R := List.range (X.u.natDegree + 1)
  let L : List (QF d) := R.map X.u.coeff ++
    (R.flatMap fun j => R.map fun i => X.u.coeff j * (((p : ℚ) ^ (-vch i) : ℚ) : QF d)) ++
    (List.range cenS.length).map TS
  obtain ⟨K, hK⟩ := exists_threshold (fun (z : QF d) (k : ℕ) => z.im = 0 ∨
    (1 ≤ vq p z.im + k ∧ (z ≠ 0 → ‖((z.im : ℚ) : 𝕂)‖ * (p : ℝ) ^ (-(k : ℤ)) < ‖σ z‖))) L
    (fun z _ => eventually_prec σ z)
  refine ⟨K, fun s k sk hk hag => ?_⟩
  let e : PEmb := ⟨p, s, k, sk⟩
  haveI : Fact (Nat.Prime e.p) := hp
  have hrat := ratMP_spec (X := X)
  have hagz : ∀ z : QF d, (ratMP X = true → z.im = 0) → AgreesAt σ e z := by
    intro z hz
    rcases hag with h | h
    · exact Or.inl (hz h)
    · exact Or.inr h
  have himq : ∀ (z : QF d) (q : ℚ), (z * ((q : ℚ) : QF d)).im = z.im * q := by
    intro z q; simp
  have hprecL : ∀ z ∈ L, (ratMP X = true → z.im = 0) → PrecAt e σ z := by
    intro z hz hr
    have h2 := hK z hz k hk
    unfold PrecAt
    exact ⟨hagz z hr, h2⟩
  have hprec0 : PrecAt e σ 0 := ⟨Or.inl rfl, Or.inl rfl⟩
  have hc : ∀ j, PrecAt e σ (X.u.coeff j) := by
    intro j
    by_cases hj : j ≤ X.u.natDegree
    · exact hprecL _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩))) fun h => (hrat h).1 j
    · rw [coeff_eq_zero_of_gt _ (by omega)]; exact hprec0
  have hs : ∀ j (v : ℤ), (∃ i, X.u.coeff i ≠ 0 ∧ ‖σ (X.u.coeff i)‖ = (p : ℝ) ^ (-v)) →
      PrecAt e σ (X.u.coeff j * (((p : ℚ) ^ (-v) : ℚ) : QF d)) := by
    rintro j v ⟨i, hi0, hiv⟩
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hi : i ≤ X.u.natDegree := by
      by_contra h; exact hi0 (coeff_eq_zero_of_gt _ (by omega))
    have hvi : vch i = v := by
      have hex : ∃ v : ℤ, ‖σ (X.u.coeff i)‖ = (p : ℝ) ^ (-v) := ⟨v, hiv⟩
      simp only [vch, dif_pos hex]
      have h1 := (Classical.choose_spec hex).symm.trans hiv
      have := zpow_right_injective₀ (by positivity : (0 : ℝ) < p) hp1.ne' h1
      simp only [neg_inj] at this
      exact this
    by_cases hj : j ≤ X.u.natDegree
    · rw [← hvi]
      refine hprecL _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨j, List.mem_range.2 (by omega),
          List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩⟩))) fun h => ?_
      rw [himq, (hrat h).1 j, zero_mul]
    · rw [coeff_eq_zero_of_gt _ (by omega), zero_mul]; exact hprec0
  obtain ⟨⟨j0, ub⟩, hfp⟩ := finPart_isSome (e := e) hXv.1 σ hc hs
  have hagu : ∀ j (q : ℚ), AgreesAt σ e (X.u.coeff j * (q : QF d)) := fun j q =>
    hagz _ fun h => by rw [himq, (hrat h).1 j, zero_mul]
  obtain ⟨hcard, hub⟩ := finPart_spec (e := e) hXv.1 σ hagu hfp
  have hubs : (tp ubs).map (zmodK (p := p)) = finRed U :=
    Classical.epsilon_spec (p := fun ub : Poly (ZMod p) => (tp ub).map (zmodK (p := p)) = finRed U)
      ⟨ub, hub⟩
  have hubeq : ub = ubs := CPolynomial.toPoly_injective
    (Polynomial.map_injective _ (zmodK (p := p)).injective (hub.trans hubs.symm))
  subst hubeq
  have hw : @kprod P d _ e hp X = ⟨cenS, (coeffs qS).map fun z => (z.re, z.im),
      (coeffs (bezout1 (pbarPoly p P) (CPolynomial.derivative (pbarPoly p P))).1).map ZMod.val,
      (coeffs (bezout1 (pbarPoly p P) (CPolynomial.derivative (pbarPoly p P))).2).map ZMod.val⟩ := by
    simp only [kprod, hfp, Option.map_some, Option.getD_some]
    rfl
  -- facts over `𝕂`
  obtain ⟨hpint, hlc, -, hsqP⟩ := hgood
  have hpint' : ∀ k', pInt p (pcoeff P k') = true := hpint
  have hF : IntPoly (polyCl σ (polyQF d P)) := intPoly_F (e := e) σ hpint'
  obtain ⟨jg, hjg⟩ := hodd
  have hgdef : genus P = jg := by rw [genus, hjg]; omega
  have hFdeg : (polyCl σ (polyQF d P)).natDegree ≤ 2 * genus P + 1 :=
    (natDegree_F (e := e) σ P).trans (by omega)
  have hroot : ∀ α ∈ U.roots, (polyCl σ X.v).eval α ^ 2 = (polyCl σ (polyQF d P)).eval α := by
    intro α hα
    have hd := Polynomial.map_dvd σ hvalid.2.2
    rw [Polynomial.map_sub, Polynomial.map_pow] at hd
    have h0 := eval_eq_zero_of_dvd_of_eval_eq_zero hd (eval_root (e := e) σ hvalid.1 hα)
    rw [eval_sub, eval_pow] at h0
    exact (sub_eq_zero.1 h0).symm
  have hUdeg : U.natDegree = X.u.natDegree := by
    rw [hUdef, polyCl, hvalid.1.natDegree_map, CPolynomial.natDegree_toPoly]
  have hfr : (finRoots U).card ≤ 3 :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans
      ((card_roots' U).trans (by rw [hUdeg]; omega))
  have hfrg : (finRoots U).card ≤ genus P :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans
      ((card_roots' U).trans (by rw [hUdeg]; omega))
  obtain ⟨ξ, hξ⟩ := finRed_eq_pow hp2 hpat hF hroot hfr
  rw [hcard] at hξ hfr hfrg
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le; omega
  have hinjz : Function.Injective (zmodK (p := p)) := (zmodK (p := p)).injective
  obtain ⟨c0, hform⟩ : ∃ c0 : ZMod p, (j0 = 0 ∧ cenS = [] ∧ tp ubs = 1) ∨
      (1 ≤ j0 ∧ cenS = [(c0.val, j0)] ∧ tp ubs = (Polynomial.X - C c0) ^ j0 ∧ zmodK c0 = ξ) := by
    rcases Nat.eq_zero_or_pos j0 with h0 | h1
    · have h1 : tp ubs = 1 := Polynomial.map_injective _ hinjz (by
        rw [hubs, hξ, h0, pow_zero, Polynomial.map_one])
      exact ⟨0, Or.inl ⟨h0, kprodCen_nil h1, h1⟩⟩
    · obtain ⟨c0, hc0⟩ := rational_centre (hubs.trans hξ) h1 (by omega)
      have h2 : tp ubs = (Polynomial.X - C c0) ^ j0 := Polynomial.map_injective _ hinjz (by
        rw [hubs, hξ, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, hc0])
      exact ⟨c0, Or.inr ⟨h1, kprodCen_eq h2 h1, h2, hc0⟩⟩
  have hlen : cenS.length < p := by
    rcases hform with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> simp <;> omega
  -- `u(a) ≠ 0`
  have hua : (tp X.u).eval ((aS : ℚ) : QF d) ≠ 0 := by
    intro h0
    have hσa : ((aS : ℕ) : 𝕂) = σ (((aS : ℚ)) : QF d) := by rw [map_ratCast]; push_cast; rfl
    have hrootU : ((aS : ℕ) : 𝕂) ∈ U.roots := by
      rw [mem_roots hU.ne_zero, IsRoot, hUdef, polyCl, eval_map, hσa, eval₂_at_apply, h0,
        map_zero]
    have hfin : ((aS : ℕ) : 𝕂) ∈ finRoots U :=
      Multiset.mem_filter.2 ⟨hrootU, norm_natCast_le _⟩
    have hred : rd ((aS : ℕ) : 𝕂) ∈ (finRed U).roots := by
      rw [finRed_roots]; exact Multiset.mem_map_of_mem _ hfin
    rw [← hubs, mem_roots (by rw [hubs]; exact (finRed_monic U).ne_zero), IsRoot, rd_natCast,
      ← map_natCast (zmodK (p := p)), eval_map, eval₂_at_apply, map_eq_zero_iff _ hinjz] at hred
    rcases hform with ⟨-, -, h1⟩ | ⟨hj1, hc, h2, -⟩
    · rw [h1, eval_one] at hred; exact one_ne_zero hred
    · rw [h2, eval_pow, eval_sub, eval_X, eval_C] at hred
      have hac : ((aS : ℕ) : ZMod p) = c0 := sub_eq_zero.1 (pow_eq_zero_iff (by omega)|>.1 hred)
      have := freeRes_spec cenS hlen (c0.val, j0) (by rw [hc]; simp)
      exact this (by rw [ZMod.natCast_zmod_val]; exact hac)
  -- the Bézout witness
  have hbezS : ((CPolynomial.X - CPolynomial.C (((aS : ℚ)) : QF d)) ^ MS * qS) % X.u = 1 := by
    set A := (CPolynomial.X - CPolynomial.C (((aS : ℚ)) : QF d)) ^ MS
    have htA : tp A = (Polynomial.X - C (((aS : ℚ)) : QF d)) ^ MS := by
      simp only [A, CPolynomial.toPoly_pow, CPolynomial.toPoly_sub, CPolynomial.X_toPoly,
        CPolynomial.C_toPoly]
    have hcop : IsCoprime (tp A) (tp X.u) := by
      rw [htA]
      refine IsCoprime.pow_left ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.2 ?_)
      rw [dvd_iff_isRoot]; exact hua
    have hb := bezout1_spec hcop
    set sb := (bezout1 A X.u).1
    set tb := (bezout1 A X.u).2
    apply CPolynomial.toPoly_injective
    have hum := hvalid.1
    rw [tp_mod_monic _ _ hum, mod_monic_eq _ _ hum, CPolynomial.toPoly_one, CPolynomial.toPoly_mul,
      tp_mod_monic _ _ hum, mod_monic_eq _ _ hum]
    have hdeg1 : (1 : (QF d)[X]).degree < (tp X.u).degree := by
      rw [degree_one]
      refine natDegree_pos_iff_degree_pos.1 ?_
      rw [← CPolynomial.natDegree_toPoly]; omega
    rw [show (1 : (QF d)[X]) = 1 %ₘ tp X.u from ((modByMonic_eq_self_iff hum).2 hdeg1).symm]
    refine modByMonic_eq_of_dvd_sub hum ⟨-tp tb - tp A * (tp sb /ₘ tp X.u), ?_⟩
    rw [modByMonic_eq_sub_mul_div]
    linear_combination hb
  rw [hw]
  unfold kcheck
  have hfp' : finPart ⟨p, s, k, sk⟩ X.u = some (j0, ubs) := hfp
  simp only [hfp', qPoly_coeffs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, hX1⟩, hgp⟩, ?_⟩, hlc⟩, ?_⟩, ?_⟩, ?_⟩, hbezS⟩, ?_⟩
  · -- validity and reducedness
    simp only [validRed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true]
    have hPd : CPolynomial.natDegree (polyQF d P) = pdeg P := by
      rw [CPolynomial.natDegree_toPoly, natDegree_tp_polyQF]
    rw [hPd]
    exact ⟨⟨⟨⟨⟨jg, hjg⟩, hXv.1⟩, by rw [genus] at hXg; exact hXg⟩, hXv.2.1⟩, hXv.2.2⟩
  · exact fun x _ => hpint' x
  · -- the squarefree witness
    have key : ∀ q : Poly (ZMod p),
        ofList ((List.map ZMod.val (coeffs q)).map fun n : ℕ => (n : ZMod p)) = q := fun q =>
      CPolynomial.toPoly_injective
        (tp_ofList_map_coeffs ZMod.val (fun n : ℕ => (n : ZMod p)) ZMod.natCast_zmod_val q)
    set b := bezout1 (pbarPoly p P) (CPolynomial.derivative (pbarPoly p P))
    have hgoal : ofList ((List.map ZMod.val (coeffs b.1)).map fun n : ℕ => (n : ZMod p)) *
        pbarPoly p P + ofList ((List.map ZMod.val (coeffs b.2)).map fun n : ℕ => (n : ZMod p)) *
        CPolynomial.derivative (pbarPoly p P) = 1 := by
      rw [key, key]
      apply CPolynomial.toPoly_injective
      rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
        CPolynomial.toPoly_one]
      refine bezout1_spec ?_
      rw [CPolynomial.derivative_toPoly, ← Polynomial.separable_def]
      exact PerfectField.separable_iff_squarefree.2 hsqP
    convert hgoal using 3 <;> simp [flatMap_val]
  · -- the centres
    rcases hform with ⟨h0, hc, h1⟩ | ⟨hj1, hc, h2, -⟩
    · rw [hc]
      refine ⟨⟨⟨by simp, List.nodup_nil⟩, ?_⟩, by simp [h0]⟩
      exact CPolynomial.toPoly_injective (by rw [h1, List.foldl_nil, CPolynomial.toPoly_one])
    · rw [hc]
      refine ⟨⟨⟨by simpa using hj1, List.nodup_singleton _⟩, ?_⟩, by simp⟩
      apply CPolynomial.toPoly_injective
      simp only [List.foldl_cons, List.foldl_nil, one_mul, CPolynomial.toPoly_pow,
        CPolynomial.toPoly_sub, CPolynomial.X_toPoly, CPolynomial.C_toPoly, h2,
        ZMod.natCast_zmod_val]
  · -- Weierstrass centres are even
    rcases hform with ⟨-, hc, -⟩ | ⟨hj1, hc, h2, hc0⟩
    · rw [hc]; simp
    · rw [hc]
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      by_cases hW : CPolynomial.eval ((c0.val : ℕ) : ZMod p) (pbarPoly p P) = 0
      · right
        set c : 𝕂 := ((c0.val : ℕ) : 𝕂)
        have hc1 : ‖c‖ ≤ 1 := norm_natCast_le _
        have hrdc : rd c = ξ := by
          rw [rd_natCast, ← hc0, ← map_natCast (zmodK (p := p)), ZMod.natCast_zmod_val]
        have hW' : (tp (pbarPoly p P)).eval c0 = 0 := by
          rw [← CPolynomial.eval_toPoly]; rwa [ZMod.natCast_zmod_val] at hW
        obtain ⟨yc, hyc⟩ := IsAlgClosed.exists_pow_nat_eq ((polyCl σ (polyQF d P)).eval c) two_pos
        have hy1 : ‖yc‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
          (by rw [← norm_pow, hyc]; exact norm_eval_le_one hF hc1)
        have hrdy : rd yc = 0 := by
          have h1 : rd yc ^ 2 = 0 := by
            rw [← rd_pow hy1, hyc, rd_eval hF hc1, redP_F (e := e) σ hpint', hrdc, ← hc0,
              eval_map, eval₂_at_apply, hW', map_zero]
          exact pow_eq_zero_iff two_ne_zero |>.1 h1
        have hlt : ‖yc‖ < 1 := (rd_eq_zero_iff hy1).1 hrdy
        obtain ⟨m, hm⟩ := (hpat c hc1 yc hyc).1 hlt
        have hall : ∀ α ∈ finRoots U, rd α = ξ := by
          intro α hα
          have h1 : rd α ∈ (finRed U).roots := by
            rw [finRed_roots]; exact Multiset.mem_map_of_mem _ hα
          rw [hξ, roots_pow, roots_X_sub_C] at h1
          exact Multiset.eq_of_mem_replicate (by rwa [Multiset.nsmul_singleton] at h1)
        have hD : (U.roots.filter fun α => ‖α - c‖ < 1) = finRoots U := by
          unfold finRoots
          refine Multiset.filter_congr fun α hα => ⟨fun h => norm_le_one_of_disc hc1 h, fun h => ?_⟩
          have hmem : α ∈ finRoots U := Multiset.mem_filter.2 ⟨hα, h⟩
          exact (rd_eq_iff h hc1).1 ((hall α hmem).trans hrdc.symm)
        have hm' : (U.roots.filter fun α => ‖α - c‖ < 1).card = m + m := by convert hm
        rw [hD, hcard] at hm'
        simp only
        omega
      · left; simpa using hW
  · -- the traces
    intro i hi
    rcases hform with ⟨-, hc, -⟩ | ⟨hj1, hc, h2, hc0⟩
    · rw [hc] at hi; simp at hi
    have hi0 : i = 0 := by rw [hc] at hi; simpa using hi
    subst hi0
    by_cases hW : CPolynomial.eval (((cenS.getD 0 (0, 0)).1 : ℕ) : ZMod p) (pbarPoly p P) = 0
    · exact Or.inl hW
    right; right
    have hq : qPoly d ((coeffs qS).map fun z => (z.re, z.im)) = qS := qPoly_coeffs qS
    set T := tr X.u (X.v * wpoly cenS 0 * qS) with hTdef
    have hTL : T ∈ L := by
      refine List.mem_append_right _ (List.mem_map.2 ⟨0, List.mem_range.2 (by rw [hc]; simp), ?_⟩)
      simp only [TS, hq]; rfl
    have hTim : ratMP X = true → T.im = 0 := fun h =>
      trace_im (e := e) σ hvalid.1 hX1 hbezS (hrat h).1 (hrat h).2 cenS 0
    have hPT := hprecL T hTL hTim
    -- `‖σ T‖ < 1`
    have hcen0 : cenS.getD 0 (0, 0) = (c0.val, j0) := by rw [hc]; rfl
    have hξc : (((c0.val : ℕ) : 𝓀[𝕂])) = ξ := by
      rw [← hc0, ← map_natCast (zmodK (p := p)), ZMod.natCast_zmod_val]
    have hlen1 : cenS.length = 1 := by rw [hc]; rfl
    have hfin : finRed U = ∏ j ∈ Finset.range cenS.length,
        (Polynomial.X - C (((cenS.getD j (0, 0)).1 : ℕ) : 𝓀[𝕂])) ^ (cenS.getD j (0, 0)).2 := by
      rw [hlen1, Finset.prod_range_one, hcen0, hξ, hξc]
    have hdist : ∀ j < cenS.length, ∀ k' < cenS.length,
        (((cenS.getD j (0, 0)).1 : ℕ) : 𝓀[𝕂]) = ((cenS.getD k' (0, 0)).1 : ℕ) → j = k' := by
      intro j hj k' hk' _; rw [hlen1] at hj hk'; omega
    have ha : ∀ j < cenS.length, ((aS : ℕ) : 𝓀[𝕂]) ≠ ((cenS.getD j (0, 0)).1 : ℕ) := by
      intro j hj h
      rw [hlen1] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      have hspec := freeRes_spec cenS hlen (c0.val, j0) (by rw [hc]; simp)
      apply hspec
      rw [hcen0] at h
      exact hinjz (by rw [map_natCast, map_natCast]; exact h)
    have hne : (redP (polyCl σ (polyQF d P))).eval
        ((((cenS.getD 0 (0, 0)).1 : ℕ) : 𝓀[𝕂])) ≠ 0 := by
      rw [redP_F (e := e) σ hpint', ← map_natCast (zmodK (p := p)), eval_map, eval₂_at_apply,
        map_ne_zero_iff _ hinjz, ← CPolynomial.eval_toPoly]
      exact hW
    have hsmall := trace_small_of_pattern (g := genus P) (a := aS) hp2 hF hFdeg hroot hfin hdist ha
      hpat (by rw [hlen1]; omega) hne
    have hσT : σ T = _ := trace_formula (e := e) σ hvalid.1 hX1 hbezS cenS 0 (v := X.v)
    rw [← hσT] at hsmall
    obtain ⟨r, hr⟩ := redEmb_isSome (e := e) σ hPT.1 hsmall.le (hPT.2.imp id fun h => h.1)
    obtain ⟨x, hx, hxr⟩ := redEmb_spec (e := e) σ hPT.1 hr
    have hr0 : r = 0 := by
      apply hinjz
      rw [← hxr, map_zero, resK_eq_zero_iff, hx]
      exact hsmall
    have hgoalT : tr X.u (X.v * List.foldl (fun acc j => acc *
        (CPolynomial.X - CPolynomial.C (((((cenS.getD j (0, 0)).1 : ℕ) : ℚ)) : QF d))) 1
        (List.filter (fun x_1 => decide (x_1 ≠ 0)) (List.range cenS.length)) * qS) = T := rfl
    rw [hgoalT]
    change (match redEmb e T with | some t => t == 0 | none => false) = true
    rw [hr, hr0]; simp

end Main

end Risch.JacK
