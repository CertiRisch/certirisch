import Risch.JacK.MumPattern
import Risch.Jac.RunSpec

/-!
# ADR 0027 K6 (F4, F6): reduced representatives over `k`, and `ordMod`'s termination

* `roots_eq_zero_of_pattern` (F4): a valid pair whose points are symmetric under `y ↦ −y` and even
  at the Weierstrass points has no points (validity makes it semi-reduced);
* `u_eq_one_of_rel`: a valid pair of degree `≤ g` that is principal (in `pattern_of_rel`'s
  relation form) is `0`.
-/

open Polynomial

namespace Risch.JacK.Mum

open Risch.Jac CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

section Pts

variable {k : Type} [Field k]

/-- The points of a Mumford pair `(u, v)`: `(α, v(α))` for each root `α` of `u`. -/
noncomputable def ptsK (u v : k[X]) : Multiset (k × k) := u.roots.map fun α => (α, v.eval α)

lemma count_ptsK [DecidableEq k] (u v : k[X]) (a b : k) :
    (ptsK u v).count (a, b) = mpDivK u v a b := by
  classical
  rw [ptsK, Multiset.count_map, mpDivK]
  split_ifs with h
  · rw [← count_roots, Multiset.count_eq_card_filter_eq]
    congr 1
    refine Multiset.filter_congr fun α _ => ?_
    constructor
    · intro e; exact (Prod.ext_iff.1 e).1
    · intro e; subst e; rw [h.2]
  · rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro α hα e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only at e1 e2
    subst e1
    exact h ⟨(mem_roots'.1 hα).2, e2.symm⟩

lemma ptsK_on_curve {P u v : k[X]} (hdvd : u ∣ P - v ^ 2) :
    ∀ s ∈ ptsK u v, s.2 ^ 2 = P.eval s.1 := by
  intro s hs
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hs
  have := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (mem_roots'.1 hα).2
  rw [eval_sub, eval_pow, sub_eq_zero] at this
  exact this.symm

/-- **F4.** A valid pair (`u ∣ P − v²`, `P` separable of odd degree) whose points are symmetric
and even at the Weierstrass points has no points. -/
theorem roots_eq_zero_of_pattern [DecidableEq k] (h2 : (2 : k) ≠ 0) {P u v : k[X]}
    (hsep : P.Separable) (hodd : Odd P.natDegree) (hu : u ≠ 0) (hdvd : u ∣ P - v ^ 2)
    (hsym : ∀ a b : k, b ^ 2 = P.eval a → (ptsK u v).count (a, b) = (ptsK u v).count (a, -b))
    (hev : ∀ a : k, P.eval a = 0 → Even ((ptsK u v).count (a, 0))) : u.roots = 0 := by
  by_contra hne
  obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hne
  have hα0 : u.eval α = 0 := (mem_roots hu).1 hα
  have hb : (v.eval α) ^ 2 = P.eval α := by
    have := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hα0
    rw [eval_sub, eval_pow, sub_eq_zero] at this
    exact this.symm
  have hpos : 0 < rootMultiplicity α u := (rootMultiplicity_pos hu).2 hα0
  by_cases hb0 : v.eval α = 0
  · have hPα : P.eval α = 0 := by rw [← hb, hb0]; ring
    have hc := hev α hPα
    rw [count_ptsK, mpDivK, if_pos ⟨hα0, hb0⟩] at hc
    have hPv : P - v ^ 2 ≠ 0 := odd_ne_sq hodd
    have hle := rootMultiplicity_le_rootMultiplicity_of_dvd hPv hdvd α
    rw [mult_wei' hsep hPα hPv, if_pos hb0] at hle
    have : rootMultiplicity α u = 1 := by omega
    rw [this] at hc
    exact Nat.not_even_one hc
  · have hs := hsym α (v.eval α) hb
    rw [count_ptsK, count_ptsK, mpDivK, mpDivK, if_pos ⟨hα0, rfl⟩,
      if_neg (fun h => hb0 (by
        have h4 : (2 : k) * v.eval α = 0 := by linear_combination h.2
        exact (mul_eq_zero.1 h4).resolve_left h2))] at hs
    omega

end Pts

section Rel

variable {K k : Type} [Field K] [DecidableEq K] [Field k] {ι : K →+* k}

/-- **A principal reduced pair is `0`** (F4 with `pattern_of_rel`). -/
theorem u_eq_one_of_rel [IsAlgClosed k] [DecidableEq k] (h2 : (2 : k) ≠ 0) {g : ℕ} {P : Poly K}
    (hP : (tp P).natDegree = 2 * g + 1) (hsep : (mapP ι P).Separable) {X : MP K} (hX : X.Valid P)
    (hXg : X.u.natDegree ≤ g) {R₁ R₂ F G n : k[X]} (hFG : F ≠ 0 ∨ G ≠ 0)
    (hrel : ∀ x y : k, y ^ 2 = (mapP ι P).eval x →
      ordAt (mapP ι P) R₁ R₂ x y + ordAt (mapP ι P) n 0 x y =
        ordAt (mapP ι P) F G x y + (mpDivK (mapP ι X.u) (mapP ι X.v) x y : ℕ∞)) :
    tp X.u = 1 := by
  obtain ⟨hXu, hXd⟩ := valid_map (ι := ι) hX
  have hPdeg : (mapP ι P).natDegree = 2 * g + 1 := by
    rw [mapP, natDegree_map_eq_of_injective ι.injective, hP]
  have hodd : Odd (mapP ι P).natDegree := by rw [hPdeg]; exact odd_two_mul_add_one g
  have hdegu : (mapP ι X.u).natDegree = X.u.natDegree := by
    rw [mapP, natDegree_map_eq_of_injective ι.injective, CPolynomial.natDegree_toPoly]
  have hcard : (ptsK (mapP ι X.u) (mapP ι X.v)).card ≤ g := by
    rw [ptsK, Multiset.card_map]
    exact (card_roots' _).trans (hdegu ▸ hXg)
  obtain ⟨hsym, hev⟩ := pattern_of_rel h2 hPdeg hsep.squarefree hFG (ptsK_on_curve hXd) hcard
    fun x y hxy => by rw [count_ptsK]; exact hrel x y hxy
  have hr := roots_eq_zero_of_pattern h2 hsep hodd hXu hXd hsym hev
  have hmon : (mapP ι X.u).Monic := by
    rw [valid_iff] at hX; exact hX.1.map ι
  have h0 : (mapP ι X.u).natDegree = 0 := by
    rw [← IsAlgClosed.card_roots_eq_natDegree, hr, Multiset.card_zero]
  have h1 : mapP ι X.u = 1 := eq_one_of_monic_natDegree_zero hmon h0
  apply Polynomial.map_injective ι ι.injective
  rw [Polynomial.map_one]; exact h1

end Rel

section Count

variable {K : Type} [Field K] [DecidableEq K]

/-- The iterates are valid and reduced. -/
lemma citer_valid {g : ℕ} {P : Poly K} (hP : (tp P).natDegree = 2 * g + 1) {D : MP K}
    (hD : D.Valid P) (m : ℕ) : (citer g P D m).Valid P ∧ (citer g P D m).u.natDegree ≤ g := by
  have e : ∀ m, citer g P D (m + 1) = cadd g P (citer g P D m) D := fun m => by
    simp only [citer, Function.iterate_succ_apply']
  have hv : ∀ m, (citer g P D m).Valid P := by
    intro m
    induction m with
    | zero => exact zero_valid P
    | succ m ih => rw [e]; exact (cadd_valid hP ih hD).1
  cases m with
  | zero =>
    refine ⟨zero_valid P, ?_⟩
    simp [citer, MP.zero]
  | succ m => rw [e]; exact cadd_valid hP (hv m) hD

/-- A code for reduced pairs: the degree of `u` and the low coefficients of `u` and `v`. -/
noncomputable def mpCode (g : ℕ) (X : MP K) : Fin (g + 1) × (Fin g → K) × (Fin g → K) :=
  (⟨min X.u.natDegree g, by omega⟩, fun i => (tp X.u).coeff i, fun i => (tp X.v).coeff i)

lemma mpCode_inj {g : ℕ} {P : Poly K} {X Y : MP K} (hX : X.Valid P) (hY : Y.Valid P)
    (hXg : X.u.natDegree ≤ g) (hYg : Y.u.natDegree ≤ g) (h : mpCode g X = mpCode g Y) : X = Y := by
  rw [valid_iff] at hX hY
  simp only [mpCode, Prod.mk.injEq, Fin.mk.injEq, funext_iff] at h
  obtain ⟨hd, hu, hv⟩ := h
  rw [min_eq_left hXg, min_eq_left hYg] at hd
  have hdX : (tp X.u).natDegree = X.u.natDegree := (CPolynomial.natDegree_toPoly _).symm
  have hdY : (tp Y.u).natDegree = Y.u.natDegree := (CPolynomial.natDegree_toPoly _).symm
  have hU : tp X.u = tp Y.u := by
    ext i
    rcases lt_trichotomy i X.u.natDegree with hi | hi | hi
    · exact hu ⟨i, by omega⟩
    · rw [show i = (tp X.u).natDegree by omega, hX.1.coeff_natDegree,
        show (tp X.u).natDegree = (tp Y.u).natDegree by omega, hY.1.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  have hvz : ∀ (Z : MP K), (tp Z.v = 0 ∨ (tp Z.v).natDegree < (tp Z.u).natDegree) →
      (tp Z.u).natDegree ≤ g → ∀ i, g ≤ i → (tp Z.v).coeff i = 0 := by
    intro Z hZ hZg i hi
    rcases hZ with h0 | hlt
    · rw [h0, coeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hV : tp X.v = tp Y.v := by
    ext i
    by_cases hi : i < g
    · exact hv ⟨i, hi⟩
    · rw [hvz X hX.2.1 (by omega) i (by omega), hvz Y hY.2.1 (by omega) i (by omega)]
  have e1 := CPolynomial.toPoly_injective hU
  have e2 := CPolynomial.toPoly_injective hV
  cases X; cases Y
  simp only at e1 e2
  rw [e1, e2]

/-- **Pigeonhole**: two of the first `(g + 1)·q^{2g} + 1` iterates coincide. -/
theorem exists_citer_eq [Fintype K] {g : ℕ} {P : Poly K} (hP : (tp P).natDegree = 2 * g + 1)
    {D : MP K} (hD : D.Valid P) :
    ∃ i j, i < j ∧ j ≤ (g + 1) * Fintype.card K ^ (2 * g) ∧ citer g P D i = citer g P D j := by
  set N := (g + 1) * Fintype.card K ^ (2 * g)
  have hc : Fintype.card (Fin (g + 1) × (Fin g → K) × (Fin g → K)) < Fintype.card (Fin (N + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, N]
    rw [two_mul, pow_add]; omega
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun n : Fin (N + 1) => mpCode g (citer g P D n)) hc
  have he' := mpCode_inj (citer_valid hP hD a).1 (citer_valid hP hD b).1 (citer_valid hP hD a).2
    (citer_valid hP hD b).2 he
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact ⟨a, b, h, by omega, he'⟩
  · exact ⟨b, a, h, by omega, he'.symm⟩

end Count

section Diff

variable {K k : Type} [Field K] [DecidableEq K] [Field k] {ι : K →+* k}

lemma ne_zero_of_ordAt_ne_top {P A B : k[X]} {a b : k} (h : ordAt P A B a b ≠ ⊤) :
    A ≠ 0 ∨ B ≠ 0 := by
  by_contra h0
  push Not at h0
  rw [h0.1, h0.2, ordAt_zero_zero] at h
  exact h rfl

/-- **The difference of two equal iterates is principal**, so `citer (j − i)` is `0`. -/
theorem citer_sub_eq_one [IsAlgClosed k] [DecidableEq k] (h2 : (2 : k) ≠ 0) {g : ℕ} {P : Poly K}
    (hP : (tp P).natDegree = 2 * g + 1) (hsep : (mapP ι P).Separable)
    (hodd : Odd (mapP ι P).natDegree) {D : MP K} (hD : D.Valid P) {i j : ℕ} (hij : i ≤ j)
    (heq : citer g P D i = citer g P D j) : (citer g P D (j - i)).u = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left]
  set Pk := mapP ι P
  obtain ⟨-, F', G', n', hn', h'⟩ := relK_citer (ι := ι) h2 hP hsep hodd hD d
  obtain ⟨-, Fi, Gi, ni, hni, hi⟩ := relK_citer (ι := ι) h2 hP hsep hodd hD i
  obtain ⟨-, Fj, Gj, nj, hnj, hj⟩ := relK_citer (ι := ι) h2 hP hsep hodd hD (i + d)
  rw [← heq] at hj
  set Y := citer g P D i
  set A₁ := mulA Pk (F'.map ι) (G'.map ι) (Fi.map ι) (Gi.map ι)
  set B₁ := mulB (F'.map ι) (G'.map ι) (Fi.map ι) (Gi.map ι)
  set Fm := mulA Pk A₁ B₁ (nj.map ι) 0
  set Gm := mulB A₁ B₁ (nj.map ι) 0
  have hFm : ∀ x y : k, y ^ 2 = Pk.eval x → ordAt Pk Fm Gm x y =
      ordAt Pk (F'.map ι) (G'.map ι) x y + ordAt Pk (Fi.map ι) (Gi.map ι) x y +
        ordAt Pk (nj.map ι) 0 x y := fun x y hxy => by
    rw [ordAt_mul h2 Pk A₁ B₁ _ 0 x y (fun _ => hxy), ordAt_mul h2 Pk _ _ _ _ x y (fun _ => hxy)]
  have hn0 : ∀ q : K[X], q ≠ 0 → ∀ x y : k, ordAt Pk (q.map ι) 0 x y ≠ ⊤ := fun q hq x y =>
    ordAt_x_ne_top ((Polynomial.map_ne_zero_iff ι.injective).2 hq)
  -- `F' + G'·y` and `Fi + Gi·y` have finite orders
  have hfin : ∀ (F G n : K[X]) (c e : ℕ), n ≠ 0 → ∀ x y : k,
      ordAt Pk (F.map ι) (G.map ι) x y + (c : ℕ∞) = ordAt Pk (n.map ι) 0 x y + (e : ℕ∞) →
      ordAt Pk (F.map ι) (G.map ι) x y ≠ ⊤ := by
    intro F G n c e hn x y h htop
    rw [htop, top_add] at h
    exact (WithTop.add_ne_top.2 ⟨hn0 n hn x y, ENat.coe_ne_top e⟩) h.symm
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (Pk.eval 0) two_pos
  have hFG : Fm ≠ 0 ∨ Gm ≠ 0 := by
    refine ne_zero_of_ordAt_ne_top (a := 0) (b := b) (P := Pk) ?_
    rw [hFm 0 b hb]
    refine WithTop.add_ne_top.2 ⟨WithTop.add_ne_top.2 ⟨?_, ?_⟩, hn0 nj hnj 0 b⟩
    · exact hfin F' G' n' _ (d * mpDivK (mapP ι D.u) (mapP ι D.v) 0 b) hn' 0 b
        (by rw [h' 0 b hb, Nat.cast_mul])
    · exact hfin Fi Gi ni _ (i * mpDivK (mapP ι D.u) (mapP ι D.v) 0 b) hni 0 b
        (by rw [hi 0 b hb, Nat.cast_mul])
  have hX' := citer_valid hP hD d
  have hu := u_eq_one_of_rel (ι := ι) h2 hP hsep hX'.1 hX'.2 (R₁ := Fj.map ι) (R₂ := Gj.map ι)
    (n := n'.map ι * ni.map ι) hFG fun x y hxy => by
      set Yc : ℕ∞ := ((mpDivK (mapP ι Y.u) (mapP ι Y.v) x y : ℕ) : ℕ∞)
      set Dc : ℕ∞ := ((mpDivK (mapP ι D.u) (mapP ι D.v) x y : ℕ) : ℕ∞)
      have hY : Yc ≠ ⊤ := ENat.coe_ne_top _
      refine ENat.add_left_injective_of_ne_top hY ?_
      simp only
      rw [hFm x y hxy, ordAt_mul_x h2 _ _ hxy]
      have e1 := h' x y hxy
      have e2 := hi x y hxy
      have e3 := hj x y hxy
      calc ordAt Pk (Fj.map ι) (Gj.map ι) x y +
              (ordAt Pk (n'.map ι) 0 x y + ordAt Pk (ni.map ι) 0 x y) + Yc
          = (ordAt Pk (Fj.map ι) (Gj.map ι) x y + Yc) + ordAt Pk (n'.map ι) 0 x y +
              ordAt Pk (ni.map ι) 0 x y := by ring
        _ = ordAt Pk (nj.map ι) 0 x y + ((i + d : ℕ) : ℕ∞) * Dc + ordAt Pk (n'.map ι) 0 x y +
              ordAt Pk (ni.map ι) 0 x y := by rw [e3]
        _ = (ordAt Pk (n'.map ι) 0 x y + (d : ℕ∞) * Dc) +
              (ordAt Pk (ni.map ι) 0 x y + (i : ℕ∞) * Dc) + ordAt Pk (nj.map ι) 0 x y := by
              push_cast; ring
        _ = (ordAt Pk (F'.map ι) (G'.map ι) x y + (mpDivK (mapP ι (citer g P D d).u) (mapP ι (citer g P D d).v) x y : ℕ∞)) +
              (ordAt Pk (Fi.map ι) (Gi.map ι) x y + Yc) + ordAt Pk (nj.map ι) 0 x y := by
              rw [e1, e2]
        _ = _ := by ring
  exact CPolynomial.toPoly_injective (hu.trans CPolynomial.toPoly_one.symm)

/-- **F6: `ordMod`'s search succeeds within `(g + 1)·q^{2g} + 1` steps** over a finite field. -/
theorem firstZero_isSome [Fintype K] [IsAlgClosed k] [DecidableEq k] (h2 : (2 : k) ≠ 0) {g : ℕ}
    {P : Poly K} (hP : (tp P).natDegree = 2 * g + 1) (hsep : (mapP ι P).Separable)
    (hodd : Odd (mapP ι P).natDegree) {D : MP K} (hD : D.Valid P) :
    (firstZero g P D ((g + 1) * Fintype.card K ^ (2 * g) + 1) 0 MP.zero).isSome := by
  classical
  obtain ⟨i, j, hij, hj, he⟩ := exists_citer_eq hP hD
  have hex : ∃ m, 0 < m ∧ (citer g P D m).u = 1 :=
    ⟨j - i, by omega, citer_sub_eq_one (ι := ι) h2 hP hsep hodd hD hij.le he⟩
  set m0 := Nat.find hex
  have hm0 := Nat.find_spec hex
  have hle : m0 ≤ j - i := Nat.find_min' hex ⟨by omega, citer_sub_eq_one (ι := ι) h2 hP hsep hodd hD hij.le he⟩
  have hz : (MP.zero : MP K) = citer g P D 0 := rfl
  rw [hz, Option.isSome_iff_exists]
  refine ⟨m0, (firstZero_spec g P D _ 0 m0).2 ⟨hm0.1, by omega, hm0.2, fun m' h1 h2' h3 => ?_⟩⟩
  exact Nat.find_min hex h2' ⟨h1, h3⟩

end Diff

end Risch.JacK.Mum
