import Risch.FF.CanonUnique
import Risch.FF.CanonBezout

/-!
# ADR 0051 route A (A2-S3): every pair has an accepted candidate

* The reduced fraction (`UniqueFactorizationMonoid.exists_reduced_factors'`), represented by well-formed
  bounded `SP`s (`exists_rep`), its sign fixed by `lint` (`lint_ne_zero`, `lint_neg`).
* The certificate's completeness (`complete`), by induction on the variable bound: Bézout to a
  nonzero constant over `ℤ[x_{<w}]` (`bezout_const`, through `Φ w`, the last variable isolated)
  gives the cofactors; the combination's meaning uses only variables `< w`
  (`varsBelow_of_den_rename`); the coefficient list stays coprime (`cop_coeffsV`); the base is
  `ints` (`ints_check`).
-/

set_option autoImplicit false

namespace Risch.FF

open SP MvPolynomial

namespace CanonProof

/-! ## The decidable checks are complete -/

theorem bdB_complete {b : ℕ} : ∀ {x : SP}, varsBelow b x → bdB b x = true
  | c _, _ => rfl
  | p u _, h => by
    have hu : u < b := h
    simp [bdB, hu]

mutual
theorem wfB_complete : ∀ x : SP, WF x → wfB x = true
  | c _, _ => rfl
  | p v ts, h => by
    obtain ⟨ht, e, a, ts', rfl, he⟩ := h
    simp only [wfB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨wfTB_complete v _ ht, he⟩
theorem wfTB_complete (v : ℕ) : ∀ ts : List (ℕ × SP), WFT v ts → wfTB v ts = true
  | [], _ => rfl
  | (e, a) :: ts, h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [wfTB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨h1, wfB_complete a h2⟩, bdB_complete h3⟩, fun t ht => h4 t ht⟩, wfTB_complete v ts h5⟩
end

/-- The leading integer coefficient of a nonzero well-formed polynomial is nonzero. -/
theorem lint_ne_zero : ∀ x : SP, WF x → x.isZero = false → lint x ≠ 0
  | c a, _, h => by simpa [lint, isZero_c] using h
  | p v ts, hx, _ => by
    obtain ⟨ht, e, a, ts', rfl, -⟩ := hx
    simp only [lint]
    exact lint_ne_zero a ht.2.1 ht.1

/-! ## Every polynomial in `ℤ[x_{<b}]` is the meaning of a well-formed bounded `SP` -/

theorem exists_rep (b : ℕ) (Q : MvPolynomial (Fin b) ℤ) :
    ∃ y, WF y ∧ varsBelow b y ∧ den y = rename (fun i : Fin b => (i : ℕ)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨c a, trivial, trivial, by simp [den]⟩
  | add P Q hP hQ =>
    obtain ⟨y, hy, by', ey⟩ := hP
    obtain ⟨z, hz, bz, ez⟩ := hQ
    exact ⟨add y z, (wf_add hy hz by' bz).1, (wf_add hy hz by' bz).2, by rw [den_add, ey, ez, map_add]⟩
  | mul_X P i hP =>
    obtain ⟨y, hy, by', ey⟩ := hP
    have hxi : WF (p i [(1, c 1)]) ∧ varsBelow b (p i [(1, c 1)]) :=
      ⟨⟨⟨rfl, trivial, trivial, by simp, trivial⟩, 1, c 1, [], rfl, Nat.one_pos⟩, i.isLt⟩
    refine ⟨mul y (p i [(1, c 1)]), (wf_mul hy hxi.1 by' hxi.2).1, (wf_mul hy hxi.1 by' hxi.2).2, ?_⟩
    rw [den_mul, ey, map_mul, rename_X]
    simp [den, den.denT]

/-! ## The level of a polynomial whose meaning uses only variables `< w` -/

theorem ψ_rename_const {w u : ℕ} (hwu : w ≤ u) (Q : MvPolynomial (Fin w) ℤ) :
    ∃ q, ψ u (rename (fun i : Fin w => (i : ℕ)) Q) = Polynomial.C q := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨C a, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨p1, h1⟩ := hP; obtain ⟨q1, h2⟩ := hQ
    exact ⟨p1 + q1, by rw [map_add, map_add, h1, h2, map_add]⟩
  | mul_X P i hP =>
    obtain ⟨p1, h1⟩ := hP
    have hne : (i : ℕ) ≠ u := by have := i.isLt; omega
    exact ⟨p1 * X ⟨i, hne⟩, by rw [map_mul, map_mul, rename_X, h1, ψ_X_ne hne, map_mul]⟩

theorem varsBelow_of_den_rename {w : ℕ} {y : SP} (hy : WF y) (Q : MvPolynomial (Fin w) ℤ)
    (h : den y = rename (fun i : Fin w => (i : ℕ)) Q) : varsBelow w y := by
  cases y with
  | c _ => trivial
  | p u us =>
    show u < w
    by_contra hwu
    obtain ⟨e, b, us', rfl, he⟩ := hy.2
    obtain ⟨qb, -, hqb0, hcoeff⟩ := ψ_denT_coeff_head u e b us' hy.1
    obtain ⟨q, hq⟩ := ψ_rename_const (Nat.le_of_not_lt hwu) Q
    have h2 : (ψ u (den.denT u ((e, b) :: us'))).coeff e = 0 := by
      rw [← den_p, h, hq, Polynomial.coeff_C]; simp; omega
    exact hqb0 (hcoeff.symm.trans h2)

theorem lvl_lt_of_varsBelow {w : ℕ} : ∀ {y : SP}, varsBelow w y → y.lvl < (w : ℤ)
  | c _, _ => by show (-1 : ℤ) < w; omega
  | p u _, h => by simp only [lvl]; exact_mod_cast (h : u < w)

/-! ## `Φ w`: the last variable of `ℤ[x₀…x_w]` isolated -/

/-- `ℤ[x₀…x_w] ≃ (ℤ[x₀…x_{w-1}])[x_w]`. -/
noncomputable def Φ (w : ℕ) : MvPolynomial (Fin (w + 1)) ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial (Fin w) ℤ) :=
  (renameEquiv ℤ finSuccEquivLast).trans (optionEquivLeft ℤ (Fin w))

theorem Φ_rename_castSucc (w : ℕ) (δ : MvPolynomial (Fin w) ℤ) :
    Φ w (rename Fin.castSucc δ) = Polynomial.C δ := by
  induction δ using MvPolynomial.induction_on with
  | C a => simp [Φ, renameEquiv]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add]
  | mul_X P i hP =>
    rw [map_mul, map_mul, hP, map_mul, rename_X]
    simp [Φ, renameEquiv, finSuccEquivLast_castSucc]

/-! ## Coprimality in `ℤ[x_{<b}]`, read through `den` -/

/-- Every common divisor in `ℤ[x_{<b}]` of the list's meanings is a unit. -/
def Cop (b : ℕ) (L : List SP) : Prop :=
  ∀ g : MvPolynomial (Fin b) ℤ, (∀ l ∈ L, rename (fun i : Fin b => (i : ℕ)) g ∣ den l) → IsUnit g

theorem foldl_gcd_dvd : ∀ (l : List SP) (acc : ℕ),
    (l.foldl (fun g x => Nat.gcd g (CopCert.intOf x).natAbs) acc) ∣ acc ∧
      ∀ x ∈ l, (l.foldl (fun g x => Nat.gcd g (CopCert.intOf x).natAbs) acc) ∣ (CopCert.intOf x).natAbs
  | [], _ => ⟨dvd_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | x :: l, acc => by
    obtain ⟨h1, h2⟩ := foldl_gcd_dvd l (Nat.gcd acc (CopCert.intOf x).natAbs)
    simp only [List.foldl_cons]
    refine ⟨h1.trans (Nat.gcd_dvd_left _ _), fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h1.trans (Nat.gcd_dvd_right _ _)
    · exact h2 y hy

/-- The base: a coprime list of constants has an `ints` certificate. -/
theorem ints_check {b B : ℕ} (L : List SP) (hL : ∀ l ∈ L, l.lvl < 0) (hc : Cop b L) :
    CopCert.check B .ints L = true := by
  simp only [CopCert.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨hL, ?_⟩
  set m := L.foldl (fun g x => Nat.gcd g (CopCert.intOf x).natAbs) 0
  have hdvd := (foldl_gcd_dvd L 0).2
  have hu : IsUnit (C (m : ℤ) : MvPolynomial (Fin b) ℤ) := hc _ fun l hl => by
    rw [rename_C, eq_c_of_lvl_neg (hL l hl)]
    simp only [den]
    exact _root_.map_dvd C (Int.natCast_dvd.2 (hdvd l hl))
  have := (hu.map (constantCoeff : MvPolynomial (Fin b) ℤ →+* ℤ))
  rw [constantCoeff_C, Int.isUnit_iff] at this
  omega

/-! ## The combination's meaning -/

theorem den_foldl_zipWith : ∀ (s L : List SP) (acc : SP),
    den ((List.zipWith mul s L).foldl add acc) =
      den acc + (List.zipWith (fun a b => den a * den b) s L).sum
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: s, b :: L, acc => by
    simp only [List.zipWith_cons_cons, List.foldl_cons, List.sum_cons]
    rw [den_foldl_zipWith s L, den_add, den_mul]; ring

theorem sum_zipWith_ofFn {M : Type*} [AddCommMonoid M] {α : Type*} (f : α → α → M) :
    ∀ {m : ℕ} (y z : Fin m → α), (List.zipWith f (List.ofFn y) (List.ofFn z)).sum = ∑ i, f (y i) (z i)
  | 0, _, _ => by simp
  | m + 1, y, z => by
    rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons,
      sum_zipWith_ofFn f (fun i => y i.succ) (fun i => z i.succ), Fin.sum_univ_succ]

theorem dvd_denT {G : MvPolynomial ℕ ℤ} (v : ℕ) : ∀ ts : List (ℕ × SP),
    (∀ t ∈ ts, G ∣ den t.2) → G ∣ den.denT v ts
  | [], _ => by simp [den.denT]
  | (e, a) :: ts, h => by
    simp only [den.denT]
    exact dvd_add (dvd_mul_of_dvd_right (h _ List.mem_cons_self) _)
      (dvd_denT v ts fun t ht => h t (List.mem_cons_of_mem _ ht))

/-- The coefficient list of a list in `ℤ[x_{≤w}]`: well-formed, in `ℤ[x_{<w}]`. -/
theorem coeffsV_wf {w : ℕ} {L : List SP} (hL : ∀ l ∈ L, WF l ∧ varsBelow (w + 1) l) :
    ∀ z ∈ CopCert.coeffsV w L, WF z ∧ varsBelow w z := by
  intro z hz
  obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.mp hz
  split at hzx
  · rename_i hxv
    obtain ⟨ts, rfl⟩ := lvl_eq_nat hxv
    simp only [terms, ite_true, List.mem_map] at hzx
    obtain ⟨t, ht, rfl⟩ := hzx
    have m := WFT.mem (hL _ hx).1.1 t ht
    exact ⟨m.2.1, m.2.2⟩
  · rename_i hxv
    rw [List.mem_singleton] at hzx
    rw [hzx]
    refine ⟨(hL x hx).1, ?_⟩
    cases x with
    | c _ => trivial
    | p u _ =>
      have h1 : u < w + 1 := (hL _ hx).2
      have h2 : u ≠ w := fun h => hxv (by simp [lvl, h])
      show u < w; omega

/-- Coprimality passes to the coefficient list. -/
theorem cop_coeffsV {w : ℕ} {L : List SP} (hc : Cop (w + 1) L) : Cop w (CopCert.coeffsV w L) := by
  intro g hg
  have hren : rename (fun i : Fin (w + 1) => (i : ℕ)) (rename Fin.castSucc g) =
      rename (fun i : Fin w => (i : ℕ)) g := by
    rw [rename_rename]; rfl
  have hu : IsUnit (rename Fin.castSucc g) := hc _ fun l hl => by
    rw [hren]
    by_cases hlv : l.lvl = (w : ℤ)
    · obtain ⟨ts, rfl⟩ := lvl_eq_nat hlv
      rw [den_p]
      refine dvd_denT w ts fun t ht => hg _ (List.mem_flatMap.mpr ⟨_, hl, ?_⟩)
      simp only [hlv, ite_true, terms, List.mem_map]
      exact ⟨t, ht, rfl⟩
    · exact hg l (List.mem_flatMap.mpr ⟨l, hl, by simp [hlv]⟩)
  obtain ⟨r, hr, hgr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
  have : g = C r := rename_injective _ (Fin.castSucc_injective w) (by rw [hgr, rename_C])
  rw [this]; exact hr.map C

/-- **The certificate is complete:** a coprime list of well-formed polynomials in `ℤ[x_{<w}]` has a
certificate (for any cofactor bound `B ≥ w`). -/
theorem complete (B : ℕ) : ∀ w : ℕ, w ≤ B → ∀ L : List SP, (∀ l ∈ L, WF l ∧ varsBelow w l) →
    Cop w L → ∃ cert, CopCert.check B cert L = true
  | 0, _, L, hL, hc => ⟨.ints, ints_check L (fun l hl => by
      have := lvl_lt_of_varsBelow (hL l hl).2; simpa using this) hc⟩
  | w + 1, hw, L, hL, hc => by
    let m := L.length
    let Lf : Fin m → SP := L.get
    let P : Fin m → Polynomial (MvPolynomial (Fin w) ℤ) := fun i => Φ w (denK w (Lf i))
    have hLf : ∀ i, WF (Lf i) ∧ varsBelow (w + 1) (Lf i) := fun i => hL _ (List.get_mem L i)
    have hcop : ∀ q, (∀ i, q ∣ P i) → IsUnit q := by
      intro q hq
      have hg : IsUnit ((Φ w).symm q) := hc _ fun l hl => by
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hl
        have h1 := _root_.map_dvd (Φ w).symm (hq i)
        rw [AlgEquiv.symm_apply_apply] at h1
        rw [← rename_denK (hLf i).1 (hLf i).2]
        exact _root_.map_dvd _ h1
      simpa using hg.map (Φ w)
    obtain ⟨s, δ, hδ, hsum⟩ := bezout_const P hcop
    choose y hyw hyb hyd using fun i => exists_rep (w + 1) ((Φ w).symm (s i))
    let S := List.ofFn y
    have hS : ∀ z ∈ S, WF z ∧ varsBelow (w + 1) z := fun z hz => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      exact ⟨hyw i, hyb i⟩
    have hr := wf_comb S L hS hL
    have hLofFn : L = List.ofFn Lf := (List.ofFn_get L).symm
    have hden : den (CopCert.comb S L) = rename (fun i : Fin w => (i : ℕ)) δ := by
      have h1 : den (CopCert.comb S L) = ∑ i, den (y i) * den (Lf i) := by
        unfold CopCert.comb
        rw [den_foldl_zipWith, hLofFn, sum_zipWith_ofFn]
        simp [den]
      have h2 : ∑ i, (Φ w).symm (s i) * denK w (Lf i) = rename Fin.castSucc δ := by
        apply (Φ w).injective
        rw [map_sum, Φ_rename_castSucc, ← hsum]
        simp [P]
      rw [h1]
      simp only [hyd, ← rename_denK (hLf _).1 (hLf _).2, ← map_mul, ← map_sum, h2, rename_rename]
      rfl
    have hr0 : (CopCert.comb S L).isZero = false := by
      rcases h : (CopCert.comb S L).isZero
      · rfl
      · have := den_isZero h
        rw [hden] at this
        exact absurd (rename_injective _ Fin.val_injective (this.trans (map_zero _).symm)) hδ
    have hrv : (CopCert.comb S L).lvl < (w : ℤ) :=
      lvl_lt_of_varsBelow (varsBelow_of_den_rename hr.1 δ hden)
    obtain ⟨sub, hsub⟩ := complete B w (by omega) (CopCert.coeffsV w L) (coeffsV_wf hL)
      (cop_coeffsV hc)
    refine ⟨.lvl w S sub, ?_⟩
    simp only [CopCert.check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true',
      decide_eq_true_eq]
    refine ⟨⟨⟨?_, fun z hz => ?_⟩, hr0, hrv⟩, hsub⟩
    · simp [S, m]
    · exact ⟨wfB_complete z (hS z hz).1, bdB_complete (varsBelow_mono hw (hS z hz).2)⟩

/-- An accepted pair, from its meaning: reduced, positive `lint`, coprime. -/
theorem okCanon_of {k : ℕ} (x : FQpair k) {n d : SP} (hn : WF n) (bn : varsBelow (k + 1) n)
    (hd : WF d) (bd : varsBelow (k + 1) d) (hd0 : d.isZero = false) (hl : 0 < lint d)
    (hcls : denK k n * denK k x.d.val = denK k x.n.val * denK k d)
    (hrel : IsRelPrime (denK k n) (denK k d)) : ∃ cert, okCanon x n d cert = true := by
  have hL : ∀ l ∈ [n, d], WF l ∧ varsBelow (k + 1) l := by
    intro l hl'; rcases List.mem_pair.mp hl' with rfl | rfl
    · exact ⟨hn, bn⟩
    · exact ⟨hd, bd⟩
  have hcop : Cop (k + 1) [n, d] := by
    intro g hg
    have h := fun l (hl' : l ∈ [n, d]) => _root_.map_dvd (ρ k) (hg l hl')
    rw [ρ_rename] at h
    exact hrel (h n (by simp)) (h d (by simp))
  obtain ⟨cert, hcert⟩ := complete (k + 1) (k + 1) le_rfl [n, d] hL hcop
  refine ⟨cert, ?_⟩
  simp only [okCanon, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨wfB_complete n hn, bdB_complete bn⟩, wfB_complete d hd⟩, bdB_complete bd⟩, hd0⟩, hl⟩,
    (cls_iff x hn bn hd bd).2 hcls⟩, hcert⟩

theorem denK_of_rep {k : ℕ} {z : SP} {Q : MvPolynomial (Fin (k + 1)) ℤ} (hz : WF z)
    (bz : varsBelow (k + 1) z) (h : den z = rename (fun i : Fin (k + 1) => (i : ℕ)) Q) :
    denK k z = Q :=
  rename_injective _ Fin.val_injective (by rw [rename_denK hz bz, h])

/-- **A2-S3 (the witness form).** -/
theorem exists_ok {k : ℕ} (x : FQpair k) : ∃ n d cert, okCanon x n d cert = true := by
  have hY := x.d.denK_ne_zero x.hd
  obtain ⟨N, D, c', hrel, hN, hD⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' (denK k x.n.val) (denK k x.d.val) hY
  have hD0 : D ≠ 0 := by rintro rfl; rw [mul_zero] at hD; exact hY hD.symm
  have hcls : N * denK k x.d.val = denK k x.n.val * D := by rw [← hN, ← hD]; ring
  obtain ⟨n0, hn0, bn0, en0⟩ := exists_rep (k + 1) N
  obtain ⟨d0, hd0, bd0, ed0⟩ := exists_rep (k + 1) D
  have eN := denK_of_rep hn0 bn0 en0
  have eD := denK_of_rep hd0 bd0 ed0
  have hz : d0.isZero = false := by
    rcases h : d0.isZero
    · rfl
    · exact absurd ((denK_eq_zero_iff hd0 bd0).2 h) (eD ▸ hD0)
  rcases lt_or_gt_of_ne (lint_ne_zero d0 hd0 hz) with hl | hl
  · have wn := wf_neg hn0 bn0
    have wd := wf_neg hd0 bd0
    obtain ⟨cert, h⟩ := okCanon_of x wn.1 wn.2 wd.1 wd.2 (by rw [isZero_neg]; exact hz)
      (by rw [lint_neg]; omega) (by rw [denK_neg, denK_neg, eN, eD, neg_mul, mul_neg, hcls])
      (by rw [denK_neg, denK_neg, eN, eD]
          exact fun g h1 h2 => hrel (dvd_neg.1 h1) (dvd_neg.1 h2))
    exact ⟨_, _, cert, h⟩
  · obtain ⟨cert, h⟩ := okCanon_of x hn0 bn0 hd0 bd0 hz hl (by rw [eN, eD, hcls])
      (by rw [eN, eD]; exact hrel)
    exact ⟨_, _, cert, h⟩

end CanonProof

end Risch.FF
