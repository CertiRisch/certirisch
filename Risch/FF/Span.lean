import Risch.FF.Field
import Risch.Const.Span
import Risch.Linear.Arr
import Risch.P11b.Spec.SolveConst

/-!
# ADR 0047 F-D7: `ConstSpan (FQ k)` (signed off 2026-11-21, draft v2; decision 1 (a))

A basis by independence tests and coordinates on cleared numerators by `Linear.solveArr`, over
representatives chosen by `Quotient.finChoice`. F-S3 (proved): the width and frame do not depend
on the representatives (`widthR_resp`, `frameR_resp`; the basis is decided by `ℚ`-independence,
which depends only on the classes, and coordinates relative to an independent family are unique),
and the frame is linear and injective on the family's span (`frame_lin'`, `frame_inj'`).
-/

set_option autoImplicit false

namespace Risch.FF

open SP MvPolynomial

/-! ## F-D7: `ConstSpan (FQ k)` (decision 1 (a): a basis by independence tests, coordinates on
cleared numerators by `Linear.solveArr`) -/

namespace SP

mutual
/-- The monomials of `x` (variable–exponent lists, outermost first) with their coefficients. -/
def monos : SP → List (List (ℕ × ℕ) × ℤ)
  | c a => if a = 0 then [] else [([], a)]
  | p v ts => monosT v ts
def monosT (v : ℕ) : List (ℕ × SP) → List (List (ℕ × ℕ) × ℤ)
  | [] => []
  | (d, a) :: ts => (monos a).map (fun mk => (if d = 0 then mk.1 else (v, d) :: mk.1, mk.2)) ++ monosT v ts
end

end SP

/-! ### Build, F-S3: what `monos` means -/

namespace SP
open MvPolynomial

/-- A monomial key's exponent vector. -/
noncomputable def toF : List (ℕ × ℕ) → (ℕ →₀ ℕ)
  | [] => 0
  | (v, e) :: m => Finsupp.single v e + toF m

/-- Canonical keys: positive exponents, strictly decreasing variables. -/
def Canon : List (ℕ × ℕ) → Prop
  | [] => True
  | (v, e) :: m => 0 < e ∧ (∀ t ∈ m, t.1 < v) ∧ Canon m

theorem toF_apply_of_lt : ∀ {m : List (ℕ × ℕ)} {v : ℕ}, (∀ t ∈ m, t.1 < v) → toF m v = 0
  | [], _, _ => rfl
  | (w, e) :: m, v, h => by
    have hw : w < v := h _ List.mem_cons_self
    have := toF_apply_of_lt (m := m) (v := v) (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp [toF, Finsupp.single_apply, Nat.ne_of_lt hw, this]

theorem toF_inj : ∀ {m m' : List (ℕ × ℕ)}, Canon m → Canon m' → toF m = toF m' → m = m'
  | [], [], _, _, _ => rfl
  | [], (v, e) :: m', _, ⟨he, _, _⟩, h => by
    have := congrArg (· v) h; simp [toF] at this; omega
  | (v, e) :: m, [], ⟨he, _, _⟩, _, h => by
    have := congrArg (· v) h; simp [toF] at this; omega
  | (v, e) :: m, (v', e') :: m', ⟨he, hl, hc⟩, ⟨he', hl', hc'⟩, h => by
    have z := toF_apply_of_lt hl
    have z' := toF_apply_of_lt hl'
    rcases lt_trichotomy v v' with hv | rfl | hv
    · have := congrArg (· v') h
      have z2 := toF_apply_of_lt (m := m) (v := v') (fun t ht => lt_trans (hl t ht) hv)
      simp [toF, Finsupp.single_apply, Nat.ne_of_lt hv, z2, z'] at this; omega
    · have hev := congrArg (· v) h
      simp [toF, z, z'] at hev
      subst hev
      have hm : toF m = toF m' := by simpa [toF] using h
      rw [toF_inj hc hc' hm]
    · have := congrArg (· v) h
      have z2 := toF_apply_of_lt (m := m') (v := v) (fun t ht => lt_trans (hl' t ht) hv)
      simp [toF, Finsupp.single_apply, Nat.ne_of_lt hv, z2, z] at this; omega

theorem toF_key (v d : ℕ) (m : List (ℕ × ℕ)) :
    toF (if d = 0 then m else (v, d) :: m) = Finsupp.single v d + toF m := by
  split_ifs with hd
  · subst hd; simp
  · rfl

mutual
/-- `den` is the sum of `monos`' terms. -/
theorem den_monos : ∀ q : SP, den q = ((monos q).map fun ka => monomial (toF ka.1) ka.2).sum
  | c a => by
    by_cases h : a = 0
    · simp [monos, h, den]
    · simp [monos, h, den, toF, C_apply]
  | p v ts => by simp only [den, monos]; exact denT_monos v ts
theorem denT_monos (v : ℕ) : ∀ ts : List (ℕ × SP),
    den.denT v ts = ((monosT v ts).map fun ka => monomial (toF ka.1) ka.2).sum
  | [] => by simp [den.denT, monosT]
  | (d, a) :: ts => by
    rw [den.denT, monosT, List.map_append, List.sum_append, denT_monos v ts, den_monos a,
      List.map_map]
    congr 1
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro ka _
    simp only [Function.comp_apply, toF_key, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
end

mutual
theorem monos_canon : ∀ q : SP, WF q → ∀ b, varsBelow b q →
    ∀ ka ∈ monos q, Canon ka.1 ∧ ∀ t ∈ ka.1, t.1 < b
  | c a, _, b, _, ka, h => by
    by_cases ha : a = 0
    · simp [monos, ha] at h
    · simp only [monos, ha, if_false, List.mem_singleton] at h
      subst h; exact ⟨trivial, fun t ht => by simp at ht⟩
  | p v ts, hx, b, hb, ka, h => monosT_canon v ts hx.1 b hb ka h
theorem monosT_canon (v : ℕ) : ∀ ts : List (ℕ × SP), WFT v ts → ∀ b, v < b →
    ∀ ka ∈ monosT v ts, Canon ka.1 ∧ ∀ t ∈ ka.1, t.1 < b
  | [], _, _, _, _, h => by simp [monosT] at h
  | (d, a) :: ts, ⟨_, h1, h2, _, h4⟩, b, hb, ka, h => by
    simp only [monosT, List.mem_append, List.mem_map] at h
    rcases h with ⟨kb, hkb, rfl⟩ | h
    · obtain ⟨hc, hlt⟩ := monos_canon a h1 v h2 kb hkb
      split_ifs with hd
      · exact ⟨hc, fun t ht => lt_trans (hlt t ht) hb⟩
      · refine ⟨⟨Nat.pos_of_ne_zero hd, hlt, hc⟩, fun t ht => ?_⟩
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact hb
        · exact lt_trans (hlt t ht) hb
    · exact monosT_canon v ts h4 b hb ka h
end

theorem monosT_v (v : ℕ) : ∀ ts : List (ℕ × SP), WFT v ts →
    ∀ ka ∈ monosT v ts, ∃ t ∈ ts, toF ka.1 v = t.1
  | [], _, _, h => by simp [monosT] at h
  | (d, a) :: ts, ⟨_, h1, h2, _, h4⟩, ka, h => by
    simp only [monosT, List.mem_append, List.mem_map] at h
    rcases h with ⟨kb, hkb, rfl⟩ | h
    · refine ⟨(d, a), List.mem_cons_self, ?_⟩
      have := toF_apply_of_lt (monos_canon a h1 v h2 kb hkb).2
      simp [toF_key, this]
    · obtain ⟨t, ht, e⟩ := monosT_v v ts h4 ka h
      exact ⟨t, List.mem_cons_of_mem _ ht, e⟩

mutual
theorem monos_nodup : ∀ q : SP, WF q → ((monos q).map fun ka => toF ka.1).Nodup
  | c a, _ => by by_cases ha : a = 0 <;> simp [monos, ha]
  | p v ts, hx => monosT_nodup v ts hx.1
theorem monosT_nodup (v : ℕ) : ∀ ts : List (ℕ × SP), WFT v ts →
    ((monosT v ts).map fun ka => toF ka.1).Nodup
  | [], _ => by simp [monosT]
  | (d, a) :: ts, hw => by
    obtain ⟨_, h1, h2, h3, h4⟩ := hw
    rw [monosT, List.map_append, List.map_map, List.nodup_append]
    have e : (monos a).map ((fun ka => toF ka.1) ∘
        fun kb : List (ℕ × ℕ) × ℤ => (if d = 0 then kb.1 else (v, d) :: kb.1, kb.2)) =
        ((monos a).map fun ka => toF ka.1).map (fun f => Finsupp.single v d + f) := by
      simp [List.map_map, Function.comp_def, toF_key]
    refine ⟨?_, monosT_nodup v ts h4, ?_⟩
    · rw [e]; exact (monos_nodup a h1).map (add_right_injective _)
    · intro x hx y hy hxy
      rw [e] at hx
      simp only [List.mem_map] at hx hy
      obtain ⟨f, ⟨kb, hkb, rfl⟩, rfl⟩ := hx
      obtain ⟨ka, hka, rfl⟩ := hy
      obtain ⟨t, ht, et⟩ := monosT_v v ts h4 ka hka
      have z := toF_apply_of_lt (monos_canon a h1 v h2 kb hkb).2
      have := congrArg (· v) hxy
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, z, add_zero] at this
      have := h3 t ht
      omega
end

/-- The coefficient lookup `coeffRows` uses. -/
def lk (m : List (ℕ × ℕ)) (q : SP) : ℤ :=
  (((monos q).find? (fun (mk : List (ℕ × ℕ) × ℤ) => mk.1 == m)).map (·.2)).getD 0

theorem coeff_list_sum (L : List (MvPolynomial ℕ ℤ)) (d : ℕ →₀ ℕ) :
    L.sum.coeff d = (L.map fun q => q.coeff d).sum := by
  induction L with
  | nil => simp
  | cons q L ih => rw [List.sum_cons, coeff_add_aux, ih, List.map_cons, List.sum_cons]

theorem coeff_den (q : SP) (d : ℕ →₀ ℕ) :
    (den q).coeff d = ((monos q).map fun ka => if toF ka.1 = d then ka.2 else 0).sum := by
  rw [den_monos, coeff_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ka _
  simp [coeff_monomial]

/-- **The lookup reads `den`'s coefficients** (well-formed `q`, canonical key `m`). -/
theorem coeff_eq_lk {q : SP} (hq : WF q) {b : ℕ} (hb : varsBelow b q) {m : List (ℕ × ℕ)}
    (hm : Canon m) : (den q).coeff (toF m) = lk m q := by
  rw [coeff_den, lk]
  have hc : ∀ ka ∈ monos q, Canon ka.1 := fun ka h => (monos_canon q hq b hb ka h).1
  have hn := monos_nodup q hq
  generalize monos q = L at hc hn
  induction L with
  | nil => simp
  | cons ka L ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rw [List.map_cons, List.sum_cons, List.find?_cons]
    by_cases h : ka.1 = m
    · subst h
      simp only [beq_self_eq_true, Option.map_some, Option.getD_some, if_true]
      have : (L.map fun kb => if toF kb.1 = toF ka.1 then kb.2 else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨kb, hkb, rfl⟩ := hx
        rw [if_neg]
        intro e; exact hn.1 ⟨kb, hkb, e⟩
      rw [this, add_zero]
    · have hne : toF ka.1 ≠ toF m := fun e => h (toF_inj (hc ka List.mem_cons_self) hm e)
      have hb' : (ka.1 == m) = false := by simpa using h
      rw [if_neg hne, zero_add, hb']
      exact ih (fun kb h => hc kb (List.mem_cons_of_mem _ h)) hn.2

end SP

namespace FQ
variable {k : ℕ}

/-- Each numerator times the product of the other denominators (ring operations only). -/
def cleared (rs : List (FQpair k)) : List SP :=
  (List.range rs.length).map fun i =>
    (List.range rs.length).foldl (fun acc j =>
      if j = i then acc else SP.mul acc ((rs.getD j FQpair.one).d.val)) ((rs.getD i FQpair.one).n.val)

/-- The coefficient rows of a list of polynomials, over the union of their monomials. -/
def coeffRows (ps : List SP) : Array (Array ℚ) :=
  let ms := ps.foldl (fun acc q => (SP.monos q).foldl (fun acc mk =>
    if acc.contains mk.1 then acc else acc.push mk.1) acc) (#[] : Array (List (ℕ × ℕ)))
  ms.map fun m => (ps.map fun q =>
    (((((SP.monos q).find? (fun (mk : List (ℕ × ℕ) × ℤ) => mk.1 == m)).map (·.2)).getD 0 : ℤ) : ℚ)).toArray

/-- Is the last column in the span of the first `n` columns? (`Linear.solveArr`) -/
def solveLast (A : Array (Array ℚ)) (n : ℕ) : Option (Array ℚ) :=
  let rows := A.size
  let M := A.map fun row => (row.extract 0 n)
  let b := A.map fun row => row.getD n 0
  match Risch.Linear.solveArr rows n M b with
  | .inl x => some x
  | .inr _ => none

/-- The greedy basis: indices `i` (in order) whose cleared numerator is not in the span of the
previous basis members. -/
def basisIdx (ps : List SP) : List ℕ :=
  (List.range ps.length).foldl (fun B i =>
    let A := coeffRows ((B.map fun j => ps.getD j (c 0)) ++ [ps.getD i (c 0)])
    match solveLast A B.length with
    | some _ => B
    | none => B ++ [i]) []

/-- **F-D7.** On representatives: the family `rs` (last entry: `a`), the width and the frame. -/
def widthR (rs : List (FQpair k)) : ℕ := (basisIdx (cleared rs)).length
def frameR (rs : List (FQpair k)) (a : FQpair k) : List ℚ :=
  let ps := cleared (rs ++ [a])
  let B := basisIdx (cleared rs)
  let A := coeffRows ((B.map fun j => ps.getD j (c 0)) ++ [ps.getD rs.length (c 0)])
  match solveLast A B.length with
  | some x => x.toList.take B.length
  | none => List.replicate B.length 0

/-! ### Build, F-S3: the coefficient rows read `den`, and the solver's answers -/

/-- The row keys of `coeffRows`. -/
def msOf (ps : List SP) : Array (List (ℕ × ℕ)) :=
  ps.foldl (fun acc q => (SP.monos q).foldl (fun acc mk =>
    if acc.contains mk.1 then acc else acc.push mk.1) acc) (#[] : Array (List (ℕ × ℕ)))

theorem coeffRows_eq (ps : List SP) :
    coeffRows ps = (msOf ps).map fun m => (ps.map fun q => ((SP.lk m q : ℤ) : ℚ)).toArray := rfl

theorem mem_inner_foldl (L : List (List (ℕ × ℕ) × ℤ)) : ∀ (acc : Array (List (ℕ × ℕ))) (x : List (ℕ × ℕ)),
    x ∈ L.foldl (fun acc mk => if acc.contains mk.1 then acc else acc.push mk.1) acc ↔
      x ∈ acc ∨ ∃ mk ∈ L, mk.1 = x := by
  induction L with
  | nil => intro acc x; simp
  | cons mk L ih =>
    intro acc x
    rw [List.foldl_cons, ih]
    split_ifs with h
    · rw [Array.contains_iff_mem] at h
      constructor
      · rintro (h1 | ⟨mk', h2, h3⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨mk', List.mem_cons_of_mem _ h2, h3⟩
      · rintro (h1 | ⟨mk', h2, h3⟩)
        · exact Or.inl h1
        · simp only [List.mem_cons] at h2
          rcases h2 with rfl | h2
          · exact Or.inl (h3 ▸ h)
          · exact Or.inr ⟨mk', h2, h3⟩
    · rw [Array.mem_push]
      constructor
      · rintro ((h1 | h1) | ⟨mk', h2, h3⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨mk, List.mem_cons_self, h1.symm⟩
        · exact Or.inr ⟨mk', List.mem_cons_of_mem _ h2, h3⟩
      · rintro (h1 | ⟨mk', h2, h3⟩)
        · exact Or.inl (Or.inl h1)
        · simp only [List.mem_cons] at h2
          rcases h2 with rfl | h2
          · exact Or.inl (Or.inr h3.symm)
          · exact Or.inr ⟨mk', h2, h3⟩

theorem mem_msOf_aux (ps : List SP) : ∀ (acc : Array (List (ℕ × ℕ))) (x : List (ℕ × ℕ)),
    x ∈ ps.foldl (fun acc q => (SP.monos q).foldl (fun acc mk =>
      if acc.contains mk.1 then acc else acc.push mk.1) acc) acc ↔
      x ∈ acc ∨ ∃ q ∈ ps, ∃ mk ∈ SP.monos q, mk.1 = x := by
  induction ps with
  | nil => intro acc x; simp
  | cons q ps ih =>
    intro acc x
    rw [List.foldl_cons, ih, mem_inner_foldl]
    constructor
    · rintro ((h1 | h1) | ⟨q', h2, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨q, List.mem_cons_self, h1⟩
      · exact Or.inr ⟨q', List.mem_cons_of_mem _ h2, h3⟩
    · rintro (h1 | ⟨q', h2, h3⟩)
      · exact Or.inl (Or.inl h1)
      · simp only [List.mem_cons] at h2
        rcases h2 with rfl | h2
        · exact Or.inl (Or.inr h3)
        · exact Or.inr ⟨q', h2, h3⟩

theorem mem_msOf (ps : List SP) (x : List (ℕ × ℕ)) :
    x ∈ msOf ps ↔ ∃ q ∈ ps, ∃ mk ∈ SP.monos q, mk.1 = x := by
  rw [msOf, mem_msOf_aux]; simp

/-- Well-formed polynomials in variables `≤ k`. -/
def OK (k : ℕ) (q : SP) : Prop := WF q ∧ varsBelow (k + 1) q

/-- **Integer relations among `den`s are read by the rows.** -/
theorem rows_iff_int (ps : List SP) (hps : ∀ q ∈ ps, OK k q) (z : Fin ps.length → ℤ) :
    (∀ r : Fin (msOf ps).size, ∑ j : Fin ps.length, z j * SP.lk (msOf ps)[r] (ps.get j) = 0) ↔
      ∑ j : Fin ps.length, MvPolynomial.C (z j) * SP.den (ps.get j) = 0 := by
  have hcan : ∀ x ∈ msOf ps, SP.Canon x := by
    intro x hx
    obtain ⟨q, hq, mk, hmk, rfl⟩ := (mem_msOf ps x).mp hx
    exact (SP.monos_canon q (hps q hq).1 (k + 1) (hps q hq).2 mk hmk).1
  have hlk : ∀ x ∈ msOf ps, ∀ j : Fin ps.length,
      (SP.den (ps.get j)).coeff (SP.toF x) = SP.lk x (ps.get j) := fun x hx j =>
    SP.coeff_eq_lk (hps _ (List.get_mem _ _)).1 (hps _ (List.get_mem _ _)).2 (hcan x hx)
  have hcoeff : ∀ d, (∑ j : Fin ps.length, MvPolynomial.C (z j) * SP.den (ps.get j)).coeff d =
      ∑ j : Fin ps.length, z j * (SP.den (ps.get j)).coeff d := by
    intro d
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_congr rfl fun j _ => MvPolynomial.coeff_C_mul _ _ _
  have h0 : ∀ d, (0 : MvPolynomial ℕ ℤ).coeff d = 0 := fun d => by simp
  constructor
  · intro h
    ext d
    rw [hcoeff, h0]
    by_cases hd : ∃ r : Fin (msOf ps).size, SP.toF (msOf ps)[r] = d
    · obtain ⟨r, rfl⟩ := hd
      rw [← h r]
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg _ (hlk _ (Array.getElem_mem _) j)
    · apply Finset.sum_eq_zero
      intro j _
      by_contra hne
      have hne' : (SP.den (ps.get j)).coeff d ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      rw [SP.coeff_den] at hne'
      obtain ⟨y, hy, hy0⟩ := List.exists_mem_ne_zero_of_sum_ne_zero hne'
      simp only [List.mem_map] at hy
      obtain ⟨ka, hka, rfl⟩ := hy
      split_ifs at hy0 with he
      · have hx : ka.1 ∈ msOf ps := (mem_msOf ps _).mpr ⟨_, List.get_mem _ _, ka, hka, rfl⟩
        obtain ⟨r, hr, hr'⟩ := Array.mem_iff_getElem.mp hx
        exact hd ⟨⟨r, hr⟩, by rw [← he, ← hr']; rfl⟩
      · exact hy0 rfl
  · intro h r
    have := congrArg (fun P => P.coeff (SP.toF (msOf ps)[r])) h
    simp only [hcoeff, h0] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro j _
    exact (congrArg _ (hlk _ (Array.getElem_mem _) j)).symm

/-- The image of a polynomial in the fraction field. -/
noncomputable def ιs (k : ℕ) (q : SP) : FQpair.Fk k := algebraMap _ (FQpair.Fk k) (denK k q)

theorem ιs_mul (q r : SP) : ιs k (SP.mul q r) = ιs k q * ιs k r := by
  simp [ιs, denK_mul]

theorem ιs_c0 : ιs k (c 0) = 0 := by simp [ιs, denK_c]

theorem den_sum_iff (ps : List SP) (hps : ∀ q ∈ ps, OK k q) (z : Fin ps.length → ℤ) :
    ∑ j : Fin ps.length, MvPolynomial.C (z j) * SP.den (ps.get j) = 0 ↔
      ∑ j : Fin ps.length, (z j : FQpair.Fk k) * ιs k (ps.get j) = 0 := by
  have hr : MvPolynomial.rename (fun i : Fin (k + 1) => (i : ℕ))
      (∑ j : Fin ps.length, MvPolynomial.C (z j) * denK k (ps.get j)) =
      ∑ j : Fin ps.length, MvPolynomial.C (z j) * SP.den (ps.get j) := by
    simp only [map_sum, map_mul, MvPolynomial.rename_C]
    apply Finset.sum_congr rfl
    intro j _
    rw [rename_denK (hps _ (List.get_mem _ _)).1 (hps _ (List.get_mem _ _)).2]
  have hi : algebraMap _ (FQpair.Fk k)
      (∑ j : Fin ps.length, MvPolynomial.C (z j) * denK k (ps.get j)) =
      ∑ j : Fin ps.length, (z j : FQpair.Fk k) * ιs k (ps.get j) := by
    simp only [map_sum, map_mul, ιs]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (MvPolynomial.C (z j) : MvPolynomial (Fin (k + 1)) ℤ) = (z j : MvPolynomial (Fin (k + 1)) ℤ)
      from eq_intCast MvPolynomial.C (z j), map_intCast]
  rw [← hr, ← hi, map_eq_zero_iff _ (MvPolynomial.rename_injective _ Fin.val_injective),
    map_eq_zero_iff _ (IsFractionRing.injective _ _)]

/-- Clearing denominators of finitely many rationals. -/
theorem clear_denoms (c : ℕ → ℚ) (n : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : ℕ → ℤ, ∀ j < n, (z j : ℚ) = N * c j := by
  refine ⟨∏ j ∈ Finset.range n, (c j).den, Finset.prod_pos fun j _ => (c j).den_pos,
    fun j => ((∏ i ∈ Finset.range n, (c i).den) / (c j).den : ℕ) * (c j).num, fun j hj => ?_⟩
  have hd : (c j).den ∣ ∏ i ∈ Finset.range n, (c i).den :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)
  have e : (((∏ i ∈ Finset.range n, (c i).den) / (c j).den : ℕ) : ℚ) =
      ((∏ i ∈ Finset.range n, (c i).den : ℕ) : ℚ) / (c j).den :=
    Nat.cast_div hd (by exact_mod_cast (c j).den_nz)
  rw [Int.cast_mul, Int.cast_natCast, e]
  conv_rhs => rw [← Rat.num_div_den (c j)]
  ring

/-- The matrix entry `Linear.solveArr` reads. -/
def ent (A : Array (Array ℚ)) (r j : ℕ) : ℚ := (A.getD r #[]).getD j 0

theorem ent_coeffRows (ps : List SP) (r : Fin (msOf ps).size) (j : ℕ) :
    ent (coeffRows ps) r j = ((SP.lk (msOf ps)[r] (ps.getD j (c 0)) : ℤ) : ℚ) := by
  rw [ent, coeffRows_eq]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  rw [Array.getElem?_eq_getElem r.isLt]
  simp only [Option.map_some, Option.getD_some, List.getElem?_toArray, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases h : ps[j]? with
  | none => simp [SP.lk, SP.monos]
  | some q => simp

theorem size_coeffRows (ps : List SP) : (coeffRows ps).size = (msOf ps).size := by
  rw [coeffRows_eq, Array.size_map]

/-- **Rational relations among the polynomials' images are read by the rows.** -/
theorem rows_iff (ps : List SP) (hps : ∀ q ∈ ps, OK k q) (cf : ℕ → ℚ) :
    (∀ r : Fin (msOf ps).size,
      ∑ j ∈ Finset.range ps.length, ent (coeffRows ps) r j * cf j = 0) ↔
      ∑ j ∈ Finset.range ps.length, (cf j : FQpair.Fk k) * ιs k (ps.getD j (c 0)) = 0 := by
  obtain ⟨N, hN, z, hz⟩ := clear_denoms cf ps.length
  have hget : ∀ j : Fin ps.length, ps.get j = ps.getD j.val (c 0) := fun j => by
    simp [List.getD_eq_getElem?_getD]
  have h1 := rows_iff_int (k := k) ps hps (fun j => z j)
  have h2 := den_sum_iff (k := k) ps hps (fun j => z j)
  rw [h2] at h1
  simp only [hget] at h1
  rw [Fin.sum_univ_eq_sum_range (fun j => (z j : FQpair.Fk k) * ιs k (ps.getD j (c 0)))] at h1
  have hNK : ((N : ℚ) : FQpair.Fk k) ≠ 0 := by exact_mod_cast hN.ne'
  have eK : ∑ j ∈ Finset.range ps.length, (z j : FQpair.Fk k) * ιs k (ps.getD j (c 0)) =
      (N : FQpair.Fk k) * ∑ j ∈ Finset.range ps.length, (cf j : FQpair.Fk k) * ιs k (ps.getD j (c 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have := congrArg (fun q : ℚ => (q : FQpair.Fk k)) (hz j (Finset.mem_range.mp hj))
    simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    rw [this, mul_assoc]
  rw [eK, mul_eq_zero, or_iff_right (by exact_mod_cast hN.ne')] at h1
  rw [← h1]
  apply forall_congr'
  intro r
  rw [Fin.sum_univ_eq_sum_range (fun j => z j * SP.lk (msOf ps)[r] (ps.getD j (c 0)))]
  have eQ : ((∑ j ∈ Finset.range ps.length, z j * SP.lk (msOf ps)[r] (ps.getD j (c 0)) : ℤ) : ℚ) =
      (N : ℚ) * ∑ j ∈ Finset.range ps.length, ent (coeffRows ps) r j * cf j := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hz j (Finset.mem_range.mp hj), ent_coeffRows]
    ring
  constructor
  · intro h
    have : (N : ℚ) * ∑ j ∈ Finset.range ps.length, ent (coeffRows ps) r j * cf j = 0 := by
      rw [h, mul_zero]
    rw [← eQ] at this
    exact_mod_cast this
  · intro h
    have := congrArg (fun z : ℤ => (z : ℚ)) h
    simp only [Int.cast_zero] at this
    rw [eQ, mul_eq_zero] at this
    exact this.resolve_left (by exact_mod_cast hN.ne')

theorem toMatrix_ent (A : Array (Array ℚ)) (n : ℕ) (r : Fin A.size) (j : Fin n) :
    Risch.Linear.Arr.toMatrix A.size n (A.map fun row => row.extract 0 n) r j = ent A r j := by
  simp only [Risch.Linear.Arr.toMatrix, ent, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_eq_getElem r.isLt, Option.map_some, Option.getD_some, Array.getElem?_extract]
  by_cases hj : (j : ℕ) < A[(r : ℕ)].size
  · simp [hj, j.isLt]
  · simp [hj, j.isLt, Array.getElem?_eq_none (Nat.le_of_not_lt hj)]

theorem toVec_ent (A : Array (Array ℚ)) (n : ℕ) (r : Fin A.size) :
    Risch.Linear.Arr.toVec A.size (A.map fun row => row.getD n 0) r = ent A r n := by
  simp [Risch.Linear.Arr.toVec, ent, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_eq_getElem r.isLt]

/-- `solveLast`'s answer solves the system (`solve_spec`). -/
theorem solveLast_some {A : Array (Array ℚ)} {n : ℕ} {x : Array ℚ} (h : solveLast A n = some x) :
    x.size = n ∧ ∀ r < A.size, ∑ j ∈ Finset.range n, ent A r j * x.getD j 0 = ent A r n := by
  unfold solveLast at h
  simp only at h
  cases hs : Risch.Linear.solveArr A.size n (A.map fun row => row.extract 0 n)
      (A.map fun row => row.getD n 0) with
  | inr y => rw [hs] at h; cases h
  | inl x' =>
    rw [hs] at h
    have hx := Option.some.inj h
    subst hx
    refine ⟨Risch.P11b.solveArr_inl_size _ _ _ _ _ hs, fun r hr => ?_⟩
    have spec := Risch.Linear.solve_spec A.size n
      (Risch.Linear.Arr.toMatrix A.size n (A.map fun row => row.extract 0 n))
      (Risch.Linear.Arr.toVec A.size (A.map fun row => row.getD n 0))
    rw [← Risch.Linear.solveArr_eq, hs] at spec
    have := congrFun spec ⟨r, hr⟩
    simp only [Matrix.mulVec, dotProduct, toMatrix_ent, toVec_ent] at this
    rw [← Fin.sum_univ_eq_sum_range (fun j => ent A r j * x'.getD j 0)]
    exact this

/-- No answer from `solveLast`: the system has no solution (`solve_spec`'s certificate). -/
theorem solveLast_none {A : Array (Array ℚ)} {n : ℕ} (h : solveLast A n = none) (x : ℕ → ℚ) :
    ¬ ∀ r < A.size, ∑ j ∈ Finset.range n, ent A r j * x j = ent A r n := by
  intro hx
  unfold solveLast at h
  simp only at h
  cases hs : Risch.Linear.solveArr A.size n (A.map fun row => row.extract 0 n)
      (A.map fun row => row.getD n 0) with
  | inl x' => rw [hs] at h; cases h
  | inr y =>
    have spec := Risch.Linear.solve_spec A.size n
      (Risch.Linear.Arr.toMatrix A.size n (A.map fun row => row.extract 0 n))
      (Risch.Linear.Arr.toVec A.size (A.map fun row => row.getD n 0))
    rw [← Risch.Linear.solveArr_eq, hs] at spec
    simp only [Sum.map_inr] at spec
    obtain ⟨h1, h2⟩ := spec
    apply h2
    have hM : (Risch.Linear.Arr.toMatrix A.size n (A.map fun row => row.extract 0 n)).mulVec
        (fun j : Fin n => x j) = Risch.Linear.Arr.toVec A.size (A.map fun row => row.getD n 0) := by
      funext r
      have := hx r r.isLt
      rw [← Fin.sum_univ_eq_sum_range (fun j => ent A r j * x j)] at this
      simp only [Matrix.mulVec, dotProduct, toMatrix_ent, toVec_ent]
      exact this
    rw [← hM, Matrix.dotProduct_mulVec, h1, zero_dotProduct]

/-! ### Build, F-S3: the greedy basis, by the values -/

theorem sel_rows (Bs : List SP) (t : SP) (hB : ∀ q ∈ Bs, OK k q) (ht : OK k t) (x : ℕ → ℚ) :
    (∀ r < (coeffRows (Bs ++ [t])).size, ∑ j ∈ Finset.range Bs.length,
        ent (coeffRows (Bs ++ [t])) r j * x j = ent (coeffRows (Bs ++ [t])) r Bs.length) ↔
      ∑ j ∈ Finset.range Bs.length, (x j : FQpair.Fk k) * ιs k (Bs.getD j (c 0)) = ιs k t := by
  have hok : ∀ q ∈ Bs ++ [t], OK k q := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact hB q h
    · rw [List.mem_singleton.mp h]; exact ht
  let cf : ℕ → ℚ := fun j => if j < Bs.length then x j else -1
  have h := rows_iff (k := k) (Bs ++ [t]) hok cf
  have hlen : (Bs ++ [t]).length = Bs.length + 1 := by simp
  simp only [hlen, Finset.sum_range_succ] at h
  have e1 : ∀ r : Fin (msOf (Bs ++ [t])).size,
      ∑ j ∈ Finset.range Bs.length, ent (coeffRows (Bs ++ [t])) r j * cf j =
      ∑ j ∈ Finset.range Bs.length, ent (coeffRows (Bs ++ [t])) r j * x j := fun r =>
    Finset.sum_congr rfl fun j hj => by simp [cf, Finset.mem_range.mp hj]
  have e2 : ∑ j ∈ Finset.range Bs.length, (cf j : FQpair.Fk k) * ιs k ((Bs ++ [t]).getD j (c 0)) =
      ∑ j ∈ Finset.range Bs.length, (x j : FQpair.Fk k) * ιs k (Bs.getD j (c 0)) :=
    Finset.sum_congr rfl fun j hj => by
      rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hj)]
      simp only [cf, if_pos (Finset.mem_range.mp hj)]
  have e3 : (Bs ++ [t]).getD Bs.length (c 0) = t := by
    rw [List.getD_append_right _ _ _ _ le_rfl]; simp
  simp only [e1, e2, e3, cf, lt_irrefl, if_false, Rat.cast_neg, Rat.cast_one, neg_one_mul,
    mul_neg, mul_one, ← sub_eq_add_neg, sub_eq_zero] at h
  rw [← h, size_coeffRows]
  exact ⟨fun h' r => h' r r.isLt, fun h' r hr => h' ⟨r, hr⟩⟩

/-- `t`'s image is a rational combination of `Bs`'s images. -/
def InSpanP (k : ℕ) (Bs : List SP) (t : SP) : Prop :=
  ∃ x : ℕ → ℚ, ∑ j ∈ Finset.range Bs.length, (x j : FQpair.Fk k) * ιs k (Bs.getD j (c 0)) = ιs k t

theorem sel_some {Bs : List SP} {t : SP} (hB : ∀ q ∈ Bs, OK k q) (ht : OK k t) {x : Array ℚ}
    (h : solveLast (coeffRows (Bs ++ [t])) Bs.length = some x) :
    x.size = Bs.length ∧
      ∑ j ∈ Finset.range Bs.length, (x.getD j 0 : FQpair.Fk k) * ιs k (Bs.getD j (c 0)) = ιs k t :=
  ⟨(solveLast_some h).1, (sel_rows Bs t hB ht (fun j => x.getD j 0)).mp (solveLast_some h).2⟩

theorem sel_none {Bs : List SP} {t : SP} (hB : ∀ q ∈ Bs, OK k q) (ht : OK k t)
    (h : solveLast (coeffRows (Bs ++ [t])) Bs.length = none) : ¬ InSpanP k Bs t := by
  rintro ⟨x, hx⟩
  exact solveLast_none h x ((sel_rows Bs t hB ht x).mpr hx)

/-- `W i` is a rational combination of the `W`s indexed by `B`. -/
def InSpanW (W : ℕ → FQpair.Fk k) (B : List ℕ) (i : ℕ) : Prop :=
  ∃ x : ℕ → ℚ, ∑ j ∈ Finset.range B.length, (x j : FQpair.Fk k) * W (B.getD j 0) = W i

open Classical in
/-- The greedy basis of a family of values. -/
noncomputable def basisW (W : ℕ → FQpair.Fk k) (len : ℕ) : List ℕ :=
  (List.range len).foldl (fun B i => if InSpanW W B i then B else B ++ [i]) []

open Classical in
theorem basisW_succ (W : ℕ → FQpair.Fk k) (n : ℕ) :
    basisW W (n + 1) = if InSpanW W (basisW W n) n then basisW W n else basisW W n ++ [n] := by
  classical
  simp only [basisW, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  congr

/-- The family of a list's images. -/
noncomputable def Wof (k : ℕ) (ps : List SP) : ℕ → FQpair.Fk k := fun j => ιs k (ps.getD j (c 0))

theorem basisIdx_eq (ps : List SP) (hps : ∀ q ∈ ps, OK k q) :
    basisIdx ps = basisW (Wof k ps) ps.length := by
  classical
  have hget : ∀ j, OK k (ps.getD j (c 0)) := by
    intro j
    rw [List.getD_eq_getElem?_getD]
    cases h : ps[j]? with
    | none => exact ⟨trivial, trivial⟩
    | some q => exact hps q (List.mem_of_getElem? h)
  unfold basisIdx basisW
  congr 1
  funext B i
  have hB : ∀ q ∈ B.map (fun j => ps.getD j (c 0)), OK k q := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    exact hget j
  have hiff : InSpanP k (B.map fun j => ps.getD j (c 0)) (ps.getD i (c 0)) ↔ InSpanW (Wof k ps) B i := by
    have e : ∀ x : ℕ → ℚ,
        ∑ j ∈ Finset.range (B.map fun j => ps.getD j (c 0)).length,
          (x j : FQpair.Fk k) * ιs k ((B.map fun j => ps.getD j (c 0)).getD j (c 0)) =
        ∑ j ∈ Finset.range B.length, (x j : FQpair.Fk k) * Wof k ps (B.getD j 0) := fun x => by
      rw [List.length_map]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [Wof, List.getD_eq_getElem _ _ (by simpa using hj'), List.getD_eq_getElem _ _ hj',
        List.getElem_map]
    simp only [InSpanP, InSpanW, e, Wof]
  cases h : solveLast (coeffRows ((B.map fun j => ps.getD j (c 0)) ++ [ps.getD i (c 0)]))
      (B.map fun j => ps.getD j (c 0)).length with
  | some x =>
    have := sel_some hB (hget i) h
    rw [if_pos (hiff.mp ⟨fun j => x.getD j 0, this.2⟩)]
    simp only [List.length_map] at h
    show (match solveLast _ B.length with | some _ => B | none => B ++ [i]) = B
    rw [h]
  | none =>
    have := sel_none hB (hget i) h
    rw [if_neg (fun h' => this (hiff.mpr h'))]
    simp only [List.length_map] at h
    show (match solveLast _ B.length with | some _ => B | none => B ++ [i]) = B ++ [i]
    rw [h]

theorem inSpanW_scale {W W' : ℕ → FQpair.Fk k} {l : FQpair.Fk k} (hl : l ≠ 0) (h : ∀ j, W' j = l * W j)
    (B : List ℕ) (i : ℕ) : InSpanW W' B i ↔ InSpanW W B i := by
  simp only [InSpanW, h]
  apply exists_congr
  intro x
  have : ∑ j ∈ Finset.range B.length, (x j : FQpair.Fk k) * (l * W (B.getD j 0)) =
      l * ∑ j ∈ Finset.range B.length, (x j : FQpair.Fk k) * W (B.getD j 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [this]
  exact mul_right_inj' hl

theorem basisW_scale {W W' : ℕ → FQpair.Fk k} {l : FQpair.Fk k} (hl : l ≠ 0) (h : ∀ j, W' j = l * W j)
    (n : ℕ) : basisW W' n = basisW W n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih => rw [basisW_succ, basisW_succ, ih, inSpanW_scale hl h]

theorem basisW_lt (W : ℕ → FQpair.Fk k) : ∀ n, ∀ j ∈ basisW W n, j < n
  | 0, j, h => by simp [basisW] at h
  | n + 1, j, h => by
    rw [basisW_succ] at h
    split_ifs at h
    · exact Nat.lt_succ_of_lt (basisW_lt W n j h)
    · rcases List.mem_append.mp h with h | h
      · exact Nat.lt_succ_of_lt (basisW_lt W n j h)
      · rw [List.mem_singleton.mp h]; exact Nat.lt_succ_self n

theorem getD_append_lt (B : List ℕ) (i j : ℕ) (hj : j < B.length) : (B ++ [i]).getD j 0 = B.getD j 0 :=
  List.getD_append _ _ _ _ hj

theorem getD_append_eq (B : List ℕ) (i : ℕ) : (B ++ [i]).getD B.length 0 = i := by
  rw [List.getD_append_right _ _ _ _ le_rfl]; simp

/-- **The basis is independent.** -/
theorem basisW_indep (W : ℕ → FQpair.Fk k) : ∀ n (y : ℕ → ℚ),
    ∑ j ∈ Finset.range (basisW W n).length, (y j : FQpair.Fk k) * W ((basisW W n).getD j 0) = 0 →
      ∀ j < (basisW W n).length, y j = 0
  | 0, y, _, j, hj => by simp [basisW] at hj
  | n + 1, y, h, j, hj => by
    rw [basisW_succ] at h hj
    split_ifs at h hj with hs
    · exact basisW_indep W n y h j hj
    · set B := basisW W n
      rw [List.length_append, List.length_singleton, Finset.sum_range_succ, getD_append_eq] at h
      have hsum : ∑ j ∈ Finset.range B.length, (y j : FQpair.Fk k) * W ((B ++ [n]).getD j 0) =
          ∑ j ∈ Finset.range B.length, (y j : FQpair.Fk k) * W (B.getD j 0) :=
        Finset.sum_congr rfl fun j hj => by rw [getD_append_lt _ _ _ (Finset.mem_range.mp hj)]
      rw [hsum] at h
      have hlast : y B.length = 0 := by
        by_contra hne
        apply hs
        refine ⟨fun j => -y j / y B.length, ?_⟩
        have hne' : (y B.length : FQpair.Fk k) ≠ 0 := by exact_mod_cast hne
        have : ∑ j ∈ Finset.range B.length, (y j : FQpair.Fk k) * W (B.getD j 0) =
            -((y B.length : FQpair.Fk k) * W n) := eq_neg_of_add_eq_zero_left h
        calc ∑ j ∈ Finset.range B.length, ((-y j / y B.length : ℚ) : FQpair.Fk k) * W (B.getD j 0)
            = -(y B.length : FQpair.Fk k)⁻¹ *
                ∑ j ∈ Finset.range B.length, (y j : FQpair.Fk k) * W (B.getD j 0) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; push_cast; ring
          _ = W n := by rw [this]; field_simp
      rw [hlast, Rat.cast_zero, zero_mul, add_zero] at h
      rw [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact basisW_indep W n y h j hj
      · exact hlast

/-- **The basis spans.** -/
theorem basisW_span (W : ℕ → FQpair.Fk k) : ∀ n, ∀ i < n, InSpanW W (basisW W n) i
  | 0, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
    have ext : ∀ (B : List ℕ) (m i : ℕ), InSpanW W B i → InSpanW W (B ++ [m]) i := by
      rintro B m i ⟨x, hx⟩
      refine ⟨fun j => if j < B.length then x j else 0, ?_⟩
      rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
      simp only [lt_irrefl, if_false, Rat.cast_zero, zero_mul, add_zero]
      rw [← hx]
      exact Finset.sum_congr rfl fun j hj => by
        rw [if_pos (Finset.mem_range.mp hj), getD_append_lt _ _ _ (Finset.mem_range.mp hj)]
    rw [basisW_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · split_ifs
      · exact basisW_span W n i hi
      · exact ext _ _ _ (basisW_span W n i hi)
    · split_ifs with hs
      · exact hs
      · refine ⟨fun j => if j = (basisW W i).length then 1 else 0, ?_⟩
        rw [List.length_append, List.length_singleton, Finset.sum_range_succ, getD_append_eq]
        simp only [if_true, Rat.cast_one, one_mul]
        rw [Finset.sum_eq_zero, zero_add]
        intro j hj
        rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hj)), Rat.cast_zero, zero_mul]

/-! ### Build, F-S3: what `cleared` means -/

/-- The denominators' product. -/
noncomputable def Dof (rs : List (FQpair k)) : FQpair.Fk k :=
  ∏ j ∈ Finset.range rs.length, FQpair.ι (rs.getD j FQpair.one).d

/-- The values, padded by `0`. -/
noncomputable def Vof (rs : List (FQpair k)) (j : ℕ) : FQpair.Fk k :=
  if j < rs.length then FQpair.value (rs.getD j FQpair.one) else 0

theorem Dof_ne_zero (rs : List (FQpair k)) : Dof rs ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => FQpair.ι_ne_zero (rs.getD j FQpair.one).hd

theorem clearedFold_OK (rs : List (FQpair k)) (i : ℕ) : ∀ (l : List ℕ) (acc : SP), OK k acc →
    OK k (l.foldl (fun acc j => if j = i then acc else SP.mul acc ((rs.getD j FQpair.one).d.val)) acc)
  | [], _, h => h
  | j :: l, acc, h => by
    rw [List.foldl_cons]
    apply clearedFold_OK rs i l
    split_ifs
    · exact h
    · have := wf_mul h.1 (rs.getD j FQpair.one).d.wf h.2 (rs.getD j FQpair.one).d.bd
      exact ⟨this.1, this.2⟩

theorem clearedFold_ιs (rs : List (FQpair k)) (i : ℕ) : ∀ (l : List ℕ) (acc : SP),
    ιs k (l.foldl (fun acc j => if j = i then acc else SP.mul acc ((rs.getD j FQpair.one).d.val)) acc) =
      ιs k acc * (l.map fun j => if j = i then 1 else FQpair.ι (rs.getD j FQpair.one).d).prod
  | [], acc => by simp
  | j :: l, acc => by
    rw [List.foldl_cons, clearedFold_ιs rs i l, List.map_cons, List.prod_cons]
    split_ifs
    · ring
    · rw [ιs_mul]; simp only [FQpair.ι, ιs]; ring

theorem prod_range_list (f : ℕ → FQpair.Fk k) : ∀ n, ((List.range n).map f).prod = ∏ j ∈ Finset.range n, f j
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.prod_append, prod_range_list f n,
      Finset.prod_range_succ]; simp

theorem cleared_length (rs : List (FQpair k)) : (cleared rs).length = rs.length := by
  simp [cleared]

theorem cleared_OK (rs : List (FQpair k)) : ∀ q ∈ cleared rs, OK k q := by
  intro q hq
  simp only [cleared, List.mem_map] at hq
  obtain ⟨i, _, rfl⟩ := hq
  exact clearedFold_OK rs i _ _ ⟨(rs.getD i FQpair.one).n.wf, (rs.getD i FQpair.one).n.bd⟩

theorem Wof_cleared (rs : List (FQpair k)) (j : ℕ) : Wof k (cleared rs) j = Dof rs * Vof rs j := by
  by_cases hj : j < rs.length
  · rw [Wof, Vof, if_pos hj, List.getD_eq_getElem _ _ (by rw [cleared_length]; exact hj)]
    simp only [cleared, List.getElem_map, List.getElem_range]
    rw [clearedFold_ιs, prod_range_list, Dof, FQpair.value]
    have hd := FQpair.ι_ne_zero (rs.getD j FQpair.one).hd
    have hsplit : ∏ l ∈ Finset.range rs.length, FQpair.ι (rs.getD l FQpair.one).d =
        FQpair.ι (rs.getD j FQpair.one).d *
          ∏ l ∈ Finset.range rs.length, (if l = j then 1 else FQpair.ι (rs.getD l FQpair.one).d) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj)]
      congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj), if_pos rfl, one_mul]
      apply Finset.prod_congr rfl
      intro l hl
      rw [if_neg (Finset.ne_of_mem_erase hl)]
    rw [hsplit]
    simp only [ιs, FQpair.ι] at hd ⊢
    field_simp
  · rw [Wof, Vof, if_neg hj, mul_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [cleared_length]; omega)]
    exact ιs_c0

theorem basisIdx_cleared (rs : List (FQpair k)) :
    basisIdx (cleared rs) = basisW (Vof rs) rs.length := by
  rw [basisIdx_eq _ (cleared_OK rs), cleared_length]
  exact basisW_scale (Dof_ne_zero rs) (Wof_cleared rs) _

theorem Vof_eq {rs rs' : List (FQpair k)} (h : List.Forall₂ (FQpair.setoid k).r rs rs') :
    Vof rs = Vof rs' := by
  funext j
  rw [Vof, Vof, h.length_eq]
  split_ifs with hj
  · have hj' : j < rs.length := by rw [h.length_eq]; exact hj
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj]
    exact (FQpair.r_iff _ _).mp (h.get hj' hj)
  · rfl

theorem Vof_append_lt (rs : List (FQpair k)) (a : FQpair k) {j : ℕ} (hj : j < rs.length) :
    Vof (rs ++ [a]) j = Vof rs j := by
  rw [Vof, Vof, if_pos (by simp; omega), if_pos hj, List.getD_append _ _ _ _ hj]

theorem Vof_append_eq (rs : List (FQpair k)) (a : FQpair k) :
    Vof (rs ++ [a]) rs.length = FQpair.value a := by
  rw [Vof, if_pos (by simp), List.getD_append_right _ _ _ _ le_rfl]; simp

/-- `L` is the coordinate list of `t` relative to `V` on `B`. -/
def Coord (V : ℕ → FQpair.Fk k) (B : List ℕ) (t : FQpair.Fk k) (L : List ℚ) : Prop :=
  L.length = B.length ∧ ∑ j ∈ Finset.range B.length, (L.getD j 0 : FQpair.Fk k) * V (B.getD j 0) = t

/-- **Uniqueness of coordinates** relative to the basis. -/
theorem coord_unique {V : ℕ → FQpair.Fk k} {n : ℕ} {t : FQpair.Fk k} {L L' : List ℚ}
    (h : Coord V (basisW V n) t L) (h' : Coord V (basisW V n) t L') : L = L' := by
  have hz := basisW_indep V n (fun j => L.getD j 0 - L'.getD j 0) (by
    simp only [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, h.2, h'.2, sub_self])
  apply List.ext_getElem (h.1.trans h'.1.symm)
  intro j h1 h2
  have := hz j (h.1 ▸ h1)
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, sub_eq_zero] at this
  exact this

theorem B_lt {rs : List (FQpair k)} {j : ℕ} (hj : j < (basisW (Vof rs) rs.length).length) :
    (basisW (Vof rs) rs.length).getD j 0 < rs.length :=
  basisW_lt _ _ _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)

/-- **The frame, characterized:** coordinates when the element is in the basis's span, zeros
otherwise. -/
theorem frameR_spec (rs : List (FQpair k)) (a : FQpair k) :
    ((∃ y : ℕ → ℚ, ∑ j ∈ Finset.range (basisW (Vof rs) rs.length).length,
        (y j : FQpair.Fk k) * Vof rs ((basisW (Vof rs) rs.length).getD j 0) = FQpair.value a) →
      Coord (Vof rs) (basisW (Vof rs) rs.length) (FQpair.value a) (frameR rs a)) ∧
    ((¬ ∃ y : ℕ → ℚ, ∑ j ∈ Finset.range (basisW (Vof rs) rs.length).length,
        (y j : FQpair.Fk k) * Vof rs ((basisW (Vof rs) rs.length).getD j 0) = FQpair.value a) →
      frameR rs a = List.replicate (basisW (Vof rs) rs.length).length 0) := by
  set B := basisW (Vof rs) rs.length with hBdef
  set ps := cleared (rs ++ [a])
  have hps : ∀ q ∈ ps, OK k q := cleared_OK _
  have hget : ∀ j, OK k (ps.getD j (c 0)) := by
    intro j
    rw [List.getD_eq_getElem?_getD]
    cases h : ps[j]? with
    | none => exact ⟨trivial, trivial⟩
    | some q => exact hps q (List.mem_of_getElem? h)
  have hBs : ∀ q ∈ B.map (fun j => ps.getD j (c 0)), OK k q := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    exact hget j
  have hD := Dof_ne_zero (rs ++ [a])
  -- the selected images are `Dof · V`
  have eB : ∀ x : ℕ → ℚ, ∑ j ∈ Finset.range (B.map fun j => ps.getD j (c 0)).length,
      (x j : FQpair.Fk k) * ιs k ((B.map fun j => ps.getD j (c 0)).getD j (c 0)) =
      Dof (rs ++ [a]) * ∑ j ∈ Finset.range B.length, (x j : FQpair.Fk k) * Vof rs (B.getD j 0) := by
    intro x
    rw [List.length_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map,
      ← List.getD_eq_getElem _ 0 hj']
    have := Wof_cleared (rs ++ [a]) (B.getD j 0)
    rw [Wof, Vof_append_lt _ _ (B_lt hj')] at this
    rw [this]; ring
  have et : ιs k (ps.getD rs.length (c 0)) = Dof (rs ++ [a]) * FQpair.value a := by
    have := Wof_cleared (rs ++ [a]) rs.length
    rw [Wof, Vof_append_eq] at this
    exact this
  have hB : basisIdx (cleared rs) = B := basisIdx_cleared rs
  constructor
  · intro hex
    unfold frameR
    simp only
    rw [hB]
    cases h : solveLast (coeffRows ((B.map fun j => ps.getD j (c 0)) ++ [ps.getD rs.length (c 0)]))
        B.length with
    | none =>
      exfalso
      obtain ⟨y, hy⟩ := hex
      have h' : solveLast (coeffRows ((B.map fun j => ps.getD j (c 0)) ++ [ps.getD rs.length (c 0)]))
          (B.map fun j => ps.getD j (c 0)).length = none := by rw [List.length_map]; exact h
      apply sel_none hBs (hget _) h'
      refine ⟨y, ?_⟩
      rw [eB, et, hy]
    | some x =>
      have h' : solveLast (coeffRows ((B.map fun j => ps.getD j (c 0)) ++ [ps.getD rs.length (c 0)]))
          (B.map fun j => ps.getD j (c 0)).length = some x := by rw [List.length_map]; exact h
      obtain ⟨hs, he⟩ := sel_some hBs (hget _) h'
      rw [eB, et] at he
      rw [List.length_map] at hs
      have he' := mul_left_cancel₀ hD he
      show Coord (Vof rs) B (FQpair.value a) (x.toList.take B.length)
      refine ⟨by simp [hs], ?_⟩
      rw [← he']
      apply Finset.sum_congr rfl
      intro j hj
      congr 2
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (Finset.mem_range.mp hj),
        Array.getD_eq_getD_getElem?, Array.getElem?_toList]
  · intro hno
    unfold frameR
    simp only
    rw [hB]
    cases h : solveLast (coeffRows ((B.map fun j => ps.getD j (c 0)) ++ [ps.getD rs.length (c 0)]))
        B.length with
    | none => rfl
    | some x =>
      exfalso
      have h' : solveLast (coeffRows ((B.map fun j => ps.getD j (c 0)) ++ [ps.getD rs.length (c 0)]))
          (B.map fun j => ps.getD j (c 0)).length = some x := by rw [List.length_map]; exact h
      obtain ⟨_, he⟩ := sel_some hBs (hget _) h'
      rw [eB, et] at he
      exact hno ⟨fun j => x.getD j 0, mul_left_cancel₀ hD he⟩

/-- **F-S3a (proved; plan: the basis is decided by independence over `ℚ`, which depends only on
the classes; coordinates relative to an independent family are unique).** The width and frame do
not depend on the representatives. -/
theorem widthR_resp (rs rs' : List (FQpair k)) (h : List.Forall₂ (FQpair.setoid k).r rs rs') :
    widthR rs = widthR rs' := by
  rw [widthR, widthR, basisIdx_cleared, basisIdx_cleared, Vof_eq h, h.length_eq]
theorem frameR_resp (rs rs' : List (FQpair k)) (a a' : FQpair k)
    (h : List.Forall₂ (FQpair.setoid k).r rs rs') (ha : (FQpair.setoid k).r a a') :
    frameR rs a = frameR rs' a' := by
  have hV := Vof_eq h
  have hl := h.length_eq
  have hv : FQpair.value a = FQpair.value a' := (FQpair.r_iff _ _).mp ha
  have s1 := frameR_spec rs a
  have s2 := frameR_spec rs' a'
  rw [← hV, ← hl, ← hv] at s2
  by_cases hex : ∃ y : ℕ → ℚ, ∑ j ∈ Finset.range (basisW (Vof rs) rs.length).length,
      (y j : FQpair.Fk k) * Vof rs ((basisW (Vof rs) rs.length).getD j 0) = FQpair.value a
  · exact coord_unique (s1.1 hex) (s2.1 hex)
  · rw [s1.2 hex, s2.2 hex]

/-- Representatives of a list of classes (`Quotient.finChoice`), as a class of lists. -/
def repsOf (F : List (FQ k)) : Quotient (@piSetoid (Fin F.length) (fun _ => FQpair k)
    (fun _ => FQpair.setoid k)) :=
  Quotient.finChoice (fun i => F.get i)

/-- Pointwise-related representatives give related lists (proved). -/
theorem forall₂_ofFn {n : ℕ} (f g : Fin n → FQpair k) (h : ∀ i, (FQpair.setoid k).r (f i) (g i)) :
    List.Forall₂ (FQpair.setoid k).r (List.ofFn f) (List.ofFn g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih _ _ fun i => h i.succ)

/-- **F-D7 on classes.** The width and the frame, lifted by F-S3a. -/
def widthQ (F : List (FQ k)) : ℕ :=
  Quotient.lift (fun f : (i : Fin F.length) → FQpair k => widthR (List.ofFn f))
    (fun a b h => widthR_resp _ _ (forall₂_ofFn a b h)) (repsOf F)
def frameQ (F : List (FQ k)) (a : FQ k) : List ℚ :=
  Quotient.lift₂ (fun (f : (i : Fin F.length) → FQpair k) (x : FQpair k) => frameR (List.ofFn f) x)
    (fun a₁ _ a₂ _ h1 h2 => frameR_resp _ _ _ _ (forall₂_ofFn a₁ a₂ h1) h2) (repsOf F) a
def frameF (F : List (FQ k)) (a : FQ k) : Fin (widthQ F) → ℚ := fun i => (frameQ F a).getD i.val 0

/-! ### Build, F-S3: the frame on classes -/

/-- `toFrac` as a ring map. -/
noncomputable def toFracHom : FQ k →+* FQpair.Fk k :=
  { toFun := toFrac, map_one' := toFrac_one, map_mul' := toFrac_mul,
    map_zero' := toFrac_zero, map_add' := toFrac_add }

theorem repsOf_eq (F : List (FQ k)) :
    repsOf F = Quotient.mk _ (fun i : Fin F.length => (F.get i).out) := by
  unfold repsOf
  have : (fun i => F.get i) = fun i : Fin F.length => Quotient.mk (FQpair.setoid k) (F.get i).out :=
    funext fun i => (Quotient.out_eq _).symm
  rw [this]
  exact Quotient.finChoice_eq _

theorem widthQ_eq (F : List (FQ k)) :
    widthQ F = (basisW (Vof (List.ofFn fun i : Fin F.length => (F.get i).out)) F.length).length := by
  rw [widthQ, repsOf_eq]
  show widthR _ = _
  rw [widthR, basisIdx_cleared, List.length_ofFn]

theorem frameQ_eq (F : List (FQ k)) (a : FQ k) :
    frameQ F a = frameR (List.ofFn fun i : Fin F.length => (F.get i).out) a.out := by
  rw [frameQ, repsOf_eq]
  conv_lhs => rw [← Quotient.out_eq a]
  rfl

theorem Vof_ofFn (F : List (FQ k)) (i : ℕ) (hi : i < F.length) :
    Vof (List.ofFn fun i : Fin F.length => (F.get i).out) i = toFrac (F.get ⟨i, hi⟩) := by
  rw [Vof, if_pos (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_ofFn]
  conv_rhs => rw [← Quotient.out_eq (F.get ⟨i, hi⟩)]
  rfl

theorem toFrac_out (x : FQ k) : FQpair.value x.out = toFrac x := by
  conv_rhs => rw [← Quotient.out_eq x]
  rfl

/-- In `F`'s span, the frame is the coordinate list. -/
theorem frame_coord (F : List (FQ k)) (c : Fin F.length → ℚ) (x : FQ k)
    (hx : toFrac x = ∑ i, (c i : FQpair.Fk k) * toFrac (F.get i)) :
    Coord (Vof (List.ofFn fun i : Fin F.length => (F.get i).out))
      (basisW (Vof (List.ofFn fun i : Fin F.length => (F.get i).out)) F.length) (toFrac x)
      (frameR (List.ofFn fun i : Fin F.length => (F.get i).out) x.out) := by
  classical
  set rs := List.ofFn fun i : Fin F.length => (F.get i).out
  have hl : rs.length = F.length := List.length_ofFn
  have sp := (frameR_spec rs x.out).1
  rw [toFrac_out, hl] at sp
  apply sp
  set V := Vof rs
  set B := basisW V F.length
  have hspan : ∀ i : Fin F.length, ∃ y : ℕ → ℚ,
      ∑ j ∈ Finset.range B.length, (y j : FQpair.Fk k) * V (B.getD j 0) = V i := fun i =>
    basisW_span V F.length i i.isLt
  choose X hX using hspan
  refine ⟨fun j => ∑ i, c i * X i j, ?_⟩
  rw [hx]
  simp only [Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [show toFrac (F.get i) = V i from (Vof_ofFn F i i.isLt).symm, ← hX i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem toFrac_comb (F : List (FQ k)) (c : Fin F.length → ℚ) :
    toFrac (∑ i, (c i : FQ k) * F.get i) = ∑ i, (c i : FQpair.Fk k) * toFrac (F.get i) := by
  show toFracHom (∑ i, (c i : FQ k) * F.get i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  congr 1
  exact toFrac_ratCast (c i)

/-- **F-S3b (proved; plan: P-S coefficient extraction (`monos` is `den`'s coefficients), the solver's
specification (`solveArr_eq`), uniqueness).** `ConstSpan`'s `frame_lin` for `widthQ`/`frameF`. -/
theorem frame_lin' (F : List (FQ k)) (c : Fin F.length → ℚ) :
    frameF F (∑ i, (c i : FQ k) * F.get i) = ∑ i, c i • frameF F (F.get i) := by
  classical
  set rs := List.ofFn fun i : Fin F.length => (F.get i).out
  set V := Vof rs
  set B := basisW V F.length
  have hL := frame_coord F c _ (toFrac_comb F c)
  have hLi : ∀ i : Fin F.length, Coord V B (toFrac (F.get i)) (frameR rs (F.get i).out) := fun i =>
    frame_coord F (fun i' => if i' = i then 1 else 0) (F.get i) (by
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
      simp)
  set L' : List ℚ := (List.range B.length).map fun j =>
    ∑ i, c i * (frameR rs (F.get i).out).getD j 0
  have hL' : Coord V B (toFrac (∑ i, (c i : FQ k) * F.get i)) L' := by
    refine ⟨by simp [L'], ?_⟩
    rw [toFrac_comb]
    have e : ∀ j ∈ Finset.range B.length, ((L'.getD j 0 : ℚ) : FQpair.Fk k) =
        ∑ i, (c i : FQpair.Fk k) * ((frameR rs (F.get i).out).getD j 0 : FQpair.Fk k) := by
      intro j hj
      rw [List.getD_eq_getElem _ _ (by simpa [L'] using Finset.mem_range.mp hj)]
      simp [L']
    rw [Finset.sum_congr rfl (fun j hj => by rw [e j hj])]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← (hLi i).2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hEq := coord_unique hL hL'
  funext j
  have hj : (j : ℕ) < B.length := lt_of_lt_of_eq j.isLt (widthQ_eq F)
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, frameF, frameQ_eq]
  rw [hEq, List.getD_eq_getElem _ _ (by simpa [L'] using hj), List.getElem_map, List.getElem_range]
/-- **F-S3c (proved; plan: as F-S3b, with the basis spanning `F` over `ℚ`).** `ConstSpan`'s
`frame_inj` for `widthQ`/`frameF`. -/
theorem frame_inj' (F : List (FQ k)) (c : Fin F.length → ℚ) :
    frameF F (∑ i, (c i : FQ k) * F.get i) = 0 → ∑ i, (c i : FQ k) * F.get i = 0 := by
  intro h0
  set rs := List.ofFn fun i : Fin F.length => (F.get i).out
  set B := basisW (Vof rs) F.length
  have hL := frame_coord F c _ (toFrac_comb F c)
  apply toFrac_injective
  rw [toFrac_zero, ← hL.2]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' : j < widthQ F := lt_of_lt_of_eq (Finset.mem_range.mp hj) (widthQ_eq F).symm
  have := congrFun h0 ⟨j, hj'⟩
  simp only [frameF, frameQ_eq, Pi.zero_apply] at this
  rw [this, Rat.cast_zero, zero_mul]

instance instConstSpan : Risch.S2.ConstSpan (FQ k) where
  width := widthQ
  frame := frameF
  frame_lin := frame_lin'
  frame_inj := frame_inj'

end FQ

end Risch.FF
