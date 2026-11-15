import Risch.NonVac.Defs

/-!
# ADR 0030, M2: `Val.ev` of the value-ring operations

Given root values `z` with `z_kᴺᵏ = φ(g_k)` and exponent lists of length `m = z.length`, `Val.ev`
is additive and multiplicative on the canonical-form operations (`ins`, `norm`, `add`, `neg`,
`reduceMono`, `mul`, `pow`, `const`, `one`), reads `pure?` values as `φ c`, and is compatible
with lifting (`liftVal`) and with `addRoot`'s padding. These are L1's lemmas (ADR 0030 §3, review
N-1). Also: the operations keep every exponent list of length `m` (`Len`).
-/

namespace Risch.NonVac

universe u

variable {L : Type u} [Field L] {n : ℕ}

/-- The monomial `∏ z_kᵉᵏ` (over the common length). -/
def mono (z : List L) (e : List ℕ) : L := ((e.zip z).map fun q => q.2 ^ q.1).prod

/-- One term `φ(c)·∏ z_kᵉᵏ`. -/
def term (φ : Lvl n →+* L) (z : List L) (t : List ℕ × Lvl n) : L := φ t.2 * mono z t.1

theorem ev_eq (φ : Lvl n →+* L) (z : List L) (v : Val n) :
    Val.ev φ z v = (v.map (term φ z)).sum := rfl

@[simp] theorem ev_nil (φ : Lvl n →+* L) (z : List L) : Val.ev φ z ([] : Val n) = 0 := rfl

theorem ev_cons (φ : Lvl n →+* L) (z : List L) (t : List ℕ × Lvl n) (v : Val n) :
    Val.ev φ z (t :: v) = term φ z t + Val.ev φ z v := by
  simp [ev_eq]

theorem ev_append (φ : Lvl n →+* L) (z : List L) (a b : Val n) :
    Val.ev φ z (a ++ b) = Val.ev φ z a + Val.ev φ z b := by
  simp [ev_eq]

theorem mono_replicate_zero (z : List L) (m : ℕ) : mono z (List.replicate m 0) = 1 := by
  induction m generalizing z with
  | zero => simp [mono]
  | succ m ih =>
    cases z with
    | nil => simp [mono]
    | cons a z => simpa [mono, List.replicate_succ] using ih z

theorem mono_of_all_zero (z : List L) (e : List ℕ) (h : e.all (· = 0) = true) : mono z e = 1 := by
  induction e generalizing z with
  | nil => simp [mono]
  | cons a e ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases z with
    | nil => simp [mono]
    | cons b z => simpa [mono, h.1] using ih z h.2

/-! ## Insertion and canonical form -/

theorem ev_ins (φ : Lvl n →+* L) (z : List L) (v : Val n) (t : List ℕ × Lvl n) :
    Val.ev φ z (Val.ins v t) = Val.ev φ z v + term φ z t := by
  induction v with
  | nil =>
    unfold Val.ins
    split_ifs with h
    · simp [term, h]
    · simp [ev_cons]
  | cons s rest ih =>
    unfold Val.ins
    split_ifs with h1 h2 h3 h4
    · -- like terms cancel
      have : term φ z s + term φ z t = 0 := by
        rw [term, term, h1, ← add_mul, ← map_add, h2, map_zero, zero_mul]
      simp only [ev_cons]; linear_combination -this
    · simp only [ev_cons, term, h1, map_add]; ring
    · rw [term, h4, map_zero, zero_mul, add_zero]
    · simp only [ev_cons]; ring
    · simp only [ev_cons, ih]; ring

theorem ev_foldl_ins (φ : Lvl n →+* L) (z : List L) (v acc : Val n) :
    Val.ev φ z (v.foldl Val.ins acc) = Val.ev φ z acc + Val.ev φ z v := by
  induction v generalizing acc with
  | nil => simp
  | cons t v ih => rw [List.foldl_cons, ih, ev_ins, ev_cons]; ring

theorem ev_norm (φ : Lvl n →+* L) (z : List L) (v : Val n) :
    Val.ev φ z (Val.norm v) = Val.ev φ z v := by
  rw [Val.norm, ev_foldl_ins]; simp

theorem ev_add (φ : Lvl n →+* L) (z : List L) (a b : Val n) :
    Val.ev φ z (Val.add a b) = Val.ev φ z a + Val.ev φ z b := by
  rw [Val.add, ev_norm, ev_append]

theorem ev_neg (φ : Lvl n →+* L) (z : List L) (a : Val n) :
    Val.ev φ z (Val.neg a) = - Val.ev φ z a := by
  induction a with
  | nil => simp [Val.neg]
  | cons t a ih =>
    simp only [Val.neg, List.map_cons] at ih ⊢
    rw [ev_cons, ev_cons, ih, term, term, map_neg]; ring

theorem ev_const (φ : Lvl n →+* L) (z : List L) (m : ℕ) (c : Lvl n) :
    Val.ev φ z (Val.const m c) = φ c := by
  rw [Val.const, ev_norm, ev_cons, ev_nil, term, mono_replicate_zero]; ring

theorem ev_one (φ : Lvl n →+* L) (z : List L) (m : ℕ) : Val.ev φ z (Val.one m : Val n) = 1 := by
  rw [Val.one, ev_cons, ev_nil, term, mono_replicate_zero]; simp

theorem ev_pure (φ : Lvl n →+* L) (z : List L) {v : Val n} {c : Lvl n} (h : v.pure? = some c) :
    Val.ev φ z v = φ c := by
  match v, h with
  | [], h =>
    simp only [Val.pure?, Option.some.injEq] at h
    subst h; simp
  | [(e, c')], h =>
    simp only [Val.pure?] at h
    split_ifs at h with he
    cases h
    rw [ev_cons, ev_nil, term, mono_of_all_zero z e he]; ring

/-! ## Products -/

theorem mono_zipWith_add (z : List L) :
    ∀ (e₁ e₂ : List ℕ), e₁.length = z.length → e₂.length = z.length →
      mono z (List.zipWith (· + ·) e₁ e₂) = mono z e₁ * mono z e₂ := by
  induction z with
  | nil => intro e₁ e₂ h₁ h₂; simp [mono]
  | cons a z ih =>
    intro e₁ e₂ h₁ h₂
    match e₁, e₂, h₁, h₂ with
    | x :: e₁, y :: e₂, h₁, h₂ =>
      simp only [List.length_cons, add_left_inj] at h₁ h₂
      have := ih e₁ e₂ h₁ h₂
      simp only [mono, List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons,
        List.prod_cons] at this ⊢
      rw [this, pow_add]; ring

/-- **`reduceMono` keeps the term**, given the relations `z_kᴺᵏ = φ(g_k)`. -/
theorem term_reduceMono (φ : Lvl n →+* L) :
    ∀ (z : List L) (rels : List (RootRel n)) (e : List ℕ) (c : Lvl n),
      rels.length = z.length → e.length = z.length →
      (∀ i (hz : i < z.length) (hr : i < rels.length), z[i] ^ (rels[i]).N = φ (rels[i]).g) →
      term φ z (Val.reduceMono rels e c) = φ c * mono z e := by
  intro z
  induction z with
  | nil =>
    intro rels e c hr he _
    rw [List.length_nil, List.length_eq_zero_iff] at hr he
    subst hr; subst he; simp [Val.reduceMono, term, mono]
  | cons a z ih =>
    intro rels e c hr he hrel
    match rels, e, hr, he with
    | r :: rels, x :: e, hr, he =>
      simp only [List.length_cons, add_left_inj] at hr he
      have hrel' : ∀ i (hz : i < z.length) (hr : i < rels.length),
          z[i] ^ (rels[i]).N = φ (rels[i]).g := fun i hz hr' =>
        hrel (i + 1) (by simp; omega) (by simp; omega)
      have h0 : a ^ r.N = φ r.g := hrel 0 (by simp) (by simp)
      set c' : Lvl n := if x / r.N = 0 then c else c * r.g ^ (x / r.N) with hc'
      have ih' := ih rels e c' hr he hrel'
      simp only [Val.reduceMono, term, mono, List.zip_cons_cons, List.map_cons,
        List.foldl_cons, List.prod_cons] at ih' ⊢
      rw [show (if x / r.N = 0 then c else c * r.g ^ (x / r.N)) = c' from rfl]
      rw [mul_left_comm, ih']
      have hφc : φ c' = φ c * (φ r.g) ^ (x / r.N) := by
        rw [hc']; split_ifs with hq
        · rw [hq, pow_zero, mul_one]
        · rw [map_mul, map_pow]
      rw [hφc, ← h0, ← pow_mul]
      conv_rhs => rw [← Nat.div_add_mod x r.N, pow_add]
      ring

/-- Every exponent list of `v` has length `m`. -/
def Len (m : ℕ) (v : Val n) : Prop := ∀ t ∈ v, t.1.length = m

theorem len_ins {m : ℕ} {v : Val n} {t : List ℕ × Lvl n} (hv : Len m v) (ht : t.1.length = m) :
    Len m (Val.ins v t) := by
  induction v with
  | nil =>
    unfold Val.ins; split_ifs
    · intro s hs; simp at hs
    · intro s hs; simp at hs; rw [hs]; exact ht
  | cons s rest ih =>
    have hs : s.1.length = m := hv s (by simp)
    have hrest : Len m rest := fun u hu => hv u (by simp [hu])
    unfold Val.ins
    split_ifs
    · exact hrest
    · intro u hu; simp at hu; rcases hu with rfl | hu
      · exact hs
      · exact hrest u hu
    · exact hv
    · intro u hu; simp at hu; rcases hu with rfl | rfl | hu
      · exact ht
      · exact hs
      · exact hrest u hu
    · intro u hu; simp at hu; rcases hu with rfl | hu
      · exact hs
      · exact ih hrest u hu

theorem len_foldl_ins {m : ℕ} (v acc : Val n) (hv : Len m v) (hacc : Len m acc) :
    Len m (v.foldl Val.ins acc) := by
  induction v generalizing acc with
  | nil => exact hacc
  | cons t v ih =>
    exact ih _ (fun u hu => hv u (by simp [hu])) (len_ins hacc (hv t (by simp)))

theorem len_norm {m : ℕ} {v : Val n} (hv : Len m v) : Len m (Val.norm v) :=
  len_foldl_ins v [] hv (fun _ h => by simp at h)

theorem len_add {m : ℕ} {a b : Val n} (ha : Len m a) (hb : Len m b) : Len m (Val.add a b) :=
  len_norm (fun t ht => by
    rcases List.mem_append.mp ht with h | h
    · exact ha t h
    · exact hb t h)

theorem len_neg {m : ℕ} {a : Val n} (ha : Len m a) : Len m (Val.neg a) := by
  intro t ht; simp only [Val.neg, List.mem_map] at ht
  obtain ⟨s, hs, rfl⟩ := ht; exact ha s hs

theorem len_const (m : ℕ) (c : Lvl n) : Len m (Val.const m c) :=
  len_norm (fun t ht => by simp at ht; rw [ht]; simp)

theorem len_one (m : ℕ) : Len m (Val.one m : Val n) := by
  intro t ht; simp [Val.one] at ht; rw [ht]; simp

theorem len_reduceMono (rels : List (RootRel n)) (e : List ℕ) (c : Lvl n) :
    (Val.reduceMono rels e c).1.length = min e.length rels.length := by
  simp [Val.reduceMono]

theorem len_mul {m : ℕ} {rels : List (RootRel n)} (hr : rels.length = m) {a b : Val n}
    (ha : Len m a) (hb : Len m b) : Len m (Val.mul rels a b) := by
  apply len_norm
  intro t ht
  simp only [List.mem_flatMap, List.mem_map] at ht
  obtain ⟨s, hs, u, hu, rfl⟩ := ht
  rw [len_reduceMono, List.length_zipWith, ha s hs, hb u hu, hr]; simp

theorem len_pow {m : ℕ} {rels : List (RootRel n)} (hr : rels.length = m) {a : Val n}
    (ha : Len m a) (k : ℕ) : Len m (Val.pow rels m a k) := by
  unfold Val.pow
  induction k with
  | zero => simpa using len_one m
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact len_mul hr ih ha

section Mul

variable (φ : Lvl n →+* L) {z : List L} {rels : List (RootRel n)}
  (hr : rels.length = z.length)
  (hrel : ∀ i (hz : i < z.length) (hr : i < rels.length), z[i] ^ (rels[i]).N = φ (rels[i]).g)

include hr hrel in
theorem ev_mul {a b : Val n} (ha : Len z.length a) (hb : Len z.length b) :
    Val.ev φ z (Val.mul rels a b) = Val.ev φ z a * Val.ev φ z b := by
  rw [Val.mul, ev_norm]
  induction a with
  | nil => simp
  | cons s a ih =>
    have hs : s.1.length = z.length := ha s (by simp)
    rw [List.flatMap_cons, ev_append, ih (fun t ht => ha t (by simp [ht])), ev_cons, add_mul]
    congr 1
    clear ih
    induction b with
    | nil => simp
    | cons t b ihb =>
      have ht : t.1.length = z.length := hb t (by simp)
      rw [List.map_cons, ev_cons, ihb (fun u hu => hb u (by simp [hu])), ev_cons,
        term_reduceMono φ z rels _ _ hr (by rw [List.length_zipWith, hs, ht]; simp) hrel,
        mono_zipWith_add z _ _ hs ht, term, term, map_mul]
      ring

include hr hrel in
theorem ev_pow {a : Val n} (ha : Len z.length a) (k : ℕ) :
    Val.ev φ z (Val.pow rels z.length a k) = Val.ev φ z a ^ k := by
  unfold Val.pow
  induction k with
  | zero => simpa using ev_one φ z z.length
  | succ k ih =>
    have hl := len_pow (n := n) hr ha k
    unfold Val.pow at hl
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ev_mul φ hr hrel hl ha, ih, pow_succ]

end Mul

/-! ## Lifting and padding -/

theorem ev_liftVal (φ : Lvl (n + 1) →+* L) (z : List L) (v : Val n) :
    Val.ev φ z (MSt.liftVal v) = Val.ev (φ.comp Lvl.up) z v := by
  simp [Val.ev, MSt.liftVal, List.map_map, Function.comp_def]

/-- A monomial does not see entries of `z` beyond its exponent list. -/
theorem mono_take (z : List L) (e : List ℕ) : mono (z.take e.length) e = mono z e := by
  induction e generalizing z with
  | nil => simp [mono]
  | cons x e ih =>
    cases z with
    | nil => simp [mono]
    | cons a z =>
      have := ih z
      simp only [mono] at this ⊢
      simp only [List.length_cons, List.take_succ_cons, List.zip_cons_cons, List.map_cons,
        List.prod_cons, this]

theorem mono_pad (z : List L) (e : List ℕ) : mono z (e ++ [0]) = mono z e := by
  induction e generalizing z with
  | nil => cases z <;> simp [mono]
  | cons x e ih =>
    cases z with
    | nil => simp [mono]
    | cons a z =>
      have := ih z
      simp only [mono] at this ⊢
      simp only [List.cons_append, List.zip_cons_cons, List.map_cons, List.prod_cons, this]

/-- `addRoot`'s padding: read with one more root value, a padded value is the old one. -/
theorem ev_pad (φ : Lvl n →+* L) (z : List L) {m : ℕ} {v : Val n} (hv : Len m v) :
    Val.ev φ z (v.map fun t => (t.1 ++ [0], t.2)) = Val.ev φ (z.take m) v := by
  induction v with
  | nil => simp
  | cons t v ih =>
    have ht : t.1.length = m := hv t (by simp)
    rw [List.map_cons, ev_cons, ev_cons, ih (fun u hu => hv u (by simp [hu])), term, term,
      mono_pad, ← ht, mono_take]

theorem ev_take (φ : Lvl n →+* L) (z : List L) {m : ℕ} {v : Val n} (hv : Len m v) :
    Val.ev φ (z.take m) v = Val.ev φ z v := by
  induction v with
  | nil => simp
  | cons t v ih =>
    have ht : t.1.length = m := hv t (by simp)
    rw [ev_cons, ev_cons, ih (fun u hu => hv u (by simp [hu])), term, term, ← ht, mono_take]


/-! ## `rootOf`'s reduced monomial (ADR 0030 F7, review L-3) -/

/-- The monomial with one nonzero exponent `e` at index `i` reads `zᵢᵉ`. -/
theorem mono_set_replicate : ∀ (z : List L) (M i e : ℕ) (hz : z.length = M) (hi : i < M),
    mono z ((List.replicate M 0).set i e) = z[i]'(by omega) ^ e
  | [], M, i, e, hz, hi => by simp at hz; omega
  | a :: z, M + 1, 0, e, hz, _ => by
    have := mono_replicate_zero z M
    simp only [mono] at this
    simp [mono, List.replicate_succ, this]
  | a :: z, M + 1, i + 1, e, hz, hi => by
    have ih := mono_set_replicate z M i e (by simpa using hz) (by omega)
    simp only [mono] at ih ⊢
    simp [List.replicate_succ, ih]
  | _ :: _, 0, _, _, hz, hi => by omega

/-- **`rootOf`'s reduction (L-3).** The reduced monomial the checker builds for `rootOf i m k`
(exponent `m mod N` at index `i`, coefficient `c₀·g^{⌊m/N⌋}`) evaluates to `φ(c₀)·zᵢᵐ`, given
`zᵢᴺ = φ g`. With `c₀ = ∏ρᵏ` this is the `exp` node's value. -/
theorem rootOf_reduce (φ : Lvl n →+* L) (z : List L) {M i N : ℕ}
    (hi : i < M) (hzl : z.length = M) (hN : 0 < N) {g : Lvl n} {zi : L} (hz : z[i]? = some zi)
    (hrel : zi ^ N = φ g) (hz0 : zi ≠ 0) (m : ℤ) (c₀ : Lvl n) :
    Val.ev φ z (Val.norm [((List.replicate M 0).set i (m % (N : ℤ)).toNat,
      c₀ * g ^ (m / (N : ℤ)))]) = φ c₀ * zi ^ m := by
  rw [ev_norm, ev_cons, ev_nil, add_zero, term, mono_set_replicate z M i _ hzl hi]
  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hz
  subst hz
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hmod : (((m % (N : ℤ)).toNat : ℕ) : ℤ) = m % (N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hN')
  rw [map_mul, map_zpow₀, ← hrel, ← zpow_natCast z[i] (m % (N : ℤ)).toNat, hmod,
    ← zpow_natCast z[i] N, ← zpow_mul, mul_assoc, ← zpow_add₀ hz0, Int.mul_ediv_add_emod]

end Risch.NonVac
