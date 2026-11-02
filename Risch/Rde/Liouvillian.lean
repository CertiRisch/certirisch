import Risch.Rde.LimIntStages
import Risch.Linear.ConstantSystem

/-!
# The Liouvillian cancellation case on the limited-integration path (ADR 0005, P9; pp.241–242)

`b = 0` (the invariant `invariant_chain`) and `t` primitive (`Dt = η₀ ∈ k`). The problem is
`Dp = Σ cᵢ qᵢ` with `deg p ≤ n`.

* The coefficients of `Σ cᵢ qᵢ` above `n` must vanish (`deg Dp ≤ deg p` for primitive `t`). These
  are linear equations over `k` in the constants `c`; ConstantSystem (P6, Lemma 7.1.2) makes
  them constant rows.
* Then, for `j = n, n−1, …, 0`, the coefficient of `tʲ` gives the level-below problem
  `D pⱼ = Σₗ eₗ·coeff(Qₗ, j)` ((7.22) with `b = 0`), over the parameters `e` collected so far.
  Its answer (`ParamRdeAns`, checked) gives `pⱼ = Σ dᵣ fᵣ` with constant rows on `(e, d)`. The
  parameter list grows by `d`, and the rest of the problem is
  `D p'' = Σ e Q − D(pⱼ tʲ)`, which is linear in `(e, d)`.

The state of the rounds is `LState`; `LState.Rel` is its solution set, `liouRound` is the
exactness of one round, and `liouRun_spec` the induction. The output is a `ParamPolyOut` whose
parameters are all of `e` (the original `c` among them), linked to `c` by the rows `e_{emb i} = cᵢ`.
-/

namespace Risch.Rde

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η

/-! ## Polynomial helpers -/

omit [CharZero k] in
/-- `D(a·tʲ) = a′·tʲ + η₀·j·a·tʲ⁻¹` for primitive `t`. -/
theorem implicitDeriv_C_mul_X_pow (η₀ a : k) (j : ℕ) :
    (𝒟 (C η₀)) (C a * X ^ j) = C a′ * X ^ j + C (η₀ * j * a) * X ^ (j - 1) := by
  rw [implicitDeriv_mul, Differential.implicitDeriv_C, Derivation.leibniz_pow,
    Differential.implicitDeriv_X]
  simp only [nsmul_eq_mul, smul_eq_mul, map_mul, map_natCast]
  ring

omit [CharZero k] [Differential k] in
/-- Removing the coefficient of `tʲ` from a polynomial of degree `≤ j`. -/
theorem degree_sub_C_coeff_lt {x : k[X]} {j : ℕ} (hx : x.degree < ((j + 1 : ℕ) : WithBot ℕ)) :
    (x - C (x.coeff j) * X ^ j).degree < (j : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_sub, coeff_C_mul_X_pow]
  rcases eq_or_lt_of_le hi with rfl | hlt
  · simp
  · rw [ite_eq_right (by omega), sub_zero]
    exact (degree_lt_iff_coeff_zero _ _).mp hx i (by omega)

omit [CharZero k] [Differential k] in
theorem coeff_sum_C_mul {M : ℕ} (e : Fin M → k) (Q : Fin M → k[X]) (j : ℕ) :
    (∑ l, C (e l) * Q l).coeff j = ∑ l, e l * (Q l).coeff j := by
  rw [finsetSum_coeff]; simp only [coeff_C_mul]

omit [CharZero k] [Differential k] in
theorem sum_C_mul_C_mul_X_pow {r : ℕ} (d f : Fin r → k) (j : ℕ) :
    ∑ x, C (d x) * (C (f x) * X ^ j) = C (∑ x, d x * f x) * X ^ j := by
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [map_mul]; ring

/-! ## The state of the rounds -/

/-- The state: parameters `e : Fin M → k` (the original `c` at `emb`), the solution
contributions `P`, the remaining right sides `Q`, and constant rows on `e`. -/
structure LState (k : Type*) [Field k] (m : ℕ) where
  M : ℕ
  emb : Fin m → Fin M
  P : Fin M → k[X]
  Q : Fin M → k[X]
  rows : List (Fin M → k)

/-- `e` satisfies every row. -/
def RowsSat {M : ℕ} (rows : List (Fin M → k)) (e : Fin M → k) : Prop :=
  ∀ v ∈ rows, ∑ j, v j * e j = 0

/-- The solutions of a state with budget `j` (the remaining `p'` has degree `< j`). -/
def LState.Rel (η₀ : k) {m : ℕ} (S : LState k m) (j : ℕ) (c : Fin m → k) (p : k[X]) : Prop :=
  ∃ e : Fin S.M → k, IsConstVec e ∧ (∀ i, e (S.emb i) = c i) ∧ RowsSat S.rows e ∧
    ∃ p' : k[X], p'.degree < j ∧ (𝒟 (C η₀)) p' = ∑ l, C (e l) * S.Q l ∧
      p = ∑ l, C (e l) * S.P l + p'

/-- The round's level-below query: the coefficients of `tʲ` in the right sides. -/
def LState.query {m : ℕ} (S : LState k m) (j : ℕ) : Fin S.M → k := fun l => (S.Q l).coeff j

/-- The next state, from the answer `pⱼ = Σ dᵣ fᵣ`. -/
noncomputable def LState.next (η₀ : k) {m : ℕ} (S : LState k m) (j : ℕ) (ans : ParamRdeAns k S.M) :
    LState k m where
  M := S.M + ans.r
  emb := fun i => Fin.castAdd ans.r (S.emb i)
  P := Fin.append S.P fun x => C (ans.f x) * X ^ j
  Q := Fin.append (fun l => S.Q l - C ((S.Q l).coeff j) * X ^ j)
    fun x => -(C (η₀ * j * ans.f x) * X ^ (j - 1))
  rows := S.rows.map (fun v => Fin.append v 0) ++ List.ofFn ans.A

omit [CharZero k] in
theorem isConstVec_append {M r : ℕ} (e : Fin M → k) (d : Fin r → k) :
    IsConstVec (Fin.append e d) ↔ IsConstVec e ∧ IsConstVec d := by
  constructor
  · intro h
    exact ⟨fun l => by simpa using h (Fin.castAdd r l), fun x => by simpa using h (Fin.natAdd M x)⟩
  · rintro ⟨he, hd⟩ x
    refine Fin.addCases (fun l => ?_) (fun x => ?_) x
    · simpa using he l
    · simpa using hd x

omit [CharZero k] [Differential k] in
theorem rowsSat_next {M r : ℕ} (rows : List (Fin M → k)) {s : ℕ} (A : Fin s → Fin (M + r) → k)
    (e : Fin M → k) (d : Fin r → k) :
    RowsSat (rows.map (fun v => Fin.append v 0) ++ List.ofFn A) (Fin.append e d) ↔
      RowsSat rows e ∧ ∀ l, ∑ j, A l j * Fin.append e d j = 0 := by
  simp only [RowsSat, List.mem_append, List.mem_map, List.mem_ofFn]
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun l => h _ (Or.inr ⟨l, rfl⟩)⟩
    have := h _ (Or.inl ⟨v, hv, rfl⟩)
    simpa [Fin.sum_univ_add] using this
  · rintro ⟨h1, h2⟩ v (⟨w, hw, rfl⟩ | ⟨l, rfl⟩)
    · simpa [Fin.sum_univ_add] using h1 w hw
    · exact h2 l

/-- **One round is exact** (`b = 0`, primitive `t`): with a passing answer that spans, the
solutions of budget `j + 1` are those of the next state with budget `j`, and the degree
invariant `deg Qₗ < j` carries over. -/
theorem liouRound (η₀ : k) {m : ℕ} (S : LState k m) (j : ℕ) (ans : ParamRdeAns k S.M)
    (hQ : ∀ l, (S.Q l).degree < (j + 1 : ℕ)) (hchk : ans.Check 0 (S.query j))
    (hsp : ans.Spans 0 (S.query j)) :
    (∀ c p, S.Rel η₀ (j + 1) c p ↔ (S.next η₀ j ans).Rel η₀ j c p) ∧
      ∀ l, ((S.next η₀ j ans).Q l).degree < j := by
  -- the right sides of the next state, summed
  have hQsum : ∀ (e : Fin S.M → k) (d : Fin ans.r → k),
      ∑ l, C (Fin.append e d l) * (S.next η₀ j ans).Q l =
        ∑ l, C (e l) * S.Q l - C (∑ l, e l * S.query j l) * X ^ j -
          C (η₀ * j * ∑ x, d x * ans.f x) * X ^ (j - 1) := by
    intro e d
    simp only [LState.next, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_sub,
      Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, LState.query]
    rw [sum_C_mul_C_mul_X_pow, Finset.mul_sum, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
    have : ∀ x, C (d x) * (C (η₀ * ↑j * ans.f x) * X ^ (j - 1)) =
        C (η₀ * ↑j * (d x * ans.f x)) * X ^ (j - 1) := fun x => by rw [← mul_assoc, ← map_mul]; ring_nf
    simp only [this]
    ring
  have hPsum : ∀ (e : Fin S.M → k) (d : Fin ans.r → k),
      ∑ l, C (Fin.append e d l) * (S.next η₀ j ans).P l =
        ∑ l, C (e l) * S.P l + C (∑ x, d x * ans.f x) * X ^ j := by
    intro e d
    simp only [LState.next, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    rw [sum_C_mul_C_mul_X_pow]
  refine ⟨fun c p => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨e, he, hemb, hrows, p', hp'd, hD, rfl⟩
    -- the coefficient of `tʲ`: `(p'ⱼ)′ = Σ eₗ·coeff(Qₗ, j)`
    set a := p'.coeff j
    have hcoef : a′ + 0 * a = ∑ l, e l * S.query j l := by
      have := congrArg (fun x => x.coeff j) hD
      simp only [coeff_implicitDeriv_C, coeff_sum_C_mul] at this
      rw [coeff_eq_zero_of_degree_lt (hp'd.trans_le (by exact_mod_cast le_rfl) :
        p'.degree < (j + 1 : ℕ)), zero_mul, mul_zero, add_zero] at this
      rw [zero_mul, add_zero]; exact this
    obtain ⟨d, hd, hA, ha⟩ := hsp e a he hcoef
    refine ⟨Fin.append e d, (isConstVec_append e d).mpr ⟨he, hd⟩, fun i => by
      simp [LState.next, hemb i], (rowsSat_next S.rows ans.A e d).mpr ⟨hrows, hA⟩,
      p' - C a * X ^ j, degree_sub_C_coeff_lt hp'd, ?_, ?_⟩
    · erw [hQsum]; rw [map_sub, implicitDeriv_C_mul_X_pow, hD, ← ha]
      rw [zero_mul, add_zero] at hcoef
      rw [← hcoef]; ring
    · erw [hPsum]; rw [← ha]; ring
  · rintro ⟨e', he', hemb, hrows, p'', hp''d, hD, rfl⟩
    obtain ⟨e, d, rfl⟩ : ∃ e d, e' = Fin.append e d := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
    obtain ⟨he, hd⟩ := (isConstVec_append e d).mp he'
    obtain ⟨hrows', hA⟩ := (rowsSat_next S.rows ans.A e d).mp hrows
    set y := ∑ x, d x * ans.f x
    have hy := ParamRdeAns.sound 0 (S.query j) ans hchk e d he hd hA
    rw [zero_mul, add_zero] at hy
    refine ⟨e, he, fun i => by simpa [LState.next] using hemb i, hrows', C y * X ^ j + p'', ?_, ?_, ?_⟩
    · refine (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_pow_le _ _).trans_lt ?_) ?_)
      · exact_mod_cast Nat.lt_succ_self j
      · exact hp''d.trans (by exact_mod_cast Nat.lt_succ_self j)
    · rw [map_add, implicitDeriv_C_mul_X_pow, hD]; erw [hQsum]; rw [hy]; ring
    · erw [hPsum]; ring
  · intro l
    refine Fin.addCases (fun l => ?_) (fun x => ?_) l
    · simp only [LState.next, Fin.append_left]
      exact degree_sub_C_coeff_lt (hQ l)
    · simp only [LState.next, Fin.append_right, degree_neg]
      rcases j with _ | j
      · simp
      · exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Nat.lt_succ_self j)

/-! ## The run -/

open Classical in
/-- The rounds `j − 1, …, 0`. A failing answer rejects (`none`). -/
noncomputable def liouRun (η₀ : k) (oracle : (M : ℕ) → (Fin M → k) → ParamRdeAns k M) {m : ℕ} :
    ℕ → LState k m → Option (LState k m)
  | 0, S => some S
  | j + 1, S =>
    if (oracle S.M (S.query j)).Check 0 (S.query j) then
      liouRun η₀ oracle j (S.next η₀ j (oracle S.M (S.query j)))
    else none

open Classical in
/-- The level-below queries the rounds make. -/
noncomputable def liouQueries (η₀ : k) (oracle : (M : ℕ) → (Fin M → k) → ParamRdeAns k M)
    {m : ℕ} : ℕ → LState k m → List (Σ M : ℕ, Fin M → k)
  | 0, _ => []
  | j + 1, S =>
    ⟨S.M, S.query j⟩ ::
      if (oracle S.M (S.query j)).Check 0 (S.query j) then
        liouQueries η₀ oracle j (S.next η₀ j (oracle S.M (S.query j)))
      else []

/-- **The rounds are exact**, given that every answer to a query made spans. -/
theorem liouRun_spec (η₀ : k) (oracle : (M : ℕ) → (Fin M → k) → ParamRdeAns k M) {m : ℕ} :
    ∀ (j : ℕ) (S : LState k m), (∀ l, (S.Q l).degree < j) →
      (∀ x ∈ liouQueries η₀ oracle j S, (oracle x.1 x.2).Spans 0 x.2) →
      ∀ S', liouRun η₀ oracle j S = some S' →
        (∀ c p, S.Rel η₀ j c p ↔ S'.Rel η₀ 0 c p) ∧ ∀ l, (S'.Q l).degree < 0
  | 0, S, hQ, _, S', h => by
    simp only [liouRun, Option.some.injEq] at h
    subst h
    exact ⟨fun _ _ => Iff.rfl, hQ⟩
  | j + 1, S, hQ, hsp, S', h => by
    simp only [liouRun] at h
    split_ifs at h with hchk
    have hsp0 : (oracle S.M (S.query j)).Spans 0 (S.query j) :=
      hsp ⟨S.M, S.query j⟩ (by simp [liouQueries])
    obtain ⟨hR, hQ'⟩ := liouRound η₀ S j _ hQ hchk hsp0
    obtain ⟨hR', hQ''⟩ := liouRun_spec η₀ oracle j _ hQ' (fun x hx => hsp x (by
      simp only [liouQueries, ite_eq_left hchk]; exact List.mem_cons_of_mem _ hx)) S' h
    exact ⟨fun c p => (hR c p).trans (hR' c p), hQ''⟩

omit [CharZero k] in
/-- At budget `0` (all `Qₗ = 0`), the solutions are `p = Σ eₗ Pₗ`. -/
theorem LState.rel_zero (η₀ : k) {m : ℕ} (S : LState k m) (hQ : ∀ l, (S.Q l).degree < 0)
    (c : Fin m → k) (p : k[X]) :
    S.Rel η₀ 0 c p ↔ ∃ e : Fin S.M → k, IsConstVec e ∧ (∀ i, e (S.emb i) = c i) ∧
      RowsSat S.rows e ∧ p = ∑ l, C (e l) * S.P l := by
  have hQ0 : ∀ l, S.Q l = 0 := fun l => by simpa using hQ l
  constructor
  · rintro ⟨e, he, hemb, hrows, p', hp', -, rfl⟩
    have : p' = 0 := by simpa using hp'
    exact ⟨e, he, hemb, hrows, by rw [this, add_zero]⟩
  · rintro ⟨e, he, hemb, hrows, rfl⟩
    exact ⟨e, he, hemb, hrows, 0, by simp, by simp [hQ0], by rw [add_zero]⟩

/-! ## The initial state: the coefficients above `n` -/

/-- The part of `x` of degree `≤ n`. -/
noncomputable def lowPart (n : ℕ) (x : k[X]) : k[X] :=
  ∑ j ∈ Finset.range (n + 1), C (x.coeff j) * X ^ j

omit [CharZero k] [Differential k] in
theorem coeff_lowPart (n : ℕ) (x : k[X]) (i : ℕ) :
    (lowPart n x).coeff i = if i ≤ n then x.coeff i else 0 := by
  classical
  rw [lowPart, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

omit [CharZero k] [Differential k] in
theorem degree_lowPart_lt (n : ℕ) (x : k[X]) : (lowPart n x).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_lowPart, ite_eq_right (by omega)]

/-- The equations "the coefficient of `tʲ` in `Σ cᵢ qᵢ` vanishes", for `n < j ≤ n + max deg qᵢ`. -/
noncomputable def highEqs {m : ℕ} (q : Fin m → k[X]) (n : ℕ) : List (Risch.Linear.Eqn k m) :=
  (List.range' (n + 1) (Finset.univ.sup fun i => (q i).natDegree)).map
    fun j => (fun i => (q i).coeff j, 0)

open Classical in
/-- The initial state: parameters `c`, no contributions yet, right sides truncated at `n`, and the
rows of ConstantSystem (P6) applied to `highEqs`. -/
noncomputable def liouInit {m : ℕ} (q : Fin m → k[X]) (n : ℕ) : LState k m where
  M := m
  emb := id
  P := 0
  Q := fun i => lowPart n (q i)
  rows := (Risch.Linear.constantSystem (highEqs q n)).map Prod.fst

omit [CharZero k] in
/-- For constant `c`, the ConstantSystem rows say exactly that the coefficients above `n` vanish. -/
theorem rowsSat_liouInit {m : ℕ} (q : Fin m → k[X]) (n : ℕ) (c : Fin m → k) (hc : IsConstVec c) :
    RowsSat (liouInit q n).rows c ↔ ∀ j, n < j → ∑ i, c i * (q i).coeff j = 0 := by
  classical
  set E := highEqs q n
  have hspec := Risch.Linear.constantSystem_spec E
  -- every right side of the constant system is `0` (the zero vector is a constant solution)
  have hrhs : ∀ e ∈ Risch.Linear.constantSystem E, e.2 = 0 := by
    intro e he
    have h0 : Risch.Linear.Sat E 0 := by
      intro e' he'
      simp only [E, highEqs, List.mem_map] at he'
      obtain ⟨j, -, rfl⟩ := he'
      simp
    have := ((hspec.2 0 (fun _ => by simp)).mpr h0) e he
    rw [← this]; simp
  have hrows : RowsSat (liouInit q n).rows c ↔ Risch.Linear.Sat (Risch.Linear.constantSystem E) c := by
    simp only [RowsSat, liouInit, Risch.Linear.Sat]
    constructor
    · intro h e he
      rw [hrhs e he, ← h e.1 (List.mem_map.mpr ⟨e, he, rfl⟩)]; rfl
    · intro h v hv
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
      rw [← hrhs e he, ← h e he]; rfl
  rw [hrows, (hspec.2 c hc)]
  simp only [Risch.Linear.Sat, E, highEqs, List.mem_map, List.mem_range'_1]
  constructor
  · intro h j hj
    by_cases hjD : j < n + 1 + Finset.univ.sup fun i => (q i).natDegree
    · have := h _ ⟨j, ⟨hj, hjD⟩, rfl⟩
      simp only [dotProduct] at this
      rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [coeff_eq_zero_of_natDegree_lt, mul_zero]
      have := Finset.le_sup (f := fun i => (q i).natDegree) (Finset.mem_univ i)
      omega
  · rintro h e ⟨j, ⟨hj, -⟩, rfl⟩
    simp only [dotProduct]
    rw [← h j (by omega)]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [CharZero k] in
/-- **The initial state is exact.** -/
theorem liouInit_rel (η₀ : k) {m : ℕ} (q : Fin m → k[X]) (n : ℕ) (c : Fin m → k)
    (hc : IsConstVec c) (p : k[X]) :
    PolyParamRdeSol (C η₀) 1 0 q n c p ↔ (liouInit q n).Rel η₀ (n + 1) c p := by
  have hlow : ∀ (e : Fin m → k) (i : ℕ), (∑ l, C (e l) * (liouInit q n).Q l).coeff i =
      if i ≤ n then (∑ l, C (e l) * q l).coeff i else 0 := by
    intro e i
    simp only [liouInit, coeff_sum_C_mul, coeff_lowPart]
    split_ifs <;> simp
  constructor
  · rintro ⟨-, hpn, hD⟩
    rw [one_mul, zero_mul, add_zero] at hD
    have hpd : p.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
      rcases hpn with rfl | hpn
      · simp
      · exact (degree_le_natDegree).trans_lt (by exact_mod_cast (by omega : p.natDegree < n + 1))
    have hhigh : ∀ j, n < j → ∑ i, c i * (q i).coeff j = 0 := by
      intro j hj
      rw [← coeff_sum_C_mul, ← hD]
      exact coeff_eq_zero_of_degree_lt ((degree_implicitDeriv_C_le η₀ p).trans_lt
        (hpd.trans_le (by exact_mod_cast hj)))
    refine ⟨c, hc, fun _ => rfl, (rowsSat_liouInit q n c hc).mpr hhigh, p, hpd, ?_, by
      simp [liouInit]⟩
    ext i
    erw [hlow]; rw [← hD]
    split_ifs with hi
    · rfl
    · rw [hD, coeff_sum_C_mul]; exact hhigh i (by omega)
  · rintro ⟨e, -, hemb, hrows, p', hpd, hD, rfl⟩
    obtain rfl : e = c := funext hemb
    have hhigh := (rowsSat_liouInit q n e hc).mp hrows
    refine ⟨hc, ?_, ?_⟩
    · simp only [liouInit, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      by_cases hp0 : p' = 0
      · exact Or.inl hp0
      · right
        have := (degree_eq_natDegree hp0) ▸ hpd
        have : p'.natDegree < n + 1 := by exact_mod_cast this
        omega
    · simp only [liouInit, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, one_mul,
        zero_mul, add_zero]
      ext i
      rw [hD]; erw [hlow]
      split_ifs with hi
      · rfl
      · erw [coeff_sum_C_mul]; exact (hhigh i (by omega)).symm

/-! ## The output -/

/-- The output: the parameters are all of `e`, with the rows of the state and the link rows
`e_{emb i} − cᵢ = 0`. -/
noncomputable def LState.toOut {m : ℕ} (S : LState k m) : ParamPolyOut k m where
  r := S.M
  h := S.P
  s := S.rows.length + m
  A := Fin.append (fun l => Fin.append (0 : Fin m → k) (S.rows.get l))
    fun i => Fin.append (-(Pi.single i (1 : k))) (Pi.single (S.emb i) 1)

omit [CharZero k] [Differential k] in
/-- The rows of the output: the state's rows on `e`, and the link rows. -/
theorem linkRows_iff {m M len : ℕ} (rows : Fin len → Fin M → k) (emb : Fin m → Fin M)
    (c : Fin m → k) (d : Fin M → k) :
    (∀ l : Fin (len + m), ∑ j : Fin (m + M),
        Fin.append (fun l => Fin.append (0 : Fin m → k) (rows l))
          (fun i => Fin.append (-(Pi.single i (1 : k))) (Pi.single (emb i) 1)) l j *
          Fin.append c d j = 0) ↔
      (∀ l, ∑ j, rows l j * d j = 0) ∧ ∀ i, d (emb i) = c i := by
  classical
  rw [Fin.forall_fin_add]
  apply and_congr
  · simp [Fin.sum_univ_add]
  · refine forall_congr' fun i => ?_
    simp only [Fin.append_right, Fin.sum_univ_add, Fin.append_left, Pi.neg_apply, Pi.single_apply,
      neg_mul, ite_mul, one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [neg_add_eq_zero, eq_comm]

omit [CharZero k] in
theorem LState.toOut_sol {m : ℕ} (S : LState k m) (c : Fin m → k) (p : k[X]) :
    S.toOut.Sol c p ↔ ∃ e : Fin S.M → k, IsConstVec e ∧ (∀ i, e (S.emb i) = c i) ∧
      RowsSat S.rows e ∧ p = ∑ l, C (e l) * S.P l := by
  have hrow : ∀ (d : Fin S.M → k), (∀ l, ∑ j, S.toOut.A l j * Fin.append c d j = 0) ↔
      RowsSat S.rows d ∧ ∀ i, d (S.emb i) = c i := by
    intro d
    have hL : RowsSat S.rows d ↔ ∀ l, ∑ j, S.rows.get l j * d j = 0 := by
      constructor
      · intro h l; exact h _ (List.get_mem _ _)
      · intro h v hv
        obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hv
        exact h l
    rw [hL]
    exact linkRows_iff S.rows.get S.emb c d
  simp only [ParamPolyOut.Sol]
  constructor
  · rintro ⟨d, hd, hA, rfl⟩
    obtain ⟨h1, h2⟩ := (hrow d).mp hA
    exact ⟨d, hd, h2, h1, rfl⟩
  · rintro ⟨e, he, hemb, hrows, rfl⟩
    exact ⟨e, he, (hrow e).mpr ⟨hrows, hemb⟩, rfl⟩

/-! ## The stage -/

/-- **The Liouvillian cancellation case on the limited-integration path (pp.241–242)**: `b = 0`
and `t` primitive (`Dt = η₀`). The answers are checked (a failing one rejects). -/
noncomputable def paramLiouvillian (η₀ : k) {m : ℕ} (q : Fin m → k[X]) (n : ℕ)
    (oracle : (M : ℕ) → (Fin M → k) → ParamRdeAns k M) : SolOut (ParamPolyOut k m) :=
  match liouRun η₀ oracle (n + 1) (liouInit q n) with
  | some S => .sol S.toOut
  | none => .reject

/-- The level-below queries `paramLiouvillian` makes (computed). -/
noncomputable def paramLiouvillianQueries (η₀ : k) {m : ℕ} (q : Fin m → k[X]) (n : ℕ)
    (oracle : (M : ℕ) → (Fin M → k) → ParamRdeAns k M) : List (Σ M : ℕ, Fin M → k) :=
  liouQueries η₀ oracle (n + 1) (liouInit q n)

/-- **The Liouvillian stage is exact**, given that the answers to the queries it makes span (the
hypothesis P10 discharges, row 7, at `b = 0`). It never answers "no". -/
theorem paramLiouvillian_spec (η₀ : k) (_hη₀ : ∀ v : k, v′ ≠ η₀) {m : ℕ} (q : Fin m → k[X])
    (n : ℕ) (oracle : (M : ℕ) → (Fin M → k) → ParamRdeAns k M)
    (hspan : ∀ x ∈ paramLiouvillianQueries η₀ q n oracle, (oracle x.1 x.2).Spans 0 x.2) :
    match paramLiouvillian η₀ q n oracle with
    | .sol o => ∀ c p, PolyParamRdeSol (C η₀) 1 0 q n c p ↔ IsConstVec c ∧ o.Sol c p
    | .no => False
    | .reject => True := by
  unfold paramLiouvillian
  cases hS : liouRun η₀ oracle (n + 1) (liouInit q n) with
  | none => trivial
  | some S =>
    dsimp only
    obtain ⟨hR, hQ⟩ := liouRun_spec η₀ oracle (n + 1) (liouInit q n)
      (fun l => degree_lowPart_lt n (q l)) hspan S hS
    intro c p
    by_cases hc : IsConstVec c
    · rw [liouInit_rel η₀ q n c hc p, hR c p, S.rel_zero η₀ hQ, S.toOut_sol]
      exact (and_iff_right hc).symm
    · exact ⟨fun h => absurd h.1 hc, fun h => absurd h.1 hc⟩

/-- Every row of a state is constant. -/
def LState.RowsConst {m : ℕ} (S : LState k m) : Prop := ∀ v ∈ S.rows, ∀ j, (v j)′ = 0

omit [CharZero k] in
theorem liouRun_rowsConst (η₀ : k) (oracle : (M : ℕ) → (Fin M → k) → ParamRdeAns k M) {m : ℕ} :
    ∀ (j : ℕ) (S : LState k m), S.RowsConst → ∀ S', liouRun η₀ oracle j S = some S' →
      S'.RowsConst
  | 0, S, hS, S', h => by
    simp only [liouRun, Option.some.injEq] at h; exact h ▸ hS
  | j + 1, S, hS, S', h => by
    simp only [liouRun] at h
    split_ifs at h with hchk
    refine liouRun_rowsConst η₀ oracle j _ ?_ S' h
    intro v hv
    have hv' : v ∈ S.rows.map (fun v => Fin.append v 0) ++
        List.ofFn (oracle S.M (S.query j)).A := hv
    rcases List.mem_append.mp hv' with h1 | h2
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h1
      intro x
      refine Fin.addCases (fun x => ?_) (fun x => ?_) x
      · simpa using hS w hw x
      · simp
    · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp h2
      exact hchk.1 l

omit [CharZero k] in
/-- The output rows are constant when the state's rows are. -/
theorem linkRows_const {m M len : ℕ} (rows : Fin len → Fin M → k) (emb : Fin m → Fin M)
    (hrows : ∀ l j, (rows l j)′ = 0) :
    ∀ l j, (Fin.append (fun l => Fin.append (0 : Fin m → k) (rows l))
      (fun i => Fin.append (-(Pi.single i (1 : k))) (Pi.single (emb i) 1)) l j)′ = 0 := by
  classical
  intro l j
  refine Fin.addCases (fun l => ?_) (fun i => ?_) l
  · rw [Fin.append_left]
    refine Fin.addCases (fun x => ?_) (fun x => ?_) j
    · simp
    · rw [Fin.append_right]; exact hrows l x
  · rw [Fin.append_right]
    refine Fin.addCases (fun x => ?_) (fun x => ?_) j
    · rw [Fin.append_left, Pi.neg_apply, map_neg, neg_eq_zero, Pi.single_apply]
      split_ifs <;> simp
    · rw [Fin.append_right, Pi.single_apply]
      split_ifs <;> simp

omit [CharZero k] in
/-- **The output rows are constant** (as the re-encoding requires). -/
theorem paramLiouvillian_rowsConst (η₀ : k) {m : ℕ} (q : Fin m → k[X]) (n : ℕ)
    (oracle : (M : ℕ) → (Fin M → k) → ParamRdeAns k M) :
    match paramLiouvillian η₀ q n oracle with
    | .sol o => ∀ l j, (o.A l j)′ = 0
    | _ => True := by
  classical
  unfold paramLiouvillian
  cases hS : liouRun η₀ oracle (n + 1) (liouInit q n) with
  | none => trivial
  | some S =>
    dsimp only
    have h0 : (liouInit q n).RowsConst := by
      intro v hv j
      simp only [liouInit] at hv
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
      convert (Risch.Linear.constantSystem_spec (highEqs q n)).1 e he j
    have hS' := liouRun_rowsConst η₀ oracle (n + 1) _ h0 S hS
    exact linkRows_const S.rows.get S.emb fun l j => hS' _ (List.get_mem _ _) j

end Risch.Rde
