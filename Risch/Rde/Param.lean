import Risch.Rde.Basic
import Risch.Linear.Solve
import Risch.Monomial.Normal

/-!
# Parametric problems and limited integration (ADR 0005, P9; signed off 2026-11-02)

The limited-integration path of IntegratePrimitive on log towers (Bronstein Ch. 7, §7.1–7.2):
* **S28**, the problems: `IsConstVec`, `ParamRdeSol` ((7.1)), `ParamRdeSolSpecial`,
  `PolyParamRdeSolR`, `PolyParamRdeSol`, `LimIntSol` ((7.30)), and the oracle questions in
  element form.
* **S29**, the parametric stage forms: `PSound`, `PSoundBounded`, their composition and
  constraint stability (all proved).
* **S30**, the oracle interface: `ParamRdeAns` (the sound direction is checked:
  `ParamRdeAns.sound`) and its spanning contract `ParamRdeAns.Spans`, the one hypothesis P10
  discharges.
* **The invariant `b_final = 0`** (`invariant_chain`): with monic witnesses, the post-SPDE `b` on
  the limited-integration path is `0`.

Chapter 7 assumes `Const(k(t)) = Const(k)` (p.218), which holds on regular towers; the parameters
are constants of `k`. Design and reviews: ADR 0005 "P9 design", P9.5–P9.10;
`notes/reviews/2026-11-02-p9*.md`.
-/

namespace Risch.Rde

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "𝒟" η => Differential.implicitDeriv η

/-! ## S28: the parametric problems -/

/-- **S28.** A vector of constants of `k`. -/
def IsConstVec {m : ℕ} (c : Fin m → k) : Prop := ∀ i, (c i)′ = 0

/-- **S28.** A solution of the parametric RDE (7.1), p.217: constants `c` and `y ∈ k(t)` with
`Dy + f·y = Σ cᵢ·gᵢ`. -/
def ParamRdeSol (η : k[X]) (f : RatFunc k) {m : ℕ} (g : Fin m → RatFunc k) (c : Fin m → k)
    (y : RatFunc k) : Prop :=
  IsConstVec c ∧ (Δ η) y + f * y = ∑ i, algebraMap k (RatFunc k) (c i) * g i

/-- **S28.** The same with `a·Dq + b·q = Σ cᵢ·gᵢ` and `q ∈ k⟨t⟩` ((7.2)–(7.3), pp.219–220). -/
def ParamRdeSolSpecial (η a : k[X]) (b : RatFunc k) {m : ℕ} (g : Fin m → RatFunc k)
    (c : Fin m → k) (q : RatFunc k) : Prop :=
  IsConstVec c ∧ HasSpecialDenom η q ∧
    φ a * (Δ η) q + b * q = ∑ i, algebraMap k (RatFunc k) (c i) * g i

/-- **S28.** The polynomial parametric problem (7.7), p.223: `p ∈ k[t]`, `deg p ≤ n`. -/
def PolyParamRdeSol (η a b : k[X]) {m : ℕ} (q : Fin m → k[X]) (n : ℤ) (c : Fin m → k)
    (p : k[X]) : Prop :=
  IsConstVec c ∧ (p = 0 ∨ (p.natDegree : ℤ) ≤ n) ∧ a * (𝒟 η) p + b * p = ∑ i, C (c i) * q i

/-- **S28.** Limited integration (7.30), p.245: constants `c` and `v ∈ k(t)` with
`f = Dv + Σ cᵢ·wᵢ`. -/
def LimIntSol (η : k[X]) (f : RatFunc k) {m : ℕ} (w : Fin m → RatFunc k) (c : Fin m → k)
    (v : RatFunc k) : Prop :=
  IsConstVec c ∧ f = (Δ η) v + ∑ i, algebraMap k (RatFunc k) (c i) * w i

/-- **S28, oracle question (element form; P7.5 §10–11).** `α = m·β + z′` for `m ∈ ℤ`, `z ∈ k`.
Asked by RdeBoundDegreePrim (p.198) with `β = Dt`. -/
def IntLimIntSolvable (α β : k) : Prop := ∃ (m : ℤ) (z : k), α = (m : k) * β + z′

/-- **S28, oracle question.** `α = z′/z` for `z ∈ k*` (an element, not a radical: P8 review 2,
M-4; p.198, p.212). -/
def IsLogDerivElt (α : k) : Prop := ∃ z : k, z ≠ 0 ∧ α = z′ / z

/-! ## S29: parametric stage forms -/

/-- **S29, exact parametric stage.** The current problem's solutions are exactly the images, under
the computed map `T`, of the next problem's solutions. -/
def PSound {X X' : Type*} (Sol : X → Prop) (Sol' : X' → Prop) (T : X' → X) : Prop :=
  ∀ x, Sol x ↔ ∃ x', Sol' x' ∧ T x' = x

/-- **S29, bounded parametric stage** (as `Outcome.SoundBounded`). Every bounded solution is the
image of a bounded next solution, and every unbounded next solution maps to an unbounded current
one. -/
def PSoundBounded {X X' : Type*} (S Sinf : X → Prop) (S' S'inf : X' → Prop) (T : X' → X) : Prop :=
  (∀ x, S x → ∃ x', S' x' ∧ T x' = x) ∧ ∀ x', S'inf x' → Sinf (T x')

/-- `T` may **extend the parameters** (review M-1): the next problem's solution type can carry
new constants `d`, with `T (c, d) = (c, Σ dⱼ·hⱼ)` (ParamPolyRischDENoCancel1–2, the Liouvillian
case). `PSound` and `PSoundBounded` are stated for arbitrary `X, X'`, so nothing changes in their
shape. -/
theorem PSound.trans {X X' X'' : Type*} {Sol : X → Prop} {Sol' : X' → Prop} {Sol'' : X'' → Prop}
    {T : X' → X} {T' : X'' → X'} (h : PSound Sol Sol' T) (h' : PSound Sol' Sol'' T') :
    PSound Sol Sol'' (T ∘ T') := fun x => by
  rw [h x]
  constructor
  · rintro ⟨x', hx', rfl⟩
    obtain ⟨x'', hx'', rfl⟩ := (h' x').mp hx'
    exact ⟨x'', hx'', rfl⟩
  · rintro ⟨x'', hx'', rfl⟩
    exact ⟨T' x'', (h' _).mpr ⟨x'', hx'', rfl⟩, rfl⟩

theorem PSoundBounded.trans {X X' X'' : Type*} {S Sinf : X → Prop} {S' S'inf : X' → Prop}
    {S'' S''inf : X'' → Prop} {T : X' → X} {T' : X'' → X'}
    (h : PSoundBounded S Sinf S' S'inf T) (h' : PSoundBounded S' S'inf S'' S''inf T') :
    PSoundBounded S Sinf S'' S''inf (T ∘ T') := by
  refine ⟨fun x hx => ?_, fun x'' hx'' => h.2 _ (h'.2 _ hx'')⟩
  obtain ⟨x', hx', rfl⟩ := h.1 x hx
  obtain ⟨x'', hx'', rfl⟩ := h'.1 x' hx'
  exact ⟨x'', hx'', rfl⟩

/-- **Constraint stability (review L-1)**: conjoining a predicate `Q` on the parameters is
preserved, when `T` keeps the parameters (`(T x').1 = π x'`). This is how LinearConstraints' and
the divide-by-`g` stage's constraints `Σ cᵢ rᵢ = 0` travel with the problem. -/
theorem PSound.constrain {C : Type*} {X X' : Type*} {Sol : X → Prop} {Sol' : X' → Prop}
    {T : X' → X} (h : PSound Sol Sol' T) (par : X → C) (par' : X' → C)
    (hT : ∀ x', par (T x') = par' x') (Q : C → Prop) :
    PSound (fun x => Sol x ∧ Q (par x)) (fun x' => Sol' x' ∧ Q (par' x')) T := fun x => by
  constructor
  · rintro ⟨hx, hq⟩
    obtain ⟨x', hx', rfl⟩ := (h x).mp hx
    exact ⟨x', ⟨hx', by rwa [← hT]⟩, rfl⟩
  · rintro ⟨x', ⟨hx', hq⟩, rfl⟩
    exact ⟨(h _).mpr ⟨x', hx', rfl⟩, by rwa [hT]⟩

theorem PSoundBounded.constrain {C : Type*} {X X' : Type*} {S Sinf : X → Prop}
    {S' S'inf : X' → Prop} {T : X' → X} (h : PSoundBounded S Sinf S' S'inf T) (par : X → C)
    (par' : X' → C) (hT : ∀ x', par (T x') = par' x') (Q : C → Prop) :
    PSoundBounded (fun x => S x ∧ Q (par x)) (fun x => Sinf x ∧ Q (par x))
      (fun x' => S' x' ∧ Q (par' x')) (fun x' => S'inf x' ∧ Q (par' x')) T := by
  refine ⟨fun x ⟨hx, hq⟩ => ?_, fun x' ⟨hx', hq⟩ => ⟨h.2 x' hx', by rwa [hT]⟩⟩
  obtain ⟨x', hx', rfl⟩ := h.1 x hx
  exact ⟨x', ⟨hx', by rwa [← hT]⟩, rfl⟩

/-! ## S30: the oracle interface -/

/-- **S30.** An oracle answer to `IntLimIntSolvable α β`: a checked witness, or "no". -/
inductive IntLimAns (k : Type*) where
  | yes (m : ℤ) (z : k)
  | no

/-- **S30.** What a correct answer means. "yes" is checked by substitution; "no" is the
hypothesis that the level-below pipeline (P10, by induction on the tower) discharges. -/
def IntLimAns.Correct (α β : k) : IntLimAns k → Prop
  | .yes m z => α = (m : k) * β + z′
  | .no => ¬ IntLimIntSolvable α β

/-- **S30.** An answer to `IsLogDerivElt α`. -/
inductive LogDerivAns (k : Type*) where
  | yes (z : k)
  | no

def LogDerivAns.Correct (α : k) : LogDerivAns k → Prop
  | .yes z => z ≠ 0 ∧ α = z′ / z
  | .no => ¬ IsLogDerivElt α

/-- **S28.** A polynomial unknown with **rational** right sides: `a·Dp + b·p = Σ cᵢ·gᵢ` with
`p ∈ k[t]` and `gᵢ ∈ k(t)`. This is the problem between the special part and LinearConstraints
(review 2, H-1). -/
def PolyParamRdeSolR (η a b : k[X]) {m : ℕ} (g : Fin m → RatFunc k) (c : Fin m → k)
    (p : k[X]) : Prop :=
  IsConstVec c ∧ φ a * (Δ η) (φ p) + φ b * φ p = ∑ i, algebraMap k (RatFunc k) (c i) * g i

/-- The output of a terminal stage: a solution, "no", or a witness that failed its check. -/
inductive SolOut (A : Type*) where
  | sol (q : A)
  | no
  | reject

/-! ## The level-below parametric RDE oracle (review M-1) -/

/-- **S30, the answer of a level-below parametric RDE** `Dy + b·y = Σ cᵢ·gᵢ` over `k`
(Bronstein's ParamRischDE output): a basis `f₁ … f_r ∈ k` and constraint rows `A` (constant
entries) on `(c, d) ∈ k^{m+r}`. The solutions are `y = Σ dⱼ fⱼ` with `A·(c, d) = 0`. The
witness `W` certifies the **sound** direction by a linear identity: the coefficient vector
`(−gᵢ ; Dfⱼ + b·fⱼ)` is `Wᵀ·A`. -/
structure ParamRdeAns (k : Type*) [Field k] (m : ℕ) where
  r : ℕ
  f : Fin r → k
  s : ℕ
  A : Fin s → Fin (m + r) → k
  W : Fin s → k

/-- The checked part: constant entries, and the coefficient identity. -/
def ParamRdeAns.Check (b : k) {m : ℕ} (g : Fin m → k) (ans : ParamRdeAns k m) : Prop :=
  (∀ l j, (ans.A l j)′ = 0) ∧
    ∀ j : Fin (m + ans.r), ∑ l, ans.W l * ans.A l j =
      Fin.addCases (fun i => -g i) (fun j' => (ans.f j')′ + b * ans.f j') j

/-- **The spanning contract** (the "no"-type hypothesis of this oracle, discharged by P10's
recursion): every solution lies in the span of the `fⱼ` under `A`. -/
def ParamRdeAns.Spans (b : k) {m : ℕ} (g : Fin m → k) (ans : ParamRdeAns k m) : Prop :=
  ∀ (c : Fin m → k) (y : k), IsConstVec c → y′ + b * y = ∑ i, c i * g i →
    ∃ d : Fin ans.r → k, IsConstVec d ∧ (∀ l, ∑ j, ans.A l j * Fin.append c d j = 0) ∧
      y = ∑ j, d j * ans.f j

omit [CharZero k] in
/-- The sound direction holds for **any** passing answer. -/
theorem ParamRdeAns.sound (b : k) {m : ℕ} (g : Fin m → k) (ans : ParamRdeAns k m)
    (h : ans.Check b g) (c : Fin m → k) (d : Fin ans.r → k) (_hc : IsConstVec c)
    (hd : IsConstVec d) (hA : ∀ l, ∑ j, ans.A l j * Fin.append c d j = 0) :
    (∑ j, d j * ans.f j)′ + b * ∑ j, d j * ans.f j = ∑ i, c i * g i := by
  obtain ⟨-, hW⟩ := h
  -- `Σ_j vec_j·(c,d)_j = Σ_l W_l·(A·(c,d))_l = 0`
  have h0 : ∑ j : Fin (m + ans.r), (∑ l, ans.W l * ans.A l j) * Fin.append c d j = 0 := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hA, mul_zero, Finset.sum_const_zero]
  simp_rw [hW] at h0
  rw [Fin.sum_univ_add] at h0
  simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right] at h0
  have hD : (∑ j, d j * ans.f j)′ = ∑ j, d j * (ans.f j)′ := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, hd j, smul_zero, add_zero, smul_eq_mul]
  rw [hD, Finset.mul_sum, ← Finset.sum_add_distrib]
  have : ∑ i, -g i * c i + ∑ j, ((ans.f j)′ + b * ans.f j) * d j = 0 := h0
  have hn : ∑ i, -g i * c i = -∑ i, g i * c i := by simp [Finset.sum_neg_distrib, neg_mul]
  rw [hn] at this
  have e1 : ∑ j, (d j * (ans.f j)′ + b * (d j * ans.f j)) =
      ∑ j, ((ans.f j)′ + b * ans.f j) * d j :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [e1]
  have e2 : ∑ i, c i * g i = ∑ i, g i * c i := Finset.sum_congr rfl fun i _ => by ring
  rw [e2]
  linear_combination this

/-- The output of the post-SPDE stages: polynomials `h₁ … h_r` and constant constraint rows on
`(c, d)`. The solutions are `q = Σ dⱼ hⱼ` with the rows vanishing (`T (c, d) = (c, Σ dⱼ hⱼ)`,
parameter-extending). -/
structure ParamPolyOut (k : Type*) [Field k] (m : ℕ) where
  r : ℕ
  h : Fin r → k[X]
  s : ℕ
  A : Fin s → Fin (m + r) → k

def ParamPolyOut.Sol {m : ℕ} (o : ParamPolyOut k m) (c : Fin m → k) (q : k[X]) : Prop :=
  ∃ d : Fin o.r → k, IsConstVec d ∧ (∀ l, ∑ j, o.A l j * Fin.append c d j = 0) ∧
    q = ∑ j, C (d j) * o.h j

omit [CharZero k] in
/-- **Limited integration as a parametric RDE (Cor. 7.2.1, p.247)**: `f = Dv + Σ cᵢ·wᵢ` iff
`(c₀, −c) = (1, −c)` solves `Dv = c₀·f − Σ cᵢ·wᵢ`. -/
theorem limInt_iff_param (η : k[X]) (f : RatFunc k) {m : ℕ} (w : Fin m → RatFunc k)
    (c : Fin m → k) (v : RatFunc k) :
    LimIntSol η f w c v ↔ ParamRdeSol η 0 (Fin.cons f fun i => -w i) (Fin.cons 1 c) v := by
  unfold LimIntSol ParamRdeSol IsConstVec
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_one, one_mul, zero_mul, add_zero,
    mul_neg, Finset.sum_neg_distrib]
  constructor
  · rintro ⟨hc, hf⟩
    refine ⟨fun i => ?_, by rw [hf]; ring⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using hc j
  · rintro ⟨hc, hf⟩
    refine ⟨fun i => by simpa using hc i.succ, by rw [hf]; ring⟩

/-! ## The limited-integration path (review 2, M-1, option 1; Bronstein §7.2, pp.246–248)

On IntegratePrimitive's path every parametric problem has `f = 0` (limited integration). With
**monic** gcd and `h` witnesses, the post-SPDE `b` is `0` (the invariant below), so the recursion
stays in limited-integration form (`b′ = 0`) and needs no element log-derivative answer.
P9b moves to before P11. -/

omit [CharZero k] in
/-- `f = 0` is weakly normalized: the parametric normal denominator applies with no oracle. For
`f = 0` its `h` is `gcd(e_n, De_n)`, which is Thm 7.2.1's `h_n = gcd(c, dc/dt)` (with `D`; P8.6
L-1). -/
theorem isWeaklyNormalized_zero (η : k[X]) : IsWeaklyNormalized η 0 := by
  intro p hp _ _ hpd
  rw [RatFunc.denom_zero] at hpd
  exact absurd (isUnit_of_dvd_one hpd) hp.not_isUnit

/-! ### The invariant `b_final = 0` (proved; the acceptance condition of option 1)

Track the **homogeneous solution** `p_hom` through the chain:
* it starts as `h` (normal denominator with `f = 0`: `a = h`, `b = −Dh`, and `h·Dh − Dh·h = 0`);
* divide-by-`g` keeps it (`invariant_divGcd`);
* an SPDE step divides it by `a` (`invariant_spde`; `c = 0` gives `r = 0`).

With monic witnesses it stays **monic**. At the end (`deg a = 0`, `a` monic, so `a = 1`),
`invariant_final` gives `b = 0`. -/

omit [CharZero k] in
/-- The homogeneous problem's solution at the start: `h·Dh + (−Dh)·h = 0`. -/
theorem invariant_init (η h : k[X]) : h * (𝒟 η) h + (-(𝒟 η) h) * h = 0 := by ring

omit [CharZero k] in
/-- **Divide by `g`** keeps the homogeneous solution, and keeps `a` monic when `a, g` are. -/
theorem invariant_divGcd (η a b : k[X]) (G : GcdEv k) (hG : G.Check a b) (ha : a ≠ 0)
    (p : k[X]) (hp : a * (𝒟 η) p + b * p = 0) :
    G.qa * (𝒟 η) p + G.qb * p = 0 ∧ (a.Monic → G.g.Monic → G.qa.Monic) := by
  obtain ⟨h1, h2, -⟩ := hG
  have hg0 : G.g ≠ 0 := by rintro h0; rw [h1, h0, zero_mul] at ha; exact ha rfl
  refine ⟨mul_left_cancel₀ hg0 ?_, fun ham hgm => ?_⟩
  · rw [mul_zero, ← hp, h1, h2]; ring
  · rw [h1] at ham
    exact hgm.of_mul_monic_left ham

omit [CharZero k] in
/-- **An SPDE step** divides the homogeneous solution by `a` (`gcd(a, b) = 1`), and keeps it
monic when `a` is. -/
theorem invariant_spde (η a b : k[X]) (ha0 : a ≠ 0) (s t : k[X]) (hst : s * a + t * b = 1)
    (p : k[X])
    (hp : a * (𝒟 η) p + b * p = 0) :
    ∃ p', p = a * p' ∧ a * (𝒟 η) p' + (b + (𝒟 η) a) * p' = 0 ∧
      (a.Monic → p.Monic → p'.Monic) := by
  -- `a ∣ b·p`, and `a, b` coprime
  have hdiv : a ∣ p := by
    have hcop : IsCoprime a b := ⟨s, t, hst⟩
    exact hcop.dvd_of_dvd_mul_left ⟨-(𝒟 η) p, by linear_combination hp⟩
  obtain ⟨p', rfl⟩ := hdiv
  refine ⟨p', rfl, ?_, fun ham hpm => ham.of_mul_monic_left hpm⟩
  apply mul_left_cancel₀ ha0
  rw [mul_zero, ← hp, implicitDeriv_mul]; ring

omit [CharZero k] in
/-- **The end of the chain** (primitive `t`, `Dt = η₀ ∈ k`): if `p` is monic and `Dp + b·p = 0`,
then `b = 0`. The top coefficient of `Dp` is `(lc p)′ = 0`, so `deg Dp < deg p ≤ deg(b·p)` unless
`b = 0`. -/
theorem invariant_final (η₀ : k) (b p : k[X]) (hp : p.Monic)
    (h : (𝒟 (C η₀)) p + b * p = 0) : b = 0 := by
  by_contra hb
  have hp0 : p ≠ 0 := hp.ne_zero
  set d := p.natDegree
  -- the coefficient of `t^d` in `Dp` is `(lc p)′ = 1′ = 0`
  have htop : ((𝒟 (C η₀)) p).coeff d = 0 := by
    rw [coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self d), zero_mul,
      mul_zero, add_zero, show p.coeff d = 1 from hp, Derivation.map_one_eq_zero]
  have hle : ((𝒟 (C η₀)) p).natDegree ≤ d := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt hi,
      coeff_eq_zero_of_natDegree_lt (by omega : d < i + 1), map_zero, zero_mul, mul_zero, add_zero]
  have hbp : (b * p).natDegree = b.natDegree + d := natDegree_mul hb hp0
  have heq : (b * p) = -(𝒟 (C η₀)) p := by linear_combination h
  by_cases hD : (𝒟 (C η₀)) p = 0
  · rw [hD, neg_zero] at heq
    exact mul_ne_zero hb hp0 heq
  · have hlt : ((𝒟 (C η₀)) p).natDegree < d := by
      rcases Nat.lt_or_ge ((𝒟 (C η₀)) p).natDegree d with h1 | h1
      · exact h1
      · exfalso; apply hD
        have h2 : ((𝒟 (C η₀)) p).natDegree = d := le_antisymm hle h1
        rw [← leadingCoeff_eq_zero, leadingCoeff, h2, htop]
    have := congrArg natDegree heq
    rw [natDegree_neg, hbp] at this
    omega

/-- A step of the limited-integration chain on `(a, b)`: divide by a witnessed gcd, or one SPDE
step (Bézout witness for `gcd(a, b) = 1`). -/
inductive LIStep (k : Type*) [Field k] where
  | div (G : GcdEv k)
  | spde (s t : k[X])

/-- The step's effect on `(a, b)` (the right sides do not matter for the invariant). -/
noncomputable def LIStep.apply (η : k[X]) : LIStep k → k[X] × k[X] → k[X] × k[X]
  | .div G, _ => (G.qa, G.qb)
  | .spde _ _, (a, b) => (a, b + (𝒟 η) a)

/-- A step is valid with **monic** witnesses. -/
def LIStep.Valid : LIStep k → k[X] × k[X] → Prop
  | .div G, (a, b) => G.Check a b ∧ G.g.Monic
  | .spde s t, (a, b) => s * a + t * b = 1

/-- Run a list of steps. -/
noncomputable def runLI (η : k[X]) : List (LIStep k) → k[X] × k[X] → k[X] × k[X]
  | [], ab => ab
  | st :: rest, ab => runLI η rest (st.apply η ab)

/-- Every step of the list is valid at the point where it is applied. -/
def AllValid (η : k[X]) : List (LIStep k) → k[X] × k[X] → Prop
  | [], _ => True
  | st :: rest, ab => st.Valid ab ∧ AllValid η rest (st.apply η ab)

omit [CharZero k] in
/-- The invariant along a run: `a` monic, and a monic homogeneous solution exists. -/
theorem invariant_run (η : k[X]) :
    ∀ (L : List (LIStep k)) (ab : k[X] × k[X]), AllValid η L ab → ab.1.Monic →
      (∃ p : k[X], p.Monic ∧ ab.1 * (𝒟 η) p + ab.2 * p = 0) →
      (runLI η L ab).1.Monic ∧
        ∃ p : k[X], p.Monic ∧ (runLI η L ab).1 * (𝒟 η) p + (runLI η L ab).2 * p = 0
  | [], ab, _, ham, hp => ⟨ham, hp⟩
  | .div G :: rest, (a, b), ⟨⟨hG, hgm⟩, hrest⟩, ham, ⟨p, hpm, hp⟩ => by
    obtain ⟨hp', hm⟩ := invariant_divGcd η a b G hG ham.ne_zero p hp
    exact invariant_run η rest (G.qa, G.qb) hrest (hm ham hgm) ⟨p, hpm, hp'⟩
  | .spde s t :: rest, (a, b), ⟨hst, hrest⟩, ham, ⟨p, hpm, hp⟩ => by
    obtain ⟨p', rfl, hp', hm⟩ := invariant_spde η a b ham.ne_zero s t hst p hp
    exact invariant_run η rest (a, b + (𝒟 η) a) hrest ham ⟨p', hm ham hpm, hp'⟩

omit [CharZero k] in
/-- **The invariant `b_final = 0`** (option 1's acceptance condition). On the limited-integration
path over a primitive `t`, start from `(h, −Dh)` with `h` monic and apply any list of valid steps
with monic gcd witnesses. If `a` ends at `1`, then `b` ends at `0`. -/
theorem invariant_chain (η₀ : k) (h : k[X]) (hh : h.Monic) (L : List (LIStep k))
    (hL : AllValid (C η₀) L (h, -(𝒟 (C η₀)) h)) (hend : (runLI (C η₀) L (h, -(𝒟 (C η₀)) h)).1 = 1) :
    (runLI (C η₀) L (h, -(𝒟 (C η₀)) h)).2 = 0 := by
  obtain ⟨-, p, hpm, hp⟩ := invariant_run (C η₀) L (h, -(𝒟 (C η₀)) h) hL hh
    ⟨h, hh, invariant_init (C η₀) h⟩
  rw [hend, one_mul] at hp
  exact invariant_final η₀ _ p hpm hp

/-! ### The `n < 0` glue (review 2, L-1) -/

omit [CharZero k] in
/-- A negative bound leaves only `p = 0`, so the problem is the constraint `Σ cᵢ qᵢ = 0`. -/
theorem polyParam_neg (η a b : k[X]) {m : ℕ} (q : Fin m → k[X]) (n : ℤ) (hn : n < 0)
    (c : Fin m → k) (p : k[X]) :
    PolyParamRdeSol η a b q n c p ↔ IsConstVec c ∧ p = 0 ∧ ∑ i, C (c i) * q i = 0 := by
  constructor
  · rintro ⟨hc, hpn, hpe⟩
    have hp0 : p = 0 := by
      rcases hpn with h | h
      · exact h
      · omega
    subst hp0
    exact ⟨hc, rfl, by rw [← hpe]; simp⟩
  · rintro ⟨hc, rfl, hs⟩
    exact ⟨hc, Or.inl rfl, by rw [hs]; simp⟩

omit [CharZero k] in
/-- **From limited integration to the integer question** (the glue for `IntLimAns`). If
`α = c·β + z′` with a constant `c` (from LimitedIntegrate w.r.t. `β`), the `c` is unique when `β`
is not a derivative. Then `IntLimIntSolvable α β ⇔ c ∈ ℤ`. -/
theorem intLim_of_limInt (α β : k) (hβ : ∀ v : k, v′ ≠ β) (c z : k) (hc : c′ = 0)
    (h : α = c * β + z′) : IntLimIntSolvable α β ↔ ∃ m : ℤ, c = m := by
  constructor
  · rintro ⟨m, w, hw⟩
    refine ⟨m, ?_⟩
    by_contra hne
    have hk : c - (m : k) ≠ 0 := sub_ne_zero.mpr hne
    apply hβ ((c - m)⁻¹ * (w - z))
    have hcm : (c - (m : k))′ = 0 := by simp [hc]
    have hcinv : ((c - (m : k))⁻¹)′ = 0 := by rw [Derivation.leibniz_inv, hcm, smul_zero]
    have key : w′ - z′ = (c - m) * β := by linear_combination h - hw
    rw [Derivation.leibniz, hcinv, smul_zero, add_zero, smul_eq_mul, map_sub, key,
      inv_mul_cancel_left₀ hk]
  · rintro ⟨m, rfl⟩
    exact ⟨m, z, h⟩

end Risch.Rde
