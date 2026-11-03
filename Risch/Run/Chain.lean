import Risch.Rde.Reencode
import Risch.Rde.LimInt
import Risch.Rde.LimIntStages
import Risch.Rde.IPP

/-!
# The composite chain (ADR 0005 P10b, review M-2; signed off in Appendix H v5)

The witnesses of one LimitedIntegrate / parametric-RDE run with `b = 0` on `k(t)`, `Dt = η₀`
(primitive), and the composition of P9's stage lemmas along it:
- `limIntNormalDenom_sound`, `paramSpecial_prim`, `linearConstraints_sound` and
  `limIntBound_sound`;
- `divGcd_sound` and `parSpde_sound` along the steps (`steps_fwd`, `steps_bwd`);
- `paramLiouvillian_spec`.

The results:
- `chain_sound`;
- `chain_hsound`, the `hsound` that `reencode_spans` takes;
- `chain_hvec`, the `hvec` that `findW_inl` takes.
-/

namespace Risch.Run

open Polynomial Risch.Rde
open scoped Differential

section Chain

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "φk" => algebraMap k[X] (RatFunc k)
local notation "𝒟" η => Differential.implicitDeriv η

/-- One divide-by-`g` or SPDE step with its right-side data. -/
inductive ChainStep (k : Type*) [Field k] (m : ℕ) where
  | div (G : GcdEv k) (sq tq : Fin m → k[X])
  | spde (s t : k[X]) (r z : Fin m → k[X])

/-- The steps' checks along the way, from `(a, b, q)`: P9's `LIStep.Valid` with the side
conditions of `divGcd_sound` (`a ≠ 0`) and `parSpde_sound` (`0 < deg a`), and the right-side
division data. -/
def StepsOk (η : k[X]) {m : ℕ} : List (ChainStep k m) → k[X] → k[X] → (Fin m → k[X]) → Prop
  | [], _, _, _ => True
  | .div G sq tq :: rest, a, b, q =>
    G.Check a b ∧ G.g.Monic ∧ a ≠ 0 ∧ (∀ i, q i = G.g * sq i + tq i) ∧
      (∀ i, tq i = 0 ∨ (tq i).natDegree < G.g.natDegree) ∧ StepsOk η rest G.qa G.qb sq
  | .spde s t r z :: rest, a, b, q =>
    s * a + t * b = 1 ∧ 0 < a.natDegree ∧ (∀ i, q i = a * z i + b * r i) ∧
      (∀ i, r i = 0 ∨ (r i).natDegree < a.natDegree) ∧
      StepsOk η rest a (b + (𝒟 η) a) (fun i => z i - (𝒟 η) (r i))

/-- The problem `(a, b, q)` after the steps. -/
noncomputable def stepsEnd (η : k[X]) {m : ℕ} :
    List (ChainStep k m) → k[X] → k[X] → (Fin m → k[X]) → k[X] × k[X] × (Fin m → k[X])
  | [], a, b, q => (a, b, q)
  | .div G sq _ :: rest, _, _, _ => stepsEnd η rest G.qa G.qb sq
  | .spde _ _ r z :: rest, a, b, _ => stepsEnd η rest a (b + (𝒟 η) a) (fun i => z i - (𝒟 η) (r i))

/-- The total degree drop of the SPDE steps (the bound goes from `N` to `N − drop`). -/
def stepsDrop {m : ℕ} : List (ChainStep k m) → k[X] → ℕ
  | [], _ => 0
  | .div G _ _ :: rest, _ => stepsDrop rest G.qa
  | .spde _ _ _ _ :: rest, a => a.natDegree + stepsDrop rest a

/-- The back-transform `p = M·p_fin + Σ cᵢ ρᵢ` (SPDE: `p = a·p′ + Σ cᵢ rᵢ`; divide: `p = p′`),
as `(ρ, M)`. -/
noncomputable def stepsBack (η : k[X]) {m : ℕ} :
    List (ChainStep k m) → k[X] → k[X] → (Fin m → k[X]) → (Fin m → k[X]) × k[X]
  | [], _, _, _ => (0, 1)
  | .div G sq _ :: rest, _, _, _ => stepsBack η rest G.qa G.qb sq
  | .spde _ _ r z :: rest, a, b, _ =>
    let back := stepsBack η rest a (b + (𝒟 η) a) (fun i => z i - (𝒟 η) (r i))
    (fun i => a * back.1 i + r i, a * back.2)

/-- The constraint vectors of the divide-by-`g` steps (`Σ cᵢ·tqᵢ = 0` for each). -/
def stepsCons {m : ℕ} : List (ChainStep k m) → List (Fin m → k[X])
  | [] => []
  | .div _ _ tq :: rest => tq :: stepsCons rest
  | .spde _ _ _ _ :: rest => stepsCons rest

/-- The rows of `Σ cᵢ·vᵢ = 0` (coefficients up to the top degree). -/
noncomputable def polyRows {m : ℕ} (v : Fin m → k[X]) : List (Fin m → k) :=
  (List.range ((Finset.univ.sup fun i => (v i).natDegree) + 1)).map fun j i => (v i).coeff j


/-! ### Along the steps -/

/-- **Forward along the steps**: a bounded solution gives the steps' constraints and a bounded
solution of the final problem (bound lowered by the SPDE degrees), with `p = M·p_fin + Σ cᵢρᵢ`. -/
theorem steps_fwd (η : k[X]) {m : ℕ} :
    ∀ (L : List (ChainStep k m)) (a b : k[X]) (q : Fin m → k[X]), StepsOk η L a b q →
      ∀ (n : ℤ) (c : Fin m → k) (p : k[X]), PolyParamRdeSol η a b q n c p →
        (∀ v ∈ stepsCons L, ∑ i, C (c i) * v i = 0) ∧
        ∃ pf, PolyParamRdeSol η (stepsEnd η L a b q).1 (stepsEnd η L a b q).2.1
            (stepsEnd η L a b q).2.2 (n - stepsDrop L a) c pf ∧
          p = (stepsBack η L a b q).2 * pf + ∑ i, C (c i) * (stepsBack η L a b q).1 i
  | [], a, b, q, _, n, c, p, hp => ⟨by simp [stepsCons], p, by simpa [stepsEnd, stepsDrop] using hp,
      by simp [stepsBack]⟩
  | .div G sq tq :: rest, a, b, q, ⟨hG, _, ha, hq, ht, hrest⟩, n, c, p, hp => by
    obtain ⟨hc, hp'⟩ := (divGcd_sound η a b ha G hG q sq tq hq ht n c p).mp hp
    obtain ⟨h1, pf, h2, h3⟩ := steps_fwd η rest G.qa G.qb sq hrest n c p hp'
    refine ⟨fun v hv => ?_, pf, by simpa [stepsEnd, stepsDrop] using h2, by simpa [stepsBack] using h3⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hc
    · exact h1 v hv
  | .spde s t r z :: rest, a, b, q, ⟨hst, ha, hqr, hr, hrest⟩, n, c, p, hp => by
    obtain ⟨⟨c', p'⟩, hp', hT⟩ := (parSpde_sound η a b ha s t hst q r z hqr hr n).1 (c, p) hp
    simp only [Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    obtain ⟨h1, pf, h2, h3⟩ := steps_fwd η rest a (b + (𝒟 η) a) (fun i => z i - (𝒟 η) (r i)) hrest
      (n - a.natDegree) c' p' hp'
    refine ⟨fun v hv => h1 v hv, pf, ?_, ?_⟩
    · simp only [stepsEnd, stepsDrop]
      rw [show (n - ((a.natDegree + stepsDrop rest a : ℕ) : ℤ)) =
        n - a.natDegree - stepsDrop rest a by push_cast; ring]
      exact h2
    · simp only [stepsBack]
      rw [h3, Finset.sum_congr rfl fun i _ => show C (c' i) * (a * (stepsBack η rest a
        (b + (𝒟 η) a) (fun i => z i - (𝒟 η) (r i))).1 i + r i) = a * (C (c' i) *
        (stepsBack η rest a (b + (𝒟 η) a) (fun i => z i - (𝒟 η) (r i))).1 i) + C (c' i) * r i by
          ring, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

/-- **Backward along the steps**: a solution of the final problem (any bound) with the steps'
constraints gives a solution of the first (some bound). -/
theorem steps_bwd (η : k[X]) {m : ℕ} :
    ∀ (L : List (ChainStep k m)) (a b : k[X]) (q : Fin m → k[X]), StepsOk η L a b q →
      ∀ (c : Fin m → k) (pf : k[X]), (∀ v ∈ stepsCons L, ∑ i, C (c i) * v i = 0) →
        (∃ n', PolyParamRdeSol η (stepsEnd η L a b q).1 (stepsEnd η L a b q).2.1
            (stepsEnd η L a b q).2.2 n' c pf) →
        ∃ n', PolyParamRdeSol η a b q n' c
          ((stepsBack η L a b q).2 * pf + ∑ i, C (c i) * (stepsBack η L a b q).1 i)
  | [], a, b, q, _, c, pf, _, ⟨n', h⟩ => ⟨n', by simpa [stepsEnd, stepsBack] using h⟩
  | .div G sq tq :: rest, a, b, q, ⟨hG, _, ha, hq, ht, hrest⟩, c, pf, hcons, hf => by
    obtain ⟨n', h⟩ := steps_bwd η rest G.qa G.qb sq hrest c pf
      (fun v hv => hcons v (List.mem_cons_of_mem _ hv)) (by simpa [stepsEnd] using hf)
    refine ⟨n', (divGcd_sound η a b ha G hG q sq tq hq ht n' c _).mpr ⟨hcons tq List.mem_cons_self,
      by simpa [stepsBack] using h⟩⟩
  | .spde s t r z :: rest, a, b, q, ⟨hst, ha, hqr, hr, hrest⟩, c, pf, hcons, hf => by
    obtain ⟨n', h⟩ := steps_bwd η rest a (b + (𝒟 η) a) (fun i => z i - (𝒟 η) (r i)) hrest c pf
      hcons (by simpa [stepsEnd] using hf)
    obtain ⟨n'', h'⟩ := (parSpde_sound η a b ha s t hst q r z hqr hr 0).2 (c, _) ⟨n', h⟩
    refine ⟨n'', ?_⟩
    convert h' using 1
    simp only [stepsBack]
    rw [Finset.sum_congr rfl fun i _ => show C (c i) * (a * (stepsBack η rest a
        (b + (𝒟 η) a) (fun i => z i - (𝒟 η) (r i))).1 i + r i) = a * (C (c i) *
        (stepsBack η rest a (b + (𝒟 η) a) (fun i => z i - (𝒟 η) (r i))).1 i) + C (c i) * r i by
          ring, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

/-- The witnesses of one run. -/
structure ChainEv (k : Type*) [Field k] (m : ℕ) where
  nd : ParamNormalDenomEv k m
  d : k[X]
  qd : Fin m → k[X]
  q : Fin m → k[X]
  r : Fin m → k[X]
  steps : List (ChainStep k m)
  μ : ℤ
  nB : ℕ
  o : ParamPolyOut k m

variable {m : ℕ}

/-- The problem after the normal denominator: `a₀ = d_n·h`, `b₀ = −d_n·Dh`, `g₁ = d_n·h²·g`. -/
noncomputable def ChainEv.g₁ (ev : ChainEv k m) (g : Fin m → RatFunc k) : Fin m → RatFunc k :=
  fun i => φk (ev.nd.sd.dn * ev.nd.h ^ 2) * g i

/-- **The checks of the run.** Every stage's checked hypotheses, on the problem data each stage
computes from `g` and the earlier witnesses. -/
def ChainEv.Check (η₀ : k) (g : Fin m → RatFunc k)
    (oracle : (M : ℕ) → (Fin M → k) → ParamRdeAns k M) (ev : ChainEv k m) : Prop :=
  ev.nd.CheckLI (C η₀) g ∧
  -- LinearConstraints on `g₁` with `d`
  ev.d ≠ 0 ∧ (∀ i, ev.d = (ev.g₁ g i).denom * ev.qd i) ∧
  (∀ i, (ev.g₁ g i).num * ev.qd i = ev.d * ev.q i + ev.r i) ∧
  (∀ i, ev.r i = 0 ∨ (ev.r i).natDegree < ev.d.natDegree) ∧
  -- the bound: `μ` below every `ν∞(g₁ᵢ)`, and `nB = N − drop`
  (∀ i, ev.g₁ g i ≠ 0 → ev.μ ≤ ((ev.g₁ g i).denom.natDegree : ℤ) - (ev.g₁ g i).num.natDegree) ∧
  ((ev.nB : ℤ) = ev.nd.h.natDegree + max 0 (1 - ev.μ) -
      stepsDrop ev.steps (ev.nd.sd.dn * ev.nd.h)) ∧
  -- divide-by-`g` and SPDE
  StepsOk (C η₀) ev.steps (ev.nd.sd.dn * ev.nd.h) (-(ev.nd.sd.dn * (𝒟 (C η₀)) ev.nd.h)) ev.q ∧
  -- the invariant at the end (option 1): `a = 1`, `b = 0`
  (stepsEnd (C η₀) ev.steps (ev.nd.sd.dn * ev.nd.h) (-(ev.nd.sd.dn * (𝒟 (C η₀)) ev.nd.h))
      ev.q).1 = 1 ∧
  (stepsEnd (C η₀) ev.steps (ev.nd.sd.dn * ev.nd.h) (-(ev.nd.sd.dn * (𝒟 (C η₀)) ev.nd.h))
      ev.q).2.1 = 0 ∧
  -- the Liouvillian stage succeeded with output `o`, and its queries' answers span
  paramLiouvillian η₀ (stepsEnd (C η₀) ev.steps (ev.nd.sd.dn * ev.nd.h)
      (-(ev.nd.sd.dn * (𝒟 (C η₀)) ev.nd.h)) ev.q).2.2 ev.nB oracle = .sol ev.o ∧
  ∀ x ∈ paramLiouvillianQueries η₀ (stepsEnd (C η₀) ev.steps (ev.nd.sd.dn * ev.nd.h)
      (-(ev.nd.sd.dn * (𝒟 (C η₀)) ev.nd.h)) ev.q).2.2 ev.nB oracle,
    (oracle x.1 x.2).Spans 0 x.2

/-- The back-transform data `(ρ, M)` of the run. -/
noncomputable def ChainEv.back (η₀ : k) (ev : ChainEv k m) : (Fin m → k[X]) × k[X] :=
  stepsBack (C η₀) ev.steps (ev.nd.sd.dn * ev.nd.h) (-(ev.nd.sd.dn * (𝒟 (C η₀)) ev.nd.h)) ev.q

/-- The target solution set: constant `(c, d)` satisfying the output rows, the LinearConstraints
condition, and every divide-by-`g` condition. -/
def ChainEv.Sol' (ev : ChainEv k m) (c : Fin m → k) (d : Fin ev.o.r → k) : Prop :=
  IsConstVec c ∧ IsConstVec d ∧ (∀ l, ∑ j, ev.o.A l j * Fin.append c d j = 0) ∧
    ∑ i, C (c i) * ev.r i = 0 ∧ ∀ v ∈ stepsCons ev.steps, ∑ i, C (c i) * v i = 0

/-- The transform `T (c, d) = (Σ cᵢ ρᵢ + M·Σ dⱼ hⱼ)/h`. -/
noncomputable def ChainEv.T (η₀ : k) (ev : ChainEv k m) (c : Fin m → k) (d : Fin ev.o.r → k) :
    RatFunc k :=
  φk (∑ i, C (c i) * (ev.back η₀).1 i + (ev.back η₀).2 * ∑ j, C (d j) * ev.o.h j) / φk ev.nd.h


/-! ### Helpers for the composition -/

omit [CharZero k] in
/-- `ν∞(P·g) = ν∞(g) − deg P` in the `deg den − deg num` form. -/
theorem nu_mul (P : k[X]) (hP : P ≠ 0) (g : RatFunc k) (hg : g ≠ 0) :
    ((φk P * g).denom.natDegree : ℤ) - (φk P * g).num.natDegree =
      ((g.denom.natDegree : ℤ) - g.num.natDegree) - P.natDegree := by
  have h1 : (φk P * g).intDegree = (φk P).intDegree + g.intDegree :=
    RatFunc.intDegree_mul (RatFunc.algebraMap_ne_zero hP) hg
  rw [RatFunc.intDegree_polynomial] at h1
  simp only [RatFunc.intDegree] at h1
  linarith

/-- The normal-denominator output with a unit `d_n = C u`: dividing by `u`. -/
theorem polyParamRdeSolR_scale (η : k[X]) (u : k) (hu : u ≠ 0) (h : k[X]) {m : ℕ}
    (g : Fin m → RatFunc k) (c : Fin m → k) (p : k[X]) :
    PolyParamRdeSolR η (C u * h) (-(C u * (𝒟 η) h)) (fun i => φk (C u * h ^ 2) * g i) c p ↔
      PolyParamRdeSolR η h (-(𝒟 η) h) (fun i => φk (h ^ 2) * g i) c p := by
  have hu' : (algebraMap k (RatFunc k) u) ≠ 0 := (_root_.map_ne_zero _).mpr hu
  have hC : φk (C u) = algebraMap k (RatFunc k) u := by
    rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  unfold PolyParamRdeSolR
  refine and_congr_right fun _ => ?_
  simp only [map_mul, map_neg, hC, map_pow]
  constructor
  · intro H
    apply mul_left_cancel₀ hu'
    rw [mul_add, Finset.mul_sum]
    convert H using 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  · intro H
    rw [show ∑ i, algebraMap k (RatFunc k) (c i) *
        (algebraMap k (RatFunc k) u * φk h ^ 2 * g i) =
        algebraMap k (RatFunc k) u * ∑ i, algebraMap k (RatFunc k) (c i) * (φk h ^ 2 * g i) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, ← H]
    ring

/-- **The composite chain (M-2).** On a passing run, the solutions of `Dy = Σ cᵢ gᵢ` are exactly
the images under `T` of `Sol'`. -/
theorem chain_sound (η₀ : k) (hη₀ : ∀ v : k, v′ ≠ η₀) (g : Fin m → RatFunc k)
    (oracle : (M : ℕ) → (Fin M → k) → ParamRdeAns k M) (ev : ChainEv k m)
    (hev : ev.Check η₀ g oracle) :
    PSound (fun x : (Fin m → k) × RatFunc k => ParamRdeSol (C η₀) 0 g x.1 x.2)
      (fun x : (Fin m → k) × (Fin ev.o.r → k) => ev.Sol' x.1 x.2)
      (fun x => (x.1, ev.T η₀ x.1 x.2)) := by
  obtain ⟨hnd, hd0, hqd, hdiv, hr, hμ, hnB, hsteps, ha1, hb0, hlio, hspan⟩ := hev
  set dn := ev.nd.sd.dn with hdn
  set h := ev.nd.h with hh
  set a₀ := dn * h
  set b₀ := -(dn * (𝒟 (C η₀)) h)
  set fin := stepsEnd (C η₀) ev.steps a₀ b₀ ev.q
  set back := stepsBack (C η₀) ev.steps a₀ b₀ ev.q with hback
  -- the normal-denominator facts: `d_n` is a unit constant, `h` monic
  have hsd := hnd.1.2.1
  rw [RatFunc.denom_zero] at hsd
  have hdnu : IsUnit dn := IsUnit.of_mul_eq_one ev.nd.sd.ds (by rw [mul_comm]; exact hsd.1.symm)
  obtain ⟨u, hu, hdnC⟩ := Polynomial.isUnit_iff.mp hdnu
  have hu0 : u ≠ 0 := hu.ne_zero
  have hhm : h.Monic := hnd.2
  have hh0 : h ≠ 0 := hhm.ne_zero
  have hdn0 : dn ≠ 0 := hdnu.ne_zero
  -- the stages
  have hnc := modelNoNewConstants_of_primitive η₀ hη₀
  have hsp : ∀ p : k[X], IsSpecialPoly (C η₀) p → p ≠ 0 → p.natDegree = 0 := fun p hs hp0 =>
    natDegree_eq_zero_of_isSpecialPoly_prim η₀ hnc hp0 hs
  have S1 := limIntNormalDenom_sound (C η₀) g ev.nd hnd.1
  have S2 := paramSpecial_prim (C η₀) a₀ b₀ (ev.g₁ g) hsp
  have hb₀ : φk (ev.nd.sd.dn * ev.nd.h) * 0 - φk (ev.nd.sd.dn * (𝒟 (C η₀)) ev.nd.h) = φk b₀ := by
    rw [mul_zero, zero_sub, ← map_neg]
  have LIO := paramLiouvillian_spec η₀ fin.2.2 ev.nB oracle hspan
  rw [hlio] at LIO
  -- the final problem is `(1, 0, q_fin)` with bound `nB`
  have hfin : ∀ n c pf, PolyParamRdeSol (C η₀) fin.1 fin.2.1 fin.2.2 n c pf ↔
      PolyParamRdeSol (C η₀) 1 0 fin.2.2 n c pf := fun n c pf => by
    rw [show fin.1 = 1 from ha1, show fin.2.1 = 0 from hb0]
  intro ⟨c, y⟩
  constructor
  · intro hy
    obtain ⟨⟨c1, y1⟩, h1, hT1⟩ := (S1 (c, y)).mp hy
    simp only [Prod.mk.injEq] at hT1
    obtain ⟨rfl, rfl⟩ := hT1
    rw [hb₀] at h1
    obtain ⟨⟨c2, p⟩, h2, hT2⟩ := (S2 (c1, y1)).mp h1
    simp only [Prod.mk.injEq] at hT2
    obtain ⟨rfl, rfl⟩ := hT2
    obtain ⟨hc, hrc, hpeq⟩ := (linearConstraints_sound (C η₀) a₀ b₀ (ev.g₁ g) ev.d hd0 ev.qd hqd
      ev.q ev.r hdiv hr c2 p).mp h2
    -- the bound
    have h2' : PolyParamRdeSolR (C η₀) h (-(𝒟 (C η₀)) h) (fun i => φk (h ^ 2) * g i) c2 p := by
      have := h2
      rw [show a₀ = C u * h by show dn * h = C u * h; rw [← hdnC],
        show b₀ = -(C u * (𝒟 (C η₀)) h) by show -(dn * (𝒟 (C η₀)) h) = _; rw [← hdnC],
        show ev.g₁ g = fun i => φk (C u * h ^ 2) * g i by
          funext i; rw [ChainEv.g₁, ← hdn, ← hdnC]] at this
      exact (polyParamRdeSolR_scale (C η₀) u hu0 h g c2 p).mp this
    have hμ' : ∀ i, g i ≠ 0 → ev.μ + 2 * h.natDegree ≤
        ((g i).denom.natDegree : ℤ) - (g i).num.natDegree := by
      intro i hgi
      have hP : dn * h ^ 2 ≠ 0 := mul_ne_zero hdn0 (pow_ne_zero 2 hh0)
      have hg1 : ev.g₁ g i ≠ 0 := mul_ne_zero (RatFunc.algebraMap_ne_zero hP) hgi
      have := hμ i hg1
      rw [ChainEv.g₁, nu_mul _ hP _ hgi, natDegree_mul hdn0 (pow_ne_zero 2 hh0), natDegree_pow,
        show dn.natDegree = 0 by rw [← hdnC, natDegree_C]] at this
      push_cast at this
      linarith
    have hbnd := limIntBound_sound η₀ hη₀ h hh0 g (ev.μ + 2 * h.natDegree) hμ' c2 p h2'
    set N : ℤ := (h.natDegree : ℤ) + max 0 (1 - ev.μ)
    have hbnd' : p = 0 ∨ (p.natDegree : ℤ) ≤ N := by
      rcases hbnd with h0 | h0
      · exact Or.inl h0
      · right
        refine h0.trans ?_
        have : (1 : ℤ) - (ev.μ + 2 * h.natDegree) ≤ 1 - ev.μ := by omega
        exact (add_le_add_iff_left _).mpr (max_le_max le_rfl this)
    obtain ⟨hcons, pf, hpf, hpback⟩ := steps_fwd (C η₀) ev.steps a₀ b₀ ev.q hsteps N c2 p
      ⟨hc, hbnd', hpeq⟩
    rw [hfin, show N - (stepsDrop ev.steps a₀ : ℤ) = (ev.nB : ℤ) by rw [hnB]] at hpf
    obtain ⟨-, d, hd, hrows, hpfeq⟩ := (LIO c2 pf).mp hpf
    rw [← hback] at hpback
    refine ⟨(c2, d), ⟨hc, hd, hrows, hrc, hcons⟩, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    rw [ChainEv.T, ChainEv.back, ← hback, ← hpfeq, hpback]
    congr 2
    ring
  · rintro ⟨⟨c', d⟩, ⟨hc, hd, hrows, hrc, hcons⟩, hT⟩
    simp only [Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    set pf := ∑ j, C (d j) * ev.o.h j
    have hpf : PolyParamRdeSol (C η₀) fin.1 fin.2.1 fin.2.2 ev.nB c' pf :=
      (hfin _ _ _).mpr ((LIO c' pf).mpr ⟨hc, d, hd, hrows, rfl⟩)
    obtain ⟨n', hn'⟩ := steps_bwd (C η₀) ev.steps a₀ b₀ ev.q hsteps c' pf hcons ⟨_, hpf⟩
    set p := back.2 * pf + ∑ i, C (c' i) * back.1 i
    have h2 : PolyParamRdeSolR (C η₀) a₀ b₀ (ev.g₁ g) c' p :=
      (linearConstraints_sound (C η₀) a₀ b₀ (ev.g₁ g) ev.d hd0 ev.qd hqd ev.q ev.r hdiv hr c'
        p).mpr ⟨hc, hrc, hn'.2.2⟩
    have h1 := (S2 (c', φk p)).mpr ⟨(c', p), h2, rfl⟩
    rw [← hb₀] at h1
    have h0 := (S1 (c', φk p / φk h)).mpr ⟨(c', φk p), h1, rfl⟩
    convert h0 using 2
    refine Prod.ext rfl ?_
    rw [ChainEv.T, ChainEv.back, ← hback]
    show _ = φk (back.2 * pf + ∑ i, C (c' i) * back.1 i) / φk h
    rw [add_comm (back.2 * pf)]

end Chain

end Risch.Run
