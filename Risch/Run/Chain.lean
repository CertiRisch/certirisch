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

/-- The re-encoded answer's basis (block (7.18)): `ρᵢ/h` for `i < m`, `M·hⱼ/h`. -/
noncomputable def ChainEv.basis (η₀ : k) (ev : ChainEv k m) : Fin (m + ev.o.r) → RatFunc k :=
  Fin.append (fun i => φk ((ev.back η₀).1 i) / φk ev.nd.h)
    (fun j => φk ((ev.back η₀).2 * ev.o.h j) / φk ev.nd.h)

/-- The raw LinearConstraints and divide-by-`g` rows (on `c`): coefficients in `k`, (7.8). -/
noncomputable def ChainEv.rawConsRows (ev : ChainEv k m) : List (Fin m → k) :=
  (polyRows ev.r) ++ (stepsCons ev.steps).flatMap polyRows

open Classical in
/-- **F-1 (P10c, signed off 2026-11-03).** The LinearConstraints and divide-by-`g` rows made
constant by ConstantSystem (Bronstein p.224, Lemma 7.1.2): the same constant solutions, constant
coefficients. -/
noncomputable def ChainEv.consRows (ev : ChainEv k m) : List (Fin m → k) :=
  (Risch.Linear.constantSystem (ev.rawConsRows.map fun v => (v, (0 : k)))).map (·.1)

/-- Its rows on `(c ; d)`: the output rows, and the constant LinearConstraints and divide-by-`g`
rows (`consRows`, on `c` only). -/
noncomputable def ChainEv.rows (ev : ChainEv k m) : List (Fin (m + ev.o.r) → k) :=
  List.ofFn ev.o.A ++ ev.consRows.map fun v => Fin.append v 0

/-- The answer's rows on `(c ; d′ ; d)` (the re-encoding, `d′ = c`): the link rows `d′ᵢ − cᵢ = 0`,
and `rows` on `(c ; d)` with the `d′` columns zero. -/
noncomputable def ChainEv.ansRows (ev : ChainEv k m) : List (Fin (m + (m + ev.o.r)) → k) :=
  (List.finRange m).map (fun i => Fin.append (-(Pi.single i 1)) (Fin.append (Pi.single i 1) 0)) ++
    ev.rows.map fun v => Fin.append (fun i => v (Fin.castAdd ev.o.r i))
      (Fin.append (0 : Fin m → k) (fun j => v (Fin.natAdd m j)))

/-! ### The rows -/

omit [CharZero k] [Differential k] in
theorem polyRows_iff (w : Fin m → k[X]) (c : Fin m → k) :
    (∀ v ∈ polyRows w, ∑ i, v i * c i = 0) ↔ ∑ i, C (c i) * w i = 0 := by
  set N := (Finset.univ.sup fun i => (w i).natDegree) + 1
  have hcoeff : ∀ j, (∑ i, C (c i) * w i).coeff j = ∑ i, (w i).coeff j * c i := fun j => by
    rw [finset_sum_coeff]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, mul_comm]
  constructor
  · intro H
    ext j
    rw [hcoeff, coeff_zero]
    by_cases hj : j < N
    · exact H _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [coeff_eq_zero_of_natDegree_lt, zero_mul]
      have : (w i).natDegree ≤ Finset.univ.sup fun i => (w i).natDegree :=
        Finset.le_sup (f := fun i => (w i).natDegree) (Finset.mem_univ i)
      omega
  · intro H v hv
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hv
    have := congrArg (fun p => p.coeff j) H
    simp only [hcoeff, coeff_zero] at this
    exact this

omit [CharZero k] in
/-- `consRows` has constant coefficients (`constantSystem_spec`). -/
theorem ChainEv.consRows_const (ev : ChainEv k m) : ∀ v ∈ ev.consRows, ∀ i, (v i)′ = 0 := by
  classical
  intro v hv i
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  convert (Risch.Linear.constantSystem_spec _).1 e he i

omit [CharZero k] in
/-- On constant `c`, `consRows` says what the raw rows say (`constantSystem_spec`). -/
theorem ChainEv.consRows_iff (ev : ChainEv k m) (c : Fin m → k) (hc : ∀ i, (c i)′ = 0) :
    (∀ v ∈ ev.consRows, ∑ i, v i * c i = 0) ↔ ∀ v ∈ ev.rawConsRows, ∑ i, v i * c i = 0 := by
  classical
  set E := ev.rawConsRows.map fun v => (v, (0 : k))
  have h0 := Risch.Linear.constantSystem_rhs_zero E (by simp [E])
  have hS := (Risch.Linear.constantSystem_spec E).2 c hc
  have hcs : ev.consRows = (Risch.Linear.constantSystem E).map (·.1) := by
    unfold ChainEv.consRows; congr
  rw [hcs]
  constructor
  · intro H v hv
    have := hS.mp (fun e he => by
      rw [h0 e he]; exact H e.1 (List.mem_map_of_mem he)) (v, 0) (List.mem_map_of_mem hv)
    simpa [dotProduct] using this
  · intro H v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    have := hS.mpr (fun e' he' => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he'
      simpa [dotProduct] using H w hw) e he
    rw [h0 e he] at this
    simpa [dotProduct] using this

omit [CharZero k] in
/-- What `rows` says on constants `(c ; d)`. -/
theorem ChainEv.rows_iff (ev : ChainEv k m) (c : Fin m → k) (hc : ∀ i, (c i)′ = 0)
    (d : Fin ev.o.r → k) :
    (∀ v ∈ ev.rows, ∑ j, v j * Fin.append c d j = 0) ↔
      (∀ l, ∑ j, ev.o.A l j * Fin.append c d j = 0) ∧ ∑ i, C (c i) * ev.r i = 0 ∧
        ∀ v ∈ stepsCons ev.steps, ∑ i, C (c i) * v i = 0 := by
  have hpad : ∀ v : Fin m → k, ∑ j, Fin.append v (0 : Fin ev.o.r → k) j * Fin.append c d j =
      ∑ i, v i * c i := fun v => by
    rw [Fin.sum_univ_add]; simp
  have hraw : (∀ v ∈ ev.rows, ∑ j, v j * Fin.append c d j = 0) ↔
      (∀ l, ∑ j, ev.o.A l j * Fin.append c d j = 0) ∧
        ∀ v ∈ ev.rawConsRows, ∑ i, v i * c i = 0 := by
    rw [← ev.consRows_iff c hc]
    simp only [ChainEv.rows, List.mem_append, List.mem_ofFn, List.mem_map]
    constructor
    · intro H
      exact ⟨fun l => H _ (Or.inl ⟨l, rfl⟩), fun v hv => by
        rw [← hpad]; exact H _ (Or.inr ⟨v, hv, rfl⟩)⟩
    · rintro ⟨h1, h2⟩ v (⟨l, rfl⟩ | ⟨v', hv', rfl⟩)
      · exact h1 l
      · rw [hpad]; exact h2 v' hv'
  rw [hraw]
  simp only [ChainEv.rawConsRows, List.mem_append, List.mem_flatMap]
  refine and_congr Iff.rfl ⟨fun H => ⟨(polyRows_iff _ _).mp fun v hv => H v (Or.inl hv),
    fun w hw => (polyRows_iff _ _).mp fun v hv => H v (Or.inr ⟨w, hw, hv⟩)⟩, ?_⟩
  rintro ⟨h2, h3⟩ v (hv | ⟨w, hw, hv⟩)
  · exact (polyRows_iff _ _).mpr h2 v hv
  · exact (polyRows_iff _ _).mpr (h3 w hw) v hv

/-- Constants of `k(t)` come from constants of `k`. -/
theorem constVec_preimage (η₀ : k) (hnc : ModelNoNewConstants (C η₀)) {N : ℕ}
    (x : Fin N → RatFunc k) (hx : ∀ i, monomialDerivation (φk (C η₀)) (x i) = 0) :
    ∃ x' : Fin N → k, IsConstVec x' ∧ ∀ i, algebraMap k (RatFunc k) (x' i) = x i := by
  choose x' hx' using fun i => hnc (x i) (hx i)
  refine ⟨x', fun i => ?_, hx'⟩
  apply FaithfulSMul.algebraMap_injective k (RatFunc k)
  rw [map_zero, ← monomialDerivation_algebraMap (φk (C η₀)), hx', hx i]

theorem alg_mul_phi (a : k) (p : k[X]) :
    algebraMap k (RatFunc k) a * φk p = φk (C a * p) := by
  rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

/-- `T` as the `F`-combination of the basis. -/
theorem ChainEv.T_eq (η₀ : k) (ev : ChainEv k m) (c : Fin m → k) (d : Fin ev.o.r → k) :
    ev.T η₀ c d = (∑ i, algebraMap k (RatFunc k) (c i) * φk ((ev.back η₀).1 i) +
      ∑ j, algebraMap k (RatFunc k) (d j) * φk ((ev.back η₀).2 * ev.o.h j)) / φk ev.nd.h := by
  rw [ChainEv.T, map_add, map_sum, Finset.mul_sum, map_sum]
  congr 2
  · exact Finset.sum_congr rfl fun i _ => (alg_mul_phi _ _).symm
  · exact Finset.sum_congr rfl fun j _ => by rw [alg_mul_phi]; ring_nf

/-- **`hsound` for `reencode_spans` (M-2)**, over `F = k(t)`. -/
theorem chain_hsound (η₀ : k) (hη₀ : ∀ v : k, v′ ≠ η₀) (hnc : ModelNoNewConstants (C η₀))
    (g : Fin m → RatFunc k) (oracle : (M : ℕ) → (Fin M → k) → ParamRdeAns k M)
    (ev : ChainEv k m) (hev : ev.Check η₀ g oracle) :
    letI : Differential (RatFunc k) := ⟨monomialDerivation (φk (C η₀))⟩
    PSound
      (fun x : (Fin m → RatFunc k) × RatFunc k => IsConstVec x.1 ∧
        x.2′ + 0 * x.2 = ∑ i, x.1 i * g i)
      (fun x : (Fin m → RatFunc k) × (Fin ev.o.r → RatFunc k) => IsConstVec x.1 ∧
        IsConstVec x.2 ∧
        ∀ v ∈ ev.rows, ∑ j, algebraMap k (RatFunc k) (v j) * Fin.append x.1 x.2 j = 0)
      (fun x => (x.1, (∑ i, x.1 i * φk ((ev.back η₀).1 i) +
        ∑ j, x.2 j * φk ((ev.back η₀).2 * ev.o.h j)) / φk ev.nd.h)) := by
  letI : Differential (RatFunc k) := ⟨monomialDerivation (φk (C η₀))⟩
  have CS := chain_sound η₀ hη₀ g oracle ev hev
  have hrowsF : ∀ (c : Fin m → k) (d : Fin ev.o.r → k),
      (∀ v ∈ ev.rows, ∑ j, algebraMap k (RatFunc k) (v j) *
        Fin.append (fun i => algebraMap k (RatFunc k) (c i))
          (fun j => algebraMap k (RatFunc k) (d j)) j = 0) ↔
      ∀ v ∈ ev.rows, ∑ j, v j * Fin.append c d j = 0 := fun c d => by
    refine forall₂_congr fun v _ => ?_
    have : ∑ j, algebraMap k (RatFunc k) (v j) * Fin.append (fun i => algebraMap k (RatFunc k)
        (c i)) (fun j => algebraMap k (RatFunc k) (d j)) j =
        algebraMap k (RatFunc k) (∑ j, v j * Fin.append c d j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      congr 1
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp
    rw [this, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective k (RatFunc k))]
  rintro ⟨c, y⟩
  constructor
  · rintro ⟨hc, hy⟩
    obtain ⟨c', hc', rfl⟩ : ∃ c' : Fin m → k, IsConstVec c' ∧
        (fun i => algebraMap k (RatFunc k) (c' i)) = c := by
      obtain ⟨c', h1, h2⟩ := constVec_preimage η₀ hnc c hc
      exact ⟨c', h1, funext h2⟩
    have hsol : ParamRdeSol (C η₀) 0 g c' y := ⟨hc', by simpa using hy⟩
    obtain ⟨⟨c'', d⟩, ⟨_, hd, hrest⟩, hT⟩ := (CS (c', y)).mp hsol
    simp only [Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    refine ⟨(fun i => algebraMap k (RatFunc k) (c'' i), fun j => algebraMap k (RatFunc k) (d j)),
      ⟨fun i => by
        show monomialDerivation _ _ = 0
        rw [monomialDerivation_algebraMap, hc' i, map_zero],
       fun j => by
        show monomialDerivation _ _ = 0
        rw [monomialDerivation_algebraMap, hd j, map_zero],
       (hrowsF c'' d).mpr ((ev.rows_iff c'' hc' d).mpr hrest)⟩, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    rw [ChainEv.T_eq]
  · rintro ⟨⟨c, d⟩, ⟨hc, hd, hrows⟩, hT⟩
    obtain ⟨c', hc', hcc⟩ := constVec_preimage η₀ hnc c hc
    obtain ⟨d', hd', hdd⟩ := constVec_preimage η₀ hnc d hd
    have hc'' : c = fun i => algebraMap k (RatFunc k) (c' i) := funext fun i => (hcc i).symm
    have hd'' : d = fun j => algebraMap k (RatFunc k) (d' j) := funext fun j => (hdd j).symm
    subst hc'' hd''
    simp only [Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    have hsol := (CS (c', ev.T η₀ c' d')).mpr
      ⟨(c', d'), ⟨hc', hd', (ev.rows_iff c' hc' d').mp ((hrowsF c' d').mp hrows)⟩, rfl⟩
    refine ⟨fun i => by
      show monomialDerivation _ _ = 0
      rw [monomialDerivation_algebraMap, hc' i, map_zero], ?_⟩
    rw [← ChainEv.T_eq]
    simpa using hsol.2

/-- **`hvec` for `findW_inl` (M-2).** -/
theorem chain_hvec (η₀ : k) (hη₀ : ∀ v : k, v′ ≠ η₀) (g : Fin m → RatFunc k)
    (oracle : (M : ℕ) → (Fin M → k) → ParamRdeAns k M) (ev : ChainEv k m)
    (hev : ev.Check η₀ g oracle) :
    letI : Differential (RatFunc k) := ⟨monomialDerivation (φk (C η₀))⟩
    ∀ x : Fin (m + (m + ev.o.r)) → RatFunc k, IsConstVec x →
      (∀ v ∈ ev.ansRows, ∑ j, algebraMap k (RatFunc k) (v j) * x j = 0) →
      ∑ j, Fin.addCases (motive := fun _ => RatFunc k) (fun i => -g i)
        (fun j' => (ev.basis η₀ j')′) j * x j = 0 := by
  letI : Differential (RatFunc k) := ⟨monomialDerivation (φk (C η₀))⟩
  intro x hx hrows
  have hnc := modelNoNewConstants_of_primitive η₀ hη₀
  obtain ⟨x', hx', hxx⟩ := constVec_preimage η₀ hnc x hx
  have hxe : x = fun j => algebraMap k (RatFunc k) (x' j) := funext fun j => (hxx j).symm
  subst hxe
  set c : Fin m → k := fun i => x' (Fin.castAdd (m + ev.o.r) i)
  set d' : Fin m → k := fun i => x' (Fin.natAdd m (Fin.castAdd ev.o.r i))
  set d : Fin ev.o.r → k := fun j => x' (Fin.natAdd m (Fin.natAdd m j))
  have hrows' : ∀ v ∈ ev.ansRows, ∑ j, v j * x' j = 0 := fun v hv => by
    have := hrows v hv
    rw [← map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective k (RatFunc k)), map_sum]
    simpa [map_mul] using this
  -- the link rows give `d′ = c`
  have hlink : d' = c := funext fun i => by
    have := hrows' _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    rw [Fin.sum_univ_add, Fin.sum_univ_add] at this
    simp [Fin.append_left, Fin.append_right, Pi.single_apply] at this
    linear_combination this
  -- the other rows say `rows` on `(c ; d)`
  have hrcd : ∀ v ∈ ev.rows, ∑ j, v j * Fin.append c d j = 0 := fun v hv => by
    have := hrows' _ (List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
    rw [Fin.sum_univ_add, Fin.sum_univ_add] at this
    rw [Fin.sum_univ_add]
    simpa [Fin.append_left, Fin.append_right, c, d] using this
  have hsol := (chain_sound η₀ hη₀ g oracle ev hev (c, ev.T η₀ c d)).mpr
    ⟨(c, d), ⟨fun i => hx' _, fun j => hx' _, (ev.rows_iff c (fun i => hx' _) d).mp hrcd⟩, rfl⟩
  -- `Σ vecⱼ xⱼ = −Σ cᵢ gᵢ + (T c d)′ = 0`
  have hT : ev.T η₀ c d = ∑ j, algebraMap k (RatFunc k) (x' (Fin.natAdd m j)) * ev.basis η₀ j := by
    rw [ChainEv.T_eq, Fin.sum_univ_add, add_div, Finset.sum_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [ChainEv.basis, Fin.append_left, mul_div_assoc]
      congr 2
      exact congrFun hlink.symm i
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [ChainEv.basis, Fin.append_right, mul_div_assoc]
  have hD : (ev.T η₀ c d)′ = ∑ j, algebraMap k (RatFunc k) (x' (Fin.natAdd m j)) *
      (ev.basis η₀ j)′ := by
    rw [hT, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    show _ * _ + _ * monomialDerivation _ (algebraMap k (RatFunc k) _) = _
    rw [monomialDerivation_algebraMap, hx', map_zero, mul_zero, add_zero, mul_comm]
  have h2 := hsol.2
  simp only [zero_mul, add_zero] at h2
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  have : ∑ j, (ev.basis η₀ j)′ * algebraMap k (RatFunc k) (x' (Fin.natAdd m j)) =
      ∑ i, algebraMap k (RatFunc k) (c i) * g i := by
    rw [← h2]
    show _ = (ev.T η₀ c d)′
    rw [hD]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  erw [this]
  simp only [neg_mul, Finset.sum_neg_distrib, c]
  rw [neg_add_eq_zero]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Chain

end Risch.Run
