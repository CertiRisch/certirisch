import Risch.Run.RootSum
import Risch.Tower.Realization

/-!
# S14′: the positive certificate on `Lvl n` (ADR 0005 P10b, signed off in Appendix H v5)

`TowerIntegralCert T f`: `v`, rational logs `(cᵢ, uᵢ)` and root sums (`RootSumX n`, D5's
evidence). `checkTowerIntegral` is computable. It checks:
- nonzero log terms;
- `rootSumOk` (with `deg R ≥ 1`, `R(0) ≠ 0` and the squarefree witness) for every root sum;
- the identity `f = Dv + Σ cᵢ·Duᵢ/uᵢ + Σ contrib`.

No gcd is computed.

Certificates may contain **vacuous terms** (`S` constant at the roots, cancelling pairs). They are
sound; the display policy excludes only `0` values (review L-4, lead's decision).

* `checkTowerIntegral_sound` (model form, signed off), `checkTowerIntegral_sound_gen` (any
  differential ring hom, e.g. a realization);
* `contrib_sound` (the per-root-sum lemma, M-1), `emb_logTerm`;
* `TowerIntegralCert.up`, `checkTowerIntegral_up` (M-3 (c)).
-/

namespace Risch

open Polynomial
open scoped Differential

universe u

/-- **A root sum on level `n`** with D5's evidence. -/
abbrev RootSumX (n : ℕ) := Run.RootSumG (Lvl n)

/-- **S14′.** `v`, rational logs `(cᵢ, uᵢ)`, and root sums. -/
structure TowerIntegralCert {n : ℕ} (T : Tower n) (f : Lvl n) where
  v : Lvl n
  logs : List (ℚ × Lvl n)
  roots : List (RootSumX n)

/-- **The per-root-sum check.** -/
def rootSumOk {n : ℕ} (T : Tower n) (rs : RootSumX n) : Bool :=
  letI : Differential (Lvl n) := ⟨T.D⟩
  Run.rootOkG rs

/-- Its contribution `(Σⱼ pⱼ(R)·gⱼ)/(e·B)`. -/
def contrib {n : ℕ} (T : Tower n) (rs : RootSumX n) : Lvl n :=
  letI : Differential (Lvl n) := ⟨T.D⟩
  Run.contribG rs

/-- **S14′, the check** (computable). -/
def checkTowerIntegral {n : ℕ} (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f) : Bool :=
  c.logs.all (fun cu => decide (cu.1 ≠ 0) && decide (cu.2 ≠ 0)) &&
  c.roots.all (rootSumOk T) &&
  decide (f = T.D c.v + (c.logs.map fun cu => (cu.1 : Lvl n) * (T.D cu.2 / cu.2)).sum +
    (c.roots.map (contrib T)).sum)

section Sound

variable {n : ℕ} (T : Tower n) {L : Type*} [Field L] [CharZero L] [Differential L]
  {C : Type*} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] [DecidableEq C]

/-- The per-root-sum lemma for any differential ring hom out of `Lvl n`. -/
theorem contrib_sound_gen (ψ : Lvl n →+* L) (hψ : ∀ a, ψ (T.D a) = (ψ a)′)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (rs : RootSumX n) (h : rootSumOk T rs = true) :
    ψ (contrib T rs) =
      ∑ α ∈ ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ C)).roots.toFinset,
        algebraMap C L α * Differential.logDeriv
          (((CompPoly.CPolynomial.toPoly rs.S).map ψ).eval (algebraMap C L α)) :=
  letI : Differential (Lvl n) := ⟨T.D⟩
  Run.contribG_sound ψ hψ hconst rs h

/-- **S14′ soundness, for any differential ring hom** (a model or a realization). -/
theorem checkTowerIntegral_sound_gen {f : Lvl n} (c : TowerIntegralCert T f)
    (h : checkTowerIntegral T f c = true) (ψ : Lvl n →+* L) (hψ : ∀ a, ψ (T.D a) = (ψ a)′)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) :
    ψ f = (ψ c.v)′ +
      (c.logs.map fun cu => ((cu.1 : ℚ) : L) * Differential.logDeriv (ψ cu.2)).sum +
      (c.roots.map fun rs =>
        ∑ α ∈ ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ C)).roots.toFinset,
          algebraMap C L α * Differential.logDeriv
            (((CompPoly.CPolynomial.toPoly rs.S).map ψ).eval (algebraMap C L α))).sum := by
  simp only [checkTowerIntegral, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨-, hroots⟩, hf⟩ := h
  refine (congrArg ψ hf).trans ?_
  rw [map_add, map_add, hψ, map_list_sum, map_list_sum, List.map_map, List.map_map]
  rw [List.map_congr_left (f := ⇑ψ ∘ contrib T)
    fun rs hrs => contrib_sound_gen T ψ hψ hconst rs (hroots rs hrs)]
  congr 2
  congr 1
  refine List.map_congr_left fun cu _ => ?_
  simp [map_div₀, hψ, Differential.logDeriv]

end Sound

/-- **S14′ soundness, model form** (signed off): in every model over an algebraically closed `C`,
`f` is `Dv + Σ cᵢ·Duᵢ/uᵢ + Σ_{R(α)=0} α·DS(α)/S(α)`, the last sum over the distinct roots. No
regularity needed (D5). -/
theorem checkTowerIntegral_sound {n : ℕ} (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f)
    (h : checkTowerIntegral T f c = true) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    [DecidableEq C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    emb C n f = (emb C n c.v)′ +
      (c.logs.map fun cu => (cu.1 : MO C n) * Differential.logDeriv (emb C n cu.2)).sum +
      (c.roots.map fun rs =>
        ∑ α ∈ ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ C)).roots.toFinset,
          algebraMap C (MO C n) α * Differential.logDeriv
            (((CompPoly.CPolynomial.toPoly rs.S).map (emb C n)).eval
              (algebraMap C (MO C n) α))).sum := by
  let _ : Differential (MO C n) := ⟨MD C T⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  exact checkTowerIntegral_sound_gen T c h (emb C n) (emb_D C T) (fun c => MD_algC C T c)

/-- **The per-root-sum lemma** (signed off, model form). -/
theorem contrib_sound {n : ℕ} (T : Tower n) (rs : RootSumX n) (h : rootSumOk T rs = true)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] [DecidableEq C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    emb C n (contrib T rs) =
      ∑ α ∈ ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ C)).roots.toFinset,
        algebraMap C (MO C n) α * Differential.logDeriv
          (((CompPoly.CPolynomial.toPoly rs.S).map (emb C n)).eval (algebraMap C (MO C n) α)) := by
  let _ : Differential (MO C n) := ⟨MD C T⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  exact contrib_sound_gen T (emb C n) (emb_D C T) (fun c => MD_algC C T c) rs h

/-- The rational-log analogue (by `emb_D`). -/
theorem emb_logTerm {n : ℕ} (T : Tower n) (c : ℚ) (u : Lvl n) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    emb C n ((c : Lvl n) * (T.D u / u)) =
      algebraMap C (MO C n) (c : C) * Differential.logDeriv (emb C n u) := by
  let _ : Differential (MO C n) := ⟨MD C T⟩
  rw [map_mul, map_div₀, emb_D, map_ratCast, map_ratCast, Differential.logDeriv]
  rfl

/-! ## Lifting a certificate one level (M-3 (c)) -/

namespace Run

section MapG

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Differential K]
  {K' : Type*} [Field K'] [DecidableEq K'] [CharZero K'] [Differential K']
  (f : K →+* K') (hf : ∀ x, f x′ = (f x)′)

/-- A root sum mapped along `f`. -/
def RootSumG.map (rs : RootSumG K) : RootSumG K' :=
  ⟨rs.R, CompPoly.CPolynomial.mapRingHom f rs.S, rs.u, rs.v,
    CompPoly.CPolynomial.mapRingHom f rs.A, f rs.B, CompPoly.CPolynomial.mapRingHom f rs.Q, rs.e,
    CompPoly.CPolynomial.mapRingHom f rs.g, CompPoly.CPolynomial.mapRingHom f rs.H⟩

theorem toPoly_mapRingHom' (p : Poly K) :
    CompPoly.CPolynomial.toPoly (CompPoly.CPolynomial.mapRingHom f p) =
      (CompPoly.CPolynomial.toPoly p).map f := CompPoly.CPolynomial.toPoly_mapRingHom _ _

theorem mapRingHom_injective' : Function.Injective (CompPoly.CPolynomial.mapRingHom f (R := K)) :=
  fun p q h => CompPoly.CPolynomial.toPoly_injective (Polynomial.map_injective f f.injective
    (by rw [← toPoly_mapRingHom', ← toPoly_mapRingHom', h]))

theorem mapRingHom_toK (r : Poly ℚ) :
    CompPoly.CPolynomial.mapRingHom f (toK K r) = toK K' r := by
  apply CompPoly.CPolynomial.toPoly_injective
  rw [toPoly_mapRingHom', toPoly_toK, toPoly_toK, Polynomial.map_map]
  congr 1
  exact RingHom.ext_rat _ _

theorem mapRingHom_dz (hf : ∀ x, f x′ = (f x)′) (p : Poly K) :
    dz (CompPoly.CPolynomial.mapRingHom f p) = CompPoly.CPolynomial.mapRingHom f (dz p) := by
  apply CompPoly.CPolynomial.toPoly_injective
  rw [toPoly_mapRingHom', dz, dz, Poly.toPoly_polyDM, Poly.toPoly_polyDM, toPoly_mapRingHom',
    implicitDeriv_map f hf]
  simp only [CompPoly.CPolynomial.toPoly_zero, Polynomial.map_zero]

theorem natDegree_mapRingHom (p : Poly K) :
    (CompPoly.CPolynomial.mapRingHom f p).natDegree = p.natDegree := by
  rw [CompPoly.CPolynomial.natDegree_toPoly, toPoly_mapRingHom',
    natDegree_map_eq_of_injective f.injective, ← CompPoly.CPolynomial.natDegree_toPoly]

theorem coeff_mapRingHom (p : Poly K) (j : ℕ) :
    (CompPoly.CPolynomial.mapRingHom f p).coeff j = f (p.coeff j) := by
  rw [CompPoly.CPolynomial.coeff_toPoly, toPoly_mapRingHom', coeff_map,
    ← CompPoly.CPolynomial.coeff_toPoly]

@[simp] theorem RootSumG.map_R (rs : RootSumG K) : (rs.map f).R = rs.R := rfl
@[simp] theorem RootSumG.map_u (rs : RootSumG K) : (rs.map f).u = rs.u := rfl
@[simp] theorem RootSumG.map_v (rs : RootSumG K) : (rs.map f).v = rs.v := rfl
@[simp] theorem RootSumG.map_e (rs : RootSumG K) : (rs.map f).e = rs.e := rfl
@[simp] theorem RootSumG.map_B (rs : RootSumG K) : (rs.map f).B = f rs.B := rfl
@[simp] theorem RootSumG.map_S (rs : RootSumG K) :
    (rs.map f).S = CompPoly.CPolynomial.mapRingHom f rs.S := rfl
@[simp] theorem RootSumG.map_A (rs : RootSumG K) :
    (rs.map f).A = CompPoly.CPolynomial.mapRingHom f rs.A := rfl
@[simp] theorem RootSumG.map_Q (rs : RootSumG K) :
    (rs.map f).Q = CompPoly.CPolynomial.mapRingHom f rs.Q := rfl
@[simp] theorem RootSumG.map_g (rs : RootSumG K) :
    (rs.map f).g = CompPoly.CPolynomial.mapRingHom f rs.g := rfl
@[simp] theorem RootSumG.map_H (rs : RootSumG K) :
    (rs.map f).H = CompPoly.CPolynomial.mapRingHom f rs.H := rfl

theorem rootOkG_map (hf : ∀ x, f x′ = (f x)′) (rs : RootSumG K) (h : rootOkG rs = true) :
    rootOkG (rs.map f) = true := by
  unfold rootOkG at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  simp only [RootSumG.map_R, RootSumG.map_u, RootSumG.map_v, RootSumG.map_e, RootSumG.map_B,
    RootSumG.map_S, RootSumG.map_A, RootSumG.map_Q, RootSumG.map_g, RootSumG.map_H]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, (_root_.map_ne_zero f).mpr h5⟩, h6⟩, ?_⟩, ?_⟩, ?_⟩
  · rcases h7 with h7 | h7
    · exact Or.inl (by rw [h7, map_zero])
    · exact Or.inr (by rwa [natDegree_mapRingHom])
  · rw [← CompPoly.CPolynomial.mapRingHom_C, ← mapRingHom_toK f, ← map_mul, ← map_mul, ← map_sub,
      h8]
  · rw [← mapRingHom_toK f, mapRingHom_dz f hf, ← map_ratCast f,
      ← CompPoly.CPolynomial.mapRingHom_C, ← CompPoly.CPolynomial.mapRingHom_X f, ← map_mul,
      ← map_mul, ← map_mul, ← map_mul, ← map_add, h9]

theorem contribG_map (rs : RootSumG K) : contribG (rs.map f) = f (contribG rs) := by
  simp only [contribG, RootSumG.map, map_div₀, map_mul, map_sum, map_ratCast, coeff_mapRingHom]

end MapG

end Run

/-- A root sum lifted by `Lvl.up`. -/
def RootSumX.up {n : ℕ} (rs : RootSumX n) : RootSumX (n + 1) := Run.RootSumG.map Lvl.up rs

/-- The certificate lifted one level (`Lvl.up` on every entry). -/
def TowerIntegralCert.up {n : ℕ} {T : Tower n} {f : Lvl n} (s : Step n)
    (c : TowerIntegralCert T f) : TowerIntegralCert (T.snoc s) (Lvl.up f) :=
  ⟨Lvl.up c.v, c.logs.map fun cu => (cu.1, Lvl.up cu.2), c.roots.map RootSumX.up⟩

/-- **M-3 (c)**: lifting preserves the check (`down`'s `integral` case). -/
theorem checkTowerIntegral_up {n : ℕ} {T : Tower n} {f : Lvl n} (s : Step n)
    (c : TowerIntegralCert T f) (h : checkTowerIntegral T f c = true) :
    checkTowerIntegral (T.snoc s) (Lvl.up f) (c.up s) = true := by
  have hD : ∀ x : Lvl n, Lvl.up (T.D x) = (T.snoc s).D (Lvl.up x) := fun x => (Tower.D_up T s x).symm
  simp only [checkTowerIntegral, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hlogs, hroots⟩, hf⟩ := h
  have key : Lvl.up f = (T.snoc s).D (Lvl.up c.v) +
      ((c.logs.map fun cu => (cu.1, Lvl.up cu.2)).map fun cu =>
        (cu.1 : Lvl (n + 1)) * ((T.snoc s).D cu.2 / cu.2)).sum +
      ((c.roots.map RootSumX.up).map (contrib (T.snoc s))).sum := by
    refine (congrArg Lvl.up hf).trans ?_
    have hl : (c.logs.map fun cu => (cu.1 : Lvl n) * (T.D cu.2 / cu.2)).map Lvl.up =
        (c.logs.map fun cu => (cu.1, Lvl.up cu.2)).map fun cu =>
          (cu.1 : Lvl (n + 1)) * ((T.snoc s).D cu.2 / cu.2) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun cu _ => ?_
      simp only [Function.comp_apply, map_mul, map_div₀, map_ratCast, hD]
    have hr : (c.roots.map (contrib T)).map Lvl.up =
        (c.roots.map RootSumX.up).map (contrib (T.snoc s)) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun rs _ => ?_
      letI : Differential (Lvl n) := ⟨T.D⟩
      letI : Differential (Lvl (n + 1)) := ⟨(T.snoc s).D⟩
      exact (Run.contribG_map Lvl.up rs).symm
    rw [map_add, map_add, map_list_sum, map_list_sum, hl, hr, hD]
  unfold checkTowerIntegral TowerIntegralCert.up
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_map]
  refine ⟨⟨?_, ?_⟩, decide_eq_true key⟩
  · rintro _ ⟨cu, hcu, rfl⟩
    obtain ⟨h1, h2⟩ := hlogs cu hcu
    simp only [decide_eq_true_eq]
    exact ⟨h1, (_root_.map_ne_zero _).mpr h2⟩
  · rintro _ ⟨rs, hrs, rfl⟩
    letI : Differential (Lvl n) := ⟨T.D⟩
    letI : Differential (Lvl (n + 1)) := ⟨(T.snoc s).D⟩
    exact Run.rootOkG_map Lvl.up hD rs (hroots rs hrs)

end Risch
