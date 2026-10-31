import Risch.Tower.Level
import Risch.Tower.MapDeriv

/-!
# Models of a tower over a field of constants (ADR 0005, P3)

For a field `F` of characteristic `0` (the constants), `MO F n` is iterated `RatFunc`
over `F`: `MO F 0 = RatFunc F` and `MO F (n+1) = RatFunc (MO F n)`. With the type and
its `Field` instance defined together by recursion (`ModelOverData`), as for `Lvl`.

* `emb F n : Lvl n →+* MO F n`: the executable level inside the model
  (`ratFuncMap` of the level below, after `Frac.toRF`).
* `MD F T`: the derivation of `MO F n` for the tower `T`, defined independently of
  `T.D`: `d/dx` at the base (constants `F`) and, at each step, Phase 2's
  `monomialDerivation` with `t′ = emb (D u / u)` or `t′ = emb (D b)·t`.
* `emb_D`: `emb` carries `T.D` to `MD F T`, by induction on the tower and
  `ratFuncMap_monomialDeriv`.
* `MD_log_t`, `MD_exp_t`, `MD_up`: the values of `MD` on `t` and on the level below,
  stated in the model alone.
-/

universe u

namespace Risch

open scoped Differential

variable (F : Type u) [Field F] [CharZero F]

/-- A model level, bundled with its `Field` instance. -/
structure ModelOverData (F : Type u) where
  carrier : Type u
  [field : Field carrier]

/-- Level `0` is `RatFunc F`; level `n+1` is `RatFunc` of level `n`. -/
noncomputable def modelOverData : ℕ → ModelOverData F
  | 0 => ⟨RatFunc F⟩
  | n + 1 =>
    letI := (modelOverData n).field
    ⟨RatFunc (modelOverData n).carrier⟩

/-- The model of level `n` over the constants `F`. -/
abbrev MO (n : ℕ) : Type u := (modelOverData F n).carrier

noncomputable instance (n : ℕ) : Field (MO F n) := (modelOverData F n).field

/-- The executable level inside the model. -/
noncomputable def emb : (n : ℕ) → Lvl n →+* MO F n
  | 0 => (ratFuncMap (algebraMap ℚ F)).comp Frac.toRFHom
  | n + 1 => (ratFuncMap (emb n)).comp (Frac.toRFHom (K := Lvl n))

/-- The model derivation of a tower. -/
noncomputable def MD : {n : ℕ} → Tower n → Derivation ℤ (MO F n) (MO F n)
  | 0, .base =>
    letI : Differential F := ⟨0⟩
    monomialDerivation (1 : RatFunc F)
  | n + 1, .snoc T (.log u _) =>
    letI : Differential (MO F n) := ⟨MD T⟩
    monomialDerivation (RatFunc.C (emb F n (T.D u / u)))
  | n + 1, .snoc T (.exp b) =>
    letI : Differential (MO F n) := ⟨MD T⟩
    monomialDerivation (RatFunc.C (emb F n (T.D b)) * RatFunc.X)

/-- **`emb` carries the tower's derivation to the model derivation.** -/
theorem emb_D : {n : ℕ} → (T : Tower n) → (a : Lvl n) → emb F n (T.D a) = MD F T (emb F n a)
  | 0, .base, a => by
    let _ : Differential ℚ := ⟨0⟩
    let _ : Differential F := ⟨0⟩
    have hφ : ∀ k : ℚ, algebraMap ℚ F k′ = (algebraMap ℚ F k)′ := fun _ => by
      change algebraMap ℚ F 0 = 0; exact map_zero _
    change ratFuncMap (algebraMap ℚ F) (Frac.toRF (Frac.derivation _ a)) = _
    erw [Frac.toRF_derivation]
    rw [ratFuncMap_monomialDeriv _ hφ, Frac.tpRF_C, ratFuncMap_C, map_one, map_one]
    rfl
  | n + 1, .snoc T (.log u hu), a => by
    let _ : Differential (Lvl n) := ⟨T.D⟩
    let _ : Differential (MO F n) := ⟨MD F T⟩
    have hφ : ∀ k : Lvl n, emb F n k′ = (emb F n k)′ := fun k => emb_D T k
    change ratFuncMap (emb F n) (Frac.toRF (Frac.derivation _ a)) = _
    erw [Frac.toRF_derivation]
    rw [ratFuncMap_monomialDeriv _ hφ, Frac.tpRF_C, ratFuncMap_C]
    rfl
  | n + 1, .snoc T (.exp b), a => by
    let _ : Differential (Lvl n) := ⟨T.D⟩
    let _ : Differential (MO F n) := ⟨MD F T⟩
    have hφ : ∀ k : Lvl n, emb F n k′ = (emb F n k)′ := fun k => emb_D T k
    change ratFuncMap (emb F n) (Frac.toRF (Frac.derivation _ a)) = _
    erw [Frac.toRF_derivation]
    rw [ratFuncMap_monomialDeriv _ hφ, Frac.tpRF_C_mul_X, map_mul,
      ratFuncMap_C, ratFuncMap_X]
    rfl

/-! Value lemmas for `MD`, stated in the model alone (review P2–P3 I-3): the step
coefficient is computed from the model derivation one level down. -/

theorem MD_log_t {n : ℕ} (T : Tower n) (u : Lvl n) (hu : u ≠ 0) :
    MD F (T.snoc (.log u hu)) (RatFunc.X : RatFunc (MO F n)) =
      RatFunc.C (MD F T (emb F n u) / emb F n u) := by
  let _ : Differential (MO F n) := ⟨MD F T⟩
  change monomialDerivation _ RatFunc.X = _
  rw [monomialDerivation_X, map_div₀, emb_D]

theorem MD_exp_t {n : ℕ} (T : Tower n) (b : Lvl n) :
    MD F (T.snoc (.exp b)) (RatFunc.X : RatFunc (MO F n)) =
      RatFunc.C (MD F T (emb F n b)) * RatFunc.X := by
  let _ : Differential (MO F n) := ⟨MD F T⟩
  change monomialDerivation _ RatFunc.X = _
  rw [monomialDerivation_X, emb_D]
  rfl

theorem MD_up {n : ℕ} (T : Tower n) (s : Step n) (y : MO F n) :
    MD F (T.snoc s) (RatFunc.C y : RatFunc (MO F n)) = RatFunc.C (MD F T y) := by
  let _ : Differential (MO F n) := ⟨MD F T⟩
  cases s with
  | log u hu =>
    change monomialDerivation _ (RatFunc.C y) = _
    rw [← RatFunc.algebraMap_eq_C, monomialDerivation_algebraMap, RatFunc.algebraMap_eq_C]
    rfl
  | exp b =>
    change monomialDerivation _ (RatFunc.C y) = _
    rw [← RatFunc.algebraMap_eq_C, monomialDerivation_algebraMap, RatFunc.algebraMap_eq_C]
    rfl

end Risch
