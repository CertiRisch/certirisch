import Risch.TanP.Laws
import Risch.TanP.Readers

/-!
# ADR 0053 T2: the pullback identity (TP-S2)

If `toTan e = .ok p` and `e` is defined at `X` (`X′ = 1`, constants through `σ`), then
`θ₀ = σ(q·a₀)·X + σ(q·b₀) ∈ A`, `1 + C θ₀ ≠ 0`, `t = S θ₀/(1 + C θ₀)` has `t′ ≠ 0`, and there is
a ring hom `φ : K(t) → L` extending `σ` with `φ x = t` and `e = φ(g)·t′`.

The parts: `t` is transcendental over the constants (`t′ ≠ 0`, characteristic `0`), which gives
`φ`; TD8's affine forms evaluate to `σ α·X + σ β`; every trig argument is `r·u`
(`u = σ a₀·X + σ b₀`), so `θ₀ = q·u ∈ A` by TP-S1c; `scn n` evaluates to `(S (nθ₀), C (nθ₀))` by
the addition laws and TP-S0a; induction on `pull`.
-/

namespace Risch.TanP

open Risch Risch.S2 Risch.PF Risch.Run Polynomial
open scoped Differential

universe u

/-! ## Transcendence of a non-constant element over the constants -/

section Transc

variable {K : Type} [Field K] {L : Type u} [Field L] [Differential L] [CharZero L]

/-- Over a subfield of constants, `(q(t))′ = q′(t)·t′`. -/
private theorem deriv_aeval_const (F : Subfield L) (hF : ∀ y ∈ F, y′ = 0) (t : L) (q : F[X]) :
    (aeval t q)′ = aeval t (derivative q) * t′ := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr => simp only [map_add, hp, hr, add_mul]
  | monomial n a =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz,
      Derivation.leibniz_pow]
    have : (algebraMap F L a)′ = 0 := hF _ a.2
    rw [this]
    rcases n with _ | n
    · simp
    · simp [smul_eq_mul, Nat.cast_succ]; ring

/-- **`t` is transcendental over the constants `σ(K)`** when `t′ ≠ 0`: no nonzero `p ∈ K[X]`
has `p(t) = 0` (characteristic `0`: the minimal polynomial is separable). -/
theorem eval₂_ne_zero_of_deriv_ne (σ : K →+* L) (hσ : ∀ c, (σ c)′ = 0) (t : L) (ht : t′ ≠ 0)
    (p : K[X]) (hp : p ≠ 0) : p.eval₂ σ t ≠ 0 := by
  intro h0
  let F : Subfield L := σ.fieldRange
  have hF : ∀ y ∈ F, y′ = 0 := by
    rintro y ⟨c, rfl⟩; exact hσ c
  let σF : K →+* F := σ.rangeRestrictField
  have hq : p.map σF ≠ 0 := (Polynomial.map_ne_zero_iff σF.injective).mpr hp
  have hroot : aeval t (p.map σF) = 0 := by
    rw [aeval_def, eval₂_map]
    have : (algebraMap F L).comp σF = σ := by ext c; rfl
    rw [this]; exact h0
  have halg : IsAlgebraic F t := ⟨p.map σF, hq, hroot⟩
  have hint : IsIntegral F t := halg.isIntegral
  have hsep : (minpoly F t).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have hd := congrArg (fun z : L => z′) (minpoly.aeval F t)
  simp only [Derivation.map_zero] at hd
  rw [deriv_aeval_const F hF] at hd
  exact ht ((mul_eq_zero.1 hd).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval F t)))

end Transc

/-! ## `φ : K(t) → L` -/

section Phi

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {L : Type u} [Field L] [Differential L] [CharZero L]

/-- The lift `K(X) → L`, `X ↦ t`, for `t` transcendental over `σ(K)`. -/
noncomputable def liftT (σ : K →+* L) (hσ : ∀ c, (σ c)′ = 0) (t : L) (ht : t′ ≠ 0) :
    RatFunc K →+* L :=
  RatFunc.liftRingHom (Polynomial.eval₂RingHom σ t) fun p hp => by
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, coe_eval₂RingHom] at hp ⊢
    exact eval₂_ne_zero_of_deriv_ne σ hσ t ht p hp

/-- `φ : K(t) → L`, constants through `σ`, `x ↦ t`. -/
noncomputable def phiT (σ : K →+* L) (hσ : ∀ c, (σ c)′ = 0) (t : L) (ht : t′ ≠ 0) :
    LvlK K 0 →+* L :=
  (liftT σ hσ t ht).comp (Frac.toRFHom (K := K))

omit [DecidableEq K] [CharZero K] in
private theorem liftT_alg (σ : K →+* L) (hσ : ∀ c, (σ c)′ = 0) (t : L) (ht : t′ ≠ 0) (p : K[X]) :
    liftT σ hσ t ht (algebraMap K[X] (RatFunc K) p) = p.eval₂ σ t := by
  rw [liftT, ← div_one (algebraMap K[X] (RatFunc K) p), ← map_one (algebraMap K[X] (RatFunc K)),
    RatFunc.liftRingHom_apply_div]
  simp

theorem phiT_const (σ : K →+* L) (hσ : ∀ c, (σ c)′ = 0) (t : L) (ht : t′ ≠ 0) (c : K) :
    phiT σ hσ t ht (LvlK.const c) = σ c := by
  show liftT σ hσ t ht (Frac.toRFHom (Frac.C c)) = σ c
  rw [Frac.toRFHom_apply, Frac.toRF_C, ← RatFunc.algebraMap_C, liftT_alg]; simp

theorem phiT_x (σ : K →+* L) (hσ : ∀ c, (σ c)′ = 0) (t : L) (ht : t′ ≠ 0) :
    phiT σ hσ t ht (LvlK.x 0) = t := by
  show liftT σ hσ t ht (Frac.toRFHom Frac.X) = t
  rw [Frac.toRFHom_apply, Frac.toRF_X, ← RatFunc.algebraMap_X, liftT_alg]; simp

/-- The base level's derivation is `d/dX` on `RatFunc K`. -/
theorem toRF_baseD (g : LvlK K 0) :
    Frac.toRF ((TowerK.base : TowerK K 0).D g) = ratDeriv (Frac.toRF (show Frac K from g)) := by
  let _ : Differential K := ⟨0⟩
  have : Fact (∀ c : K, c′ = 0) := ⟨fun _ => rfl⟩
  have hD : Frac.toRF ((TowerK.base : TowerK K 0).D g) =
      monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C 1)) (Frac.toRF (show Frac K from g)) :=
    Frac.toRF_derivation _ _
  rw [Frac.tpRF_C, map_one] at hD
  rw [hD, ← monomialDerivation_apply, monomialDerivation_one]
  rfl

omit [DecidableEq K] [CharZero K] in
/-- The chain rule for `liftT`: `(ψ g)′ = ψ(dg/dX)·t′`. -/
theorem liftT_deriv (σ : K →+* L) (hσ : ∀ c, (σ c)′ = 0) (t : L) (ht : t′ ≠ 0) (g : RatFunc K) :
    (liftT σ hσ t ht g)′ = liftT σ hσ t ht (ratDeriv g) * t′ := by
  have hS : IntermediateField.adjoin K ({RatFunc.X} : Set (RatFunc K)) = ⊤ := RatFunc.adjoin_X
  have hX : liftT σ hσ t ht RatFunc.X = t := by
    rw [← RatFunc.algebraMap_X, liftT_alg]; simp
  have h := deriv_eq_of_adjoin (F := K) hS (liftT σ hσ t ht) (fun g => (liftT σ hσ t ht g)′)
    (fun g => liftT σ hσ t ht (ratDeriv g) * t′)
    (fun a b => by rw [map_add, Derivation.map_add])
    (fun a b => by rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul])
    (fun a b => by rw [ratDeriv_add, map_add, add_mul])
    (fun a b => by rw [ratDeriv_mul, map_add, map_mul, map_mul]; ring)
    (fun c => by
      rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, liftT_alg, eval₂_C]; exact hσ c)
    (fun c => by
      rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ratDeriv_algebraMap, derivative_C,
        map_zero, map_zero, zero_mul])
    (fun s hs => by
      rw [Set.mem_singleton_iff.mp hs, ← RatFunc.algebraMap_X, ratDeriv_algebraMap,
        derivative_X, map_one, map_one, one_mul, RatFunc.algebraMap_X, hX])
  exact congrFun h g

/-- **The chain rule for `φ`:** `(φ a)′ = φ(D a)·t′` with `D` the base level's `d/dx`. -/
theorem phiT_deriv (σ : K →+* L) (hσ : ∀ c, (σ c)′ = 0) (t : L) (ht : t′ ≠ 0) (a : LvlK K 0) :
    (phiT σ hσ t ht a)′ = phiT σ hσ t ht ((TowerK.base : TowerK K 0).D a) * t′ := by
  change (liftT σ hσ t ht (Frac.toRF (show Frac K from a)))′ =
    liftT σ hσ t ht (Frac.toRF (show Frac K from (TowerK.base : TowerK K 0).D a)) * t′
  rw [toRF_baseD, liftT_deriv]

end Phi

/-! ## Values of affine forms and of the multiples of `θ₀` -/

section Values

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {L : Type u} [Field L] [Differential L] [CharZero L]

omit [DecidableEq K] [ConstSpan K] in
/-- TD8's affine forms evaluate to `σ α·X + σ β`. -/
theorem Affine.eval {a : ExprT K} {α β : K} (h : Affine a α β) (σ : K →+* L) (T : TrigFns L)
    (X : L) : a.eval σ T X = σ α * X + σ β := by
  induction h with
  | x => simp [ExprT.eval]
  | cst c => simp [ExprT.eval]
  | add _ _ h1 h2 => simp only [ExprT.eval, h1, h2, map_add]; ring
  | neg _ h1 => simp only [ExprT.eval, h1, map_neg]; ring
  | mulL _ _ h1 h2 => simp only [ExprT.eval, h1, h2, map_mul, map_zero]; ring
  | mulR _ _ _ h1 h2 => simp only [ExprT.eval, h1, h2, map_mul, map_zero]; ring
  | inv _ _ h1 => simp only [ExprT.eval, h1, map_inv₀, map_zero]; ring

/-- `ratioTo a₀ b₀ ab = some r` reads `ab = (r·a₀, r·b₀)`, `r ≠ 0`. -/
theorem ratioTo_spec {a₀ b₀ : K} {ab : K × K} {r : ℚ} (h : ratioTo a₀ b₀ ab = some r) :
    r ≠ 0 ∧ ab = ((r : K) * a₀, (r : K) * b₀) := by
  unfold ratioTo at h
  cases hr : ratOf? (ab.1 / a₀) with
  | none => simp [hr] at h
  | some r' =>
    rw [hr] at h
    change (if r' ≠ 0 ∧ ab.1 = (r' : K) * a₀ ∧ ab.2 = (r' : K) * b₀ then some r' else none) = some r at h
    split_ifs at h with hc
    cases h
    exact ⟨hc.1, Prod.ext hc.2.1 hc.2.2⟩

/-- `mult q a₀ b₀ a = some n` reads `a`'s value as `n·θ₀`. -/
theorem mult_eval {q : ℚ} {a₀ b₀ : K} {a : ExprT K} {n : ℤ} (h : mult q a₀ b₀ a = some n)
    (hq : q ≠ 0) (σ : K →+* L) (T : TrigFns L) (X : L) :
    a.eval σ T X = (n : L) * (σ ((q : K) * a₀) * X + σ ((q : K) * b₀)) := by
  unfold mult at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ab, hab, r, hr, h⟩ := h
  split_ifs at h with hd
  simp only [Option.pure_def, Option.some.injEq] at h
  obtain ⟨-, rfl⟩ := ratioTo_spec hr
  rw [Affine.eval ((linT_iff a _ _).mp hab)]
  have hrn : r = (n : ℚ) * q := by
    have h1 := Rat.coe_int_num_of_den_eq_one hd
    rw [h] at h1; rw [h1]; field_simp
  simp only [map_mul, map_ratCast, hrn]
  push_cast; ring

end Values

/-! ## `scn n` evaluates to `(S (nθ₀), C (nθ₀))` -/

section Scn

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {L : Type u} [Field L] [Differential L] [CharZero L]

theorem scNat_eval (φ : LvlK K 0 →+* L) (T : TrigFns L) (θ : L) (hθ : θ ∈ T.A)
    (hs : φ s1 = T.S θ) (hc : φ c1 = T.C θ) (n : ℕ) :
    φ (scNat n).1 = T.S ((n : L) * θ) ∧ φ (scNat n).2 = T.C ((n : L) * θ) := by
  induction n with
  | zero =>
    obtain ⟨h0, h1, -⟩ := T.zero_neg θ hθ
    simp [scNat, h0, h1]
  | succ n ih =>
    have hn : (n : L) * θ ∈ T.A := by
      have := T.A.nsmul_mem hθ n; rwa [nsmul_eq_mul] at this
    rw [show ((n + 1 : ℕ) : L) * θ = (n : L) * θ + θ by push_cast; ring,
      T.S_add _ hn _ hθ, T.C_add _ hn _ hθ]
    simp only [scNat, map_add, map_mul, map_sub, ih.1, ih.2, hs, hc]
    exact ⟨trivial, trivial⟩

theorem scn_eval (φ : LvlK K 0 →+* L) (T : TrigFns L) (θ : L) (hθ : θ ∈ T.A)
    (hs : φ s1 = T.S θ) (hc : φ c1 = T.C θ) (n : ℤ) :
    φ (scn n).1 = T.S ((n : L) * θ) ∧ φ (scn n).2 = T.C ((n : L) * θ) := by
  unfold scn
  split_ifs with h
  · obtain ⟨h1, h2⟩ := scNat_eval φ T θ hθ hs hc n.toNat
    have : ((n.toNat : ℕ) : L) = (n : L) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [this] at h1 h2; exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := scNat_eval φ T θ hθ hs hc (-n).toNat
    have : (((-n).toNat : ℕ) : L) = -(n : L) := by
      have h' : (((-n).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg (by omega)
      have := congrArg (fun z : ℤ => (z : L)) h'
      push_cast at this; exact this
    rw [this] at h1 h2
    have hm : (n : L) * θ ∈ T.A := by
      have := T.A.zsmul_mem hθ n; rwa [zsmul_eq_mul] at this
    obtain ⟨-, -, hS, hC⟩ := T.zero_neg _ hm
    simp only [map_neg, h1, h2, neg_mul, hS, hC, neg_neg]
    exact ⟨trivial, trivial⟩

end Scn

/-! ## `front`'s facts and `θ₀ ∈ A` -/

section Front

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {L : Type u} [Field L] [Differential L] [CharZero L]

theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ y ∈ l', ∃ x ∈ l, f x = some y
  | [], l', h => by simp at h; subst h; simp
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp [ha, hl] at h
        subst h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨x, hx, hfx⟩ := mapM_some_mem hl y hy
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem mapM_some_ne_nil {α β : Type} {f : α → Option β} {l : List α} {l' : List β}
    (h : l.mapM f = some l') (hl : l ≠ []) : l' ≠ [] := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [List.mapM_cons] at h
  cases ha : f a with
  | none => simp [ha] at h
  | some b =>
    cases hl : l.mapM f with
    | none => simp [ha, hl] at h
    | some bs =>
      simp [ha, hl] at h
      subst h; simp

omit [DecidableEq K] [CharZero K] [ConstSpan K] [CharZero L] in
/-- Every trig argument of a defined `e` is in `T.A`. -/
theorem trigArgs_mem_A (σ : K →+* L) (T : TrigFns L) (X : L) :
    ∀ (e : ExprT K), e.Defined σ T X → ∀ a ∈ e.trigArgs, a.eval σ T X ∈ T.A
  | .x, _, a, ha => by simp [ExprT.trigArgs] at ha
  | .cst _, _, a, ha => by simp [ExprT.trigArgs] at ha
  | .add b c, hd, a, ha => by
    simp only [ExprT.trigArgs, List.mem_append] at ha
    rcases ha with ha | ha
    · exact trigArgs_mem_A σ T X b hd.1 a ha
    · exact trigArgs_mem_A σ T X c hd.2 a ha
  | .mul b c, hd, a, ha => by
    simp only [ExprT.trigArgs, List.mem_append] at ha
    rcases ha with ha | ha
    · exact trigArgs_mem_A σ T X b hd.1 a ha
    · exact trigArgs_mem_A σ T X c hd.2 a ha
  | .neg b, hd, a, ha => trigArgs_mem_A σ T X b hd a ha
  | .inv b, hd, a, ha => trigArgs_mem_A σ T X b hd.1 a ha
  | .zpow b _, hd, a, ha => trigArgs_mem_A σ T X b hd.1 a ha
  | .sin b, hd, a, ha => by
    simp only [ExprT.trigArgs, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hd.2
    · exact trigArgs_mem_A σ T X b hd.1 a ha
  | .cos b, hd, a, ha => by
    simp only [ExprT.trigArgs, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hd.2
    · exact trigArgs_mem_A σ T X b hd.1 a ha

/-- `front`'s facts: `q ≠ 0`, `a₀ ≠ 0`, and `q = qgcd rs` for a nonempty list `rs` of nonzero
ratios, each the ratio of some trig argument's form to `(a₀, b₀)`. -/
theorem front_spec {e : ExprT K} {q : ℚ} {a₀ b₀ : K} (h : front e = some (q, a₀, b₀)) :
    q ≠ 0 ∧ a₀ ≠ 0 ∧ ∃ rs : List ℚ, rs ≠ [] ∧ (∀ r ∈ rs, r ≠ 0) ∧ q = qgcd rs ∧
      ∀ r ∈ rs, ∃ a ∈ e.trigArgs, linT a = some ((r : K) * a₀, (r : K) * b₀) := by
  simp only [front, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨forms, hf, ⟨a₁, b₁⟩, hh, h⟩ := h
  dsimp only at h
  split_ifs at h with ha
  · simp at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨rs, hr, h⟩ := h
  split_ifs at h with hq
  · simp at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hne : forms ≠ [] := by intro h0; simp [h0] at hh
  refine ⟨hq, ha, rs, mapM_some_ne_nil hr hne, ?_, rfl, ?_⟩
  · intro r hrs
    obtain ⟨ab, -, hab⟩ := mapM_some_mem hr r hrs
    exact (ratioTo_spec hab).1
  · intro r hrs
    obtain ⟨ab, hab, hrab⟩ := mapM_some_mem hr r hrs
    obtain ⟨a, ha', hla⟩ := mapM_some_mem hf ab hab
    exact ⟨a, ha', (ratioTo_spec hrab).2 ▸ hla⟩

omit [DecidableEq K] [CharZero K] [ConstSpan K] in
private theorem zip_mem_A (T : TrigFns L) (u : L) :
    ∀ (m : List ℤ) (rs : List ℚ), (∀ r ∈ rs, (r : L) * u ∈ T.A) →
      (((List.zipWith (fun (a : ℤ) (r : ℚ) => (a : ℚ) * r) m rs).sum : ℚ) : L) * u ∈ T.A
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: m, r :: rs, h => by
    simp only [List.zipWith_cons_cons, List.sum_cons]
    push_cast
    rw [add_mul, mul_assoc]
    refine T.A.add_mem ?_ ?_
    · have := T.A.zsmul_mem (h r List.mem_cons_self) a
      rwa [zsmul_eq_mul] at this
    · have := zip_mem_A T u m rs (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
      push_cast at this; exact this

/-- **`θ₀ ∈ A`**: `θ₀ = q·u` is an integer combination of the trig arguments `r·u` (TP-S1c). -/
theorem theta_mem_A {e : ExprT K} {q : ℚ} {a₀ b₀ : K} (h : front e = some (q, a₀, b₀))
    (σ : K →+* L) (T : TrigFns L) (X : L) (hd : e.Defined σ T X) :
    σ ((q : K) * a₀) * X + σ ((q : K) * b₀) ∈ T.A := by
  obtain ⟨-, -, rs, hne, h0, rfl, hrs⟩ := front_spec h
  obtain ⟨-, -, m, -, hm⟩ := qgcd_spec rs hne h0
  have hu : ∀ r ∈ rs, (r : L) * (σ a₀ * X + σ b₀) ∈ T.A := by
    intro r hr
    obtain ⟨a, ha, hla⟩ := hrs r hr
    have := trigArgs_mem_A σ T X e hd a ha
    rw [Affine.eval ((linT_iff a _ _).mp hla)] at this
    simp only [map_mul, map_ratCast] at this
    convert this using 1; ring
  have := zip_mem_A T (σ a₀ * X + σ b₀) m rs hu
  rw [← hm] at this
  simp only [map_mul, map_ratCast]
  convert this using 1; ring

end Front

/-! ## The induction on `pull`, and TP-S2 -/

section PullEval

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {L : Type u} [Field L] [Differential L] [CharZero L]

/-- `pull`'s value: `e = φ f` for any ring hom `φ` extending `σ` that sends `s1`, `c1` to
`S θ₀`, `C θ₀`. -/
theorem pull_value {q : ℚ} {a₀ b₀ : K} (hq : q ≠ 0) (σ : K →+* L) (T : TrigFns L) (X : L)
    (hA : σ ((q : K) * a₀) * X + σ ((q : K) * b₀) ∈ T.A) (φ : LvlK K 0 →+* L)
    (hφ : ∀ c, φ (LvlK.const c) = σ c)
    (hs : φ s1 = T.S (σ ((q : K) * a₀) * X + σ ((q : K) * b₀)))
    (hc : φ c1 = T.C (σ ((q : K) * a₀) * X + σ ((q : K) * b₀))) :
    ∀ (e : ExprT K) (f : LvlK K 0), pull q a₀ b₀ e = some f → e.eval σ T X = φ f
  | .x, f, h => by simp [pull] at h
  | .cst c, f, h => by simp only [pull, Option.some.injEq] at h; subst h; simp [ExprT.eval, hφ]
  | .add a b, f, h => by
    simp only [pull, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    simp [ExprT.eval, pull_value hq σ T X hA φ hφ hs hc a u hu,
      pull_value hq σ T X hA φ hφ hs hc b v hv]
  | .mul a b, f, h => by
    simp only [pull, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    simp [ExprT.eval, pull_value hq σ T X hA φ hφ hs hc a u hu,
      pull_value hq σ T X hA φ hφ hs hc b v hv]
  | .neg a, f, h => by
    simp only [pull, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨u, hu, rfl⟩ := h
    simp [ExprT.eval, pull_value hq σ T X hA φ hφ hs hc a u hu]
  | .inv a, f, h => by
    simp only [pull, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    split_ifs at h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    simp [ExprT.eval, pull_value hq σ T X hA φ hφ hs hc a u hu]
  | .zpow a k, f, h => by
    simp only [pull, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    split_ifs at h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    simp [ExprT.eval, pull_value hq σ T X hA φ hφ hs hc a u hu]
  | .sin a, f, h => by
    simp only [pull, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨n, hn, rfl⟩ := h
    rw [ExprT.eval, mult_eval hn hq σ T X]
    exact ((scn_eval φ T _ hA hs hc n).1).symm
  | .cos a, f, h => by
    simp only [pull, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨n, hn, rfl⟩ := h
    rw [ExprT.eval, mult_eval hn hq σ T X]
    exact ((scn_eval φ T _ hA hs hc n).2).symm

/-- TP-S2 with the explicit `φ = phiT` (for TP-S3's chain rule, `phiT_deriv`). -/
theorem pull_eval_phiT (e : ExprT K) (p : TanProblem K) (hp : toTan e = .ok p) (σ : K →+* L)
    (hσ : ∀ c, (σ c)′ = 0) (T : TrigFns L) (X : L) (hX : X′ = 1) (hdef : e.Defined σ T X) :
    let θ₀ := σ ((p.q : K) * p.a₀) * X + σ ((p.q : K) * p.b₀)
    θ₀ ∈ T.A ∧ 1 + T.C θ₀ ≠ 0 ∧
      (let t := T.S θ₀ / (1 + T.C θ₀)
       ∃ ht : t′ ≠ 0, e.eval σ T X = phiT σ hσ t ht p.g * t′) := by
  -- unfold `toTan`
  unfold toTan at hp
  cases hfr : front e with
  | none => simp [hfr] at hp
  | some qab =>
    obtain ⟨q, a₀, b₀⟩ := qab
    rw [hfr] at hp
    by_cases hb : bareX e = true
    · simp [hb] at hp
    simp only [hb, Bool.false_eq_true, ite_false] at hp
    cases hpl : pull q a₀ b₀ e with
    | none => simp [hpl] at hp
    | some f =>
      simp only [hpl, Except.ok.injEq] at hp
      subst hp
      dsimp only
      set θ₀ : L := σ ((q : K) * a₀) * X + σ ((q : K) * b₀) with hθdef
      obtain ⟨hq, ha, -⟩ := front_spec hfr
      have hA : θ₀ ∈ T.A := theta_mem_A hfr σ T X hdef
      have hθ' : θ₀′ = σ ((q : K) * a₀) := by
        simp only [θ₀, map_add, Derivation.leibniz, hσ, hX, smul_eq_mul]; ring
      have hc0 : σ ((q : K) * a₀) ≠ 0 :=
        (map_ne_zero σ).mpr (mul_ne_zero (by exact_mod_cast hq) ha)
      have hθ'0 : θ₀′ ≠ 0 := hθ' ▸ hc0
      obtain ⟨h1C, h1t, hSt, hCt, ht'⟩ := T.half_angle θ₀ hA hθ'0
      set t : L := T.S θ₀ / (1 + T.C θ₀) with htdef
      refine ⟨hA, h1C, ?_⟩
      have htne : t′ ≠ 0 := by
        rw [ht']; exact div_ne_zero (mul_ne_zero hθ'0 h1t) two_ne_zero
      refine ⟨htne, ?_⟩
      set φ := phiT σ hσ t htne
      have hφx : φ tT = t := phiT_x σ hσ t htne
      have hs : φ s1 = T.S θ₀ := by
        rw [hSt]; simp only [s1, map_div₀, map_mul, map_add, map_pow, map_one, map_ofNat, hφx]
      have hc : φ c1 = T.C θ₀ := by
        rw [hCt]; simp only [c1, map_div₀, map_sub, map_add, map_pow, map_one, hφx]
      have hv := pull_value hq σ T X hA φ (phiT_const σ hσ t htne) hs hc e f hpl
      have hφc : ∀ c, φ (LvlK.const c) = σ c := phiT_const σ hσ t htne
      rw [hv]
      have hqa : φ (LvlK.const ((q : K) * a₀)) = σ ((q : K) * a₀) := hφc _
      rw [map_mul, map_div₀, map_mul, hqa, map_add, map_pow, map_one, map_ofNat, hφx, ht', hθ']
      field_simp

/-- **TP-S2. The pullback.** -/
theorem pull_eval (e : ExprT K) (p : TanProblem K) (hp : toTan e = .ok p) (σ : K →+* L)
    (hσ : ∀ c, (σ c)′ = 0) (T : TrigFns L) (X : L) (hX : X′ = 1) (hdef : e.Defined σ T X) :
    let θ₀ := σ ((p.q : K) * p.a₀) * X + σ ((p.q : K) * p.b₀)
    θ₀ ∈ T.A ∧ 1 + T.C θ₀ ≠ 0 ∧
      (let t := T.S θ₀ / (1 + T.C θ₀)
       t′ ≠ 0 ∧ ∃ φ : LvlK K 0 →+* L, (∀ c, φ (LvlK.const c) = σ c) ∧ φ (LvlK.x 0) = t ∧
         e.eval σ T X = φ p.g * t′) := by
  obtain ⟨hA, h1C, htne, hev⟩ := pull_eval_phiT e p hp σ hσ T X hX hdef
  exact ⟨hA, h1C, htne, _, phiT_const σ hσ _ htne, phiT_x σ hσ _ htne, hev⟩

end PullEval

end Risch.TanP
