import Risch.Const.Ext
import Risch.Build.Rep

/-!
# ADR 0026, KC1: a successful walk specializes (S2)

**`walkC_sound`** (ADR 0026, KC1, signed off 2026-11-16): a successful walk gives, in every
exp/log structure (characteristic 0, `X′ = 1`) in which `e` is defined, a subring `A` of the top
level, closed under `D`, and a ring hom `ψ : A →+* L` with `ψ ∘ D = ′ ∘ ψ`, sending every visited
value to its subterm's value. No regularity and no transcendence: a constant step (`t′ = 0`) goes
to whatever `Lg κ` or `E q` is in `S`.

The proof walks the visits (`walk_induction'`) with the invariant `SpecInv`, ADR 0008's `RepInv`
with the embedding replaced by a local specialization (`LocalSpec`, `Risch/Const/Ext.lean`):
`x ∈ A` with `ψ x = X`, every value in `A` and sent to its subterm, and every step's `θⱼ, ρⱼ ∈ A`
with `ψ θⱼ ∈ S.A`, `E (ψ θⱼ) = ψ ρⱼ`.
- A generator step extends `(A, ψ)` by `LocalSpec.extend`, with the value `E(ψ b)` or `Lg(ψ u)`.
  Definedness supplies `ψ b ∈ S.A` and `ψ u ∈ S.P`, and locality supplies `u⁻¹ ∈ A` for
  `t′ = u′/u`.
- An `inv` or negative `zpow` divides by a value whose subterm is nonzero (definedness), so it is
  in `A` by locality.
- A rewrite needs no extension: `ρⱼ⁻¹ ∈ A` by locality, and the functional equations give its value
  (`ExpLog.E_zcomb`, `Lg_E`), never injectivity.
-/

set_option linter.unusedSectionVars false

namespace Risch.Const

open Risch Risch.Build
open scoped Differential

section Helpers

variable {L : Type} [Field L] [Differential L]
variable {K₀ : Type} [Field K₀] {D : Derivation ℤ K₀ K₀}

namespace LocalSpec

variable (P : LocalSpec D L)

theorem ne_zero_of {a : K₀} {ha : a ∈ P.A} (h : P.ψ ⟨a, ha⟩ ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h ((congrArg P.ψ (Subtype.ext rfl : (⟨0, ha⟩ : P.A) = 0)).trans (map_zero _))

/-- The inverse of an element with nonzero image, and its image. -/
theorem psi_inv {a : K₀} (ha : a ∈ P.A) (h : P.ψ ⟨a, ha⟩ ≠ 0) :
    P.ψ ⟨a⁻¹, P.hloc a ha h⟩ = (P.ψ ⟨a, ha⟩)⁻¹ := by
  have h1 : (⟨a⁻¹, P.hloc a ha h⟩ : P.A) * ⟨a, ha⟩ = 1 :=
    Subtype.ext (by simp [P.ne_zero_of h])
  have := congrArg P.ψ h1
  rw [map_mul, map_one] at this
  exact eq_inv_of_mul_eq_one_left this

theorem intCast_mem (z : ℤ) : (z : K₀) ∈ P.A := _root_.intCast_mem P.A z

theorem psi_intCast (z : ℤ) : P.ψ ⟨(z : K₀), P.intCast_mem z⟩ = (z : L) := by
  have : (⟨(z : K₀), P.intCast_mem z⟩ : P.A) = (z : P.A) := Subtype.ext (by simp)
  rw [this, map_intCast]

variable [CharZero L]

/-- **Rationals are in `A`** (characteristic `0`: the denominator's image is nonzero). -/
theorem ratCast_mem (q : ℚ) : ∃ h : (q : K₀) ∈ P.A, P.ψ ⟨(q : K₀), h⟩ = (q : L) := by
  have hd : P.ψ ⟨((q.den : ℤ) : K₀), P.intCast_mem q.den⟩ ≠ 0 := by
    rw [psi_intCast]; exact_mod_cast q.den_ne_zero
  have hinv := P.hloc _ _ hd
  have hq : (q : K₀) = (q.num : K₀) * ((q.den : ℤ) : K₀)⁻¹ := by
    rw [Rat.cast_def]; push_cast; ring
  have hmem : (q : K₀) ∈ P.A := hq ▸ P.A.mul_mem (P.intCast_mem _) hinv
  refine ⟨hmem, ?_⟩
  have : (⟨(q : K₀), hmem⟩ : P.A) = ⟨_, P.intCast_mem q.num⟩ * ⟨_, hinv⟩ := Subtype.ext hq
  rw [this, map_mul, P.psi_inv _ hd, psi_intCast, psi_intCast, Rat.cast_def]
  push_cast; ring

/-- An integer power stays in `A` (a negative one when the image is nonzero: locality). -/
theorem zpow_mem {a : K₀} (ha : a ∈ P.A) (k : ℤ) (h : k < 0 → P.ψ ⟨a, ha⟩ ≠ 0) :
    ∃ h' : a ^ k ∈ P.A, P.ψ ⟨a ^ k, h'⟩ = P.ψ ⟨a, ha⟩ ^ k := by
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have hm : a ^ (m : ℤ) ∈ P.A := by rw [zpow_natCast]; exact P.A.pow_mem ha m
    refine ⟨hm, ?_⟩
    have : (⟨a ^ (m : ℤ), hm⟩ : P.A) = ⟨a, ha⟩ ^ m := Subtype.ext (by simp)
    rw [this, map_pow, zpow_natCast]
  · have h0 := h hk
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨k.natAbs, by omega⟩
    have hinv := P.hloc a ha h0
    have hm : a ^ (-(m : ℤ)) ∈ P.A := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]; exact P.A.pow_mem hinv m
    refine ⟨hm, ?_⟩
    have : (⟨a ^ (-(m : ℤ)), hm⟩ : P.A) = ⟨a⁻¹, hinv⟩ ^ m :=
      Subtype.ext (by simp [zpow_neg, inv_pow])
    rw [this, map_pow, P.psi_inv ha h0, zpow_neg, zpow_natCast, inv_pow]

/-- An integer combination stays in `A`. -/
theorem zcomb_mem {m : ℕ} (k : Fin m → ℤ) {g : Fin m → K₀} (hg : ∀ j, g j ∈ P.A) :
    ∃ h : zcomb k g ∈ P.A, P.ψ ⟨_, h⟩ = zcomb k fun j => P.ψ ⟨g j, hg j⟩ := by
  let y : P.A := ∑ j, (k j : P.A) * ⟨g j, hg j⟩
  have hy : (y : K₀) = zcomb k g := by simp [y, zcomb]
  refine ⟨hy ▸ y.2, ?_⟩
  have : (⟨zcomb k g, hy ▸ y.2⟩ : P.A) = y := Subtype.ext hy.symm
  rw [this]; simp [y, zcomb, map_sum]

/-- A product of integer powers of elements with nonzero image stays in `A`. -/
theorem zprod_mem {m : ℕ} (k : Fin m → ℤ) {g : Fin m → K₀} (hg : ∀ j, g j ∈ P.A)
    (h0 : ∀ j, P.ψ ⟨g j, hg j⟩ ≠ 0) :
    ∃ h : zprod k g ∈ P.A, P.ψ ⟨_, h⟩ = zprod k fun j => P.ψ ⟨g j, hg j⟩ := by
  choose hm hv using fun j => P.zpow_mem (hg j) (k j) (fun _ => h0 j)
  let y : P.A := ∏ j, ⟨g j ^ k j, hm j⟩
  have hy : (y : K₀) = zprod k g := by simp [y, zprod]
  refine ⟨hy ▸ y.2, ?_⟩
  have : (⟨zprod k g, hy ▸ y.2⟩ : P.A) = y := Subtype.ext hy.symm
  rw [this, map_prod]; simp only [hv, zprod]

end LocalSpec

end Helpers

/-! ## The invariant along the walk -/

section Walk

variable {L : Type} [Field L] [Differential L]

/-- **The invariant of KC1** at a state (ADR 0008's `RepInv` with a local specialization for the
embedding): `x ∈ A` with `ψ x = X`, every visited value in `A` and sent to its subterm's value, and
every step's `θⱼ, ρⱼ ∈ A` with `ψ θⱼ ∈ S.A` and `E (ψ θⱼ) = ψ ρⱼ`. -/
structure SpecInv (sub : List Expr) (S : ExpLog L) (X : L) (s : St) where
  P : LocalSpec s.T.D L
  hx : ∃ h : Lvl.x s.n ∈ P.A, P.ψ ⟨_, h⟩ = X
  hval : ∀ pv ∈ s.val, ∃ h : pv.2 ∈ P.A, P.ψ ⟨pv.2, h⟩ = (sub.getD pv.1 .x).eval S X
  hθ : ∀ j, ∃ hθ : s.T.theta j ∈ P.A, ∃ hρ : s.T.rad j ∈ P.A,
    P.ψ ⟨_, hθ⟩ ∈ S.A ∧ S.E (P.ψ ⟨_, hθ⟩) = P.ψ ⟨_, hρ⟩

variable {e : Expr} {S : ExpLog L} {X : L}

/-- A visited child's value is in `A` and goes to the child's value. -/
theorem SpecInv.child {s : St} (I : SpecInv e.subterms S X s) {p : ℕ} {node b : Expr}
    (hn : e.subterms[p]? = some node) (hc : b ∈ node.children) {vb : Lvl s.n}
    (hb : s.get (posOf e.subterms b) = some vb) :
    ∃ h : vb ∈ I.P.A, I.P.ψ ⟨vb, h⟩ = b.eval S X := by
  obtain ⟨h, hv⟩ := I.hval _ (St.mem_val_of_get hb)
  refine ⟨h, ?_⟩
  rw [hv, getD_of_getElem? (getElem?_posOf
    (Expr.child_mem_subterms (List.mem_of_getElem? hn) hc))]

theorem SpecInv.set {s : St} (I : SpecInv e.subterms S X s) (p : ℕ) (v : Lvl s.n)
    (h : v ∈ I.P.A) (hv : I.P.ψ ⟨v, h⟩ = (e.subterms.getD p .x).eval S X) :
    Nonempty (SpecInv e.subterms S X (s.set p v)) := by
  refine ⟨⟨I.P, I.hx, ?_, I.hθ⟩⟩
  intro pv hpv
  change pv ∈ s.val ++ [(p, v)] at hpv
  rcases List.mem_append.mp hpv with hpv | hpv
  · exact I.hval pv hpv
  · rw [List.mem_singleton.mp hpv]; exact ⟨h, hv⟩

theorem SpecInv.push {s : St} (I : SpecInv e.subterms S X s) (st : Step s.n) (p : ℕ)
    (Q : LocalSpec (s.T.snoc st).D L)
    (hup : ∀ a (ha : a ∈ I.P.A), ∃ h : Lvl.up a ∈ Q.A, Q.ψ ⟨_, h⟩ = I.P.ψ ⟨a, ha⟩)
    (ht : ∃ h : Lvl.t s.n ∈ Q.A, Q.ψ ⟨_, h⟩ = (e.subterms.getD p .x).eval S X)
    (hlast : ∃ hθ : (s.T.snoc st).theta (Fin.last s.n) ∈ Q.A,
      ∃ hρ : (s.T.snoc st).rad (Fin.last s.n) ∈ Q.A,
        Q.ψ ⟨_, hθ⟩ ∈ S.A ∧ S.E (Q.ψ ⟨_, hθ⟩) = Q.ψ ⟨_, hρ⟩) :
    Nonempty (SpecInv e.subterms S X (s.push st p)) := by
  refine ⟨⟨Q, ?_, ?_, ?_⟩⟩
  · obtain ⟨hx, hxv⟩ := I.hx
    obtain ⟨h, hv⟩ := hup _ hx
    exact ⟨h, hv.trans hxv⟩
  · intro pv hpv
    change pv ∈ s.val.map (fun pv => (pv.1, Lvl.up pv.2)) ++ [(p, Lvl.t s.n)] at hpv
    rcases List.mem_append.mp hpv with hpv | hpv
    · obtain ⟨pv0, hpv0, rfl⟩ := List.mem_map.mp hpv
      obtain ⟨h0, hv0⟩ := I.hval pv0 hpv0
      obtain ⟨h, hv⟩ := hup _ h0
      exact ⟨h, hv.trans hv0⟩
    · rw [List.mem_singleton.mp hpv]; exact ht
  · intro j
    change Fin (s.n + 1) at j
    refine Fin.lastCases hlast (fun i => ?_) j
    obtain ⟨hθ, hρ, hA, hE⟩ := I.hθ i
    obtain ⟨hθ', hθv⟩ := hup _ hθ
    obtain ⟨hρ', hρv⟩ := hup _ hρ
    change ∃ hθ : (s.T.snoc st).theta i.castSucc ∈ Q.A, ∃ hρ : (s.T.snoc st).rad i.castSucc ∈ Q.A,
      Q.ψ ⟨_, hθ⟩ ∈ S.A ∧ S.E (Q.ψ ⟨_, hθ⟩) = Q.ψ ⟨_, hρ⟩
    simp only [Tower.theta_castSucc, Tower.rad_castSucc]
    exact ⟨hθ', hρ', hθv ▸ hA, by rw [hθv, hρv]; exact hE⟩

theorem ratCast_deriv [CharZero L] (q : ℚ) : ((q : L))′ = 0 := by
  have hden : (q.den : L) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [← Rat.num_div_den q]; push_cast
  rw [Derivation.leibniz_div, Derivation.map_intCast, Derivation.map_natCast]; simp

/-- **The base**: `A₀ = ℚ[x]` localized at the polynomials with nonzero value at `X`, `x ↦ X`
(`LocalSpec.extend` over `ℚ` with `A = ⊤`, `t′ = 1`, `τ = X`). -/
theorem SpecInv.init [CharZero L] (hX : X′ = 1) : Nonempty (SpecInv e.subterms S X St.init) := by
  let P₀ : LocalSpec (0 : Derivation ℤ ℚ ℚ) L :=
    { A := ⊤
      ψ := (Rat.castHom L).comp (⊤ : Subring ℚ).subtype
      hD := fun _ _ => Subring.mem_top _
      hψ := fun a _ => by simp [ratCast_deriv]
      hloc := fun _ _ _ => Subring.mem_top _ }
  obtain ⟨Q, -, hX0, hXv⟩ := P₀.extend (CompPoly.CPolynomial.C 1) (Polynomial.C 1)
    (by simp only [Frac.tpRF_C]; simp [emb]) X (by simp [ev, hX])
  refine ⟨⟨Q, ⟨hX0, hXv⟩, fun pv hpv => ?_, fun j => Fin.elim0 j⟩⟩
  exact absurd hpv List.not_mem_nil

/-- **One visit keeps the invariant**, wherever `e` is defined (characteristic 0). No regularity:
a generator step extends the specialization (`LocalSpec.extend`) to whatever `E(ψ b)` or `Lg(ψ u)`
is in `S`. -/
theorem SpecInv.visit [CharZero L] (hdef : ∀ s' ∈ e.subterms, s'.LocalOK S X) {s s' : St}
    {p : ℕ} (hv : Visited e.subterms s p s') (I : SpecInv e.subterms S X s) :
    Nonempty (SpecInv e.subterms S X s') := by
  have hloc : ∀ {node : Expr}, e.subterms[p]? = some node → node.LocalOK S X :=
    fun hn => hdef _ (List.mem_of_getElem? hn)
  cases hv with
  | x hn =>
    obtain ⟨h, hxv⟩ := I.hx
    exact I.set _ _ h (by rw [getD_of_getElem? hn]; exact hxv)
  | rat q hn =>
    obtain ⟨h, hqv⟩ := I.P.ratCast_mem q
    exact I.set _ _ h (by rw [getD_of_getElem? hn, hqv]; rfl)
  | add b c vb vc hn hb hc =>
    obtain ⟨hb', hbv⟩ := I.child hn (by simp [Expr.children]) hb
    obtain ⟨hc', hcv⟩ := I.child hn (by simp [Expr.children]) hc
    refine I.set _ _ (I.P.A.add_mem hb' hc') ?_
    have : (⟨vb + vc, I.P.A.add_mem hb' hc'⟩ : I.P.A) = ⟨vb, hb'⟩ + ⟨vc, hc'⟩ := rfl
    rw [this, map_add, hbv, hcv, getD_of_getElem? hn]; rfl
  | mul b c vb vc hn hb hc =>
    obtain ⟨hb', hbv⟩ := I.child hn (by simp [Expr.children]) hb
    obtain ⟨hc', hcv⟩ := I.child hn (by simp [Expr.children]) hc
    refine I.set _ _ (I.P.A.mul_mem hb' hc') ?_
    have : (⟨vb * vc, I.P.A.mul_mem hb' hc'⟩ : I.P.A) = ⟨vb, hb'⟩ * ⟨vc, hc'⟩ := rfl
    rw [this, map_mul, hbv, hcv, getD_of_getElem? hn]; rfl
  | neg b vb hn hb =>
    obtain ⟨hb', hbv⟩ := I.child hn (by simp [Expr.children]) hb
    refine I.set _ _ (I.P.A.neg_mem hb') ?_
    have : (⟨-vb, I.P.A.neg_mem hb'⟩ : I.P.A) = -⟨vb, hb'⟩ := rfl
    rw [this, map_neg, hbv, getD_of_getElem? hn]; rfl
  | inv b vb hn hb h0 =>
    obtain ⟨hb', hbv⟩ := I.child hn (by simp [Expr.children]) hb
    have hne : I.P.ψ ⟨vb, hb'⟩ ≠ 0 := by rw [hbv]; exact hloc hn
    refine I.set _ _ (I.P.hloc _ hb' hne) ?_
    rw [I.P.psi_inv hb' hne, hbv, getD_of_getElem? hn]; rfl
  | zpow b k vb hn hb h0 =>
    obtain ⟨hb', hbv⟩ := I.child hn (by simp [Expr.children]) hb
    have hk : k < 0 → I.P.ψ ⟨vb, hb'⟩ ≠ 0 := fun hk => by rw [hbv]; exact hloc hn hk
    obtain ⟨hm, hmv⟩ := I.P.zpow_mem hb' k hk
    refine I.set _ _ hm ?_
    rw [hmv, hbv, getD_of_getElem? hn]; rfl
  | expRw b vb k hn hb hk hid =>
    obtain ⟨hb', hbv⟩ := I.child hn (by simp [Expr.children]) hb
    choose hθ hρ hA hE using I.hθ
    have hρ0 : ∀ j, I.P.ψ ⟨s.T.rad j, hρ j⟩ ≠ 0 := fun j => by
      rw [← hE j]; exact S.P_ne_zero _ (S.E_mem _ (hA j))
    obtain ⟨hm, hmv⟩ := I.P.zprod_mem (vecOf k s.n) hρ hρ0
    obtain ⟨hz, hzv⟩ := I.P.zcomb_mem (vecOf k s.n) hθ
    have hvb : I.P.ψ ⟨vb, hb'⟩ = zcomb (vecOf k s.n) fun j => I.P.ψ ⟨s.T.theta j, hθ j⟩ := by
      rw [← hzv]; congr 1; exact Subtype.ext (show vb = _ by rw [hid, combZ_eq_zcomb])
    refine I.set _ _ hm ?_
    rw [getD_of_getElem? hn]
    change I.P.ψ ⟨zprod (vecOf k s.n) s.T.rad, hm⟩ = S.E (b.eval S X)
    rw [hmv, ← hbv, hvb, S.E_zcomb _ hA]
    congr 1; funext j; exact (hE j).symm
  | logRw b vb k hn hb hk hid =>
    obtain ⟨hb', hbv⟩ := I.child hn (by simp [Expr.children]) hb
    choose hθ hρ hA hE using I.hθ
    have hρ0 : ∀ j, I.P.ψ ⟨s.T.rad j, hρ j⟩ ≠ 0 := fun j => by
      rw [← hE j]; exact S.P_ne_zero _ (S.E_mem _ (hA j))
    obtain ⟨hm, hmv⟩ := I.P.zprod_mem (vecOf k s.n) hρ hρ0
    obtain ⟨hz, hzv⟩ := I.P.zcomb_mem (vecOf k s.n) hθ
    have hvb : I.P.ψ ⟨vb, hb'⟩ = zprod (vecOf k s.n) fun j => I.P.ψ ⟨s.T.rad j, hρ j⟩ := by
      rw [← hmv]; congr 1; exact Subtype.ext (show vb = _ by rw [hid, radProd_eq_zprod])
    refine I.set _ _ (by rw [combZ_eq_zcomb]; exact hz) ?_
    rw [getD_of_getElem? hn]
    change I.P.ψ ⟨combZ (vecOf k s.n) s.T.theta, _⟩ = S.Lg (b.eval S X)
    have hzv' : I.P.ψ ⟨combZ (vecOf k s.n) s.T.theta, by rw [combZ_eq_zcomb]; exact hz⟩ =
        zcomb (vecOf k s.n) fun j => I.P.ψ ⟨s.T.theta j, hθ j⟩ := by
      rw [← hzv]; congr 1; exact Subtype.ext (combZ_eq_zcomb _ _)
    rw [hzv', ← hbv, hvb]
    have : (zprod (vecOf k s.n) fun j => I.P.ψ ⟨s.T.rad j, hρ j⟩) =
        S.E (zcomb (vecOf k s.n) fun j => I.P.ψ ⟨s.T.theta j, hθ j⟩) := by
      rw [S.E_zcomb _ hA]; congr 1; funext j; exact (hE j).symm
    rw [this, S.Lg_E _ (S.zcomb_mem _ hA)]
  | expGen b vb hn hb =>
    obtain ⟨hb', hbv⟩ := I.child hn (by simp [Expr.children]) hb
    have hA : b.eval S X ∈ S.A := hloc hn
    have hDb := I.P.hD vb hb'
    have hd : (b.eval S X)′ = I.P.ψ ⟨_, hDb⟩ := by rw [← hbv, I.P.hψ]
    obtain ⟨Q, hup, ht, htv⟩ := I.P.extend
      (CompPoly.CPolynomial.C (s.T.D vb) * CompPoly.CPolynomial.X)
      (Polynomial.C ⟨s.T.D vb, hDb⟩ * Polynomial.X)
      (by let _ : Differential (Lvl s.n) := ⟨s.T.D⟩; rw [Frac.tpRF_C_mul_X]; simp [emb])
      (S.E (b.eval S X))
      (by rw [S.deriv_E _ hA, hd]; simp only [ev, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X])
    refine I.push (.exp vb) p Q hup ⟨ht, by rw [getD_of_getElem? hn]; exact htv⟩ ?_
    obtain ⟨hu, huv⟩ := hup vb hb'
    simp only [Tower.theta, Tower.rad, Fin.lastCases_last]
    have h1 : Q.ψ ⟨Frac.C vb, hu⟩ ∈ S.A := by rw [huv, hbv]; exact hA
    have h2 : S.E (Q.ψ ⟨Frac.C vb, hu⟩) = Q.ψ ⟨Frac.X, ht⟩ := by rw [huv, hbv, htv]
    exact ⟨hu, ht, h1, h2⟩
  | logGen b vb h0 hn hb =>
    obtain ⟨hb', hbv⟩ := I.child hn (by simp [Expr.children]) hb
    have hP : b.eval S X ∈ S.P := hloc hn
    have hne : I.P.ψ ⟨vb, hb'⟩ ≠ 0 := by rw [hbv]; exact S.P_ne_zero _ hP
    have hinv := I.P.hloc _ hb' hne
    have hw : s.T.D vb * vb⁻¹ ∈ I.P.A := I.P.A.mul_mem (I.P.hD vb hb') hinv
    have h1 : I.P.ψ ⟨_, hw⟩ = (b.eval S X)′ / b.eval S X := by
      have : (⟨_, hw⟩ : I.P.A) = ⟨_, I.P.hD vb hb'⟩ * ⟨_, hinv⟩ := rfl
      rw [this, map_mul, I.P.hψ vb hb', I.P.psi_inv hb' hne, hbv, div_eq_mul_inv]
    obtain ⟨Q, hup, ht, htv⟩ := I.P.extend (CompPoly.CPolynomial.C (s.T.D vb / vb))
      (Polynomial.C ⟨_, hw⟩) (by let _ : Differential (Lvl s.n) := ⟨s.T.D⟩; rw [Frac.tpRF_C]; simp [emb, div_eq_mul_inv])
      (S.Lg (b.eval S X)) (by rw [S.deriv_Lg hP]; simp [ev, h1])
    refine I.push (.log vb h0) p Q hup ⟨ht, by rw [getD_of_getElem? hn]; exact htv⟩ ?_
    obtain ⟨hu, huv⟩ := hup vb hb'
    simp only [Tower.theta, Tower.rad, Fin.lastCases_last]
    have h1 : Q.ψ ⟨Frac.X, ht⟩ ∈ S.A := by rw [htv]; exact S.Lg_mem _ hP
    have h2 : S.E (Q.ψ ⟨Frac.X, ht⟩) = Q.ψ ⟨Frac.C vb, hu⟩ := by rw [htv, huv, hbv, S.E_Lg _ hP]
    exact ⟨ht, hu, h1, h2⟩

end Walk

/-! ## KC1 -/

section Statements

variable {L : Type} [Field L] [Differential L]

/-- **KC1 (specialization; replaces Rep's embedding).** A successful walk gives, in every structure
(characteristic 0, `X′ = 1`) where `e` is defined, a subring `A` of the top level, closed under
`D`, and a ring hom `ψ : A → L` with `ψ ∘ D = ′ ∘ ψ`, sending every visited value to its subterm.
No regularity and no transcendence: constant steps go to whatever `Lg κ`, `E q` are in `S`.
*Plan: levelwise; `A₀ = ℚ[x]` localized at the polynomials nonzero at `X`; `Aⱼ₊₁` = the fractions
`p/q` over `Aⱼ[t]` with `ψ(q(tⱼ)) ≠ 0`, `ψ(t) = E(b)` or `Lg(u)` of the step's subterm; values in
`A` by induction over the walk, with definedness giving the nonzero denominators (`inv`, negative
`zpow`, `log` arguments); `ψ ∘ D = ′ ∘ ψ` on generators by `deriv_E`/`deriv_Lg`, then by the
quotient rule.* -/
theorem walkC_sound [CharZero L] (e : Expr) (vs : List (ℕ × Ann)) (s : St)
    (hw : walk e.subterms vs = .ok s) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hdef : e.Defined S X) :
    ∃ (A : Subring (Lvl s.n)) (ψ : A →+* L),
      (∀ a (ha : a ∈ A), ∃ hD : s.T.D a ∈ A, ψ ⟨s.T.D a, hD⟩ = (ψ ⟨a, ha⟩)′) ∧
      ∀ pv ∈ s.val, ∃ h : pv.2 ∈ A, ψ ⟨pv.2, h⟩ = (e.subterms.getD pv.1 .x).eval S X := by
  have hloc := (Expr.defined_iff S X e).mp hdef
  obtain ⟨I⟩ := walk_induction' (sub := e.subterms)
    (fun s => Nonempty (SpecInv e.subterms S X s)) (SpecInv.init hX)
    (fun _ _ _ _ hv ⟨I⟩ => I.visit hloc hv) hw
  exact ⟨I.P.A, I.P.ψ, fun a ha => ⟨I.P.hD a ha, I.P.hψ a ha⟩, I.hval⟩

end Statements

end Risch.Const
