import Risch.JacK.Reflect

/-!
# ADR 0027 K5 (Step 8): an empty disc from `Δ = 0`

Pair discs (rational or conjugate): `W = V` makes the `+` and `−` branch roots agree, but the branches
are disjoint (`filter_eq_zero_of_map_eq`), so the disc is empty. Weierstrass discs (and `∞`): `W = W⁻`
makes the `y`-values symmetric; with `y² = f`, injectivity of `f` on the disc, simple roots where
`y = 0` (validity, `f` squarefree) and an even count, the disc is empty (`wdisc_step8`).
-/

open Polynomial

namespace Risch.JacK

/-- **Disjoint branches.** If the images of two disjoint sub-multisets under an injective map agree,
both are empty. -/
lemma filter_eq_zero_of_map_eq {α β : Type*} [DecidableEq β] {M : Multiset α} {Pp Pm : α → Prop}
    [DecidablePred Pp] [DecidablePred Pm] (hdisj : ∀ a ∈ M, Pp a → ¬ Pm a) {g : α → β}
    (hg : Function.Injective g) (h : (M.filter Pp).map g = (M.filter Pm).map g) :
    M.filter Pp = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro a ha
  have hb : g a ∈ (M.filter Pm).map g := h ▸ Multiset.mem_map_of_mem g ha
  obtain ⟨a', ha', he⟩ := Multiset.mem_map.1 hb
  rw [hg he] at ha'
  exact hdisj a (Multiset.mem_filter.1 ha).1 (Multiset.mem_filter.1 ha).2 (Multiset.mem_filter.1 ha').2

/-- **Step 8 at a Weierstrass disc** (abstract): the `y`-values `T` of the disc's points form a symmetric
multiset; points are determined by `f` in the disc (`hinj`), `y² = f`, a point with `y = 0` is a simple
root, and the count is even: then the disc is empty. -/
theorem wdisc_step8 {k : Type*} [Field k] [DecidableEq k] (h2 : (2 : k) ≠ 0) {D : Multiset k}
    {V F : k → k} (hsym : (D.map V).map (fun t => -t) = D.map V)
    (hF4 : ∀ α ∈ D, V α ^ 2 = F α) (hinj : ∀ α ∈ D, ∀ α' ∈ D, F α = F α' → α = α')
    (hsimple : ∀ α ∈ D, V α = 0 → D.count α ≤ 1) (heven : Even (Multiset.card D)) : D = 0 := by
  -- every point has `y = 0`
  have hzero : ∀ α ∈ D, V α = 0 := by
    intro α hα
    by_contra hne
    have hm : -V α ∈ D.map V := by
      rw [← hsym]; exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem V hα)
    obtain ⟨α', hα', he⟩ := Multiset.mem_map.1 hm
    have hF : F α = F α' := by rw [← hF4 α hα, ← hF4 α' hα', he, neg_sq]
    rw [← hinj α hα α' hα' hF] at he
    apply hne
    have : (2 : k) * V α = 0 := by linear_combination he
    exact (mul_eq_zero.1 this).resolve_left h2
  by_contra hD
  obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hD
  -- all points coincide
  have hall : ∀ α' ∈ D, α' = α := fun α' hα' =>
    hinj α' hα' α hα (by rw [← hF4 α' hα', ← hF4 α hα, hzero α' hα', hzero α hα])
  have hrep : D = Multiset.replicate (Multiset.card D) α := Multiset.eq_replicate.2 ⟨rfl, hall⟩
  have hc := hsimple α hα (hzero α hα)
  rw [hrep, Multiset.count_replicate_self] at hc
  have hpos : 0 < Multiset.card D := Multiset.card_pos.2 hD
  obtain ⟨m, hm⟩ := heven
  omega

end Risch.JacK
