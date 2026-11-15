import Risch.JacK.UnramPair

/-!
# ADR 0027 K6 (F7): the order of the reduction is the number of zeros in the disc

For an integral local subring `S ⊆ ℚ̄_p` (`IntSub`), reduction `rdS : S →+* 𝓀[𝕂]` (`rd` on `S`) has
kernel the maximal ideal. If `G = Z·h` over `S` (`Z` distinguished, `h` a unit), the reduction of
`G` has order `deg Z` (`order_map_rdS`), and `deg Z` is the number of roots of `Z` in `ℚ̄_p`. With
`pair_roots_gen`: **the order at `t = 0` of `(Ā + B̄·Ȳ)(ξ + t)` is `N` times the number of roots of
`U` in the disc on the branch** (`pair_order`), F7 at a non-Weierstrass point.
-/

open Polynomial Valued

namespace Risch.JacK.Unram

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable {S : Subring (PadicAlgCl p)} [IsLocalRing S]

/-- Reduction on `S`. -/
noncomputable def rdS (hS : IntSub S) : S →+* 𝓀[𝕂] where
  toFun x := rd (x : 𝕂)
  map_one' := by rw [Subring.coe_one, rd_one]
  map_mul' x y := by rw [Subring.coe_mul, rd_mul (hS.norm_le x) (hS.norm_le y)]
  map_zero' := (rd_eq_zero_iff (by simp)).2 (by simp)
  map_add' x y := by rw [Subring.coe_add, rd_add (hS.norm_le x) (hS.norm_le y)]

lemma rdS_apply (hS : IntSub S) (x : S) : rdS hS x = rd (x : 𝕂) := rfl

lemma rdS_eq_zero_iff (hS : IntSub S) (x : S) :
    rdS hS x = 0 ↔ x ∈ IsLocalRing.maximalIdeal S := by
  rw [rdS_apply, rd_eq_zero_iff (hS.norm_le x), hS.mem_max]

/-- `rdS` factors through the residue field. -/
lemma rdS_factor (hS : IntSub S) :
    ∃ φ : IsLocalRing.ResidueField S →+* 𝓀[𝕂], φ.comp (IsLocalRing.residue S) = rdS hS :=
  ⟨Ideal.Quotient.lift _ (rdS hS) fun x hx => (rdS_eq_zero_iff hS x).2 hx,
    RingHom.ext fun _ => rfl⟩

variable [IsAdicComplete (IsLocalRing.maximalIdeal S) S]

omit [IsAdicComplete (IsLocalRing.maximalIdeal S) S] in
/-- **The order of the reduction is the Weierstrass degree.** -/
theorem order_map_rdS (hS : IntSub S) {G h : PowerSeries S} {Z : S[X]}
    (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal S)) (hh : IsUnit h)
    (hG : G = (Z : PowerSeries S) * h) : (G.map (rdS hS)).order = Z.natDegree := by
  obtain ⟨φ, hφ⟩ := rdS_factor hS
  have hZr : (Z : PowerSeries S).map (rdS hS) = PowerSeries.X ^ Z.natDegree := by
    rw [← hφ, PowerSeries.map_comp, RingHom.comp_apply, ← Polynomial.polynomial_map_coe]
    have : Z.map (IsLocalRing.residue S) = X ^ Z.natDegree := hZ.map_eq_X_pow
    rw [this, Polynomial.coe_pow, Polynomial.coe_X, map_pow, PowerSeries.map_X]
  have hhu : IsUnit (h.map (rdS hS)) := hh.map _
  rw [hG, map_mul, hZr, PowerSeries.order_mul, PowerSeries.order_X_pow,
    PowerSeries.order_zero_of_isUnit hhu, add_zero]

/-- **F7 at a non-Weierstrass point** (unramified centre `c`): the order at `t = 0` of the
reduction of `A(c + t) + B(c + t)·Y` is `N` times the number of roots of `U` in the disc of `c` on
`Y`'s branch. -/
theorem pair_order (hS : IntSub S) (hp2 : p ≠ 2) {f A B : S[X]} {c : S} {Y : PowerSeries S}
    (hY : Y ^ 2 = shS c f) (hY0 : IsUnit (PowerSeries.constantCoeff Y))
    {U V : 𝕂[X]} (hU : U.Monic) {κ : 𝕂} (hκ : κ ≠ 0) {N : ℕ}
    (hF1 : (A ^ 2 - B ^ 2 * f).map S.subtype = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map S.subtype).eval α + (B.map S.subtype).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 →
      ¬((A.map S.subtype).eval α = 0 ∧ (B.map S.subtype).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map S.subtype).eval α)
    (hred : (shS c A + shS c B * Y).map (IsLocalRing.residue S) ≠ 0)
    (hred' : (shS c A - shS c B * Y).map (IsLocalRing.residue S) ≠ 0) :
    ((shS c A + shS c B * Y).map (rdS hS)).order =
      (N * (U.roots.filter fun α => ‖α - (c : 𝕂)‖ < 1 ∧
        ‖V.eval α - ((PowerSeries.constantCoeff Y : S) : 𝕂)‖ < 1).card : ℕ) := by
  obtain ⟨Z, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hred
  obtain ⟨Z', h', H'⟩ := PowerSeries.exists_isWeierstrassFactorization hred'
  rw [order_map_rdS hS H.isDistinguishedAt H.isUnit H.eq_mul]
  have hroots := pair_roots_gen hS hp2 hY hY0 hU hκ hF1 hF2 hF3 hF4 H.isDistinguishedAt
    H'.isDistinguishedAt H.isUnit H'.isUnit H.eq_mul H'.eq_mul
  have hcard : (Z.map S.subtype).roots.card = Z.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, H.isDistinguishedAt.monic.natDegree_map]
  have : Z.natDegree = N * (U.roots.filter fun α => ‖α - (c : 𝕂)‖ < 1 ∧
      ‖V.eval α - ((PowerSeries.constantCoeff Y : S) : 𝕂)‖ < 1).card := by
    rw [← hcard, hroots, Multiset.card_nsmul, Multiset.card_map]
  rw [this]

end Risch.JacK.Unram
