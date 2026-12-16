import Risch.GC.C5c.RedS9a

/-!
# ADR 0065 C5c-4, S9b (`checkI_charpolyAt`, review M-1 (a)–(b)): check (i) per place

For a finite place `P` with `redPlace P = deg P · Ā` and `c ∈ O_(p)` with `c̄ − γ̄ ∈ Ā`:
* `M = Λ/(Λ ∩ P)` is finite over `ℤ_(p)` (S9a: the generator of `P ∩ ℚ[x]` has a unit leading coefficient);
* every maximal ideal of `M` over `p` maps to a place of `C̄` containing `redIdeal P`, hence to `Ā`, so `c − γ` lies
  in all of them and is nilpotent mod `p`;
* `c`'s characteristic polynomial on `κ(P)` is that of `c` on the free `ℤ_(p)`-module `M`, so it is `p`-integral and
  `≡ (T − γ̄)^{deg P}`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime]

lemma ker_σq_le {r : Zq q} (hr : σq q r = 0) : ∃ s : Zq q, r = ((q : ℕ) : Zq q) * s := by
  have hdiv : (r : ℚ) / q ∈ Zq q := div_mem_Zq r.2 hr
  refine ⟨⟨_, hdiv⟩, Subtype.ext ?_⟩
  have hq0 : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  simp only [Subring.coe_mul, Subring.coe_natCast]; field_simp

lemma σq_surjective : Function.Surjective (σq q) := fun a =>
  ⟨((a.val : ℕ) : Zq q), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

/-- **Residue fields over `p` embed in `K̄`.** For an integral `ℤ_(p)`-algebra `S` and a maximal ideal `𝔔` containing
`p`, a ring map `S → K̄` killing `𝔔`. -/
lemma exists_hom_of_maxZq {S : Type*} [CommRing S] [Algebra (Zq q) S] [Algebra.IsIntegral (Zq q) S]
    (𝔔 : Ideal S) [𝔔.IsMaximal] (hq : algebraMap (Zq q) S ((q : ℕ) : Zq q) ∈ 𝔔) :
    ∃ ρ : S →+* Kbar q, ∀ z ∈ 𝔔, ρ z = 0 := by
  classical
  letI : Field (S ⧸ 𝔔) := Ideal.Quotient.field 𝔔
  set θ : Zq q →+* S ⧸ 𝔔 := (Ideal.Quotient.mk 𝔔).comp (algebraMap (Zq q) S)
  have hker : RingHom.ker (σq q) ≤ RingHom.ker θ := by
    intro r hr
    obtain ⟨s, rfl⟩ := ker_σq_le q hr
    rw [RingHom.mem_ker, RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact 𝔔.mul_mem_right _ hq
  set ι : ZMod q →+* S ⧸ 𝔔 := (σq q).liftOfSurjective (σq_surjective q) ⟨θ, hker⟩
  have hι : ι.comp (σq q) = θ := (σq q).liftOfSurjective_comp (σq_surjective q) ⟨θ, hker⟩
  letI : Algebra (ZMod q) (S ⧸ 𝔔) := ι.toAlgebra
  have halg : Algebra.IsAlgebraic (ZMod q) (S ⧸ 𝔔) := by
    refine ⟨fun a => ?_⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := Zq q) s
    refine IsIntegral.isAlgebraic ⟨p.map (σq q), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    change Polynomial.eval₂ (ι.comp (σq q)) _ p = 0
    rw [hι, ← Polynomial.hom_eval₂, hp, map_zero]
  let L : (S ⧸ 𝔔) →ₐ[ZMod q] Kbar q := IsAlgClosed.lift
  exact ⟨L.toRingHom.comp (Ideal.Quotient.mk 𝔔), fun z hz => by
    simp [Ideal.Quotient.eq_zero_iff_mem.2 hz]⟩

end Risch.GC.C5c
