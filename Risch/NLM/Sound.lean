import Risch.NLM.Kummer
import Risch.NLM.PsiX
import Risch.Hyp.Split
import Risch.Hyp.Field
import Risch.NLM.Basic

/-!
# ADR 0028 stage X4b (part 2): X-S7's `integral` case

(`psiX` and its lemmas are in `Risch/NLM/PsiX.lean`, moved there by ADR 0011 amendment A's A-b2.)
`C(X) → L`, `X ↦ X` (`psiX`; `X` is transcendental over the algebraically closed constants `C`),
with `(ψ g)′ = ψ(dg/dX)`; every `ψ(r)` has a Liouville form in `L` (`hasLF_psiX`: Hermite reduction
and the Rothstein–Trager identity over `C`, as Hyp's `hasLF_psi`); any embedding of `ℚ(x)` with
`x ↦ X` factors through it (`eq_psiX_iota`). So the run's `integral` holds (`integral_holds`):
X-S1's realization, X-S3's identity, and Liouville forms for `v′`, `c₀·ρ(t)′/ρ(t)` and `w`, H8.
X-S7 itself (`runG0X_sound`) also needs the `notElementary` case (next part).
-/


namespace Risch.NLM

open Risch Risch.Build Risch.Exp Risch.Hyp Polynomial Core
open scoped Differential

universe u

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **X-S7, the `integral` case**, for X9's body before ADR 0011 amendment B (`HoldsPre`; the
amended meaning follows by S-G3 in `runG0X_sound`): the run's `integral` holds (X-S1, X-S3, and Liouville forms for
`v′`, `c₀·ρ(t)′/ρ(t)` and `w ∈ ℚ(X)`, H8). -/
theorem integral_holdsPre (e : Expr) (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L)
    (X : L) (hX : X′ = 1) (hdef : e.Defined S X) {P : G0XProblem} {h : toG0X e = some P}
    {v : Lvl 1} {c₀ : ℚ} {w : Lvl 0} (hr : runG0X e = .integral P h v c₀ w) :
    (G0XResult.integral P h v c₀ w).HoldsPre S X := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap C L).injective
  obtain ⟨ρ, -, hx, hD, hroot, -, hF⟩ := toG0X_sound e P h S X hX hdef
  have hc := chain_integral (runG0X_integral_eq hr)
  have hid : e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) +
      ρ (Lvl.up w) := by
    rw [rho_ident P ρ hD, hc, hF]
  refine ⟨?_, ρ, hx, hD, hroot, hF, hid⟩
  rw [hid]
  apply hasElementaryIntegral_of_hasLF
  have hv : HasLF L (ρ v)′ :=
    ⟨Fin 0, inferInstance, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ρ v, by simp⟩
  have hlog : HasLF L ((c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0))) :=
    ⟨Fin 1, inferInstance, fun _ => (c₀ : L), fun _ => derivation_ratCast _ c₀,
      fun _ => ρ (Lvl.t 0), 0, by simp⟩
  have hφx : (ρ.comp Lvl.up) (Lvl.x 0) = X := hx
  have hw : HasLF L (ρ (Lvl.up w)) := by
    have := eq_psiX_iota hconst hX (ρ.comp Lvl.up) hφx w
    rw [RingHom.comp_apply] at this
    rw [this]; exact hasLF_psiX hconst hX _
  exact (hv.add hlog).add hw

end Risch.NLM
