import Risch.S2b.RanRelParts
import Risch.S2b.RanRelWalk
import Risch.S2b.ConstExt
import Risch.S2b.RelSound

/-!
# ADR 0051 S2b-C1: the `ranRel` answer's `notElementary` meaning (C-S7's `ranRel` `notElementary` case)

**`ranRel_notElementary_sound`** (new statement, for the lead's sign-off): a `ranRel` answer whose
certificate passed the relation route's checks (C-D9's `RelCert.check`, C-D11's `irrCheck`, C-D10's
`SplitCert.check`, C-D16's `towerFreeOfVar`), with no witness generator, and some part answered
`notElementary`, means what C-D4's `Holds` says: `e₀`'s value has no elementary integral over `L`,
in every structure meeting `ExpSound`'s premises and `ranRel`'s `Hyp`.

The chain (the S2b-C spike's N1–N13):
* **N6** the ψ-walk (`walk_topψ`): a local specialization `P` of `o.T`'s top level with
  `F P top = e₀`'s value, extending `ψ` on `ι(K₀)[σ]`;
* **N2′** C-D16's sibling (`towerFreeOfVar_subOther`): `o.T = mapF T₀`, `T₀` over
  `K_v' = FQ.otherSub m v`, the split's parts and `β` in its image;
* **N3** `T₀` regular (`isRegular_descendTo`); **N7** `hcR` (`otherSub_read`);
* **N8** TB's `descend`: a differential `ρ₀ : F₀ → L` at `κ'|K_v'`, agreeing with `P`;
* **N9** `s_jᵖ = κ'(β)` (C-S4 `relCert_sound`, read by `P0`);
* **N10** `e₀ = Σ s_jⁱ·ρ₀(fᵢ⁰)` (the split identity; `g ∈ P.A`, `lvl_mem_closure`);
* **N4/H** `hirr` in `F₀`; **N5** C-S5 at `F = F₀[X]/(Xᵖ − β)`; **N1** the part's `notElementary`;
* **N11** `Φ : F → L`, `root ↦ s_j`, differential; **N12** `L` generated over `C` by `Φ F`;
* **N13** `not_anyConst_of_constExt`.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Polynomial
open Risch.Build (ExpLog)
open scoped Differential
open LocalSpecF

/-! ## The symbols and the lift, on variables -/

theorem symsFQ_getD (k J j : ℕ) (hj : j < J) :
    (symsFQ k J).getD j 0 = FQ.fvar (k + J) ⟨k + 1 + j, by omega⟩ := by
  simp [symsFQ, List.getD_eq_getElem?_getD, hj]
  split_ifs with hh
  · rfl
  · omega

theorem liftFn_fvar (k J : ℕ) (i : Fin (k + 1)) :
    FQL.liftFn J (FQ.fvar k i) = FQ.fvar (k + J) ⟨i, by omega⟩ := by
  apply FQ.toFrac_injective
  rw [FQL.toFrac_liftFn, Risch.TB.toFrac_fvar, Risch.TB.toFrac_fvar, FQL.liftFrac,
    IsFractionRing.lift_algebraMap]
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.rename_X]
  rfl

/-! ## `P0`'s reading of products and sums -/

/-- A product of integer powers of read, nonzero elements is read. -/
theorem foldr_zpow_read {K L : Type} [Field K] [Field L] [Differential L]
    {D : Derivation ℤ K K} (P0 : Const.LocalSpec D L) {α : Type} (b : α → K) :
    ∀ l : List (α × ℤ), (∀ en ∈ l, b en.1 ∈ P0.A ∧ F P0 (b en.1) ≠ 0) →
      l.foldr (fun en acc => b en.1 ^ en.2 * acc) 1 ∈ P0.A ∧
      F P0 (l.foldr (fun en acc => b en.1 ^ en.2 * acc) 1) =
        l.foldr (fun en acc => F P0 (b en.1) ^ en.2 * acc) 1
  | [], _ => ⟨P0.A.one_mem, by simp [F_one]⟩
  | en :: l, h => by
    obtain ⟨h1, h2⟩ := foldr_zpow_read P0 b l fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨hb, hb0⟩ := h en List.mem_cons_self
    obtain ⟨hz, hzv⟩ := zpow_mem hb en.2 (fun _ => hb0)
    simp only [List.foldr_cons]
    exact ⟨P0.A.mul_mem hz h1, by rw [F_mul hz h1, hzv, h2]⟩

/-! ## C-S7's `ranRel` `notElementary` case -/

-- `ranRel_notElementary_sound` (ADR 0051's one-generator chain) is superseded by ADR 0064 N1-S3 (`Risch/S2b/RanRad.lean`).

end Risch.S2b
