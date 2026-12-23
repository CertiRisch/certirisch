import Risch.GK.M2.BCData
import Risch.NumField.ModFast

/-!
# `presHom` with the basis images computed once (compiled code only)

`presHom ρ w h` is `ιOf w` as a ring hom, and `ιOf w x = Σⱼ NF.ofRat (coordQ x j) * NF.ofCPoly (w.ιb[j])`
rebuilds the images `NF.ofCPoly (w.ιb[j])` of `K`'s basis (each a reduction mod the modulus) and multiplies in
`NF` for every element mapped. The root-block path maps every curve, basis and certificate element through it,
for every candidate prime and base point (GC's measurement, 2026-12-23: 3828 makes ~63,500 `NF.ofCPoly` calls
against ~10,700 in the ℚ run).

`presHomF` is the same ring hom, built once per witness: it computes the images once (`presImgs`) and maps an
element coordinatewise, `coord (ι x) i = Σⱼ coordQ x j · coord (imgⱼ) i` (`ιOfImgs`): `d · [NF : ℚ]` rational
products, no reduction. It is generic in the constant field `K` (any `ClassCBase K`, not only `ℚ`).
A proved `@[csimp]` (`presHom_eq_F`) makes compiled code use it; `presHom`, `ιOf` and their statements are
unchanged.

The images live in a ring hom (a structure), so the compiled `presHomF` computes them once and returns a
closure over them: a function-valued definition `fun x => …` after a `let` would be compiled with the `let`
inside each call.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.M2

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK

theorem NF.coord_list_sum {P : CompPoly.Extension.ExtensionParams ℚ} (l : List (NF P)) (i : Fin P.d) :
    NF.coord l.sum i = (l.map fun y => NF.coord y i).sum := by
  induction l with
  | nil => exact CompPoly.Extension.Ext.coeff_zero (P := P) i
  | cons a l ih => rw [List.sum_cons, NF.coord_add, Pi.add_apply, ih, List.map_cons, List.sum_cons]

section Pres

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

variable (K) in
/-- The images of `K`'s basis under `ιOf w`, in basis order. -/
def presImgs (w : PresW) : List (NF (presField w)) :=
  (List.finRange (ClassCBase.d K)).map fun (j : Fin (ClassCBase.d K)) => NF.ofCPoly (w.ιb.getD (j : ℕ) 0)

/-- `x` mapped through the basis images `imgs`, coordinatewise. -/
def ιOfImgs {w : PresW} (imgs : List (NF (presField w))) (x : K) : NF (presField w) :=
  NF.ofCoord fun i =>
    ((List.finRange (ClassCBase.d K)).zipWith (fun j y => ClassCBase.coordQ x j * NF.coord y i) imgs).sum

theorem ιOfImgs_eq (w : PresW) (x : K) : ιOfImgs (presImgs K w) x = ιOf w x := by
  refine CompPoly.Extension.Ext.ext fun i => ?_
  show NF.coord (ιOfImgs (presImgs K w) x) i = NF.coord (ιOf w x) i
  rw [ιOf, NF.coord_list_sum, List.map_map]
  simp only [ιOfImgs, NF.coord, NF.ofCoord, CompPoly.Extension.Ext.coeff_ofFn]
  rw [presImgs, List.zipWith_map_right, List.zipWith_self]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  rw [← qsmul_eq_ofRat_mul]
  exact (congrFun (NF.coord_qsmul (ClassCBase.coordQ x j) (NF.ofCPoly (w.ιb.getD (↑j) 0))) i).symm

/-- `presHom ρ w h` with its function replaced by `ιOfImgs imgs` (equal to it when `imgs = presImgs K w`). -/
def presHomOf (ρ : Poly K) (w : PresW) (h : checkPres ρ w = true) (imgs : List (NF (presField w)))
    (himgs : imgs = presImgs K w) : K →+* NF (presField w) :=
  (presHom ρ w h).copy (ιOfImgs imgs) (by subst himgs; funext x; exact ιOfImgs_eq w x)

/-- `presHom`, with the basis images computed once. Not inlined, so that its callers' compiled code names it (the
check in `Test/RbEmbedFast.lean`). -/
@[noinline] def presHomF (ρ : Poly K) (w : PresW) (h : checkPres ρ w = true) : K →+* NF (presField w) :=
  presHomOf ρ w h (presImgs K w) rfl

theorem presHomF_eq (ρ : Poly K) (w : PresW) (h : checkPres ρ w = true) : presHomF ρ w h = presHom ρ w h :=
  RingHom.ext fun x => ιOfImgs_eq w x

@[csimp] theorem presHom_eq_F : @presHom = @presHomF := by
  funext K _ _ _ _ ρ w h
  exact (presHomF_eq ρ w h).symm

end Pres

end Risch.GK.M2
