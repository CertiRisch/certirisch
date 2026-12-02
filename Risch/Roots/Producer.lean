import Risch.Roots.Interface
import Risch.Const.TotalK

/-!
# ADR 0059 Part P: the producer's amendment (ADR 0039 D6c/Q4)

`FactorProducer.dynR` (R-D17): `dyn` with a root finder's nonzero roots. Conservative: with the
empty finder it is `dyn` (R-S15, `rfl`). `DynLikeR` (R-D18): `DynLike` with explicit roots that are
sound, duplicate-free and nonzero; `DynLike → DynLikeR` (R-S16a), `dynR` is `DynLikeR` (R-S16b).
R-S18 (M-2): `rest = divR Rq (linK rts)` does not depend on the roots' order.
-/

set_option autoImplicit false

namespace Risch.Roots

open CompPoly

/-! ## Part P: the producer's amendment (ADR 0039 D6c/Q4) -/

section Producer
open Risch.S2
open scoped Differential

/-- **R-D17. `dyn` with a root finder:** `dyn`'s reader, squarefree part and factors (unchanged),
and the finder's nonzero roots of the read squarefree part (the root `0` would give a log with
coefficient `0`; `R(0) = res(a, d) ≠ 0` for the Rothstein–Trager resultant, so none is lost). -/
def FactorProducer.dynR (K₀ : Type) [Field K₀] [DecidableEq K₀] (K : Type) [Field K]
    [DecidableEq K] [ToConst K₀ K] (F : RootFinder K₀) : FactorProducer K₀ K :=
  { FactorProducer.dyn K₀ K with roots := fun R => (F.roots R).filter (· ≠ 0) }

/-- **R-S15 (proved). Conservativity:** with the empty finder, `dynR` is `dyn`; `ofQ` is untouched. -/
theorem dynR_empty (K₀ : Type) [Field K₀] [DecidableEq K₀] (K : Type) [Field K]
    [DecidableEq K] [ToConst K₀ K] :
    FactorProducer.dynR K₀ K (RootFinder.empty K₀) = FactorProducer.dyn K₀ K := rfl

/-- `linK` is the product of the linear factors (any order). -/
theorem linK_eq_prod {K₀ : Type} [Field K₀] [DecidableEq K₀] (l : List K₀) :
    linK l = (l.map fun c => CPolynomial.X - CPolynomial.C c).prod := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [linK, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢; rw [ih, mul_comm]

/-- **R-S18 (proved; M-2). The squarefree part's remainder does not depend on the roots' order:**
`rest = divR Rq (linK rts)` is the same for permuted lists (`linK` is a product in the canonical
`CPolynomial`). With R-S17b, `rest`, and so every sub-problem the log part splits or cites, is the
same for every lawful representative; only the order of the explicit logs varies. -/
theorem divR_linK_perm {K₀ : Type} [Field K₀] [DecidableEq K₀] (Rq : Poly K₀) {l l' : List K₀}
    (h : l.Perm l') : CPolynomial.divR Rq (linK l) = CPolynomial.divR Rq (linK l') := by
  rw [linK_eq_prod, linK_eq_prod, (h.map _).prod_eq]

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **R-D18. What totality uses of a producer, with explicit roots:** `DynLike` with `roots = []`
replaced by sound, duplicate-free, nonzero roots. -/
structure DynLikeR (ι : K₀ →+* K) (fp : FactorProducer K₀ K) : Prop where
  sound : ReadSound ι fp
  readQ : ∀ Gq : Poly K₀, (fp.read (CompPoly.CPolynomial.mapRingHom ι Gq)).isSome
  roots_sound : ∀ p r, r ∈ fp.roots p → (CPolynomial.toPoly p).eval r = 0
  roots_nodup : ∀ p, (fp.roots p).Nodup
  roots_ne : ∀ p r, r ∈ fp.roots p → r ≠ 0
  sqfree : ∀ R, fp.sqfree R = CompPoly.CPolynomial.divR R
    (CompPoly.CPolynomial.gcdU R (CompPoly.CPolynomial.derivative R))

omit [CharZero K₀] [CharZero K] in
/-- **R-S16a (proved).** `dyn`-like producers are `DynLikeR`. -/
theorem DynLike.toR {ι : K₀ →+* K} {fp : FactorProducer K₀ K} (h : DynLike ι fp) : DynLikeR ι fp :=
  ⟨h.sound, h.readQ, fun p r hr => by rw [h.roots p] at hr; exact absurd hr List.not_mem_nil,
    fun p => by rw [h.roots p]; exact List.nodup_nil,
    fun p r hr => by rw [h.roots p] at hr; exact absurd hr List.not_mem_nil, h.sqfree⟩

omit [CharZero K₀] [CharZero K] in
/-- **R-S16b.** `dynR` over a lawful reader is `DynLikeR` (as `dynLike_dyn`; the roots' facts from
`F.sound`, `F.nodup` and the filter). -/
theorem dynLikeR_dynR [ToConst K₀ K] {ι : K₀ →+* K} (hl : ToConstLawful K₀ K ι)
    (F : RootFinder K₀) : DynLikeR ι (FactorProducer.dynR K₀ K F) :=
  ⟨fun G Gm h => readMonicK_spec hl G Gm h, fun Gq => readMonicK_map_isSome hl Gq,
    fun p r hr => F.sound p r (List.mem_filter.1 hr).1, fun p => (F.nodup p).filter _,
    fun _ _ hr => of_decide_eq_true (List.mem_filter.1 hr).2, fun _ => rfl⟩

end Producer

end Risch.Roots
