import Risch.AlgC.M2.RB.ResDivKFib

/-!
# ADR 0060 stage S3: a checked fibre from named places and given separators (general)

**General (carries to class P).** `fibreW_of_seps` without the span hypothesis: the sum condition
`Σ e·(deg μ/deg π) = n` is supplied, and each separator is read at **chosen** places named by the
witnesses (any ideals `Q i` with `PlaceIs`), not at every ideal a witness names. With these,
`checkFibreK` needs only `BasisFacts` (no maximality): its separator conditions are readings at one
named place each (`mem_iff_reading_of`, `notmem_reading_of`). Used at infinity on K1 (ADR 0060 §6.2),
where the basis `biInf` is not known to span the integral closure.
-/

namespace Risch.G5.K

open Risch.GC Risch.GC.K
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

theorem checkFibreK_of_named (hB : Risch.GC.K.BasisFacts C B mc) (π : Poly K)
    (ws : List (PlaceWK K W)) (hws : ∀ w ∈ ws, checkPlaceK S C B π w = true)
    (hsum : (ws.map fun w => w.e * (w.μ.natDegree / π.natDegree)).sum = C.n)
    (hdvd : ∀ w ∈ ws, w.μ.natDegree % π.natDegree = 0)
    (Q : Fin ws.length → Ideal (Risch.GC.K.OC C)) (hQ : ∀ i, Risch.GC.K.PlaceIs C (ws.get i) (Q i))
    (sep : List (List (Poly K))) (hsepL : sep.length = (Risch.GC.K.fibrePairs ws.length).length)
    (hsep : ∀ k (hk : k < (Risch.GC.K.fibrePairs ws.length).length),
      Risch.GC.K.zOC hB (sep.getD k []) ∈ Q ⟨_, (Risch.GC.K.mem_fibrePairs (List.getElem_mem hk)).1.trans
          (Risch.GC.K.mem_fibrePairs (List.getElem_mem hk)).2⟩ ∧
      Risch.GC.K.zOC hB (sep.getD k []) ∉ Q ⟨_, (Risch.GC.K.mem_fibrePairs (List.getElem_mem hk)).2⟩) :
    checkFibreK S C B ⟨π, ws, sep⟩ = true := by
  classical
  have hwsi : ∀ i : Fin ws.length, checkPlaceK S C B π (ws.get i) = true := fun i =>
    hws _ (List.get_mem _ _)
  simp only [checkFibreK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    gt_iff_lt]
  refine ⟨⟨⟨fun w hw => ⟨hws w hw, hdvd w hw⟩, hsum⟩, by rw [hsepL]; simp [Risch.GC.K.fibrePairs]⟩, fun x hx => ?_⟩
  change x ∈ (Risch.GC.K.fibrePairs ws.length).zip sep at hx
  obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx
  rw [List.length_zip, hsepL, min_self] at hk
  have hxe : x = ((Risch.GC.K.fibrePairs ws.length)[k], sep.getD k []) := by
    rw [← hxk, List.getElem_zip, List.getD_eq_getElem _ _ (by omega)]
  obtain ⟨hij, hjr⟩ := Risch.GC.K.mem_fibrePairs (List.getElem_mem hk)
  have gi : ws.getD ((Risch.GC.K.fibrePairs ws.length)[k]).1 default =
      ws.get ⟨_, hij.trans hjr⟩ := by
    rw [List.getD_eq_getElem _ _ (by omega)]; rfl
  have gj : ws.getD ((Risch.GC.K.fibrePairs ws.length)[k]).2 default = ws.get ⟨_, hjr⟩ := by
    rw [List.getD_eq_getElem _ _ hjr]; rfl
  obtain ⟨hmi, hmj⟩ := hsep k hk
  subst hxe
  simp only []
  rw [gi, gj]
  refine ⟨⟨⟨den_visible (hwsi _) _, (mem_iff_reading_of hB (hwsi _) (hQ _) _).1 hmi⟩,
    by have := den_visible (hwsi ⟨_, hjr⟩) (sep.getD k []); omega⟩,
    notmem_reading_of hB (hwsi _) (hQ _) _ hmj⟩

end Risch.G5.K
