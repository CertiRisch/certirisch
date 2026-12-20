import Risch.GC.C6c3b.FinIdent
import Risch.GC.C6c4.GateAt
import Risch.GC.K.G3b

/-!
# ADR 0065 C6c-3b C4: which listed witness names a place (bookkeeping for the finite half of S10)

* `wdivFun_inl_of_mem`: on a checked support, a listed pair `(w, m)` whose witness names `v` gives
  `wdivFun (.inl v) = m` (any perfect field; uniqueness from `placeIs_inj`/`placeIs_disjoint` through
  `wdivFun_inl_of`). On `C₀` this is `D₀ Q = m_{P₀}` once `Q` is named by a listed reduced witness.
* `redSupp_pairs`, `redFibre_pairs`, `mem_redSupp_fins`, `mem_redSupp_pairs`: the structure of `redSuppC`'s lists
  (its certificate argument at infinity stays generic).
* `mem_plOf_pair`: a reduced place of `plOf` comes from a listed `K`-pair `(w, m)` with the same multiplicity.
* `exists_placeIs_of_mem`: every listed witness of a checked fibre names a finite place.
* A3 in list form: `exists_cofactor`, `isCoprime_list_prod` (a pairwise-coprime factor list).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain
open Risch.GC.C6c.Ord (redP0 redPlaceAt redFibre redSuppC facZp)
open Risch.GC.C6c.Gate.GateD (plOf)
open Risch.AlgC (IrrCertSystem)

namespace Risch.GC.C6c3b

local notation "tp" => CPolynomial.toPoly

/-! ## Lists -/

lemma zip_map_fst_snd {α β : Type*} (l : List (α × β)) : (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

lemma zip_map_map {α β γ : Type*} (l : List α) (f : α → β) (g : α → γ) :
    (l.map f).zip (l.map g) = l.map fun a => (f a, g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

section Coprime

variable {F : Type} [Field F] [DecidableEq F]

/-- A polynomial coprime to every member of a list is coprime to its product. -/
lemma isCoprime_list_prod {a : F[X]} (L : List (Poly F)) (h : ∀ b ∈ L, IsCoprime a (tp b)) :
    IsCoprime a (tp L.prod) := by
  induction L with
  | nil => simpa [CPolynomial.toPoly_one] using isCoprime_one_right
  | cons b L ih =>
    rw [List.prod_cons, CPolynomial.toPoly_mul]
    exact (h b (by simp)).mul_right (ih fun c hc => h c (by simp [hc]))

/-- **A3, in list form.** In a pairwise-coprime list, every member splits off its product with a coprime
cofactor. -/
lemma exists_cofactor (L : List (Poly F)) (hL : L.Pairwise fun a b => IsCoprime (tp a) (tp b)) {a : Poly F}
    (ha : a ∈ L) : ∃ g : F[X], tp L.prod = tp a * g ∧ IsCoprime (tp a) g := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rw [List.pairwise_cons] at hL
    by_cases hab : a = b
    · subst hab
      exact ⟨tp L.prod, by rw [List.prod_cons, CPolynomial.toPoly_mul],
        isCoprime_list_prod L fun c hc => hL.1 c hc⟩
    · have ha' : a ∈ L := (List.mem_cons.1 ha).resolve_left hab
      obtain ⟨g, hg, hcop⟩ := ih hL.2 ha'
      refine ⟨tp b * g, ?_, ?_⟩
      · rw [List.prod_cons, CPolynomial.toPoly_mul, hg]; ring
      · exact (hL.1 a ha').symm.mul_right hcop

end Coprime

/-! ## `wdivFun` at a place named by a listed pair -/

section WDiv

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {W' : Type} [Inhabited W'] {S : IrrCertSystem F W'}
  (D : Curve F) [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF D)]

/-- **C4 (the value).** On a checked support, a listed pair whose witness names `v` gives `wdivFun` there. -/
theorem wdivFun_inl_of_mem {B : OrderBasis F} {mc : MaxCert F} {Bi : OrderBasis F} {mci : MaxCert F}
    {s : Risch.GC.K.WSuppK F W'} {m : Mults} (hs : Risch.GC.K.SuppFacts S D B mc Bi mci s)
    (hm : Risch.GC.K.checkMults s m = true) {x : Risch.GC.K.PlaceWK F W' × ℤ}
    (hx : x ∈ (s.fins.zip m.fin).flatMap fun fm => fm.1.places.zip fm.2)
    (v : HeightOneSpectrum (Risch.GC.K.OC D)) (hv : Risch.GC.K.PlaceIs D x.1 v.asIdeal) :
    Risch.GC.K.wdivFun D s m (.inl v) = x.2 := by
  obtain ⟨hl1, hl2, -⟩ := Risch.GC.K.checkMults_spec hm
  obtain ⟨fm, hfm, hxfm⟩ := List.mem_flatMap.1 hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hfm
  have hk1 : k < s.fins.length := by simp at hk; omega
  have hk2 : k < m.fin.length := by omega
  rw [List.getElem_zip] at hxfm
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hxfm
  have hlk : (m.fin[k]).length = s.fins[k].places.length := by
    have := hl2 k hk1; rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2] at this
  have hi1 : i < s.fins[k].places.length := by simp at hi; omega
  rw [List.getElem_zip] at hv ⊢
  rw [Risch.GC.K.wdivFun_inl_of D hs hm k hk1 i hi1 v hv, List.getD_eq_getElem m.fin [] hk2,
    List.getD_eq_getElem _ 0 (by omega)]

/-- Every listed witness of a checked fibre names a finite place. -/
lemma exists_placeIs_of_mem {B : OrderBasis F} {mc : MaxCert F} (hB : Risch.GC.K.BasisFacts D B mc)
    {fw : Risch.GC.K.FibreWK F W'} (hfw : Risch.GC.K.checkFibreK S D B fw = true) {w : Risch.GC.K.PlaceWK F W'}
    (hw : w ∈ fw.places) : ∃ v : HeightOneSpectrum (Risch.GC.K.OC D), Risch.GC.K.PlaceIs D w v.asIdeal := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hw
  obtain ⟨v, -, -, -, huniq, -⟩ := Risch.GC.K.val_bridge_of D B mc hB fw hfw i
  exact ⟨v, (huniq v).2 rfl⟩

end WDiv

/-! ## The structure of `redSuppC` -/

section Red

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]

lemma redFibre_pairs (n : ℕ) (mc0 : MaxCert (ZMod R.p)) (fw : Risch.GC.K.FibreWK K W) (ms : List ℤ)
    (πj : Poly (ZMod R.p)) :
    (redFibre R n mc0 fw ms πj).1.places.zip (redFibre R n mc0 fw ms πj).2 =
      (plOf R fw ms πj).map fun a => (redPlaceAt R (fw.places.getD a.1 default) a.2.1 πj, a.2.2) := by
  rw [Risch.GC.C6c.Gate.GateD.redFibre_eq]
  exact zip_map_map _ _ _

lemma redSupp_pairs (n : ℕ) (mc0 mcx : MaxCert (ZMod R.p)) (s : Risch.GC.K.WSuppK K W) (m : Mults) :
    (redSuppC R n mc0 mcx s m).1.fins.zip (redSuppC R n mc0 mcx s m).2.fin =
      (s.fins.zip m.fin).flatMap fun fm => (facZp R.p (redP0 R fm.1.π)).map fun πj => redFibre R n mc0 fm.1 fm.2 πj :=
  zip_map_fst_snd _

/-- A reduced fibre of `redSuppC` comes from a listed fibre `fw` and a factor `πj` of `π̄`. -/
lemma mem_redSupp_fins {n : ℕ} {mc0 mcx : MaxCert (ZMod R.p)} {s : Risch.GC.K.WSuppK K W} {m : Mults}
    {fb : Risch.GC.K.FibreWK (ZMod R.p) Risch.GC.C6c.Ord.RabW} (h : fb ∈ (redSuppC R n mc0 mcx s m).1.fins) :
    ∃ fm ∈ s.fins.zip m.fin, ∃ πj ∈ facZp R.p (redP0 R fm.1.π), fb = (redFibre R n mc0 fm.1 fm.2 πj).1 := by
  unfold redSuppC at h
  obtain ⟨rf, hrf, rfl⟩ := List.mem_map.1 h
  obtain ⟨fm, hfm, hrf⟩ := List.mem_flatMap.1 hrf
  obtain ⟨πj, hπj, rfl⟩ := List.mem_map.1 hrf
  exact ⟨fm, hfm, πj, hπj, rfl⟩

/-- Conversely, every such reduced fibre is listed. -/
lemma redFibre_mem_redSupp {n : ℕ} {mc0 mcx : MaxCert (ZMod R.p)} {s : Risch.GC.K.WSuppK K W} {m : Mults}
    {fm : Risch.GC.K.FibreWK K W × List ℤ} (hfm : fm ∈ s.fins.zip m.fin) {πj : Poly (ZMod R.p)}
    (hπj : πj ∈ facZp R.p (redP0 R fm.1.π)) :
    redFibre R n mc0 fm.1 fm.2 πj ∈ (redSuppC R n mc0 mcx s m).1.fins.zip (redSuppC R n mc0 mcx s m).2.fin := by
  rw [redSupp_pairs]
  exact List.mem_flatMap.2 ⟨fm, hfm, List.mem_map.2 ⟨πj, hπj, rfl⟩⟩

/-- A member of `plOf` comes from a listed `K`-pair with the same multiplicity, and its `μk` is a factor of
`μ̄` (filtered by the root test). -/
lemma mem_plOf_pair {fw : Risch.GC.K.FibreWK K W} {ms : List ℤ} {πj : Poly (ZMod R.p)}
    {a : ℕ × Poly (ZMod R.p) × ℤ} (ha : a ∈ plOf R fw ms πj) :
    ∃ w, fw.places.getD a.1 default = w ∧ (w, a.2.2) ∈ fw.places.zip ms ∧
      a.2.1 ∈ facZp R.p (redP0 R w.μ) := by
  obtain ⟨b, hb, hm, hd⟩ := Risch.GC.C6c.Gate.GateD.mem_pl (l := fw.places.zip ms)
    (F := fun b => (facZp R.p (redP0 R b.1.μ)).filter
      fun μk => nred μk (sevalQ μk 1 πj [redP0 R b.1.α]).head! == 0) (d := fun b => b.2) ha
  refine ⟨b.1, Risch.GC.C6c.Gate.GateD.getD_of_getElem? (Risch.GC.C6c.Gate.GateD.zip_getElem?_fst hb), ?_,
    (List.mem_filter.1 hm).1⟩
  rw [hd]
  exact List.mem_of_getElem? hb

end Red

end Risch.GC.C6c3b
