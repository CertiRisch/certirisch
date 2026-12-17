import Risch.GC.C6.RedOps

/-!
# ADR 0065 C5a-S2, the structure layer: D1's reductions are `rc` on `q`-integral data
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Polynomial

namespace Risch.GC.C6

local notation "tp" => CPolynomial.toPoly

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

/-! ## The generic computable reductions (C5a-D1/D2's shapes over a `RedData`) -/

def redRatG (r : K) : Option Fk := if q.isIn r then some (q.ρ r) else none

def redPG (a : Poly K) : Option (Poly Fk) := do
  let cs ← ((List.range (a.natDegree + 1)).map a.coeff).mapM (redRatG q)
  pure ((List.range cs.length).map fun i => CPolynomial.C (cs.getD i 0) * CPolynomial.X ^ i).sum

def redLG (l : List (Poly K)) : Option (List (Poly Fk)) := l.mapM (redPG q)
def redMG (m : List (List (Poly K))) : Option (List (List (Poly Fk))) := m.mapM (redLG q)
def redM3G (m : List (List (List (Poly K)))) : Option (List (List (List (Poly Fk)))) := m.mapM (redMG q)
def redCG (C : Curve K) : Option (Curve Fk) := do pure ⟨C.n, ← redLG q C.low⟩
def redBG (B : OrderBasis K) : Option (OrderBasis Fk) := do pure ⟨← redMG q B.num, ← redLG q B.den⟩
def redMCG (c : MaxCert K) : Option (MaxCert Fk) := do
  pure ⟨← redLG q c.one, ← redM3G q c.m, ← redPG q c.p, c.e, ← redPG q c.a, ← redPG q c.a₂, ← redPG q c.w,
    ← redPG q c.al', ← redPG q c.be', ← redPG q c.s, ← redPG q c.t, ← redMG q c.U, ← redMG q c.V, ← redMG q c.Vi,
    ← redLG q c.d, ← redLG q c.g, ← redLG q c.h, ← redLG q c.al, ← redLG q c.be, c.k, ← redM3G q c.ch,
    ← c.chW.mapM (redM3G q), ← redM3G q c.Cw, ← redMG q c.Psi, ← redMG q c.R⟩

def goodRedCG (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (δ : List ℤ) :
    Bool :=
  match redCG q C, redBG q B, redMCG q mc, redBG q Bi, redMCG q mci with
  | some C', some B', some mc', some Bi', some mci' => Risch.GC.AC.checkAccept C' B' mc' Bi' mci' δ
  | _, _, _, _, _ => false

lemma redRat_eq {r : K} (hr : r ∈ q.S) : redRatG q r = some (q.ρ r) := by
  rw [redRatG, if_pos ((q.isIn_iff r).2 hr)]

lemma mem_PI_of_coeff {a : Poly K} (h : ∀ i, (tp a).coeff i ∈ q.S) : a ∈ PI q := by
  refine (mem_PI q).2 ⟨(tp a).toSubring q.S fun c hc => ?_, (Polynomial.map_toSubring _ _ _).symm⟩
  obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
  exact h n

lemma coeff_mem_of_PI {a : Poly K} (ha : a ∈ PI q) (i : ℕ) : (tp a).coeff i ∈ q.S := by
  obtain ⟨a', ha'⟩ := (mem_PI q).1 ha
  rw [ha', Polynomial.coeff_map]; exact (a'.coeff i).2

lemma mapM_some_of {α β : Type*} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.mapM_cons, h x List.mem_cons_self, mapM_some_of f g l fun y hy => h y (List.mem_cons_of_mem _ hy),
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.map_cons]

lemma redP_eq {a : Poly K} (ha : a ∈ PI q) : redPG q a = some (rc q a) := by
  have hm := mapM_some_of (redRatG q) q.ρ ((List.range (a.natDegree + 1)).map a.coeff)
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      rw [CPolynomial.coeff_toPoly]; exact redRat_eq q (coeff_mem_of_PI q ha i))
  simp only [redPG, hm, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  apply CPolynomial.toPoly_injective
  rw [tp_rc, rPoly, List.length_map, List.length_map, List.length_range, Risch.GC.toPoly_list_sum, List.map_map,
    list_sum_range, CPolynomial.natDegree_toPoly]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
    (Finset.mem_range.1 hi), Option.map_some, Option.getD_some, CPolynomial.toPoly_mul, CPolynomial.C_toPoly,
    CPolynomial.toPoly_pow, CPolynomial.X_toPoly, CPolynomial.coeff_toPoly]

/-! ## Lists, matrices, tensors -/

def I3 (T : List (Mat K)) : Prop := ∀ A ∈ T, IM q A
noncomputable abbrev rc3 (T : List (Mat K)) : List (Mat Fk) := T.map (rcM q)

lemma redL_eq {l : List (Poly K)} (h : IL q l) : redLG q l = some (rcL q l) :=
  mapM_some_of _ _ l fun x hx => redP_eq q (h x hx)

lemma redM_eq {A : Mat K} (h : IM q A) : redMG q A = some (rcM q A) :=
  mapM_some_of _ _ A fun r hr => redL_eq q (h r hr)

lemma redM3_eq {T : List (Mat K)} (h : I3 q T) : redM3G q T = some (rc3 q T) :=
  mapM_some_of _ _ T fun A hA => redM_eq q (h A hA)

/-! ## Curves, bases, certificates -/

def IC (C : Curve K) : Prop := IL q C.low
def IB (B : OrderBasis K) : Prop := IM q B.num ∧ IL q B.den
/-- Every datum of a certificate is `q`-integral. -/
def IMC (c : MaxCert K) : Prop :=
  IL q c.one ∧ I3 q c.m ∧ c.p ∈ PI q ∧ c.a ∈ PI q ∧ c.a₂ ∈ PI q ∧ c.w ∈ PI q ∧ c.al' ∈ PI q ∧ c.be' ∈ PI q ∧
    c.s ∈ PI q ∧ c.t ∈ PI q ∧ IM q c.U ∧ IM q c.V ∧ IM q c.Vi ∧ IL q c.d ∧ IL q c.g ∧ IL q c.h ∧ IL q c.al ∧
    IL q c.be ∧ I3 q c.ch ∧ (∀ T ∈ c.chW, I3 q T) ∧ I3 q c.Cw ∧ IM q c.Psi ∧ IM q c.R

noncomputable def rcC (C : Curve K) : Curve Fk := ⟨C.n, rcL q C.low⟩
noncomputable def rcB (B : OrderBasis K) : OrderBasis Fk := ⟨rcM q B.num, rcL q B.den⟩
noncomputable def rcMC (c : MaxCert K) : MaxCert Fk :=
  ⟨rcL q c.one, rc3 q c.m, rc q c.p, c.e, rc q c.a, rc q c.a₂, rc q c.w, rc q c.al', rc q c.be', rc q c.s, rc q c.t,
    rcM q c.U, rcM q c.V, rcM q c.Vi, rcL q c.d, rcL q c.g, rcL q c.h, rcL q c.al, rcL q c.be, c.k, rc3 q c.ch,
    c.chW.map (rc3 q), rc3 q c.Cw, rcM q c.Psi, rcM q c.R⟩

lemma redC_eq {C : Curve K} (h : IC q C) : redCG q C = some (rcC q C) := by
  simp only [redCG, redL_eq q h, Option.bind_eq_bind, Option.bind_some, Option.pure_def, rcC]

lemma redB_eq {B : OrderBasis K} (h : IB q B) : redBG q B = some (rcB q B) := by
  simp only [redBG, redM_eq q h.1, redL_eq q h.2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, rcB]

lemma redMC_eq {c : MaxCert K} (h : IMC q c) : redMCG q c = some (rcMC q c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := h
  have hW : c.chW.mapM (redM3G q) = some (c.chW.map (rc3 q)) := mapM_some_of _ _ _ fun T hT => redM3_eq q (h20 T hT)
  simp only [redMCG, redL_eq q h1, redM3_eq q h2, redP_eq q h3, redP_eq q h4, redP_eq q h5, redP_eq q h6, redP_eq q h7,
    redP_eq q h8, redP_eq q h9, redP_eq q h10, redM_eq q h11, redM_eq q h12, redM_eq q h13, redL_eq q h14,
    redL_eq q h15, redL_eq q h16, redL_eq q h17, redL_eq q h18, redM3_eq q h19, hW, redM3_eq q h21, redM_eq q h22,
    redM_eq q h23, Option.bind_eq_bind, Option.bind_some, Option.pure_def, rcMC]

end Risch.GC.C6
