import Risch.TB.CrossPassLog

/-!
# Known debt 27 (ADR 0051, the restart alternative): the coprime base after the re-basing

The split's base operations commute with an injective coefficient map: `insertF` (through the monic
gcd, exact division and degrees, `BaseChange`), `baseAt`, `setAt`, `PolyLv.beq`, and the pieces'
witnesses (`LW.ofLvl` along `LvlK.mapF`), hence `splitIn`.
-/

namespace Risch.TB

set_option linter.unusedSectionVars false

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly CPolynomial

section InsertF

variable {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B] (φ : A →+* B)

/-- **`insertF` commutes with a coefficient map.** -/
theorem insertF_map : ∀ (Bs : List (Poly A × Bool)) (p : Poly A),
    insertF (Bs.map fun bc => (polyMapF φ bc.1, bc.2)) (polyMapF φ p) =
      ((insertF Bs p).1.map (fun bc => (polyMapF φ bc.1, bc.2)), (insertF Bs p).2.1.map (polyMapF φ),
        (insertF Bs p).2.2.map (polyMapF φ))
  | [], p => by
    simp only [List.map_nil, insertF, BC.polyMapF_natDegree]
    split_ifs <;> simp
  | (q, cv) :: Bs, p => by
    simp only [List.map_cons]
    unfold insertF
    simp only [BC.polyMapF_natDegree, BC.gcdMonic_polyMapF]
    by_cases hp : p.natDegree = 0
    · simp [hp]
    simp only [hp, if_false]
    by_cases hg : (gcdMonic q p).natDegree = 0
    · simp only [hg, if_true, insertF_map Bs p, List.map_cons]
    · simp only [hg, if_false, ← BC.polyMapF_div, insertF_map Bs (p / gcdMonic q p),
        BC.polyMapF_natDegree]
      split_ifs <;> simp

end InsertF

section Base

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable (φ : K →+* K)

theorem PolyLv.mapF_eq : ∀ (j : ℕ) (a : PolyLv K j),
    PolyLv.mapF φ j a = match j, a with
      | 0, a => polyMapF φ (show Poly K from a)
      | j + 1, a => polyMapF (LvlK.mapRH φ j) (show Poly (LvlK K j) from a)
  | 0, _ => rfl
  | j + 1, a => by
    show polyMapF (LvlK.mapF φ j) _ = _
    rw [← LvlK.mapRH_coe]

theorem insertLv_map : ∀ (j : ℕ) (Bs : List (PolyLv K j × Bool)) (a : PolyLv K j),
    insertLv j (Bs.map fun bc => (PolyLv.mapF φ j bc.1, bc.2)) (PolyLv.mapF φ j a) =
      ((insertLv j Bs a).1.map (fun bc => (PolyLv.mapF φ j bc.1, bc.2)),
        (insertLv j Bs a).2.1.map (PolyLv.mapF φ j), (insertLv j Bs a).2.2.map (PolyLv.mapF φ j))
  | 0, Bs, a => insertF_map φ Bs a
  | j + 1, Bs, a => by
    have h : PolyLv.mapF φ (j + 1) = polyMapF (LvlK.mapRH φ j) := by
      funext x; exact PolyLv.mapF_eq φ (j + 1) x
    simp only [h]
    exact insertF_map (LvlK.mapRH φ j) Bs a

theorem PolyLv.beq_map : ∀ (j : ℕ) (a b : PolyLv K j),
    PolyLv.beq j (PolyLv.mapF φ j a) (PolyLv.mapF φ j b) = PolyLv.beq j a b
  | 0, a, b => by
    simp only [PolyLv.beq, PolyLv.mapF]
    exact decide_eq_decide.mpr ⟨fun h => BC.polyMapF_inj φ h, fun h => by rw [h]⟩
  | j + 1, a, b => by
    simp only [PolyLv.beq, PolyLv.mapF_eq]
    exact decide_eq_decide.mpr ⟨fun h => BC.polyMapF_inj _ h, fun h => by rw [h]⟩

/-- The re-based piece. -/
def pieceRb (pc : Piece K × Bool) : Piece K × Bool := (⟨pc.1.1, PolyLv.mapF φ pc.1.1 pc.1.2⟩, pc.2)

theorem baseAt_map (Bs : List (Piece K × Bool)) (j : ℕ) :
    baseAt (Bs.map (pieceRb φ)) j = (baseAt Bs j).map fun bc => (PolyLv.mapF φ j bc.1, bc.2) := by
  induction Bs with
  | nil => rfl
  | cons pc Bs ih =>
    obtain ⟨⟨j', a⟩, cv⟩ := pc
    simp only [List.map_cons, baseAt, List.filterMap_cons] at ih ⊢
    by_cases h : j' = j
    · subst h; simp [pieceRb, ih]
    · simp [pieceRb, h, ih]

theorem setAt_map (Bs : List (Piece K × Bool)) (j : ℕ) (L : List (PolyLv K j × Bool)) :
    setAt (Bs.map (pieceRb φ)) j (L.map fun bc => (PolyLv.mapF φ j bc.1, bc.2)) =
      (setAt Bs j L).map (pieceRb φ) := by
  simp [setAt, List.filter_map, Function.comp_def, pieceRb]
  rfl

end Base

section Witness

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem polyMapF_coeff {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B] (g : A →+* B)
    (p : Poly A) (i : ℕ) : (polyMapF g p).coeff i = g (p.coeff i) := by
  rw [coeff_toPoly, coeff_toPoly, polyMapF_toPoly, Polynomial.coeff_map]

theorem LW.mapK_pow (g : K → K) (hg1 : g 1 = 1) (v : LW K) (i : ℕ) :
    (v.pow i).mapK g = (v.mapK g).pow i := by
  unfold LW.pow
  induction i with
  | zero => simp [LW.mapK, hg1]
  | succ i ih => simp only [List.replicate_succ, List.foldr_cons, LW.mapK, ih]

theorem LW.ofPolyWith_mapK {R : Type} [Zero R] (g : K → K) (hg0 : g 0 = 0) (hg1 : g 1 = 1)
    (f : R → LW K) (v : LW K) (p : Poly R) :
    (LW.ofPolyWith f v p).mapK g = LW.ofPolyWith (fun r => (f r).mapK g) (v.mapK g) p := by
  unfold LW.ofPolyWith
  generalize List.range (p.natDegree + 1) = l
  induction l with
  | nil => simp [LW.mapK, hg0]
  | cons i l ih => simp only [List.foldr_cons, LW.mapK, ih, LW.mapK_pow g hg1]

theorem LW.ofPolyWith_polyMapF {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B]
    (g : A →+* B) (f : B → LW K) (v : LW K) (p : Poly A) :
    LW.ofPolyWith f v (polyMapF g p) = LW.ofPolyWith (fun a => f (g a)) v p := by
  unfold LW.ofPolyWith
  rw [BC.polyMapF_natDegree]
  congr 1
  funext i acc
  rw [polyMapF_coeff]

/-- **A level element's witness along the map.** -/
theorem LW.ofLvl_mapF (φ : K →+* K) : ∀ (n : ℕ) (v : LvlK K n),
    LW.ofLvl n (LvlK.mapF φ n v) = (LW.ofLvl n v).mapK φ
  | 0, v => by
    have h0 : φ 0 = 0 := map_zero φ
    have h1 : φ 1 = 1 := map_one φ
    show LW.ofLvl 0 (Frac.mapF φ v) = _
    simp only [LW.ofLvl, LW.mapK, LW.ofPolyWith_mapK φ h0 h1]
    erw [BC.frac_mapF_num φ (v : Frac K), BC.frac_mapF_den φ (v : Frac K), LW.ofPolyWith_polyMapF,
      LW.ofPolyWith_polyMapF]
  | n + 1, v => by
    have h0 : φ 0 = 0 := map_zero φ
    have h1 : φ 1 = 1 := map_one φ
    show LW.ofLvl (n + 1) (Frac.mapF (LvlK.mapF φ n) v) = _
    rw [← LvlK.mapRH_coe]
    simp only [LW.ofLvl, LW.mapK, LW.ofPolyWith_mapK φ h0 h1]
    erw [BC.frac_mapF_num (LvlK.mapRH φ n) (v : Frac (LvlK K n)),
      BC.frac_mapF_den (LvlK.mapRH φ n) (v : Frac (LvlK K n)), LW.ofPolyWith_polyMapF,
      LW.ofPolyWith_polyMapF]
    simp only [LvlK.mapRH_coe, LW.ofLvl_mapF φ n]

theorem frac_mapF_ofP' {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B] (ψ : A →+* B)
    (a : CPolynomial A) : Frac.mapF ψ (Frac.ofP a) = Frac.ofP (polyMapF ψ a) := by
  apply Frac.toRF_injective
  rw [Frac.toRF_mapF, Frac.toRF_ofP, Frac.toRF_ofP, RatFn.toRatFunc_ofPoly, RatFn.toRatFunc_ofPoly,
    ratFuncMap_algebraMap, polyMapF_toPoly]

theorem pieceLW_map (φ : K →+* K) : ∀ (j : ℕ) (a : PolyLv K j),
    pieceLW j (PolyLv.mapF φ j a) = (pieceLW j a).mapK φ
  | 0, a => by
    have e : Frac.ofP (polyMapF φ (a : Poly K)) = Frac.mapF φ (Frac.ofP (a : Poly K)) :=
      (frac_mapF_ofP' φ _).symm
    show LW.ofLvl 0 (Frac.ofP (polyMapF φ (a : Poly K))) = (LW.ofLvl 0 (Frac.ofP (a : Poly K))).mapK φ
    rw [e]; exact LW.ofLvl_mapF φ 0 _
  | j + 1, a => by
    have e : Frac.ofP (polyMapF (LvlK.mapRH φ j) (a : Poly (LvlK K j))) =
        Frac.mapF (LvlK.mapRH φ j) (Frac.ofP (a : Poly (LvlK K j))) := (frac_mapF_ofP' _ _).symm
    show LW.ofLvl (j + 1) (Frac.ofP (polyMapF (LvlK.mapF φ j) (a : Poly (LvlK K j)))) =
      (LW.ofLvl (j + 1) (Frac.ofP (a : Poly (LvlK K j)))).mapK φ
    rw [← LvlK.mapRH_coe, e, LvlK.mapRH_coe]
    exact LW.ofLvl_mapF φ (j + 1) _

end Witness

section Split

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable (φ : K →+* K)

/-- **`splitIn` commutes with an injective coefficient map**: the re-based base and the witnesses
along the map. -/
theorem splitIn_map : ∀ (ps : List (Piece K × ℤ)) (Bs : List (Piece K × Bool)),
    splitIn (Bs.map (pieceRb φ)) (ps.map fun pe => (⟨pe.1.1, PolyLv.mapF φ pe.1.1 pe.1.2⟩, pe.2)) =
      ((splitIn Bs ps).1.map (pieceRb φ), (splitIn Bs ps).2.map (LW.mapK φ))
  | [], Bs => rfl
  | (⟨j, a⟩, z) :: ps, Bs => by
    simp only [List.map_cons]
    unfold splitIn
    simp only [baseAt_map, insertLv_map]
    have hbeq := PolyLv.beq_map φ j
    have hfind : ∀ (l : List (PolyLv K j × Bool)) (q : PolyLv K j),
        ((l.map fun bc => (PolyLv.mapF φ j bc.1, bc.2)).find?
          fun bc => PolyLv.beq j bc.1 (PolyLv.mapF φ j q)) =
        (l.find? fun bc => PolyLv.beq j bc.1 q).map fun bc => (PolyLv.mapF φ j bc.1, bc.2) := by
      intro l q; rw [List.find?_map]; simp only [Function.comp_def, hbeq]
    have hany : ∀ (l : List (PolyLv K j)) (q : PolyLv K j),
        ((l.map (PolyLv.mapF φ j)).any fun x => PolyLv.beq j (PolyLv.mapF φ j q) x) =
          l.any fun x => PolyLv.beq j q x := by
      intro l q; rw [List.any_map]; simp only [Function.comp_def, hbeq]
    simp only [List.filter_map, Function.comp_def, hfind, Option.any_map, List.map_map, hany]
    set r := insertLv j (baseAt Bs j) a with hr
    have hBj : (r.1.map fun x => if ((r.2.2.any fun y => PolyLv.beq j x.1 y) ||
          (r.2.1.any fun y => PolyLv.beq j x.1 y)) = true
          then (PolyLv.mapF φ j x.1, true) else (PolyLv.mapF φ j x.1, x.2)) =
        (r.1.map fun bc => if ((r.2.2.any fun y => PolyLv.beq j bc.1 y) ||
          (r.2.1.any fun y => PolyLv.beq j bc.1 y)) = true then (bc.1, true) else bc).map
          fun bc => (PolyLv.mapF φ j bc.1, bc.2) := by
      rw [List.map_map]; congr 1; funext x; simp only [Function.comp_def]; split_ifs <;> rfl
    rw [hBj]
    rw [setAt_map, splitIn_map ps]
    simp only [List.map_append, List.map_map, Function.comp_def, pieceLW_map]

end Split

end Risch.TB
