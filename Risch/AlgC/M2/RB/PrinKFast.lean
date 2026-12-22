import Risch.AlgC.M2.RB.PrinKDefs

/-!
# ADR 0065 C7a speed-up: `prinOfK`'s condition columns with each place's `y`-powers expanded once (`@[csimp]`)

Compiled code only (the lead, 2026-12-20; known debt `2026-12-19-c7a-pseudoelliptic-time`). The signed
body M2-D16 `prinOfK` (ADR 0058 part B) builds its matrix one column per unknown, `condAllK` on each
monomial, and each call expands, at every listed place, the series `yser^i` (`i < n`) inside
`PlaceWK.elemSeries`. Those powers do not depend on the element, so `prinOfKF` expands them once per
place (`supPre`) and reuses them for the zero row count and for every column. `prinOfK_eq_F` proves
`prinOfK = prinOfKF`, so the signed definition, its statements and its proofs are unchanged; the
`@[csimp]` changes only the compiled code of definitions compiled after this file is imported.
-/

namespace Risch.AlgC.M2

open CompPoly Risch Risch.GC Risch.Linear

section Fast

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

/-- The truncation `T` of `condVecK` at the place `w`. -/
def placeT (w : Risch.GC.K.PlaceWK K W) : ℕ := max (w.M + 1) (w.ys.length + 1)

/-- The `y`-series powers `yser^i`, `i < n`, at `w`, truncated at `T` (as `elemSeries`'s `ypow i`). -/
def ypowsK (C : Curve K) (w : Risch.GC.K.PlaceWK K W) (T : ℕ) : List (List (Poly K)) :=
  let yser := (List.range T).map (lget w.ys)
  (List.range C.n).map fun i => (List.range i).foldl (fun p _ => Risch.GC.smul' w.μ T p yser) [1]

/-- `elemSeries`'s numerator series, with the `y`-powers given. -/
def numSerP (C : Curve K) (B : OrderBasis K) (w : Risch.GC.K.PlaceWK K W) (T : ℕ)
    (yp : List (List (Poly K))) (u : List (Poly K)) : List (Poly K) :=
  let n := C.n
  let xs := w.xs T
  let numPoly : List (Poly K) := (List.range n).foldl (fun acc j =>
    ladd acc (lscale (lget u j * denExcept B n j) (B.num.getD j []))) []
  (List.range n).foldl (fun acc i =>
    Risch.GC.sadd T acc (Risch.GC.smul' w.μ T (Risch.GC.sevalQ w.μ T (lget numPoly i) xs) (yp.getD i []))) []

omit [Inhabited W] in
theorem elemSeries_fst_eq (C : Curve K) (B : OrderBasis K) (w : Risch.GC.K.PlaceWK K W) (T : ℕ)
    (u : List (Poly K)) : (w.elemSeries C B T u).1 = numSerP C B w T (ypowsK C w T) u := by
  simp only [Risch.GC.K.PlaceWK.elemSeries, numSerP, ypowsK]
  refine List.foldl_ext _ _ _ fun acc i hi => ?_
  rw [List.mem_range] at hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some]

/-- `condVecK` with the `y`-powers given. -/
def condVecKP (C : Curve K) (w : Risch.GC.K.PlaceWK K W) (yp : List (List (Poly K))) (t : ℕ)
    (u : List (Poly K)) : List K :=
  let num := numSerP C (powBK C.n) w (placeT w) yp u
  (List.range t).flatMap fun k => resCoords w.μ (lget num k)

omit [Inhabited W] in
theorem condVecK_eq (C : Curve K) (w : Risch.GC.K.PlaceWK K W) (t : ℕ) (u : List (Poly K)) :
    condVecK C w t u = condVecKP C w (ypowsK C w (placeT w)) t u := by
  simp only [condVecK, condVecKP, placeT, elemSeries_fst_eq]

/-- Every listed place's `y`-powers, aligned with `s.fins` and their places. -/
def supPre (C : Curve K) (s : Risch.GC.K.WSuppK K W) : List (List (List (List (Poly K)))) :=
  s.fins.map fun fw => fw.places.map fun w => ypowsK C w (placeT w)

/-- `condAllK` with the places' `y`-powers given (`pre` aligned with `s.fins`). -/
def condAllKP (C : Curve K) (s : Risch.GC.K.WSuppK K W) (pre : List (List (List (List (Poly K)))))
    (mD : Mults) (u : List (Poly K)) : List K :=
  ((s.fins.zip pre).zip mD.fin).flatMap fun fd =>
    ((fd.1.1.places.zip fd.1.2).zip fd.2).flatMap fun wd =>
      condVecKP C wd.1.1 wd.1.2 ((((clearExpK fd.1.1 fd.2 * wd.1.1.e : ℕ) : ℤ) + wd.2).toNat) u

/-- Zipping a list with its own image, then with a third list. -/
theorem flatMap_zip_map {α β γ δ : Type} (l : List α) (g : α → γ) (ms : List β)
    (F : α → γ → β → List δ) :
    ((l.zip (l.map g)).zip ms).flatMap (fun p => F p.1.1 p.1.2 p.2) =
      (l.zip ms).flatMap (fun p => F p.1 (g p.1) p.2) := by
  induction l generalizing ms with
  | nil => simp
  | cons a l ih =>
    cases ms with
    | nil => simp
    | cons b ms => simp [List.flatMap_cons, ih]

omit [Inhabited W] in
theorem condAllK_eq (C : Curve K) (s : Risch.GC.K.WSuppK K W) (mD : Mults) (u : List (Poly K)) :
    condAllK C s mD u = condAllKP C s (supPre C s) mD u := by
  simp only [condAllK, condAllKP, supPre]
  rw [flatMap_zip_map s.fins (fun fw => fw.places.map fun w => ypowsK C w (placeT w)) mD.fin
    (fun f p d => ((f.places.zip p).zip d).flatMap fun wd =>
      condVecKP C wd.1.1 wd.1.2 ((((clearExpK f d * wd.1.1.e : ℕ) : ℤ) + wd.2).toNat) u)]
  refine List.flatMap_congr fun fd _ => ?_
  rw [flatMap_zip_map fd.1.places (fun w => ypowsK C w (placeT w)) fd.2
    (fun w p e => condVecKP C w p ((((clearExpK fd.1 fd.2 * w.e : ℕ) : ℤ) + e).toNat) u)]
  refine List.flatMap_congr fun wd _ => ?_
  rw [condVecK_eq]

end Fast

/-! ## A memo for a map (C7a speed-up c3, ADR 0065 §29.19) -/

/-- `l.map f` computing `f` once per key: an element whose `key` is already in `cache` takes its cached value. -/
def memoMapAux {α κ β : Type} [DecidableEq κ] (key : α → κ) (f : α → β) : List α → List (κ × β) → List β
  | [], _ => []
  | a :: l, cache =>
    match cache.find? (fun p => decide (p.1 = key a)) with
    | some p => p.2 :: memoMapAux key f l cache
    | none => let b := f a; b :: memoMapAux key f l ((key a, b) :: cache)

/-- `memoMapAux` from the empty cache. -/
def memoMap {α κ β : Type} [DecidableEq κ] (key : α → κ) (f : α → β) (l : List α) : List β :=
  memoMapAux key f l []

theorem memoMapAux_eq {α κ β : Type} [DecidableEq κ] (key : α → κ) (f : α → β)
    (hk : ∀ a b, key a = key b → f a = f b) :
    ∀ (l : List α) (cache : List (κ × β)), (∀ p ∈ cache, ∃ a, key a = p.1 ∧ p.2 = f a) →
      memoMapAux key f l cache = l.map f
  | [], _, _ => rfl
  | a :: l, cache, hc => by
    unfold memoMapAux
    split
    · rename_i p hp
      obtain ⟨a', ha', hb⟩ := hc p (List.mem_of_find?_eq_some hp)
      have hkey : p.1 = key a := by simpa using List.find?_some hp
      rw [List.map_cons, memoMapAux_eq key f hk l cache hc, hb, hk a' a (ha'.trans hkey)]
    · show f a :: memoMapAux key f l ((key a, f a) :: cache) = _
      rw [List.map_cons, memoMapAux_eq key f hk l _ ?_]
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨a, rfl, rfl⟩
      · exact hc p hp

/-- **A memoized map is the map**, whenever equal keys give equal values. -/
theorem memoMap_eq {α κ β : Type} [DecidableEq κ] (key : α → κ) (f : α → β)
    (hk : ∀ a b, key a = key b → f a = f b) (l : List α) : memoMap key f l = l.map f :=
  memoMapAux_eq key f hk l [] (by simp)

/-- The key of a multiplicity vector: its two lists (a `Mults` is determined by them). -/
def multsKey (m : Mults) : List (List ℤ) × List ℤ := (m.fin, m.inf)

theorem multsKey_inj {β : Type} (f : Mults → β) (a b : Mults) (h : multsKey a = multsKey b) : f a = f b := by
  cases a; cases b; simp only [multsKey, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl

/-- `l.map (g ∘ h)`, computing `g` once per distinct `h a` (a `Mults`, keyed by its two lists). -/
def memoMapM {α β : Type} (h : α → Mults) (g : Mults → β) (l : List α) : List β :=
  memoMap (fun a => multsKey (h a)) (fun a => g (h a)) l

/-- **`memoMapM` is the map.** -/
theorem memoMapM_eq {α β : Type} (h : α → Mults) (g : Mults → β) (l : List α) :
    memoMapM h g l = l.map fun a => g (h a) :=
  memoMap_eq _ _ (fun a b hab => multsKey_inj g (h a) (h b) hab) l

/-- `prinOfK` with the places' `y`-powers `pre` given (`supPre C s`, computed by the caller: once per call in
`prinOfKF`, once per factor in `Run2.rbFactorS`), for the row count and every column. -/
def prinOfKP {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (C : Curve K) (s : Risch.GC.K.WSuppK K W) (pre : List (List (List (List (Poly K))))) (m : Mults) :
    Option (Risch.GC.PCert K) :=
  let n := C.n
  let mdeg := ((Risch.GC.K.superF C).getD 0).natDegree
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let dinf := m.inf.getD 0 0
  let us := M1.unknowns n mdeg δ.natDegree dinf
  let rows := (condAllKP C s pre m ((List.range n).map fun _ => 0)).length
  let cols : List (List K) := us.map fun c => condAllKP C s pre m (monoUK n c.1 c.2)
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOfK C u δ δ' dinf with
    | none => none
    | some u' =>
      let pc : Risch.GC.PCert K := ⟨u, aexp, u', aexp'⟩
      if Risch.GC.K.checkPrinRest C (powBK C.n) (mcPowK C) s m (zeroOnK s) pc then some pc else none

/-- `prinOfK` with the places' `y`-powers expanded once (`supPre`), for the row count and every column. -/
def prinOfKF {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (Risch.GC.PCert K) :=
  prinOfKP C s (supPre C s) m

/-- **`prinOfK = prinOfKF`** (compiled code only). -/
@[csimp] theorem prinOfK_eq_F : @prinOfK = @prinOfKF := by
  funext K _ _ _ W _ C s m
  have h : condAllK C s = fun mD u => condAllKP C s (supPre C s) mD u :=
    funext fun mD => funext fun u => condAllK_eq C s mD u
  simp only [prinOfK, prinOfKF]
  rw [h]
  rfl

end Risch.AlgC.M2
