import Risch.AlgC.M4.P6.OrdRedP
import Risch.AlgC.M4.P6.Basis
import Risch.AlgC.M2.RB.PrinKDefs

/-!
# ADR 0062 P6-D10: `prinOfP`, the principal certificate on P

`prinOfP C s m` looks for `a` with `div a = wdiv s m` as `a = u/δ` on the power basis (P6-D10 as signed):
- `δ = Π πₖ^{Aₖ}` (`clearExpK`), so that `δ·a` is integral at the finite places;
- **unknowns** `unkP n M`: the coefficients of `xˡyᵏ`, `k < n`, `k + l ≤ M`, with `M = max(n − 1, deg δ − min(0, min m_∞))`
  (on P, `ord_w(xˡyᵏ) ≥ −(k + l)` at every place at infinity, `e = 1`);
- **finite conditions** `condAllK` (milestone 2's, curve-generic);
- **conditions at infinity** `condInfP`: at each witnessed place at infinity, `ord_w(u*) ≥ M − deg δ + m_w` on
  `C.atInf`, where `u* = t^M·u` has the reflected coordinates `uStarP M u` (`k ↦ t^{M−k}·uₖ(1/t)`);
- a nonzero `kernelF` vector gives `u`; the inverse `u′` (of `δ′·a⁻¹`) is solved over `K` within the bound for `−D`
  (`invOfP`, on `mcPowP`);
- it answers `some pc` only if `checkPrinRest` passes against the zero divisor on `powBK`/`mcPowP` (the self-check).

Every input of the system is computed from the curve, the support and the multiplicities (rule 9c).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open CompPoly Risch Risch.GC Risch.Linear

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- The unknowns' bound for `a` with `div a ≥ D`: `max(n − 1, deg δ − min(0, min m_∞))`. -/
def boundPrinP (n dδ : ℕ) (m : Mults) : ℕ := max (n - 1) (((dδ : ℕ) : ℤ) - minInfP m).toNat

/-- The reflected coordinates on `C.atInf`: `k ↦ t^{M−k}·uₖ(1/t)`, so that `u = t^{−M}·u*` (`x = 1/t`, `y = w/t`). -/
def uStarP (n M : ℕ) (u : List (Poly K)) : List (Poly K) :=
  (List.range n).map fun k => recip (lget u k) (M - k)

/-- The conditions at infinity: `ord_w(u*) ≥ M − deg δ + m_w` at every witnessed place at infinity. -/
def condInfP (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) (M dδ : ℕ) (u : List (Poly K)) : List K :=
  (s.inf.places.zip m.inf).flatMap fun wm =>
    M2.condVecK C.atInf wm.1 (((M : ℤ) - dδ + wm.2).toNat) (uStarP C.n M u)

/-- **The inverse's coordinates** `u′` (of `δ′·a⁻¹`), solved over `K` on `mcPowP` within `unkP n M′`. -/
def invOfP (C : Curve K) (u : List (Poly K)) (δ δ' : Poly K) (M' : ℕ) : Option (List (Poly K)) :=
  let n := C.n
  let us' := unkP n M'
  let Ps : List (List (Poly K)) := us'.map fun c => prodCoords n (mcPowP C) u (M2.monoUK n c.1 c.2)
  let rhs := lscale (δ * δ') (mcPowP C).one
  let D2 := max (Ps.foldl (fun a P => max a (M2.maxDegK P)) 0) (M2.maxDegK rhs)
  let rows := n * (D2 + 1)
  let A : Matrix (Fin rows) (Fin us'.length) K := fun r c =>
    (lget (Ps.getD c []) (r / (D2 + 1))).coeff (r % (D2 + 1))
  let b : Fin rows → K := fun r => (lget rhs (r / (D2 + 1))).coeff (r % (D2 + 1))
  match solveF rows us'.length A b with
  | .inr _ => none
  | .inl x => some (M2.combUK n us' fun c => if h : c < us'.length then x ⟨c, h⟩ else 0)

/-- **P6-D10 `prinOfP`.** A principal certificate for `wdiv s m` on P, self-checked. -/
def prinOfP (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (PCert K) :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => M2.clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let M := boundPrinP n δ.natDegree m
  let us := unkP n M
  let col : ℕ × ℕ → List K := fun c =>
    M2.condAllK C s m (M2.monoUK n c.1 c.2) ++ condInfP C s m M δ.natDegree (M2.monoUK n c.1 c.2)
  let rows := (col (0, 0)).length
  let cols : List (List K) := us.map col
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := M2.combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOfP C u δ δ' (boundPrinP n δ'.natDegree (M1.negM m)) with
    | none => none
    | some u' =>
      let pc : PCert K := ⟨u, aexp, u', aexp'⟩
      if Risch.GC.K.checkPrinRest C (powBK n) (mcPowP C) s m (M2.zeroOnK s) pc then some pc else none

/-- **P6-S6, soundness half (raw).** An answer passes the self-check. -/
theorem prinOfP_check (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) (pc : PCert K)
    (h : prinOfP C s m = some pc) :
    Risch.GC.K.checkPrinRest C (powBK C.n) (mcPowP C) s m (M2.zeroOnK s) pc = true := by
  unfold prinOfP at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · split_ifs at h with hc
      cases h
      exact hc

/-! ### Compiled form (ADR 0062 §2.29.23 (e); compiled code only)

`condVecK` calls `elemSeries` once per unknown, so each place's `x(t)` and `y`'s powers are rebuilt for every column,
and the denominator series is computed and never read. `prinOfPF` computes each place's data once (`PlCacheP`), then
each unknown's column from it. `prinOfP_eq_F` proves the two equal. -/

/-- A place's data shared by every unknown: the place, the number of conditions `t`, the truncation `T`, `x(t)`, and
`y⁰, …, y^{n−1}` as `elemSeries` computes them. -/
structure PlCacheP (K : Type) [Zero K] (W : Type) where
  w : Risch.GC.K.PlaceWK K W
  t : ℕ
  T : ℕ
  xs : List (Poly K)
  yp : Array (List (Poly K))

omit [CharZero K] [Inhabited W] in
/-- The cache of a place, as `condVecK` would compute it per unknown. -/
def mkPlCacheP (C : Curve K) (w : Risch.GC.K.PlaceWK K W) (t : ℕ) : PlCacheP K W :=
  let T := max (w.M + 1) (w.ys.length + 1)
  let yser := (List.range T).map (lget w.ys)
  ⟨w, t, T, w.xs T, ((List.range C.n).map fun i => (List.range i).foldl (fun p _ => smul' w.μ T p yser) [1]).toArray⟩

omit [CharZero K] [Inhabited W] in
/-- `condVecK` from a place's cache (the numerator only, as `condVecK` reads only the numerator). -/
def condVecCP (C : Curve K) (pc : PlCacheP K W) (u : List (Poly K)) : List K :=
  let n := C.n
  let B := powBK (K := K) n
  let numPoly : List (Poly K) := (List.range n).foldl (fun acc j =>
    ladd acc (lscale (lget u j * denExcept B n j) (B.num.getD j []))) []
  let num := (List.range n).foldl (fun acc i =>
    sadd pc.T acc (smul' pc.w.μ pc.T (sevalQ pc.w.μ pc.T (lget numPoly i) pc.xs) (pc.yp.getD i []))) []
  (List.range pc.t).flatMap fun k => resCoords pc.w.μ (lget num k)

lemma foldl_congr_memP {α β : Type*} (l : List α) (f g : β → α → β) (h : ∀ b, ∀ a ∈ l, f b a = g b a) (b : β) :
    l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [h b a List.mem_cons_self]
    exact ih (fun b a ha => h b a (List.mem_cons_of_mem _ ha)) _

omit [CharZero K] [Inhabited W] in
lemma condVecCP_eq (C : Curve K) (w : Risch.GC.K.PlaceWK K W) (t : ℕ) (u : List (Poly K)) :
    condVecCP C (mkPlCacheP C w t) u = M2.condVecK C w t u := by
  simp only [condVecCP, mkPlCacheP, M2.condVecK, Risch.GC.K.PlaceWK.elemSeries, array_getD_toArray']
  refine congrArg (fun L => List.flatMap (fun k => resCoords w.μ (lget L k)) (List.range t)) ?_
  exact foldl_congr_memP _ _ _ (fun b i hi => by rw [getD_map_range _ _ _ _ (List.mem_range.1 hi)]) _

omit [CharZero K] [Inhabited W] in
/-- The finite places' caches, in `condAllK`'s order. -/
def cachesFinP (C : Curve K) (s : Risch.GC.K.WSuppK K W) (mD : Mults) : List (PlCacheP K W) :=
  (s.fins.zip mD.fin).flatMap fun fd =>
    (fd.1.places.zip fd.2).map fun wd =>
      mkPlCacheP C wd.1 ((((M2.clearExpK fd.1 fd.2 * wd.1.e : ℕ) : ℤ) + wd.2).toNat)

omit [CharZero K] [Inhabited W] in
lemma condAllK_eq_C (C : Curve K) (s : Risch.GC.K.WSuppK K W) (mD : Mults) (u : List (Poly K)) :
    M2.condAllK C s mD u = (cachesFinP C s mD).flatMap fun pc => condVecCP C pc u := by
  simp only [M2.condAllK, cachesFinP, List.flatMap_assoc, List.flatMap_map, condVecCP_eq]

omit [CharZero K] [Inhabited W] in
/-- The places at infinity's caches, in `condInfP`'s order. -/
def cachesInfP (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) (M dδ : ℕ) : List (PlCacheP K W) :=
  (s.inf.places.zip m.inf).map fun wm => mkPlCacheP C.atInf wm.1 (((M : ℤ) - dδ + wm.2).toNat)

omit [CharZero K] [Inhabited W] in
lemma condInfP_eq_C (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) (M dδ : ℕ) (u : List (Poly K)) :
    condInfP C s m M dδ u = (cachesInfP C s m M dδ).flatMap fun pc => condVecCP C.atInf pc (uStarP C.n M u) := by
  simp only [condInfP, cachesInfP, List.flatMap_map, condVecCP_eq]

omit [CharZero K] [Inhabited W] in
/-- `prinOfP` with each place's data computed once for all the unknowns. -/
def prinOfPF (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (PCert K) :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => M2.clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let M := boundPrinP n δ.natDegree m
  let us := unkP n M
  let cF := cachesFinP C s m
  let cI := cachesInfP C s m M δ.natDegree
  let col : ℕ × ℕ → List K := fun c =>
    (cF.flatMap fun pc => condVecCP C pc (M2.monoUK n c.1 c.2)) ++
      cI.flatMap fun pc => condVecCP C.atInf pc (uStarP C.n M (M2.monoUK n c.1 c.2))
  let rows := (col (0, 0)).length
  let cols : List (List K) := us.map col
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := M2.combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOfP C u δ δ' (boundPrinP n δ'.natDegree (M1.negM m)) with
    | none => none
    | some u' =>
      let pc : PCert K := ⟨u, aexp, u', aexp'⟩
      if Risch.GC.K.checkPrinRest C (powBK n) (mcPowP C) s m (M2.zeroOnK s) pc then some pc else none

/-- **`prinOfP = prinOfPF`** (ADR 0062 §2.29.23 (e); compiled code only). -/
@[csimp] theorem prinOfP_eq_F : @prinOfP = @prinOfPF := by
  funext K _ _ W C s m
  have h1 : @M2.condAllK K _ _ W = fun C s m u => (cachesFinP C s m).flatMap fun pc => condVecCP C pc u := by
    funext C s m u; exact condAllK_eq_C C s m u
  have h2 : @condInfP K _ _ W = fun C s m M dδ u =>
      (cachesInfP C s m M dδ).flatMap fun pc => condVecCP C.atInf pc (uStarP C.n M u) := by
    funext C s m M dδ u; exact condInfP_eq_C C s m M dδ u
  unfold prinOfP
  rw [h1, h2]
  rfl

end Risch.AlgC.M4.P6
