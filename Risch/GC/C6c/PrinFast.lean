import Risch.GC.C6c.PrinLin
import Risch.AlgC.M4.P6.PrinColP
import Risch.GC.C2.YCoords

/-!
# class C speed-up D2 (made for the old ℚ run, removed in ADR 0065 §28.59) (the lead, 2026-12-21): `prinOfC`'s columns by a recurrence in `x` (compiled code only)

`prinOfC`'s column of the unknown `xˡ·Bⱼ` reads, at every place, the first coefficients of that element's numerator
series, `Σᵢ (xˡ·denExceptⱼ·Bⱼ,ᵢ)(x(t))·y(t)ⁱ = x(t)ˡ·Eⱼ(t)`, where `Eⱼ` is the series of `Bⱼ` itself
(`numPolyL` is linear, `lget_numPolyL_foldl`). `prinOfCF` builds, per place and per `j`, the table
`x(t)ˡ·Eⱼ(t)`, `l ≤ M − δⱼ`: `Eⱼ` once (`elemSeries` on `monoUK n j 0`), each further entry the previous one times
`x(t) = α + c·tᵉ` (`mulXP`, two terms), instead of a full series product per unknown. At a place at infinity the
unknown `xˡ·Bⱼ` is read on `Bi` through `uStarC`, which sends it to `x^{M−δⱼ−l}·Biⱼ` (`uStarC_monoUK`): entry
`M − δⱼ − l` of the table on `C.atInf`, `Bi`.

Entries agree with the old series modulo `μ` (both approximate `x(t)ˡ·Eⱼ` in `K(θ)⟦t⟧`), and `resCoords` reads
only the residue mod `μ`. That needs `μ` monic (CompPoly's `%` scales by the leading coefficient), so a place whose
`μ` is not monic keeps the old column: `prinOfC = prinOfCF` on every input (`prinOfC_eq_F`), over any field.
Genus-0 version: `Risch/AlgC/M4/P6/PrinColP.lean` (`prinOfP_eq_G`), whose table and series lemmas this reuses.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c

open CompPoly Risch Risch.GC Risch.GC.K Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.AlgC.M4.P6 (mulXP iterArr approx_iter lget_iter_ge iterArr_spec nred_eq_of_ev'
  cfApproxElemNum cfApproxCongr cfLgetMR cfTpRecipCoeff)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] {W : Type}

/-! ### The tables -/

/-- The truncation `condVecB` uses at `w`. -/
abbrev truncPF (w : Risch.GC.K.PlaceWK K W) : ℕ := max (w.M + 1) (w.ys.length + 1)

/-- The base series of `Bⱼ` at `w`, `t`-truncated as a list of length `truncPF w`. -/
def basePF (D : Curve K) (B : OrderBasis K) (w : Risch.GC.K.PlaceWK K W) (j : ℕ) : List (Poly K) :=
  let E := (w.elemSeries D B (truncPF w) (monoUK D.n j 0)).1
  (List.range (truncPF w)).map fun i => lget E i

/-- The table at `w`: for `j < n`, the entries `x(t)ˡ·Eⱼ(t)`, `l ≤ J j`. -/
def tabPF (D : Curve K) (B : OrderBasis K) (w : Risch.GC.K.PlaceWK K W) (J : ℕ → ℕ) : Array (Array (List (Poly K))) :=
  ((List.range D.n).map fun j => iterArr (mulXP w (truncPF w)) (basePF D B w j) (J j)).toArray

/-- The table at `w` only where conditions are read (`t > 0`); empty otherwise. A place with `t = 0` reads nothing,
and the original column computes no series there (its coefficients are never forced); building a table there anyway
cost more than all the columns it replaced (entry 131, 2026-12-22). -/
def tabIfPF (D : Curve K) (B : OrderBasis K) (w : Risch.GC.K.PlaceWK K W) (t : ℕ) (J : ℕ → ℕ) :
    Array (Array (List (Poly K))) :=
  if t = 0 then #[] else tabPF D B w J

/-- The conditions read from a series: the residue coordinates of its first `t` coefficients. -/
def condOfSPF (w : Risch.GC.K.PlaceWK K W) (t : ℕ) (E : List (Poly K)) : List K :=
  (List.range t).flatMap fun k => resCoords w.μ (lget E k)

/-- The column of `xˡ·Bⱼ` at a place, from the table when `μ` is monic and `(j, l)` is in range, else as before
(`condVecB` on `D`, `B` of `u l`: `monoUK n j l` at a finite place, its `uStarC` image at infinity). -/
def colTabPF (D : Curve K) (B : OrderBasis K) (w : Risch.GC.K.PlaceWK K W) (t : ℕ) (J : ℕ → ℕ)
    (tab : Array (Array (List (Poly K)))) (j r : ℕ) (old : List (Poly K)) : List K :=
  if 0 < t ∧ w.μ.leadingCoeff = 1 ∧ j < D.n ∧ r ≤ J j then condOfSPF w t ((tab.getD j #[]).getD r [])
  else condVecB D B w t old

/-! ### `prinOfC` with its columns as a parameter -/

/-- `prinOfC`'s body with the column map `colG M dδ` as a parameter (a proof device). -/
def prinCorePF (C : Curve K) (mc : MaxCert K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (B : OrderBasis K) (colG : ℕ → ℕ → ℕ × ℕ → List K) : Option (PCert K) :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => M2.clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let M := boundC δ.natDegree m
  let us := unkC n M δs
  let col : ℕ × ℕ → List K := colG M δ.natDegree
  let rows := (col (0, 0)).length
  let cols : List (List K) := us.map col
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (Risch.Linear.kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := M2.combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOfC C mc u δ δ' (unkC n (boundC δ'.natDegree (M1.negM m)) δs) with
    | none => none
    | some u' =>
      let pc : PCert K := ⟨u, aexp, u', aexp'⟩
      if Risch.GC.K.checkPrinRest C B mc s m (M2.zeroOnK s) pc then some pc else none

/-- The finite places with their truncation `t` (from `finBand`, independent of the element) and table. -/
def finsPF (C : Curve K) (B : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) (M : ℕ) :
    List (Risch.GC.K.PlaceWK K W × ℕ × Array (Array (List (Poly K)))) :=
  (s.fins.zip m.fin).flatMap fun fd => (fd.1.places.zip fd.2).map fun wd =>
    (wd.1, (Risch.GC.K.finBand C B (deltaC s m) wd.1 (-wd.2) []).1.toNat,
      tabIfPF C B wd.1 (Risch.GC.K.finBand C B (deltaC s m) wd.1 (-wd.2) []).1.toNat
        fun j => ((M : ℤ) - δs.getD j 0).toNat)

/-- The places at infinity (on `C.atInf`, `Bi`) with their truncation and table. -/
def infsPF (C : Curve K) (Bi : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) (M dδ : ℕ) :
    List (Risch.GC.K.PlaceWK K W × ℕ × Array (Array (List (Poly K)))) :=
  (s.inf.places.zip m.inf).map fun wm =>
    (wm.1, (((sord wm.1.μ (truncPF wm.1) (wm.1.elemSeries C.atInf Bi (truncPF wm.1) []).2 : ℕ) : ℤ) +
        ((wm.1.e : ℤ) * ((M : ℤ) - dδ) + wm.2)).toNat,
      tabIfPF C.atInf Bi wm.1 (((sord wm.1.μ (truncPF wm.1) (wm.1.elemSeries C.atInf Bi (truncPF wm.1) []).2 : ℕ) : ℤ) +
        ((wm.1.e : ℤ) * ((M : ℤ) - dδ) + wm.2)).toNat fun j => ((M : ℤ) - δs.getD j 0).toNat)

/-- The fast column of `xˡ·Bⱼ`, from the places' tables `F` (finite) and `I` (at infinity). -/
def colFromPF (C : Curve K) (B Bi : OrderBasis K) (δs : List ℤ) (M : ℕ)
    (F I : List (Risch.GC.K.PlaceWK K W × ℕ × Array (Array (List (Poly K))))) (c : ℕ × ℕ) : List K :=
  let J : ℕ → ℕ := fun j => ((M : ℤ) - δs.getD j 0).toNat
  (F.flatMap fun p => colTabPF C B p.1 p.2.1 J p.2.2 c.1 c.2 (monoUK C.n c.1 c.2)) ++
    I.flatMap fun p =>
      if c.2 ≤ J c.1 then colTabPF C.atInf Bi p.1 p.2.1 J p.2.2 c.1 (J c.1 - c.2) (uStarC C.n M δs (monoUK C.n c.1 c.2))
      else condVecB C.atInf Bi p.1 p.2.1 (uStarC C.n M δs (monoUK C.n c.1 c.2))

/-- The fast column of `xˡ·Bⱼ` (the tables built in place; `prinOfCF` builds them once, before its columns). -/
def colFastPF (C : Curve K) (B Bi : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) (M dδ : ℕ)
    (c : ℕ × ℕ) : List K :=
  colFromPF C B Bi δs M (finsPF C B δs s m M) (infsPF C Bi δs s m M dδ) c

/-- **`prinOfCF`**: `prinOfC` with each place's table built once (`finsPF`, `infsPF`: `tabPF`), before the columns,
each column read from them (`colFromPF`). Its body is `prinCorePF`'s with those tables let-bound outside the column
map, so the compiled code builds them once per call, not once per unknown. -/
def prinOfCF (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δs : List ℤ)
    (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (PCert K) :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => M2.clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let M := boundC δ.natDegree m
  let us := unkC n M δs
  let F := finsPF C B δs s m M
  let I := infsPF C Bi δs s m M δ.natDegree
  let col : ℕ × ℕ → List K := fun c => colFromPF C B Bi δs M F I c
  let rows := (col (0, 0)).length
  let cols : List (List K) := us.map col
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (Risch.Linear.kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := M2.combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOfC C mc u δ δ' (unkC n (boundC δ'.natDegree (M1.negM m)) δs) with
    | none => none
    | some u' =>
      let pc : PCert K := ⟨u, aexp, u', aexp'⟩
      if Risch.GC.K.checkPrinRest C B mc s m (M2.zeroOnK s) pc then some pc else none

/-! ### Correctness -/

lemma lget_numPolyL_monoUK (B : OrderBasis K) (n j l i : ℕ) (hj : j < n) :
    tp (lget (numPolyL B n (monoUK n j l)) i) = X ^ l * tp (lget (numPolyL B n (monoUK n j 0)) i) := by
  rw [numPolyL, numPolyL, Risch.GC.C2.lget_numPolyL_foldl, Risch.GC.C2.lget_numPolyL_foldl]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
  · rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
      M2.lget_monoUK _ _ _ _ hj, M2.lget_monoUK _ _ _ _ hj]
    simp only [↓reduceIte, pow_zero, one_mul, mul_assoc]
  · intro k hk hkj
    rw [CPolynomial.toPoly_injective.eq_iff.symm]
    rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, M2.lget_monoUK _ _ _ _ (Finset.mem_range.1 hk)]
    simp [hkj, CPolynomial.toPoly_zero]
  · intro h; exact absurd (Finset.mem_range.2 hj) h
  · intro k hk hkj
    rw [CPolynomial.toPoly_injective.eq_iff.symm]
    rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, M2.lget_monoUK _ _ _ _ (Finset.mem_range.1 hk)]
    simp [hkj, CPolynomial.toPoly_zero]
  · intro h; exact absurd (Finset.mem_range.2 hj) h

/-- `uStarC` sends `xˡ·eⱼ` to `x^{dⱼ−l}·eⱼ`, `dⱼ = (M − δⱼ)⁺`, for `l ≤ dⱼ`. -/
lemma uStarC_monoUK (n M : ℕ) (δs : List ℤ) (j l : ℕ) (hl : l ≤ ((M : ℤ) - δs.getD j 0).toNat) :
    uStarC n M δs (monoUK (K := K) n j l) = monoUK n j (((M : ℤ) - δs.getD j 0).toNat - l) := by
  apply List.ext_getElem (by simp [uStarC, M2.monoUK])
  intro i hi hi2
  have hi' : i < n := by simpa [uStarC] using hi
  rw [← List.getD_eq_getElem _ (0 : Poly K) hi, ← List.getD_eq_getElem _ (0 : Poly K) hi2]
  apply CPolynomial.toPoly_injective
  rw [show (uStarC n M δs (monoUK (K := K) n j l)).getD i 0 = lget (uStarC n M δs (monoUK (K := K) n j l)) i from rfl,
    show (monoUK (K := K) n j (((M : ℤ) - δs.getD j 0).toNat - l)).getD i 0 =
      lget (monoUK (K := K) n j (((M : ℤ) - δs.getD j 0).toNat - l)) i from rfl,
    uStarC, cfLgetMR _ hi']
  ext k
  rw [cfTpRecipCoeff, M2.lget_monoUK _ _ _ _ hi', M2.lget_monoUK _ _ _ _ hi']
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    split_ifs <;> simp only [Polynomial.coeff_X_pow] <;> split_ifs <;> first | rfl | omega
  · simp [hij]

/-- **The core.** For `μ` monic and `j < n`, the table's entry `l ≤ J j` gives `condVecB`'s conditions for
`monoUK n j l`. -/
lemma condOfSPF_tab (D : Curve K) (B : OrderBasis K) (w : Risch.GC.K.PlaceWK K W) (t : ℕ) (J : ℕ → ℕ) (j l : ℕ)
    (hμ : (tp w.μ).Monic) (hj : j < D.n) (hl : l ≤ J j) :
    condOfSPF w t (((tabPF D B w J).getD j #[]).getD l []) = condVecB D B w t (monoUK D.n j l) := by
  set T := truncPF w with hT
  have htab : ((tabPF D B w J).getD j #[]).getD l [] = (mulXP w T)^[l] (basePF D B w j) := by
    rw [tabPF, array_getD_toArray' ((List.range D.n).map _) j #[],
      Risch.AlgC.M4.P6.getD_map_range _ _ _ _ hj]
    exact iterArr_spec _ _ _ _ _ hl
  rw [htab]
  have hY : ∀ i < T, Risch.GC.K.ev w.μ (lget w.ys i) = PowerSeries.coeff i (Risch.GC.K.yPS w) := fun i _ => by
    rw [Risch.GC.K.yPS, PowerSeries.coeff_mk]
  -- the base series approximates `Eⱼ`, so the `l`-th iterate approximates `x(t)ˡ·Eⱼ`
  have hB := cfApproxElemNum D B hμ T hY (monoUK D.n j 0)
  have hb : Risch.GC.K.Approx w.μ T (basePF D B w j) _ := cfApproxCongr (fun i hi => cfLgetMR _ hi) hB
  have hE := approx_iter w hμ T hb l
  -- the old column's series approximates the same `x(t)ˡ·Eⱼ`
  have hN := cfApproxElemNum D B hμ T hY (monoUK D.n j l)
  have hsum : (∑ i ∈ Finset.range D.n, Polynomial.aeval (Risch.GC.K.xPS w)
      (tp (lget (numPolyL B D.n (monoUK D.n j l)) i)) * Risch.GC.K.yPS w ^ i) =
      Risch.GC.K.xPS w ^ l * ∑ i ∈ Finset.range D.n, Polynomial.aeval (Risch.GC.K.xPS w)
        (tp (lget (numPolyL B D.n (monoUK D.n j 0)) i)) * Risch.GC.K.yPS w ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lget_numPolyL_monoUK B _ _ _ _ hj, map_mul, Polynomial.aeval_X_pow, mul_assoc]
  rw [hsum] at hN
  simp only [condOfSPF, condVecB]
  refine congrArg (fun f => List.flatMap f (List.range t)) (funext fun i => ?_)
  by_cases hi : i < T
  · rw [resCoords, resCoords, nred_eq_of_ev' hμ ((hE i hi).trans (hN i hi).symm)]
  · have h1 : lget ((mulXP w T)^[l] (basePF D B w j)) i = 0 := lget_iter_ge w T _ l (by omega)
    have h2 : lget (w.elemSeries D B T (monoUK D.n j l)).1 i = 0 := by
      rw [Risch.AlgC.M4.P6.cfElemSeries_eq]
      exact Risch.AlgC.M4.P6.lget_foldl_sadd_ge T _ _ (fun j _ => rfl) (by omega)
    rw [h1, h2]

lemma colTabPF_eq (D : Curve K) (B : OrderBasis K) (w : Risch.GC.K.PlaceWK K W) (t : ℕ) (J : ℕ → ℕ) (j l : ℕ) :
    colTabPF D B w t J (tabIfPF D B w t J) j l (monoUK D.n j l) = condVecB D B w t (monoUK D.n j l) := by
  unfold colTabPF
  split_ifs with h
  · simp only [tabIfPF, Nat.pos_iff_ne_zero.mp h.1, ↓reduceIte]
    exact condOfSPF_tab D B w t J j l (Risch.AlgC.M4.P6.monic_of_lc h.2.1) h.2.2.1 h.2.2.2
  · rfl

lemma colTabPF_inf_eq (D : Curve K) (B : OrderBasis K) (w : Risch.GC.K.PlaceWK K W) (t n M : ℕ) (δs : List ℤ)
    (hn : D.n = n) (j l : ℕ) (hl : l ≤ ((M : ℤ) - δs.getD j 0).toNat) :
    colTabPF D B w t (fun j => ((M : ℤ) - δs.getD j 0).toNat) (tabIfPF D B w t fun j => ((M : ℤ) - δs.getD j 0).toNat) j
        (((M : ℤ) - δs.getD j 0).toNat - l) (uStarC n M δs (monoUK n j l)) =
      condVecB D B w t (uStarC n M δs (monoUK n j l)) := by
  unfold colTabPF
  split_ifs with h
  · subst hn
    simp only [tabIfPF, Nat.pos_iff_ne_zero.mp h.1, ↓reduceIte]
    rw [uStarC_monoUK _ _ _ _ _ hl]
    exact condOfSPF_tab D B w t _ j _ (Risch.AlgC.M4.P6.monic_of_lc h.2.1) h.2.2.1 h.2.2.2
  · rfl

/-- The fast column is the old one. -/
lemma colFastPF_eq (C : Curve K) (B Bi : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (M dδ : ℕ) (c : ℕ × ℕ) :
    colFastPF C B Bi δs s m M dδ c =
      condAllC C B s m (deltaC s m) (monoUK C.n c.1 c.2) ++ condInfC C Bi δs s m M dδ (monoUK C.n c.1 c.2) := by
  unfold colFastPF colFromPF finsPF infsPF condAllC condInfC
  dsimp only
  rw [List.flatMap_assoc, List.flatMap_map]
  congr 1
  · refine List.flatMap_congr fun fd _ => ?_
    rw [List.flatMap_map]
    refine List.flatMap_congr fun wd _ => ?_
    exact colTabPF_eq C B wd.1 _ _ c.1 c.2
  · refine List.flatMap_congr fun wm _ => ?_
    split_ifs with hl
    · exact colTabPF_inf_eq C.atInf Bi wm.1 _ C.n M δs rfl c.1 c.2 hl
    · rfl

/-- **`prinOfC = prinOfCF`** (class C speed-up D2; compiled code only). -/
@[csimp] theorem prinOfC_eq_F : @prinOfC = @prinOfCF := by
  funext K _ _ W C B mc Bi δs s m
  have h1 : prinOfC C B mc Bi δs s m = prinCorePF C mc δs s m B fun M dδ c =>
      condAllC C B s m (deltaC s m) (monoUK C.n c.1 c.2) ++ condInfC C Bi δs s m M dδ (monoUK C.n c.1 c.2) := rfl
  have h2 : prinOfCF C B mc Bi δs s m = prinCorePF C mc δs s m B fun M dδ c => colFastPF C B Bi δs s m M dδ c := rfl
  rw [h1, h2]
  congr 1
  funext M dδ c
  exact (colFastPF_eq C B Bi δs s m M dδ c).symm

end Risch.GC.C6c
