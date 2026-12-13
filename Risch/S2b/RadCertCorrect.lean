import Risch.S2b.GensCorrect
import Risch.S2b.CanonFree

/-!
# N1-S4: the radical certificate's completeness

`radCert_check_ok`: on a ledger split by `splitLedger` (its `SplitSpec`), under the scope's facts
(`CheckHyps`: entries indexed by position, no absolute log entries, `RadFlatRun` (ii) and (iii)),
the certificate `gensOf` builds passes `RadCert.check`. The freeness clauses go through the converse
(`freeOfVar_canonRep_of_mem`, R1).
-/
namespace Risch.S2b.RadDyn
open Risch Risch.FF Risch.TB Risch.S2

variable {m : ℕ}

/-! ## Reindexing: sums over ledger positions of a function supported on distinct positions -/

/-- `findIdx?` on distinct positions finds the index of its element. -/
theorem findIdx?_nodup {L : List ℕ} (hL : L.Nodup) {j : ℕ} (hj : j < L.length) :
    L.findIdx? (· == L[j]) = some j := by
  induction L generalizing j with
  | nil => simp at hj
  | cons a L ih =>
    rw [List.findIdx?_cons]
    cases j with
    | zero => simp
    | succ j =>
      have hj' : j < L.length := by simpa using hj
      have hne : a ≠ L[j] := fun h => (List.nodup_cons.mp hL).1 (h ▸ List.getElem_mem hj')
      simp only [List.getElem_cons_succ, beq_iff_eq, hne, if_false, ih (List.nodup_cons.mp hL).2 hj',
        Option.map_some]

theorem findIdx?_none {L : List ℕ} {p : ℕ} (hp : p ∉ L) : L.findIdx? (· == p) = none := by
  rw [List.findIdx?_eq_none_iff]
  intro x hx
  simp only [beq_eq_false_iff_ne, ne_eq]
  exact fun h => hp (h ▸ hx)

/-- **Reindexing.** For distinct positions `L` below `n`, a function given by `L`'s indices: the sum
over the positions `< n` is the sum over `L`. -/
theorem sum_positions (n : ℕ) (L : List ℕ) (hL : L.Nodup) (hlt : ∀ p ∈ L, p < n)
    (h : ℕ → FQ m) :
    ((List.range n).map fun p => ((L.findIdx? (· == p)).map h).getD 0).sum =
      ((List.range L.length).map h).sum := by
  classical
  erw [← List.sum_toFinset _ List.nodup_range, ← List.sum_toFinset _ List.nodup_range]
  rw [List.toFinset_range, List.toFinset_range]
  have hsub : L.toFinset ⊆ Finset.range n := fun p hp => Finset.mem_range.mpr (hlt p (List.mem_toFinset.mp hp))
  rw [← Finset.sum_subset hsub (fun p _ hp => by
    rw [findIdx?_none (fun h' => hp (List.mem_toFinset.mpr h'))]; rfl)]
  have himg : L.toFinset = (Finset.range L.length).image fun j => L.getD j 0 := by
    ext p
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      exact ⟨j, hj, List.getD_eq_getElem _ _ hj⟩
    · rintro ⟨j, hj, rfl⟩
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  rw [himg, Finset.sum_image (fun i hi j hj hij => by
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij
    exact (List.Nodup.getElem_inj_iff hL).mp hij)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [List.getD_eq_getElem _ _ hj, findIdx?_nodup hL hj]; rfl

/-! ## Coordinates -/

theorem coord_of_mem {r : List (ℕ × ℚ)} (hr : (r.map (·.1)).Nodup) {x : ℕ × ℚ} (hx : x ∈ r) :
    coord r x.1 = x.2 := by
  unfold coord
  induction r with
  | nil => simp at hx
  | cons y r ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hr
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp
    · have hne : (y.1 == x.1) = false := by
        simpa using fun h => hr.1 ⟨x, hx', h.symm⟩
      rw [List.find?_cons, hne]
      exact ih hr.2 hx'

theorem coord_of_not_mem {r : List (ℕ × ℚ)} {b : ℕ} (hb : b ∉ r.map (·.1)) : coord r b = 0 := by
  unfold coord
  rw [List.find?_eq_none.mpr (fun x hx h => hb (List.mem_map.mpr ⟨x, hx, by simpa using h⟩))]
  rfl

/-- **A dependent's combination, over the free entries.** -/
theorem sum_coords (r : List (ℕ × ℚ)) (free : List ℕ)
    (hr : (r.map (·.1)).Nodup) (hf : free.Nodup) (hsub : ∀ x ∈ r, x.1 ∈ free) (f : ℕ → FQ m) :
    (r.map fun x => (x.2 : FQ m) * f x.1).sum =
      ((List.range free.length).map fun i => (coord r (free.getD i 0) : FQ m) * f (free.getD i 0)).sum := by
  classical
  have h1 : (r.map fun x => (x.2 : FQ m) * f x.1) = (r.map (·.1)).map fun b => (coord r b : FQ m) * f b := by
    rw [List.map_map]
    exact List.map_congr_left fun x hx => by simp [coord_of_mem hr hx]
  rw [h1]
  erw [← List.sum_toFinset _ hr, ← List.sum_toFinset _ List.nodup_range]
  rw [List.toFinset_range]
  have hsub' : (r.map (·.1)).toFinset ⊆ free.toFinset := fun b hb => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    exact List.mem_toFinset.mpr (hsub x hx)
  rw [Finset.sum_subset hsub' (fun b _ hb => by
    rw [coord_of_not_mem (fun h => hb (List.mem_toFinset.mpr h)), Rat.cast_zero, zero_mul])]
  have himg : free.toFinset = (Finset.range free.length).image fun i => free.getD i 0 := by
    ext b
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩
    · rintro ⟨i, hi, rfl⟩
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  rw [himg, Finset.sum_image (fun i hi j hj hij => by
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij
    exact (List.Nodup.getElem_inj_iff hf).mp hij)]

/-! ## `mapM` and `toInt?` -/

theorem mapM_some_spec {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys →
      ys.length = l.length ∧ ∀ i (h1 : i < l.length) (h2 : i < ys.length), f l[i] = some ys[i]
  | [], ys, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simp
  | x :: l, ys, h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    obtain ⟨hl, hi⟩ := mapM_some_spec f l ys' hys'
    refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
    cases i with
    | zero => simpa using hy
    | succ i => simpa using hi i (by simpa using h1) (by simpa using h2)

theorem toInt?_sound {q : ℚ} {z : ℤ} (h : toInt? q = some z) : (z : ℚ) = q := by
  unfold toInt? at h
  split_ifs at h with hd
  · simp only [Option.some.injEq] at h; subst h
    exact (Rat.den_eq_one_iff q).mp hd

/-! ## `gensOf`'s body, named -/

section Named
variable (Lg : List (LedgerE (FQ m))) (free : List ℕ) (deps : List (ℕ × List (ℕ × ℚ)))

def SUW : Mat × Mat × Mat := smith (Mq free deps) deps.length free.length
def dsL : List ℕ := (List.range deps.length).map fun t =>
  Nq deps / Nat.gcd (Nq deps) ((SUW free deps).1.at t t).natAbs
def gtsL : List ℕ := (List.range deps.length).filter fun t => 2 ≤ (dsL free deps).getD t 1
def ordsL : List ℕ := deps.map fun d => denLcm (d.2.map (·.2))
def usOfL (t : ℕ) : List ℕ := (List.range deps.length).map fun j =>
  ((SUW free deps).2.1.at t j % ((ordsL deps).getD j 1 : ℤ)).toNat
def qOfL (t : ℕ) : List ℚ := free.map fun b =>
  ((usOfL free deps t).zip deps).foldl (fun acc ud => acc + (ud.1 : ℚ) * coord ud.2.2 b) 0
def genF (t : ℕ) : Option RadGen := do
  let us := (List.range Lg.length).map fun p =>
    match deps.findIdx? (·.1 == p) with
    | some j => (usOfL free deps t).getD j 0
    | none => 0
  let nsF ← (qOfL free deps t).mapM fun q => toInt? (((dsL free deps).getD t 1 : ℚ) * q)
  let ns := (List.range Lg.length).map fun p =>
    match free.findIdx? (· == p) with
    | some b => nsF.getD b 0
    | none => 0
  pure (⟨us, (dsL free deps).getD t 1, ns⟩ : RadGen)
def derF (j : ℕ) : Option RadDer := do
  let d := deps.getD j (0, [])
  let cs := (gtsL free deps).map fun t => ((SUW free deps).2.2.at j t % ((dsL free deps).getD t 1 : ℤ)).toNat
  let msF ← (List.range free.length).mapM fun bi =>
    toInt? (coord d.2 (free.getD bi 0) -
      (cs.zip (gtsL free deps)).foldl (fun acc ct => acc + (ct.1 : ℚ) * (qOfL free deps ct.2).getD bi 0) 0)
  let ms := (List.range Lg.length).map fun p =>
    match free.findIdx? (· == p) with
    | some b => msF.getD b 0
    | none => 0
  pure (⟨(Lg.getD d.1 (.expK 0 0)).idx, cs, ms⟩ : RadDer)

theorem gensOf_eq : gensOf Lg free deps = (do
    let gens ← (gtsL free deps).mapM (genF Lg free deps)
    let ders ← (List.range deps.length).mapM (derF Lg free deps)
    pure (gens, ders)) := rfl

end Named

/-! ## Ledger folds as sums over positions -/

theorem zip_foldr_eq_sum {R : Type} [CommRing R] (Lg : List (LedgerE (FQ m))) (g : LedgerE (FQ m) → R)
    (f : ℕ → R) :
    (Lg.zip ((List.range Lg.length).map f)).foldr (fun eu acc => eu.2 * g eu.1 + acc) 0 =
      ((List.range Lg.length).map fun p => f p * g (Lg.getD p (.expK 0 0))).sum := by
  suffices ∀ (k : ℕ) (l : List (LedgerE (FQ m))),
      (l.zip ((List.range l.length).map fun i => f (k + i))).foldr (fun eu acc => eu.2 * g eu.1 + acc) 0 =
      ((List.range l.length).map fun i => f (k + i) * g (l.getD i (.expK 0 0))).sum by
    simpa using this 0 Lg
  intro k l
  induction l generalizing k with
  | nil => simp
  | cons e l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.zip_cons_cons, List.foldr_cons,
      List.map_cons, List.sum_cons, List.map_map, List.map_map]
    have := ih (k + 1)
    simp only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1] at this ⊢
    rw [this]
    simp [Nat.add_comm]

/-- A summand selected by `findIdx?`, moved inside. -/
theorem findIdx_mul {R : Type} [CommRing R] (L : List ℕ) (u : ℕ → R) (g : ℕ → R) (p : ℕ) :
    ((L.findIdx? (· == p)).map u).getD 0 * g p =
      ((L.findIdx? (· == p)).map fun j => u j * g (L.getD j 0)).getD 0 := by
  cases h : L.findIdx? (· == p) with
  | none => simp
  | some j =>
    simp only [Option.map_some, Option.getD_some]
    obtain ⟨hj, hjp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    simp only [beq_iff_eq] at hjp
    rw [List.getD_eq_getElem _ _ hj, hjp]

/-! ## The dependents' exponents over the free entries -/

theorem dep_a (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) {free : List ℕ}
    {deps : List (ℕ × List (ℕ × ℚ))} (hs : SplitSpec σ Lg Lg.length (free, deps)) {j : ℕ}
    (hj : j < deps.length) :
    (Lg.getD ((deps.map (·.1)).getD j 0) (.expK 0 0)).a σ =
      ((List.range free.length).map fun i =>
        (Rq free deps j i : FQ m) * (Lg.getD (free.getD i 0) (.expK 0 0)).a σ).sum := by
  have hd : deps[j] ∈ deps := List.getElem_mem hj
  obtain ⟨jj, a, hLg, ha⟩ := hs.dep_exp _ hd
  have hp : (deps.map (·.1)).getD j 0 = deps[j].1 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  rw [hp, List.getD_eq_getElem?_getD, hLg]
  show a = _
  rw [ha]
  have hf : free.Nodup := (List.nodup_append.mp hs.nodup).1
  refine (sum_coords deps[j].2 free (hs.dep_nodup _ hd) hf (hs.dep_free _ hd)
    (fun b => (Lg.getD b (.expK 0 0)).a σ)).trans ?_
  congr 1
  apply List.map_congr_left
  intro i _
  unfold Rq
  rw [List.getD_eq_getElem _ _ hj]

/-! ## A generator's exponent identity -/

theorem cast_opt_nat (o : Option ℕ) (u : ℕ → ℕ) :
    (((o.map u).getD 0 : ℕ) : FQ m) = (o.map fun j => (u j : FQ m)).getD 0 := by
  cases o <;> simp

theorem cast_opt_int (o : Option ℕ) (u : ℕ → ℤ) :
    (((o.map u).getD 0 : ℤ) : FQ m) = (o.map fun j => (u j : FQ m)).getD 0 := by
  cases o <;> simp

theorem sum_range_eq_finset (n : ℕ) (f : ℕ → FQ m) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  erw [← List.sum_toFinset _ List.nodup_range]; rw [List.toFinset_range]

theorem usOfL_getD (free : List ℕ) (deps : List (ℕ × List (ℕ × ℚ))) (t : ℕ) {j : ℕ}
    (hj : j < deps.length) : (usOfL free deps t).getD j 0 = usq deps (SUW free deps).2.1 t j := by
  unfold usOfL usq ordq ordsL
  rw [getD_map_range _ hj, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]

/-- **A generator's exponent identity:** `d_t·Σ_p us_p·a_p = Σ_p ns_p·a_p`. -/
theorem gen_identity (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) {free : List ℕ}
    {deps : List (ℕ × List (ℕ × ℚ))} (hs : SplitSpec σ Lg Lg.length (free, deps)) {t : ℕ}
    (ht : t < deps.length) (nsF : List ℤ)
    (hns : ∀ i < free.length, (nsF.getD i 0 : ℚ) =
      (dq deps ((SUW free deps).1.at t t) : ℚ) * qq free deps (SUW free deps).2.1 t i) :
    (dq deps ((SUW free deps).1.at t t) : FQ m) * ((List.range Lg.length).map fun p =>
      ((((deps.map (·.1)).findIdx? (· == p)).map fun j => (usOfL free deps t).getD j 0).getD 0 : FQ m) *
        (Lg.getD p (.expK 0 0)).a σ).sum =
    ((List.range Lg.length).map fun p =>
      (((free.findIdx? (· == p)).map fun b => nsF.getD b 0).getD 0 : FQ m) *
        (Lg.getD p (.expK 0 0)).a σ).sum := by
  have hf : free.Nodup := (List.nodup_append.mp hs.nodup).1
  have hdn : (deps.map (·.1)).Nodup := (List.nodup_append.mp hs.nodup).2.1
  simp only [cast_opt_nat, cast_opt_int]
  rw [List.map_congr_left (fun p _ => findIdx_mul (deps.map (·.1))
      (fun j => ((usOfL free deps t).getD j 0 : FQ m)) (fun p => (Lg.getD p (.expK 0 0)).a σ) p),
    List.map_congr_left (fun p _ => findIdx_mul free
      (fun b => ((nsF.getD b 0 : ℤ) : FQ m)) (fun p => (Lg.getD p (.expK 0 0)).a σ) p)]
  rw [sum_positions Lg.length (deps.map (·.1)) hdn (fun p hp => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp; exact hs.deps_lt d hd)
      (fun j => ((usOfL free deps t).getD j 0 : FQ m) *
        (Lg.getD ((deps.map (·.1)).getD j 0) (.expK 0 0)).a σ),
    sum_positions Lg.length free hf hs.free_lt
      (fun b => ((nsF.getD b 0 : ℤ) : FQ m) * (Lg.getD (free.getD b 0) (.expK 0 0)).a σ),
    List.length_map]
  rw [List.map_congr_left (fun j hj => by rw [dep_a σ Lg hs (List.mem_range.mp hj)])]
  simp only [sum_range_eq_finset]
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hcast : (nsF.getD i 0 : FQ m) = ((nsF.getD i 0 : ℚ) : FQ m) := by push_cast; rfl
  rw [hcast, hns i (Finset.mem_range.mp hi)]
  unfold qq
  rw [Fin.sum_univ_eq_sum_range (fun j => (usq deps (SUW free deps).2.1 t j : ℚ) * Rq free deps j i)]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [usOfL_getD free deps t (Finset.mem_range.mp hj)]
  ring

/-- **A generator's exponent over the free entries:** `Σ_p us_p·a_p = Σ_i q_{t,i}·a_{free i}`. -/
theorem expo_qq (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) {free : List ℕ}
    {deps : List (ℕ × List (ℕ × ℚ))} (hs : SplitSpec σ Lg Lg.length (free, deps)) (t : ℕ) :
    ((List.range Lg.length).map fun p =>
      ((((deps.map (·.1)).findIdx? (· == p)).map fun j => (usOfL free deps t).getD j 0).getD 0 : FQ m) *
        (Lg.getD p (.expK 0 0)).a σ).sum =
    ((List.range free.length).map fun i =>
      (qq free deps (SUW free deps).2.1 t i : FQ m) * (Lg.getD (free.getD i 0) (.expK 0 0)).a σ).sum := by
  have hdn : (deps.map (·.1)).Nodup := (List.nodup_append.mp hs.nodup).2.1
  simp only [cast_opt_nat]
  rw [List.map_congr_left (fun p _ => findIdx_mul (deps.map (·.1))
      (fun j => ((usOfL free deps t).getD j 0 : FQ m)) (fun p => (Lg.getD p (.expK 0 0)).a σ) p)]
  rw [sum_positions Lg.length (deps.map (·.1)) hdn (fun p hp => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp; exact hs.deps_lt d hd)
      (fun j => ((usOfL free deps t).getD j 0 : FQ m) *
        (Lg.getD ((deps.map (·.1)).getD j 0) (.expK 0 0)).a σ), List.length_map]
  rw [List.map_congr_left (fun j hj => by rw [dep_a σ Lg hs (List.mem_range.mp hj)])]
  simp only [sum_range_eq_finset]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold qq
  rw [Fin.sum_univ_eq_sum_range (fun j => (usq deps (SUW free deps).2.1 t j : ℚ) * Rq free deps j i)]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [usOfL_getD free deps t (Finset.mem_range.mp hj)]
  ring

theorem sum_list_eq_finset (L : List ℕ) (hL : L.Nodup) (f : ℕ → FQ m) :
    (L.map f).sum = ∑ t ∈ L.toFinset, f t := by
  erw [← List.sum_toFinset _ hL]

/-- **A derived symbol's exponent identity:** `a_j = Σ_{t ∈ gts} cs_t·Σ_i q_{t,i}·a_{free i} + Σ_p ms_p·a_p`. -/
theorem der_identity (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) {free : List ℕ}
    {deps : List (ℕ × List (ℕ × ℚ))} (hs : SplitSpec σ Lg Lg.length (free, deps)) {j : ℕ}
    (hj : j < deps.length) (cs : ℕ → ℕ) (msF : List ℤ)
    (hms : ∀ i < free.length, (msF.getD i 0 : ℚ) =
      Rq free deps j i - ((gtsL free deps).map fun t => (cs t : ℚ) * qq free deps (SUW free deps).2.1 t i).sum) :
    (Lg.getD ((deps.map (·.1)).getD j 0) (.expK 0 0)).a σ =
      ((gtsL free deps).map fun t => (cs t : FQ m) * ((List.range free.length).map fun i =>
        (qq free deps (SUW free deps).2.1 t i : FQ m) * (Lg.getD (free.getD i 0) (.expK 0 0)).a σ).sum).sum +
      ((List.range Lg.length).map fun p =>
        (((free.findIdx? (· == p)).map fun b => msF.getD b 0).getD 0 : FQ m) *
          (Lg.getD p (.expK 0 0)).a σ).sum := by
  have hf : free.Nodup := (List.nodup_append.mp hs.nodup).1
  have hg : (gtsL free deps).Nodup := List.Nodup.filter _ List.nodup_range
  simp only [cast_opt_int]
  rw [List.map_congr_left (fun p _ => findIdx_mul free
      (fun b => ((msF.getD b 0 : ℤ) : FQ m)) (fun p => (Lg.getD p (.expK 0 0)).a σ) p)]
  rw [sum_positions Lg.length free hf hs.free_lt
      (fun b => ((msF.getD b 0 : ℤ) : FQ m) * (Lg.getD (free.getD b 0) (.expK 0 0)).a σ)]
  rw [dep_a σ Lg hs hj]
  rw [sum_list_eq_finset _ hg]
  simp only [sum_range_eq_finset, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hcast : (msF.getD i 0 : FQ m) = ((msF.getD i 0 : ℚ) : FQ m) := by push_cast; rfl
  rw [hcast, hms i (Finset.mem_range.mp hi), ← List.sum_toFinset _ hg]
  push_cast
  rw [show (∑ t ∈ (gtsL free deps).toFinset, (cs t : FQ m) * ((qq free deps (SUW free deps).2.1 t i : FQ m) *
      (Lg.getD (free.getD i 0) (.expK 0 0)).a σ)) =
      (∑ t ∈ (gtsL free deps).toFinset, (cs t : FQ m) * (qq free deps (SUW free deps).2.1 t i : FQ m)) *
        (Lg.getD (free.getD i 0) (.expK 0 0)).a σ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ => by ring]
  ring

/-! ## `gensOf`'s output -/

theorem gensOf_out (Lg : List (LedgerE (FQ m))) (free : List ℕ) (deps : List (ℕ × List (ℕ × ℚ)))
    {gens : List RadGen} {ders : List RadDer} (h : gensOf Lg free deps = some (gens, ders)) :
    gens.length = (gtsL free deps).length ∧
    (∀ gi (h1 : gi < (gtsL free deps).length) (h2 : gi < gens.length),
      genF Lg free deps (gtsL free deps)[gi] = some gens[gi]) ∧
    ders.length = deps.length ∧
    (∀ j (h1 : j < deps.length) (h2 : j < ders.length), derF Lg free deps j = some ders[j]) := by
  rw [gensOf_eq] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨gs, hgs, ds', hds, rfl, rfl⟩ := h
  obtain ⟨l1, h1⟩ := mapM_some_spec _ _ _ hgs
  obtain ⟨l2, h2⟩ := mapM_some_spec _ _ _ hds
  refine ⟨l1, h1, by simpa using l2, fun j hj1 hj2 => ?_⟩
  have := h2 j (by simpa using hj1) hj2
  simpa using this

theorem genF_spec (Lg : List (LedgerE (FQ m))) (free : List ℕ) (deps : List (ℕ × List (ℕ × ℚ)))
    {t : ℕ} (ht : t < deps.length) {g : RadGen} (h : genF Lg free deps t = some g) :
    g.n = dq deps ((SUW free deps).1.at t t) ∧
    g.us = (List.range Lg.length).map (fun p =>
      (((deps.map (·.1)).findIdx? (· == p)).map fun j => (usOfL free deps t).getD j 0).getD 0) ∧
    ∃ nsF : List ℤ, nsF.length = free.length ∧
      (∀ i < free.length, (nsF.getD i 0 : ℚ) =
        (dq deps ((SUW free deps).1.at t t) : ℚ) * qq free deps (SUW free deps).2.1 t i) ∧
      g.ns = (List.range Lg.length).map (fun p =>
        ((free.findIdx? (· == p)).map fun b => nsF.getD b 0).getD 0) := by
  unfold genF at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨nsF, hns, rfl⟩ := h
  have hds : (dsL free deps).getD t 1 = dq deps ((SUW free deps).1.at t t) := by
    unfold dsL dq; rw [getD_map_range _ ht]
  obtain ⟨hl, hi⟩ := mapM_some_spec _ _ _ hns
  refine ⟨hds, List.map_congr_left fun p _ => ?_, nsF, by simpa [qOfL] using hl, fun i hi' => ?_,
    List.map_congr_left fun p _ => ?_⟩
  · have e : (deps.map (·.1)).findIdx? (· == p) = deps.findIdx? (·.1 == p) := by
      rw [List.findIdx?_map]; rfl
    rw [e]; split <;> (rename_i h; rw [h]; rfl)
  rotate_left
  · split <;> (rename_i h; rw [h]; rfl)
  have hiq : i < (qOfL free deps t).length := by simpa [qOfL] using hi'
  have e := hi i hiq (by rw [hl]; exact hiq)
  have v := toInt?_sound e
  rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hiq), v, hds]
  congr 1
  have q := qOf_eq free deps (SUW free deps).2.1 t ⟨i, hi'⟩
  simp only [List.getD_eq_getElem _ _ hi'] at q
  rw [← q]
  simp only [qOfL, List.getElem_map, usOfL, ordsL, SUW, Mq, Nq]

/-- The derived symbols' exponents `cs = W mod d_t`. -/
def csF (free : List ℕ) (deps : List (ℕ × List (ℕ × ℚ))) (j t : ℕ) : ℕ :=
  ((SUW free deps).2.2.at j t % ((dsL free deps).getD t 1 : ℤ)).toNat

theorem qOfL_getD (free : List ℕ) (deps : List (ℕ × List (ℕ × ℚ))) (t : ℕ) {i : ℕ}
    (hi : i < free.length) : (qOfL free deps t).getD i 0 = qq free deps (SUW free deps).2.1 t i := by
  have q := qOf_eq free deps (SUW free deps).2.1 t ⟨i, hi⟩
  simp only [List.getD_eq_getElem _ _ hi] at q
  rw [List.getD_eq_getElem _ _ (by simpa [qOfL] using hi), ← q]
  simp only [qOfL, List.getElem_map, usOfL, ordsL, SUW, Mq, Nq]

theorem derF_spec (Lg : List (LedgerE (FQ m))) (free : List ℕ) (deps : List (ℕ × List (ℕ × ℚ)))
    {j : ℕ} {d : RadDer} (h : derF Lg free deps j = some d) :
    d.j = (Lg.getD (deps.getD j (0, [])).1 (.expK 0 0)).idx ∧
    d.cs = (gtsL free deps).map (csF free deps j) ∧
    ∃ msF : List ℤ, msF.length = free.length ∧
      (∀ i < free.length, (msF.getD i 0 : ℚ) = Rq free deps j i -
        ((gtsL free deps).map fun t => (csF free deps j t : ℚ) * qq free deps (SUW free deps).2.1 t i).sum) ∧
      d.ms = (List.range Lg.length).map (fun p =>
        ((free.findIdx? (· == p)).map fun b => msF.getD b 0).getD 0) := by
  unfold derF at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨msF, hms, rfl⟩ := h
  obtain ⟨hl, hi⟩ := mapM_some_spec _ _ _ hms
  refine ⟨rfl, rfl, msF, by simpa using hl, fun i hi' => ?_, List.map_congr_left fun p _ => ?_⟩
  rotate_left
  · split <;> (rename_i h; rw [h]; rfl)
  have e := hi i (by simpa using hi') (by rw [hl]; simpa using hi')
  have v := toInt?_sound e
  rw [List.getD_eq_getElem _ _ (by rw [hl]; simpa using hi')]
  simp only [List.getElem_range] at v
  rw [v, foldl_add_eq, zero_add, zip_map_self, List.map_map]
  unfold Rq
  congr 2
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply]
  rw [qOfL_getD free deps t hi']
  rfl

/-! ## Freeness of the free factors -/

/-- A product whose nonzero exponents sit on entries with `b` in a subfield lies in it. -/
theorem freeMono_mem (σ : List (FQ m)) (K : Subfield (FQ m)) :
    ∀ (Lg : List (LedgerE (FQ m))) (zs : List ℤ), (∀ en ∈ Lg.zip zs, en.2 ≠ 0 → en.1.b σ ∈ K) →
      freeMono σ Lg zs ∈ K
  | [], _, _ => by simp [freeMono, K.one_mem]
  | _ :: _, [], _ => by simp [freeMono, K.one_mem]
  | e :: Lg, z :: zs, h => by
    have ih := freeMono_mem σ K Lg zs (fun en hen => h en (List.mem_cons_of_mem _ hen))
    unfold freeMono at ih ⊢
    rw [List.zip_cons_cons, List.foldr_cons]
    refine K.mul_mem ?_ ih
    by_cases hz : z = 0
    · subst hz; rw [zpow_zero]; exact K.one_mem
    · exact K.zpow_mem (h (e, z) List.mem_cons_self hz) z

/-- A nonzero coordinate's entry has `b` in the free subfield, by `RadFlatRun` (ii). -/
theorem b_mem_of_coord (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) {deps : List (ℕ × List (ℕ × ℚ))}
    (dep : List ℕ) (k : ℕ)
    (hii : ∀ d ∈ deps, ∀ ir ∈ d.2, ir.2 ≠ 0 → ∀ j ∈ dep,
      freeOfVar canonRep (symVar k j) ((Lg.getD ir.1 (.expK 0 0)).b σ) = true)
    {j : ℕ} (hj : j < deps.length) {b : ℕ} (hc : coord deps[j].2 b ≠ 0) :
    (Lg.getD b (.expK 0 0)).b σ ∈ FQ.otherSubD m (dep.map (symVar k)) := by
  unfold coord at hc
  cases hf : deps[j].2.find? (·.1 == b) with
  | none => rw [hf] at hc; exact absurd rfl hc
  | some ir =>
    rw [hf] at hc
    simp only [Option.map_some, Option.getD_some] at hc
    have hir := List.mem_of_find?_eq_some hf
    have hb : ir.1 = b := by simpa using List.find?_some hf
    refine freeOfVar_memOtherD canonRep _ fun v hv => ?_
    obtain ⟨jj, hjj, rfl⟩ := List.mem_map.mp hv
    rw [← hb]
    exact hii _ (List.getElem_mem hj) ir hir hc jj hjj

theorem Rq_ne_of_qq_ne (free : List ℕ) (deps : List (ℕ × List (ℕ × ℚ))) (U : Mat) {t i : ℕ}
    (h : qq free deps U t i ≠ 0) : ∃ j < deps.length, Rq free deps j i ≠ 0 := by
  unfold qq at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨j, j.isLt, fun h0 => hj (by rw [h0, mul_zero])⟩

/-- An entry of the zipped ledger, with its free index, when the coefficient is nonzero. -/
theorem zip_free_mem (Lg : List (LedgerE (FQ m))) (free : List ℕ) (F : ℕ → ℤ) {en : LedgerE (FQ m) × ℤ}
    (hen : en ∈ Lg.zip ((List.range Lg.length).map fun p =>
      match free.findIdx? (· == p) with | some b => F b | none => 0)) (hne : en.2 ≠ 0) :
    ∃ i < free.length, en.1 = Lg.getD (free.getD i 0) (.expK 0 0) ∧ F i ≠ 0 := by
  obtain ⟨p, hp1, hp2⟩ := List.mem_iff_getElem.mp hen
  simp only [List.length_zip, List.length_map, List.length_range, min_self] at hp1
  rw [List.getElem_zip] at hp2
  simp only [List.getElem_map, List.getElem_range] at hp2
  rw [← hp2] at hne ⊢
  simp only at hne ⊢
  cases hfi : free.findIdx? (· == p) with
  | none => rw [hfi] at hne; exact absurd rfl hne
  | some i =>
    rw [hfi] at hne
    obtain ⟨hi, hip, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfi
    simp only [beq_iff_eq] at hip
    refine ⟨i, hi, ?_, hne⟩
    rw [List.getD_eq_getElem _ _ hi, hip, List.getD_eq_getElem _ _ hp1]

/-! ## Folds with a cast -/

theorem zip_foldr_cast {α : Type} (c : α → FQ m) (Lg : List (LedgerE (FQ m))) (g : LedgerE (FQ m) → FQ m)
    (f : ℕ → α) :
    (Lg.zip ((List.range Lg.length).map f)).foldr (fun eu acc => c eu.2 * g eu.1 + acc) 0 =
      ((List.range Lg.length).map fun p => c (f p) * g (Lg.getD p (.expK 0 0))).sum := by
  suffices ∀ (k : ℕ) (l : List (LedgerE (FQ m))),
      (l.zip ((List.range l.length).map fun i => f (k + i))).foldr (fun eu acc => c eu.2 * g eu.1 + acc) 0 =
      ((List.range l.length).map fun i => c (f (k + i)) * g (l.getD i (.expK 0 0))).sum by
    simpa using this 0 Lg
  intro k l
  induction l generalizing k with
  | nil => simp
  | cons e l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.zip_cons_cons, List.foldr_cons,
      List.map_cons, List.sum_cons, List.map_map, List.map_map]
    have := ih (k + 1)
    simp only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1] at this ⊢
    rw [this]
    simp [Nat.add_comm]

/-- `gensOf`'s `match` on a dependent position, as an `Option`. -/
theorem match_deps_opt {α : Type} (deps : List (ℕ × List (ℕ × ℚ))) (p : ℕ) (u : ℕ → α) (z : α) :
    (match deps.findIdx? (·.1 == p) with | some j => u j | none => z) =
      (((deps.map (·.1)).findIdx? (· == p)).map u).getD z := by
  have e : (deps.map (·.1)).findIdx? (· == p) = deps.findIdx? (·.1 == p) := by
    rw [List.findIdx?_map]; rfl
  rw [e]
  cases deps.findIdx? (·.1 == p) <;> rfl

theorem match_free_opt {α : Type} (free : List ℕ) (p : ℕ) (u : ℕ → α) (z : α) :
    (match free.findIdx? (· == p) with | some j => u j | none => z) =
      ((free.findIdx? (· == p)).map u).getD z := by
  cases free.findIdx? (· == p) <;> rfl

/-! ## The generators' checks -/

/-- The scope's facts the checks need, on a ledger split as the run splits it. -/
structure CheckHyps (k : ℕ) (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (free : List ℕ)
    (deps : List (ℕ × List (ℕ × ℚ))) : Prop where
  spec : SplitSpec σ Lg Lg.length (free, deps)
  idx : ∀ p (hp : p < Lg.length), Lg[p].idx = p
  exact : ∀ e ∈ Lg, ∀ i c b, e ≠ .logK i c b true
  ii : ∀ d ∈ deps, ∀ ir ∈ d.2, ir.2 ≠ 0 → ∀ j ∈ deps.map (fun d => (Lg.getD d.1 (.expK 0 0)).idx),
    freeOfVar canonRep (symVar k j) ((Lg.getD ir.1 (.expK 0 0)).b σ) = true
  iii : ∀ ent ∈ Lg, ∀ j ∈ deps.map (fun d => (Lg.getD d.1 (.expK 0 0)).idx),
    denFreeOfVar canonRep (symVar k j) (ent.a σ) = true ∧ denFreeOfVar canonRep (symVar k j) (ent.b σ) = true

theorem radGen_check_ok (rep : FQRep) (k : ℕ) (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    {free : List ℕ} {deps : List (ℕ × List (ℕ × ℚ))} (H : CheckHyps k σ Lg free deps)
    {t : ℕ} (ht : t ∈ gtsL free deps) {g : RadGen} (hg : genF Lg free deps t = some g) :
    RadGen.check rep k (deps.map (fun d => (Lg.getD d.1 (.expK 0 0)).idx)) σ Lg g = true := by
  have htD : t < deps.length := List.mem_range.mp (List.mem_filter.mp ht).1
  obtain ⟨hn, hus, nsF, hnsl, hns, hnsd⟩ := genF_spec Lg free deps htD hg
  unfold RadGen.check
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  have hfree : free.Nodup := (List.nodup_append.mp H.spec.nodup).1
  have hdisj : ∀ x ∈ free, x ∉ deps.map (·.1) := fun x hx hd =>
    (List.nodup_append.mp H.spec.nodup).2.2 x hx x hd rfl
  have hdepeq : deps.map (fun d => (Lg.getD d.1 (.expK 0 0)).idx) = deps.map (·.1) := by
    apply List.map_congr_left
    intro d hd
    have := H.spec.deps_lt d hd
    rw [List.getD_eq_getElem _ _ this, H.idx _ this]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- the order
    rw [hn]
    have := (List.mem_filter.mp ht).2
    simp only [decide_eq_true_eq] at this
    unfold dsL at this
    rw [getD_map_range _ htD] at this
    exact this
  · rw [hus]; simp
  · -- the monomial's exponents sit on dependent exp entries
    intro x hx
    rw [hus] at hx
    obtain ⟨p, hp1, hp2⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_zip, List.length_map, List.length_range, min_self] at hp1
    rw [List.getElem_zip] at hp2
    simp only [List.getElem_map, List.getElem_range] at hp2
    rw [← hp2]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    cases hfi : (deps.map (·.1)).findIdx? (· == p) with
    | none => left; simp
    | some j =>
      right
      obtain ⟨hj, hjp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfi
      simp only [beq_iff_eq, List.getElem_map] at hjp
      have hjd : j < deps.length := by simpa using hj
      obtain ⟨jj, a, hLg, -⟩ := H.spec.dep_exp _ (List.getElem_mem hjd)
      rw [hjp] at hLg
      rw [List.getElem?_eq_getElem hp1] at hLg
      simp only [Option.some.injEq] at hLg
      rw [hdepeq, hLg]
      refine ⟨?_, rfl⟩
      simp only [List.elem_eq_mem, decide_eq_true_eq]
      rw [show (LedgerE.expK jj a).idx = Lg[p].idx by rw [hLg], H.idx p hp1, ← hjp]
      exact List.mem_map.mpr ⟨_, List.getElem_mem hjd, rfl⟩
  · -- the radicand's exponents: on free entries, none absolute
    unfold coeffsOK
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true]
    refine ⟨by rw [hnsd]; simp, fun en hen => ?_⟩
    by_cases h0 : en.2 = 0
    · left; simp [h0]
    · right
      rw [hnsd] at hen
      have hen' : en ∈ Lg.zip ((List.range Lg.length).map fun p =>
          match free.findIdx? (· == p) with | some b => nsF.getD b 0 | none => 0) := by
        convert hen using 3; funext p; split <;> (rename_i h; rw [h]; rfl)
      obtain ⟨i, hi, he, -⟩ := zip_free_mem Lg free (fun b => nsF.getD b 0) hen' h0
      have hpi : free.getD i 0 < Lg.length := H.spec.free_lt _ (by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
      have hmem : en.1 ∈ Lg := by
        rw [he, List.getD_eq_getElem _ _ hpi]; exact List.getElem_mem hpi
      refine ⟨?_, ?_⟩
      · simp only [Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not]
        rw [hdepeq, he, List.getD_eq_getElem _ _ hpi, H.idx _ hpi]
        exact hdisj _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
      · have hx := H.exact _ hmem
        rcases hen1 : en.1 with ⟨i', c', b', _ | _⟩ | ⟨i', a'⟩
        · rfl
        · exact absurd hen1 (hx i' c' b')
        · rfl
  · -- the exponent identity
    unfold RadGen.expo
    rw [hus, hnsd, hn]
    erw [zip_foldr_cast (fun z : ℕ => (z : FQ m)) Lg (fun e => e.a σ),
      zip_foldr_cast (fun z : ℤ => (z : FQ m)) Lg (fun e => e.a σ)]
    exact gen_identity σ Lg H.spec htD nsF hns
  · -- the radicand is free of the dependent symbols (the converse)
    set dep := deps.map (fun d => (Lg.getD d.1 (.expK 0 0)).idx)
    have hmem : freeMono σ Lg g.ns ∈ FQ.otherSubD m (dep.map (symVar k)) := by
      refine freeMono_mem σ _ Lg g.ns fun en hen h0 => ?_
      rw [hnsd] at hen
      have hen' : en ∈ Lg.zip ((List.range Lg.length).map fun p =>
          match free.findIdx? (· == p) with | some b => nsF.getD b 0 | none => 0) := by
        convert hen using 3; funext p; split <;> (rename_i h; rw [h]; rfl)
      obtain ⟨i, hi, he, hnz⟩ := zip_free_mem Lg free (fun b => nsF.getD b 0) hen' h0
      have hq : qq free deps (SUW free deps).2.1 t i ≠ 0 := by
        intro h0'
        apply hnz
        have := hns i hi
        rw [h0', mul_zero] at this
        exact_mod_cast this
      obtain ⟨j, hj, hR⟩ := Rq_ne_of_qq_ne free deps _ hq
      rw [he]
      refine b_mem_of_coord σ Lg dep k H.ii hj ?_
      unfold Rq at hR
      rwa [List.getD_eq_getElem _ _ hj] at hR
    unfold depFree
    rw [List.all_eq_true]
    intro j hj
    exact (freeOfVar_canonRep_of_mem _ hmem (List.mem_map_of_mem hj)).1

/-! ## The derived symbols' checks -/

theorem find?_idx (Lg : List (LedgerE (FQ m))) (hidx : ∀ p (hp : p < Lg.length), Lg[p].idx = p)
    {p : ℕ} (hp : p < Lg.length) : Lg.find? (fun e => e.idx == p) = some Lg[p] := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp [hidx p hp], p, hp, rfl, fun q hq => ?_⟩
  rw [hidx q (by omega)]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  omega

theorem gens_expo (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) {free : List ℕ}
    {deps : List (ℕ × List (ℕ × ℚ))} (hs : SplitSpec σ Lg Lg.length (free, deps))
    {gens : List RadGen} {ders : List RadDer} (h : gensOf Lg free deps = some (gens, ders)) {gi : ℕ}
    (hgi : gi < gens.length) :
    gens[gi].expo σ Lg = ((List.range free.length).map fun i =>
      (qq free deps (SUW free deps).2.1 ((gtsL free deps)[gi]'(by
        rw [← (gensOf_out Lg free deps h).1]; exact hgi)) i : FQ m) *
        (Lg.getD (free.getD i 0) (.expK 0 0)).a σ).sum := by
  obtain ⟨hl, hg, -, -⟩ := gensOf_out Lg free deps h
  have hgi' : gi < (gtsL free deps).length := by rw [← hl]; exact hgi
  have ht : (gtsL free deps)[gi] < deps.length :=
    List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hgi')).1
  obtain ⟨-, hus, -⟩ := genF_spec Lg free deps ht (hg gi hgi' hgi)
  unfold RadGen.expo
  rw [hus]
  erw [zip_foldr_cast (fun z : ℕ => (z : FQ m)) Lg (fun e => e.a σ)]
  exact expo_qq σ Lg hs _

/-- `coeffsOK` for coefficients carried by the free positions. -/
theorem coeffsOK_free (k : ℕ) (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) {free : List ℕ}
    {deps : List (ℕ × List (ℕ × ℚ))} (H : CheckHyps k σ Lg free deps) (F : ℕ → ℤ) :
    coeffsOK (deps.map (fun d => (Lg.getD d.1 (.expK 0 0)).idx)) Lg
      ((List.range Lg.length).map fun p => ((free.findIdx? (· == p)).map F).getD 0) = true := by
  have hdisj : ∀ x ∈ free, x ∉ deps.map (·.1) := fun x hx hd =>
    (List.nodup_append.mp H.spec.nodup).2.2 x hx x hd rfl
  have hdepeq : deps.map (fun d => (Lg.getD d.1 (.expK 0 0)).idx) = deps.map (·.1) := by
    apply List.map_congr_left
    intro d hd
    have := H.spec.deps_lt d hd
    rw [List.getD_eq_getElem _ _ this, H.idx _ this]
  unfold coeffsOK
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨by simp, fun en hen => ?_⟩
  by_cases h0 : en.2 = 0
  · left; simp [h0]
  · right
    have hen' : en ∈ Lg.zip ((List.range Lg.length).map fun p =>
        match free.findIdx? (· == p) with | some b => F b | none => 0) := by
      convert hen using 3; funext p; split <;> (rename_i h; rw [h]; rfl)
    obtain ⟨i, hi, he, -⟩ := zip_free_mem Lg free F hen' h0
    have hpi : free.getD i 0 < Lg.length := H.spec.free_lt _ (by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
    have hmem : en.1 ∈ Lg := by
      rw [he, List.getD_eq_getElem _ _ hpi]; exact List.getElem_mem hpi
    refine ⟨?_, ?_⟩
    · simp only [Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not]
      rw [hdepeq, he, List.getD_eq_getElem _ _ hpi, H.idx _ hpi]
      exact hdisj _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
    · have hx := H.exact _ hmem
      rcases hen1 : en.1 with ⟨i', c', b', _ | _⟩ | ⟨i', a'⟩
      · rfl
      · exact absurd hen1 (hx i' c' b')
      · rfl

/-- `depFree` of a free factor whose nonzero exponents sit on entries with a nonzero coordinate. -/
theorem depFree_free (rep : FQRep) (k : ℕ) (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    {free : List ℕ} {deps : List (ℕ × List (ℕ × ℚ))} (H : CheckHyps k σ Lg free deps) (F : ℕ → ℤ)
    (hF : ∀ i < free.length, F i ≠ 0 → ∃ j < deps.length, Rq free deps j i ≠ 0) :
    depFree rep k (deps.map (fun d => (Lg.getD d.1 (.expK 0 0)).idx))
      (freeMono σ Lg ((List.range Lg.length).map fun p => ((free.findIdx? (· == p)).map F).getD 0)) = true := by
  set dep := deps.map (fun d => (Lg.getD d.1 (.expK 0 0)).idx)
  have hmem : freeMono σ Lg ((List.range Lg.length).map fun p => ((free.findIdx? (· == p)).map F).getD 0) ∈
      FQ.otherSubD m (dep.map (symVar k)) := by
    refine freeMono_mem σ _ Lg _ fun en hen h0 => ?_
    have hen' : en ∈ Lg.zip ((List.range Lg.length).map fun p =>
        match free.findIdx? (· == p) with | some b => F b | none => 0) := by
      convert hen using 3; funext p; split <;> (rename_i h; rw [h]; rfl)
    obtain ⟨i, hi, he, hnz⟩ := zip_free_mem Lg free F hen' h0
    obtain ⟨j, hj, hR⟩ := hF i hi hnz
    rw [he]
    refine b_mem_of_coord σ Lg dep k H.ii hj ?_
    unfold Rq at hR
    rwa [List.getD_eq_getElem _ _ hj] at hR
  unfold depFree
  rw [List.all_eq_true]
  intro j hj
  exact (freeOfVar_canonRep_of_mem _ hmem (List.mem_map_of_mem hj)).1

theorem radDer_check_ok (rep : FQRep) (k : ℕ) (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    {free : List ℕ} {deps : List (ℕ × List (ℕ × ℚ))} (H : CheckHyps k σ Lg free deps)
    {gens : List RadGen} {ders : List RadDer} (hgo : gensOf Lg free deps = some (gens, ders))
    {j : ℕ} (hj : j < deps.length) {d : RadDer} (hd : derF Lg free deps j = some d) :
    RadDer.check rep k (deps.map (fun d => (Lg.getD d.1 (.expK 0 0)).idx)) σ Lg gens d = true := by
  obtain ⟨hdj, hcs, msF, hmsl, hms, hmsd⟩ := derF_spec Lg free deps hd
  obtain ⟨hgl, -, -, -⟩ := gensOf_out Lg free deps hgo
  have hp : deps[j].1 < Lg.length := H.spec.deps_lt _ (List.getElem_mem hj)
  obtain ⟨jj, aj, hLg, -⟩ := H.spec.dep_exp _ (List.getElem_mem hj)
  have hdj' : d.j = deps[j].1 := by
    rw [hdj, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hp, H.idx _ hp]
  unfold RadDer.check
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [hcs, List.length_map, hgl]
  · rw [hmsd]; exact coeffsOK_free k σ Lg H _
  · rw [hdj', find?_idx Lg H.idx hp]
    rw [List.getElem?_eq_getElem hp] at hLg
    simp only [Option.some.injEq] at hLg
    rw [hLg]
    simp only [decide_eq_true_eq]
    -- the generators' sum, over `gts`
    have hsum : ((gens.zip d.cs).map fun gc => (gc.2 : FQ m) * gc.1.expo σ Lg).sum =
        ((gtsL free deps).map fun t => (csF free deps j t : FQ m) * ((List.range free.length).map fun i =>
          (qq free deps (SUW free deps).2.1 t i : FQ m) * (Lg.getD (free.getD i 0) (.expK 0 0)).a σ).sum).sum := by
      congr 1
      rw [hcs]
      apply List.ext_getElem (by simp [hgl])
      intro gi h1 h2
      simp only [List.getElem_map, List.getElem_zip]
      rw [gens_expo σ Lg H.spec hgo (by simpa [hgl] using h1)]
    rw [hsum, hmsd]
    erw [zip_foldr_cast (fun z : ℤ => (z : FQ m)) Lg (fun e => e.a σ)]
    have hda := der_identity σ Lg H.spec hj (csF free deps j) msF hms
    have hpos : (deps.map (·.1)).getD j 0 = deps[j].1 := by
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    rw [hpos, List.getD_eq_getElem _ _ hp, hLg] at hda
    exact hda
  · rw [hmsd]
    refine depFree_free rep k σ Lg H _ fun i hi hnz => ?_
    by_contra hall
    push_neg at hall
    apply hnz
    have h1 := hms i hi
    rw [hall j hj, zero_sub] at h1
    have : ((gtsL free deps).map fun t => (csF free deps j t : ℚ) * qq free deps (SUW free deps).2.1 t i).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
      by_cases hq : qq free deps (SUW free deps).2.1 t i = 0
      · rw [hq, mul_zero]
      · obtain ⟨j', hj', hR⟩ := Rq_ne_of_qq_ne free deps _ hq
        exact absurd (hall j' hj') hR
    rw [this, neg_zero] at h1
    exact_mod_cast h1

/-! ## The certificate check -/

theorem gensOf_dep (Lg : List (LedgerE (FQ m))) {free : List ℕ} {deps : List (ℕ × List (ℕ × ℚ))}
    {gens : List RadGen} {ders : List RadDer} (h : gensOf Lg free deps = some (gens, ders)) :
    (RadCert.mk gens ders).dep = deps.map (fun d => (Lg.getD d.1 (.expK 0 0)).idx) := by
  obtain ⟨-, -, hl, hd⟩ := gensOf_out Lg free deps h
  unfold RadCert.dep
  apply List.ext_getElem (by simp [hl])
  intro j h1 h2
  have hj : j < deps.length := by simpa using h2
  simp only [List.getElem_map]
  rw [(derF_spec Lg free deps (hd j hj (by simpa using h1))).1, List.getD_eq_getElem _ _ hj]

/-- **The radical certificate's completeness:** on a ledger split as the run splits it, under the
scope's facts, `gensOf`'s certificate passes `RadCert.check`. -/
theorem radCert_check_ok (rep : FQRep) (k : ℕ) (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    {free : List ℕ} {deps : List (ℕ × List (ℕ × ℚ))} (H : CheckHyps k σ Lg free deps)
    {gens : List RadGen} {ders : List RadDer} (h : gensOf Lg free deps = some (gens, ders)) :
    RadCert.check rep k σ Lg ⟨gens, ders⟩ = true := by
  obtain ⟨hgl, hg, hdl, hd⟩ := gensOf_out Lg free deps h
  have hdep := gensOf_dep Lg h
  have hdepeq : deps.map (fun d => (Lg.getD d.1 (.expK 0 0)).idx) = deps.map (·.1) := by
    apply List.map_congr_left
    intro d hd
    have := H.spec.deps_lt d hd
    rw [List.getD_eq_getElem _ _ this, H.idx _ this]
  unfold RadCert.check
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  rw [hdep]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [hdepeq]; exact (List.nodup_append.mp H.spec.nodup).2.1
  · intro g hgm
    obtain ⟨gi, hgi, rfl⟩ := List.mem_iff_getElem.mp hgm
    have hgi' : gi < (gtsL free deps).length := by rw [← hgl]; exact hgi
    exact radGen_check_ok rep k σ Lg H (List.getElem_mem hgi') (hg gi hgi' hgi)
  · intro d hdm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hdm
    have hj' : j < deps.length := by rw [← hdl]; exact hj
    exact radDer_check_ok rep k σ Lg H h hj' (hd j hj' hj)
  · intro ent hent
    unfold depDenFree
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun j hj => (H.iii ent hent j hj).1, fun j hj => (H.iii ent hent j hj).2⟩

end Risch.S2b.RadDyn
