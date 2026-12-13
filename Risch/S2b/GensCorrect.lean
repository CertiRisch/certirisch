import Risch.S2b.SmithCorrect

/-!
# ADR 0064 (S1): `splitLedger`'s specification, and `gensOf` succeeds

- `splitLedger_spec`: each dependent entry is an exp entry whose exponent is the rational combination of
  the free entries' exponents its coordinates give; positions in range; free and dependent positions
  distinct.
- `gensOf_some`: `gensOf` returns `some` on every input. Its integrality checks (`toInt?`) hold by
  the Smith form's correctness (`smith_inv`, `smith_diag`):
  - each row of `U·M` is `s_t` times an integer row (`smith_rows`);
  - so `d_t·(U·R)_t` is integral (`dq_URq_int`);
  - the reduced exponents `us ≡ U` modulo each order give `q_t ≡ (U·R)_t` (`qq_sub_URq_int`);
  - with `W·U = 1`, each residual `ms` is integral (`residual_int`).
-/

namespace Risch.S2b.RadDyn
open Risch Risch.FF Risch.TB Risch.S2

variable {m : ℕ}

/-! ## `splitLedger` -/

/-- What `splitLedger` produces (after a prefix of the ledger). -/
structure SplitSpec (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (n : ℕ)
    (r : List ℕ × List (ℕ × List (ℕ × ℚ))) : Prop where
  free_lt : ∀ p ∈ r.1, p < n
  deps_lt : ∀ d ∈ r.2, d.1 < n
  nodup : (r.1 ++ r.2.map (·.1)).Nodup
  dep_exp : ∀ d ∈ r.2, ∃ j a, Lg[d.1]? = some (.expK j a) ∧
    a = (d.2.map fun bq => (bq.2 : FQ m) * (Lg.getD bq.1 (.expK 0 0)).a σ).sum
  dep_free : ∀ d ∈ r.2, ∀ bq ∈ d.2, bq.1 ∈ r.1
  dep_nodup : ∀ d ∈ r.2, (d.2.map (·.1)).Nodup

theorem spanQS_cst {n : ℕ} (fa : Fin n → FQ m) (a : FQ m) (r : Fin n → ℚ)
    (h : spanQS (k := 0) (fun i => LvlK.cst 0 (fa i)) (LvlK.cst 0 a) = some r) :
    a = ∑ i, (r i : FQ m) * fa i := by
  have hc := (spanQS_spec _ _).1 r h
  simp only [combQK] at hc
  apply (LvlK.cst 0 : FQ m →+* LvlK (FQ m) 0).injective
  rw [← hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_ratCast]

/-- `splitLedger`'s step. -/
def splitStep (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (acc : List ℕ × List (ℕ × List (ℕ × ℚ))) (ei : LedgerE (FQ m) × ℕ) :
    List ℕ × List (ℕ × List (ℕ × ℚ)) :=
  let (free, deps) := acc
  match ei.1 with
  | .logK .. => (free ++ [ei.2], deps)
  | .expK _ a =>
    let fa := free.map fun i => (Lg.getD i (.expK 0 0)).a σ
    match spanQS (k := 0) (fun i : Fin fa.length => LvlK.cst 0 (fa.get i)) (LvlK.cst 0 a) with
    | some r => (free, deps ++ [(ei.2, (List.finRange fa.length).map fun i => (free.getD i.1 0, r i))])
    | none => (free ++ [ei.2], deps)

theorem splitLedger_eq (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) :
    splitLedger σ Lg = Lg.zipIdx.foldl (splitStep σ Lg) ([], []) := rfl

theorem splitStep_spec (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) {n : ℕ} {e : LedgerE (FQ m)}
    (he : Lg[n]? = some e) {acc : List ℕ × List (ℕ × List (ℕ × ℚ))} (h : SplitSpec σ Lg n acc) :
    SplitSpec σ Lg (n + 1) (splitStep σ Lg acc (e, n)) := by
  obtain ⟨free, deps⟩ := acc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hn_free : n ∉ free := fun hm => by have := h1 n hm; omega
  have hn_deps : n ∉ deps.map (·.1) := fun hm => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm; have := h2 d hd; omega
  unfold splitStep
  cases e with
  | logK i c b ab =>
    refine ⟨fun p hp => ?_, fun d hd => by have := h2 d hd; omega, ?_, h4, fun d hd bq hbq => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · have := h1 p hp; omega
      · omega
    · rw [List.append_assoc, List.singleton_append, List.nodup_middle, List.nodup_cons]
      exact ⟨fun hm => (List.mem_append.mp hm).elim hn_free hn_deps, h3⟩
    · exact List.mem_append_left _ (h5 d hd bq hbq)
    · exact h6
  | expK j a =>
    simp only
    split
    · rename_i r hr
      refine ⟨fun p hp => by have := h1 p hp; omega, fun d hd => ?_, ?_, fun d hd => ?_,
        fun d hd bq hbq => ?_, fun d hd => ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · have := h2 d hd; omega
        · simp
      · rw [List.map_append, List.map_singleton, ← List.append_assoc, List.nodup_append]
        refine ⟨h3, List.nodup_singleton _, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy; subst hy
        exact fun hxn => by subst hxn; exact (List.mem_append.mp hx).elim hn_free hn_deps
      · simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact h4 d hd
        · refine ⟨j, a, he, ?_⟩
          rw [spanQS_cst _ a r hr, Fin.sum_univ_def, List.map_map]
          congr 1
          apply List.map_congr_left
          intro i _
          have hi : (i : ℕ) < free.length := by simpa using i.isLt
          simp only [Function.comp_apply, List.get_eq_getElem, List.getElem_map,
            List.getD_eq_getElem (l := free) (d := 0) hi]
      · simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact h5 d hd bq hbq
        · simp only [List.mem_map, List.mem_finRange, true_and] at hbq
          obtain ⟨i, rfl⟩ := hbq
          have hi : (i : ℕ) < free.length := by simpa using i.isLt
          simp only [List.getD_eq_getElem _ _ hi]
          exact List.getElem_mem hi
      · simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact h6 d hd
        · have hfn : free.Nodup := (List.nodup_append.mp h3).1
          have : ((List.finRange (List.map (fun i => LedgerE.a σ (Lg.getD i (LedgerE.expK 0 0))) free).length).map
              fun i => (free.getD i.1 0, r i)).map (·.1) = free := by
            apply List.ext_getElem (by simp)
            intro i h1' h2'
            simp [List.getElem?_eq_getElem h2']
          simpa only [this] using hfn
    · refine ⟨fun p hp => ?_, fun d hd => by have := h2 d hd; omega, ?_, h4,
        fun d hd bq hbq => List.mem_append_left _ (h5 d hd bq hbq), h6⟩
      · simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · have := h1 p hp; omega
        · omega
      · rw [List.append_assoc, List.singleton_append, List.nodup_middle, List.nodup_cons]
        exact ⟨fun hm => (List.mem_append.mp hm).elim hn_free hn_deps, h3⟩

theorem splitFold_spec (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) :
    ∀ (l : List (LedgerE (FQ m))) (k : ℕ) (acc : List ℕ × List (ℕ × List (ℕ × ℚ))),
    (∀ i (hi : i < l.length), Lg[k + i]? = some l[i]) → SplitSpec σ Lg k acc →
    SplitSpec σ Lg (k + l.length) ((l.zipIdx k).foldl (splitStep σ Lg) acc)
  | [], k, acc, _, h => by simpa using h
  | e :: l, k, acc, hl, h => by
    simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
    have he : Lg[k]? = some e := by have := hl 0 (by simp); simpa using this
    have := splitFold_spec σ Lg l (k + 1) _ (fun i hi => by
      have := hl (i + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
      (splitStep_spec σ Lg he h)
    rwa [show k + (l.length + 1) = k + 1 + l.length by omega]

/-- **`splitLedger`'s specification.** -/
theorem splitLedger_spec (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) :
    SplitSpec σ Lg Lg.length (splitLedger σ Lg) := by
  rw [splitLedger_eq]
  have := splitFold_spec σ Lg Lg 0 ([], []) (fun i hi => by simp [List.getElem?_eq_getElem hi])
    ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  simpa using this

/-! ## `gensOf`: rational helpers -/

theorem dvd_foldl_lcm : ∀ (qs : List ℚ) (acc : ℕ), acc ∣ qs.foldl (fun acc q => Nat.lcm acc q.den) acc ∧
    ∀ q ∈ qs, q.den ∣ qs.foldl (fun acc q => Nat.lcm acc q.den) acc
  | [], acc => ⟨dvd_rfl, by simp⟩
  | q :: qs, acc => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := dvd_foldl_lcm qs (Nat.lcm acc q.den)
    refine ⟨(Nat.dvd_lcm_left _ _).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (Nat.dvd_lcm_right _ _).trans h1
    · exact h2 x hx

theorem den_dvd_denLcm {qs : List ℚ} {q : ℚ} (hq : q ∈ qs) : q.den ∣ denLcm qs :=
  (dvd_foldl_lcm qs 1).2 q hq

theorem denLcm_pos (qs : List ℚ) : 0 < denLcm qs := by
  unfold denLcm
  suffices ∀ (l : List ℚ) (acc : ℕ), 0 < acc → 0 < l.foldl (fun acc q => Nat.lcm acc q.den) acc from
    this qs 1 one_pos
  intro l; induction l with
  | nil => intro acc h; exact h
  | cons q l ih => intro acc h; exact ih _ (Nat.lcm_pos h q.den_pos)

/-- An integer multiple of a denominator clears it. -/
theorem isInt_mul_of_den_dvd {q : ℚ} {N : ℕ} (h : q.den ∣ N) : ∃ z : ℤ, (N : ℚ) * q = z := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨c * q.num, ?_⟩
  push_cast
  rw [mul_comm (q.den : ℚ) c, mul_assoc, Rat.den_mul_eq_num]

theorem toInt?_of_int {q : ℚ} {z : ℤ} (h : q = z) : toInt? q = some z := by
  subst h; simp [toInt?]

theorem num_eq_of_int {q : ℚ} {z : ℤ} (h : q = z) : (q.num : ℚ) = q := by
  subst h; simp

theorem coord_den_dvd (r : List (ℕ × ℚ)) (b : ℕ) : (coord r b).den ∣ denLcm (r.map (·.2)) := by
  unfold coord
  cases h : r.find? (·.1 == b) with
  | none => simp
  | some x =>
    simp only [Option.map_some, Option.getD_some]
    exact den_dvd_denLcm (List.mem_map.mpr ⟨x, List.mem_of_find?_eq_some h, rfl⟩)

/-! ## Integers inside `ℚ` -/

/-- `x` is an integer. -/
def IsIntQ (x : ℚ) : Prop := ∃ z : ℤ, x = z

theorem IsIntQ.add {x y : ℚ} (hx : IsIntQ x) (hy : IsIntQ y) : IsIntQ (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; ring⟩
theorem IsIntQ.sub {x y : ℚ} (hx : IsIntQ x) (hy : IsIntQ y) : IsIntQ (x - y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a - b, by push_cast; ring⟩
theorem IsIntQ.mul {x y : ℚ} (hx : IsIntQ x) (hy : IsIntQ y) : IsIntQ (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, by push_cast; ring⟩
theorem IsIntQ.int (z : ℤ) : IsIntQ z := ⟨z, rfl⟩
theorem IsIntQ.zero : IsIntQ 0 := ⟨0, by simp⟩
theorem IsIntQ.sum {ι : Type} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, IsIntQ (f i)) :
    IsIntQ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsIntQ.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem toInt?_of_isInt {x : ℚ} (h : IsIntQ x) : ∃ z, toInt? x = some z := by
  obtain ⟨z, rfl⟩ := h; exact ⟨z, toInt?_of_int rfl⟩

/-! ## `gensOf`: integrality from the Smith form -/

section Gens

variable (free : List ℕ) (deps : List (ℕ × List (ℕ × ℚ)))

/-- The coordinates as a matrix (`j` a dependent, `b` a free index). -/
def Rq (j b : ℕ) : ℚ := coord (deps.getD j (0, [])).2 (free.getD b 0)

/-- `gensOf`'s common denominator. -/
def Nq : ℕ := denLcm (deps.flatMap fun d => d.2.map (·.2))

/-- `gensOf`'s integer matrix. -/
def Mq : Mat := deps.map fun d => free.map fun b => ((Nq deps : ℚ) * coord d.2 b).num

theorem coord_den_dvd' {r : List (ℕ × ℚ)} {L : List ℚ} (hr : ∀ x ∈ r, x.2 ∈ L) (b : ℕ) :
    (coord r b).den ∣ denLcm L := by
  unfold coord
  cases h : r.find? (·.1 == b) with
  | none => simp
  | some x =>
    simp only [Option.map_some, Option.getD_some]
    exact den_dvd_denLcm (hr x (List.mem_of_find?_eq_some h))

theorem Nq_mul_Rq_int (j b : ℕ) : ∃ z : ℤ, (Nq deps : ℚ) * Rq free deps j b = z := by
  apply isInt_mul_of_den_dvd
  unfold Rq Nq
  apply coord_den_dvd'
  intro x hx
  by_cases hj : j < deps.length
  · rw [List.getD_eq_getElem _ _ hj] at hx
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hj, List.mem_map.mpr ⟨x, hx, rfl⟩⟩
  · rw [List.getD_eq_default _ _ (by omega)] at hx; simp at hx

theorem Mq_shape : (Mq free deps).length = deps.length ∧ ∀ row ∈ Mq free deps, row.length = free.length := by
  refine ⟨by simp [Mq], fun row h => ?_⟩
  simp only [Mq, List.mem_map] at h
  obtain ⟨d, -, rfl⟩ := h; simp

theorem Mq_at {j b : ℕ} (hj : j < deps.length) (hb : b < free.length) :
    ((Mq free deps).at j b : ℚ) = (Nq deps : ℚ) * Rq free deps j b := by
  obtain ⟨z, hz⟩ := Nq_mul_Rq_int free deps j b
  simp only [Mat.at, Mq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem hb, Option.map_some, Option.getD_some]
  unfold Rq at hz ⊢
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hb] at hz ⊢
  exact num_eq_of_int hz

/-- **The Smith form's rows:** each row of `U·M` is `s_t` times an integer row. -/
theorem smith_rows (M : Mat) (D B : ℕ) (hM : M.length = D) (hMr : ∀ row ∈ M, row.length = B)
    (t : Fin D) : ∃ y : Fin B → ℤ, ∀ b, (toM (smith M D B).2.1 D D * toM M D B) t b =
      (smith M D B).1.at t t * y b := by
  obtain ⟨X, hX⟩ := (smith_inv M D B hM hMr).ux
  have hd := smith_diag M D B hM hMr
  by_cases htB : (t : ℕ) < B
  · refine ⟨fun b => X ⟨t, htB⟩ b, fun b => ?_⟩
    rw [hX, Matrix.mul_apply, Finset.sum_eq_single ⟨t, htB⟩]
    · rfl
    · intro k _ hk
      show (smith M D B).1.at t k * X k b = 0
      rw [hd t k t.isLt k.isLt (fun h => hk (Fin.ext h.symm)), zero_mul]
    · simp
  · refine ⟨fun _ => 0, fun b => ?_⟩
    rw [hX, Matrix.mul_apply, mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    show (smith M D B).1.at t k * X k b = 0
    rw [hd t k t.isLt k.isLt (fun h => by have := k.isLt; omega), zero_mul]

/-- `(U·R)_{t,b}` over `ℚ`. -/
def URq (U : Mat) (t b : ℕ) : ℚ :=
  ∑ j : Fin deps.length, (U.at t j : ℚ) * Rq free deps j b

theorem Nq_URq (U : Mat) (t : Fin deps.length) (b : Fin free.length) :
    (Nq deps : ℚ) * URq free deps U t b =
      ((toM U deps.length deps.length * toM (Mq free deps) deps.length free.length) t b : ℤ) := by
  rw [Matrix.mul_apply, URq, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [toM]
  rw [Mq_at free deps j.isLt b.isLt]
  ring

/-- `d_t = N / gcd(N, |s_t|)`. -/
def dq (s : ℤ) : ℕ := Nq deps / Nat.gcd (Nq deps) s.natAbs

/-- **`d_t·(U·R)_t` is integral** (`U` from the Smith form). -/
theorem dq_URq_int (t : Fin deps.length) (b : Fin free.length) :
    ∃ z : ℤ, (dq deps ((smith (Mq free deps) deps.length free.length).1.at t t) : ℚ) *
      URq free deps (smith (Mq free deps) deps.length free.length).2.1 t b = z := by
  obtain ⟨y, hy⟩ := smith_rows (Mq free deps) deps.length free.length (Mq_shape free deps).1
    (Mq_shape free deps).2 t
  set st := (smith (Mq free deps) deps.length free.length).1.at t t
  have hN : 0 < Nq deps := denLcm_pos _
  have hg : Nat.gcd (Nq deps) st.natAbs ∣ Nq deps := Nat.gcd_dvd_left _ _
  have hgs : (Nat.gcd (Nq deps) st.natAbs : ℤ) ∣ st :=
    Int.natAbs_dvd_natAbs.mp (by simpa using Nat.gcd_dvd_right (Nq deps) st.natAbs)
  obtain ⟨c, hc⟩ := hgs
  have hgpos : 0 < Nat.gcd (Nq deps) st.natAbs := Nat.gcd_pos_of_pos_left _ hN
  have hdq : (dq deps st : ℚ) * (Nat.gcd (Nq deps) st.natAbs : ℚ) = Nq deps := by
    unfold dq; exact_mod_cast Nat.div_mul_cancel hg
  refine ⟨c * y b, ?_⟩
  have h1 := Nq_URq free deps (smith (Mq free deps) deps.length free.length).2.1 t b
  rw [hy b, hc] at h1
  push_cast at h1
  have hgq : (Nat.gcd (Nq deps) st.natAbs : ℚ) ≠ 0 := by exact_mod_cast hgpos.ne'
  apply mul_left_cancel₀ hgq
  have e : (Nat.gcd (Nq deps) st.natAbs : ℚ) * ((dq deps st : ℚ) *
      URq free deps (smith (Mq free deps) deps.length free.length).2.1 t b) =
      (Nq deps : ℚ) * URq free deps (smith (Mq free deps) deps.length free.length).2.1 t b := by
    rw [← hdq]; ring
  rw [e, h1]
  push_cast
  ring

/-- A dependent's order: the lcm of its coordinates' denominators. -/
def ordq (j : ℕ) : ℕ := denLcm ((deps.getD j (0, [])).2.map (·.2))

/-- `gensOf`'s monomial exponents: `U` reduced modulo the orders. -/
def usq (U : Mat) (t j : ℕ) : ℕ := (U.at t j % (ordq deps j : ℤ)).toNat

/-- `q_t = Σ_j us_{t,j}·r_j` over `ℚ`. -/
def qq (U : Mat) (t b : ℕ) : ℚ := ∑ j : Fin deps.length, (usq deps U t j : ℚ) * Rq free deps j b

theorem ordq_mul_Rq_int (j b : ℕ) : IsIntQ ((ordq deps j : ℚ) * Rq free deps j b) :=
  isInt_mul_of_den_dvd (coord_den_dvd _ _)

/-- **`q_t ≡ (U·R)_t` modulo integers.** -/
theorem qq_sub_URq_int (U : Mat) (t b : ℕ) : IsIntQ (qq free deps U t b - URq free deps U t b) := by
  unfold qq URq
  rw [← Finset.sum_sub_distrib]
  refine IsIntQ.sum _ _ fun j _ => ?_
  have ho : (ordq deps j : ℤ) ≠ 0 := by exact_mod_cast (denLcm_pos _).ne'
  have hus : ((usq deps U t j : ℕ) : ℤ) = U.at t j - ordq deps j * (U.at t j / ordq deps j) := by
    unfold usq
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ ho), Int.emod_def]
  have e : (usq deps U t j : ℚ) * Rq free deps j b - (U.at t j : ℚ) * Rq free deps j b =
      ((-(U.at t j / ordq deps j) : ℤ) : ℚ) * ((ordq deps j : ℚ) * Rq free deps j b) := by
    have : (usq deps U t j : ℚ) = ((usq deps U t j : ℕ) : ℤ) := by push_cast; rfl
    rw [this, hus]; push_cast; ring
  rw [e]
  exact (IsIntQ.int _).mul (ordq_mul_Rq_int free deps j b)

/-- **`d_t·q_t` is integral.** -/
theorem dq_qq_int (t : Fin deps.length) (b : Fin free.length) :
    IsIntQ ((dq deps ((smith (Mq free deps) deps.length free.length).1.at t t) : ℚ) *
      qq free deps (smith (Mq free deps) deps.length free.length).2.1 t b) := by
  obtain ⟨z, hz⟩ := dq_URq_int free deps t b
  have h := qq_sub_URq_int free deps (smith (Mq free deps) deps.length free.length).2.1 t b
  have e : (dq deps ((smith (Mq free deps) deps.length free.length).1.at t t) : ℚ) *
      qq free deps (smith (Mq free deps) deps.length free.length).2.1 t b =
      (dq deps ((smith (Mq free deps) deps.length free.length).1.at t t) : ℚ) *
        URq free deps (smith (Mq free deps) deps.length free.length).2.1 t b +
      ((dq deps ((smith (Mq free deps) deps.length free.length).1.at t t) : ℤ) : ℚ) *
        (qq free deps (smith (Mq free deps) deps.length free.length).2.1 t b -
          URq free deps (smith (Mq free deps) deps.length free.length).2.1 t b) := by
    push_cast; ring
  rw [e, hz]
  exact (IsIntQ.int z).add ((IsIntQ.int _).mul h)

/-- `W·U = 1` over `ℚ`: `r_j = Σ_t W_{j,t}·(U·R)_t`. -/
theorem Rq_eq_W_URq (j : Fin deps.length) (b : Fin free.length) :
    Rq free deps j b = ∑ t : Fin deps.length,
      ((smith (Mq free deps) deps.length free.length).2.2.at j t : ℚ) *
        URq free deps (smith (Mq free deps) deps.length free.length).2.1 t b := by
  have hwu := (smith_inv (Mq free deps) deps.length free.length (Mq_shape free deps).1
    (Mq_shape free deps).2).wu
  unfold URq
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ k : Fin deps.length, (∑ t : Fin deps.length,
      ((smith (Mq free deps) deps.length free.length).2.2.at j t : ℚ) *
        (((smith (Mq free deps) deps.length free.length).2.1.at t k : ℚ) * Rq free deps k b)) =
      (((toM (smith (Mq free deps) deps.length free.length).2.2 deps.length deps.length *
        toM (smith (Mq free deps) deps.length free.length).2.1 deps.length deps.length) j k : ℤ) : ℚ) *
        Rq free deps k b := by
    intro k
    rw [Matrix.mul_apply]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [toM]; ring
  simp only [this, hwu, Matrix.one_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · simp

theorem dq_pos (st : ℤ) : 0 < dq deps st := by
  unfold dq
  have hN := denLcm_pos (deps.flatMap fun d => d.2.map (·.2))
  exact Nat.div_pos (Nat.gcd_le_left _ hN) (Nat.gcd_pos_of_pos_left _ hN)

/-- **The residuals are integral:** `r_j − Σ_{t ∈ gts} cs_{j,t}·q_t`, with `cs = W mod d_t`. -/
theorem residual_int (j : Fin deps.length) (b : Fin free.length) :
    let S := (smith (Mq free deps) deps.length free.length).1
    let U := (smith (Mq free deps) deps.length free.length).2.1
    let W := (smith (Mq free deps) deps.length free.length).2.2
    IsIntQ (Rq free deps j b - ∑ t ∈ Finset.univ.filter (fun t : Fin deps.length => 2 ≤ dq deps (S.at t t)),
      (((W.at j t % (dq deps (S.at t t) : ℤ)).toNat : ℕ) : ℚ) * qq free deps U t b) := by
  intro S U W
  rw [Rq_eq_W_URq free deps j b, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun t : Fin deps.length => 2 ≤ dq deps (S.at t t)), add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine (IsIntQ.sum _ _ fun t ht => ?_).add (IsIntQ.sum _ _ fun t ht => ?_)
  · have hd : (dq deps (S.at t t) : ℤ) ≠ 0 := by exact_mod_cast (dq_pos deps _).ne'
    have hcs : (((W.at j t % (dq deps (S.at t t) : ℤ)).toNat : ℕ) : ℤ) =
        W.at j t - dq deps (S.at t t) * (W.at j t / dq deps (S.at t t)) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hd), Int.emod_def]
    obtain ⟨z, hz⟩ := dq_URq_int free deps t b
    have e : (W.at j t : ℚ) * URq free deps U t b -
        (((W.at j t % (dq deps (S.at t t) : ℤ)).toNat : ℕ) : ℚ) * qq free deps U t b =
        ((W.at j t / dq deps (S.at t t) : ℤ) : ℚ) * ((dq deps (S.at t t) : ℚ) * URq free deps U t b) -
        ((((W.at j t % (dq deps (S.at t t) : ℤ)).toNat : ℕ) : ℤ) : ℚ) *
          (qq free deps U t b - URq free deps U t b) := by
      have : (((W.at j t % (dq deps (S.at t t) : ℤ)).toNat : ℕ) : ℚ) =
          ((((W.at j t % (dq deps (S.at t t) : ℤ)).toNat : ℕ) : ℤ) : ℚ) := by push_cast; rfl
      rw [this, hcs]; push_cast; ring
    rw [e, hz]
    exact ((IsIntQ.int _).mul (IsIntQ.int z)).sub ((IsIntQ.int _).mul (qq_sub_URq_int free deps U t b))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ht
    have h1 : dq deps (S.at t t) = 1 := by have := dq_pos deps (S.at t t); omega
    obtain ⟨z, hz⟩ := dq_URq_int free deps t b
    rw [show (dq deps ((smith (Mq free deps) deps.length free.length).1.at t t) : ℚ) = 1 by
      exact_mod_cast h1, one_mul] at hz
    rw [hz]
    exact (IsIntQ.int _).mul (IsIntQ.int z)

/-! ### Bridges from `gensOf`'s folds -/

theorem foldl_add_eq {α : Type} (F : α → ℚ) : ∀ (l : List α) (a : ℚ),
    l.foldl (fun acc x => acc + F x) a = a + (l.map F).sum
  | [], a => by simp
  | x :: l, a => by simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [foldl_add_eq F l]; ring

theorem mapM_some {α β : Type} (f : α → Option β) : ∀ (l : List α), (∀ x ∈ l, ∃ y, f x = some y) →
    ∃ ys, l.mapM f = some ys
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys⟩ := mapM_some f l (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

/-- `gensOf`'s `q_t` at a free position, as `qq`. -/
theorem qOf_eq (U : Mat) (t : ℕ) (bi : Fin free.length) :
    (((List.range deps.length).map fun j => (U.at t j % ((deps.map fun d => denLcm (d.2.map (·.2))).getD j 1 : ℤ)).toNat).zip
      deps).foldl (fun acc ud => acc + (ud.1 : ℚ) * coord ud.2.2 (free.getD bi 0)) 0 = qq free deps U t bi := by
  rw [foldl_add_eq (fun ud : ℕ × (ℕ × List (ℕ × ℚ)) => (ud.1 : ℚ) * coord ud.2.2 (free.getD bi 0)), zero_add]
  unfold qq usq ordq Rq
  rw [Fin.sum_univ_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_zip, List.length_range, min_self, List.length_finRange] at h1 h2
  simp only [List.getElem_map, List.getElem_zip, List.getElem_range, List.getElem_finRange]
  rw [List.getD_eq_getElem _ _ (by simpa using h1), List.getElem_map]
  simp only [Fin.coe_cast]
  rw [List.getD_eq_getElem _ _ h1]

theorem sum_filter_range (D : ℕ) (p : ℕ → Bool) (g : ℕ → ℚ) :
    (((List.range D).filter p).map g).sum = ∑ t ∈ Finset.univ.filter (fun t : Fin D => p t = true), g t := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun t => if p t = true then g t else 0)]
  induction D with
  | zero => simp
  | succ D ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    by_cases hp : p D = true <;> simp [hp]

theorem zip_map_self {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).zip l = l.map fun t => (f t, t)
  | [] => rfl
  | a :: l => by simp [zip_map_self f l]

theorem bind_some' {α β : Type} {x : Option α} {k : α → Option β} (hx : ∃ y, x = some y)
    (hk : ∀ y, ∃ z, k y = some z) : ∃ z, (x >>= k) = some z := by
  obtain ⟨y, rfl⟩ := hx; exact hk y

theorem getD_map_range {α : Type} (h : ℕ → α) {t D : ℕ} (ht : t < D) (d : α) :
    ((List.range D).map h).getD t d = h t := by
  rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map, List.getElem_range]

/-- **`gensOf` succeeds** on every input: its integrality checks hold by the Smith form's correctness. -/
theorem gensOf_some (Lg : List (LedgerE (FQ m))) : ∃ r, gensOf Lg free deps = some r := by
  unfold gensOf
  dsimp only
  refine bind_some' ?_ fun gens => bind_some' ?_ fun ders => ⟨_, rfl⟩
  · refine mapM_some _ _ fun t ht => bind_some' (mapM_some _ _ fun q hq => ?_) fun _ => ⟨_, rfl⟩
    have htD : t < deps.length := by
      simp only [List.mem_filter, List.mem_range] at ht; exact ht.1
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    obtain ⟨bi, hbi, rfl⟩ := List.getElem_of_mem hb
    have e := qOf_eq free deps (smith (Mq free deps) deps.length free.length).2.1 t ⟨bi, hbi⟩
    simp only [List.getD_eq_getElem _ _ hbi] at e
    rw [getD_map_range _ htD]
    exact toInt?_of_isInt (by
      have := dq_qq_int free deps ⟨t, htD⟩ ⟨bi, hbi⟩
      rw [← e] at this
      exact this)
  · refine mapM_some _ _ fun j hj => bind_some' (mapM_some _ _ fun bi hbi => ?_) fun _ => ⟨_, rfl⟩
    have hjD : j < deps.length := List.mem_range.mp hj
    have hbB : bi < free.length := List.mem_range.mp hbi
    apply toInt?_of_isInt
    have hres := residual_int free deps ⟨j, hjD⟩ ⟨bi, hbB⟩
    dsimp only at hres
    convert hres using 2
    · rfl
    · rw [foldl_add_eq, zero_add, zip_map_self, List.map_map, sum_filter_range]
      have hp : ∀ t : Fin deps.length, ((List.map (fun t => dq deps
          ((smith (Mq free deps) deps.length free.length).1.at t t)) (List.range deps.length)).getD t 1) =
          dq deps ((smith (Mq free deps) deps.length free.length).1.at t t) :=
        fun t => getD_map_range _ t.isLt 1
      refine Finset.sum_congr (Finset.filter_congr fun t _ => ?_) fun t ht => ?_
      · simp only [decide_eq_true_eq]
        exact Iff.of_eq (congrArg (2 ≤ ·) (hp t))
      · simp only [Function.comp_apply]
        rw [List.getD_eq_getElem (l := List.map _ free) _ (by simpa using hbB), List.getElem_map]
        have e := qOf_eq free deps (smith (Mq free deps) deps.length free.length).2.1 t ⟨bi, hbB⟩
        simp only [List.getD_eq_getElem _ _ hbB] at e
        unfold Mq Nq at e
        rw [e]
        have hp' := hp t
        unfold dq Mq Nq at hp'
        rw [hp']
        rfl

end Gens

end Risch.S2b.RadDyn
