import Risch.AlgC.M3.PrinInf3
import Risch.AlgC.M3.PrinHlen3
import Risch.AlgC.M3.PrinCleared3

/-!
# ADR 0060 stage S5a: `prinOfK3`'s matrix (the column decomposition; the equal-column-length lemma)

`prinOfK3`'s column at an unknown `c` is `condAllK (monoUK c) ++ condInfK3 c`; every block has a length independent
of `c` (`condAllK`'s by `linL_condAllK`; `condInfK3`'s pieces are `resCoords μ ·`, of length `deg μ`). So the matrix
kills `v` iff the `condAllK` part of `combUK v` vanishes and, at every listed place at infinity, the rows that
`place_rows_iff` reads vanish (`sumCol_append_iff`, `sumCol_flatMap_iff`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial Matrix

variable {K : Type} [Field K] [DecidableEq K]

/-- The combination of the columns `F (us c)` with weights `v c`, at row `r`. -/
def sumCol (us : List (ℕ × ℕ)) (F : ℕ × ℕ → List K) (v : ℕ → K) (r : ℕ) : K :=
  ∑ c ∈ Finset.range us.length, v c * (F (us.getD c (0, 0))).getD r 0

lemma sumCol_of_len (us : List (ℕ × ℕ)) (F : ℕ × ℕ → List K) (v : ℕ → K) (r : ℕ)
    (hF : ∀ c, (F c).length ≤ r) : sumCol us F v r = 0 :=
  Finset.sum_eq_zero fun c _ => by rw [List.getD_eq_default _ _ (hF _), mul_zero]

/-- **Appending blocks of uniform length.** -/
lemma sumCol_append_iff (us : List (ℕ × ℕ)) (A B : ℕ × ℕ → List K) (v : ℕ → K)
    (hA : ∀ c c', (A c).length = (A c').length) :
    (∀ r, sumCol us (fun c => A c ++ B c) v r = 0) ↔ (∀ r, sumCol us A v r = 0) ∧ ∀ r, sumCol us B v r = 0 := by
  set L := (A (0, 0)).length with hL
  have hlo : ∀ r < L, sumCol us (fun c => A c ++ B c) v r = sumCol us A v r := fun r hr =>
    Finset.sum_congr rfl fun c _ => by
      rw [List.getD_append _ _ _ _ (by rw [hA _ (0, 0)]; exact hr)]
  have hhi : ∀ r, sumCol us (fun c => A c ++ B c) v (L + r) = sumCol us B v r := fun r =>
    Finset.sum_congr rfl fun c _ => by
      rw [List.getD_append_right _ _ _ _ (by rw [hA _ (0, 0)]; omega), hA _ (0, 0), Nat.add_sub_cancel_left]
  constructor
  · intro h
    refine ⟨fun r => ?_, fun r => by rw [← hhi]; exact h _⟩
    rcases Nat.lt_or_ge r L with hr | hr
    · rw [← hlo r hr]; exact h r
    · exact sumCol_of_len _ _ _ _ fun c => by rw [hA c (0, 0)]; exact hr
  · rintro ⟨h1, h2⟩ r
    rcases Nat.lt_or_ge r L with hr | hr
    · rw [hlo r hr]; exact h1 r
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [hhi]; exact h2 r'

/-- **A `flatMap` of blocks, each of uniform length.** -/
lemma sumCol_flatMap_iff {ι : Type*} (us : List (ℕ × ℕ)) (L : List ι) (G : ι → ℕ × ℕ → List K) (v : ℕ → K)
    (hG : ∀ i ∈ L, ∀ c c', (G i c).length = (G i c').length) :
    (∀ r, sumCol us (fun c => L.flatMap fun i => G i c) v r = 0) ↔ ∀ i ∈ L, ∀ r, sumCol us (G i) v r = 0 := by
  induction L with
  | nil => simp [sumCol]
  | cons i L ih =>
    simp only [List.flatMap_cons, List.mem_cons, forall_eq_or_imp]
    rw [sumCol_append_iff us (G i) _ v (hG i List.mem_cons_self),
      ih fun j hj => hG j (List.mem_cons_of_mem _ hj)]

/-- `prinOfK3`-shaped matrices: `A *ᵥ v` at row `r` is `sumCol`. -/
lemma mulVec_cols (us : List (ℕ × ℕ)) (col : ℕ × ℕ → List K) (rows : ℕ) (v : Fin us.length → K) (r : Fin rows) :
    ((fun (r : Fin rows) (c : Fin us.length) => ((us.map col).getD c []).getD r 0) *ᵥ v) r =
      sumCol us col (extVK v) r := by
  simp only [Matrix.mulVec, dotProduct, sumCol]
  rw [← Fin.sum_univ_eq_sum_range (fun c => extVK v c * _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [extVK, c.2, dite_true, Fin.eta]
  rw [mul_comm]
  congr 2
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getD_eq_getElem _ _ c.2]

/-- **The kernel, row by row** (columns of length `rows`). -/
lemma mulVec_cols_zero_iff (us : List (ℕ × ℕ)) (col : ℕ × ℕ → List K) (v : Fin us.length → K)
    (hlen : ∀ c, (col c).length = (col (0, 0)).length) :
    ((fun (r : Fin (col (0, 0)).length) (c : Fin us.length) => ((us.map col).getD c []).getD r 0) *ᵥ v) = 0 ↔
      ∀ r, sumCol us col (extVK v) r = 0 := by
  constructor
  · intro h r
    rcases Nat.lt_or_ge r (col (0, 0)).length with hr | hr
    · have := congrFun h ⟨r, hr⟩
      rwa [mulVec_cols] at this
    · exact sumCol_of_len _ _ _ _ fun c => by rw [hlen c]; exact hr
  · intro h; funext r; rw [mulVec_cols]; exact h r

section Supp

variable [CharZero K] {W : Type} [Inhabited W] {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
  {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : Risch.GC.K.WSuppK K W}

local notation "tp" => CPolynomial.toPoly

/-- `condInfK3`, unfolded to the blocks `place_rows_iff` reads. -/
lemma condInfK3_eq {f : Poly K} (hf : Risch.GC.K.superF C = some f) (mD : Mults) (dδ : ℕ) (c : ℕ × ℕ) :
    condInfK3 C s mD dδ c = (s.inf.places.zip mD.inf).flatMap fun wm =>
      (List.range (C.n / Nat.gcd C.n f.natDegree)).flatMap fun r =>
        (List.range (costK (C.n / Nat.gcd C.n f.natDegree) (f.natDegree / Nat.gcd C.n f.natDegree)
            (((C.n / Nat.gcd C.n f.natDegree * dδ : ℕ) : ℤ) - minInf mD.inf).toNat (wm.2 - minInf mD.inf).toNat r)).flatMap
          fun j => resCoords wm.1.μ ((serInf (C.n / Nat.gcd C.n f.natDegree) (f.natDegree / Nat.gcd C.n f.natDegree)
            (((C.n / Nat.gcd C.n f.natDegree * dδ : ℕ) : ℤ) - minInf mD.inf).toNat
            (costK (C.n / Nat.gcd C.n f.natDegree) (f.natDegree / Nat.gcd C.n f.natDegree)
              (((C.n / Nat.gcd C.n f.natDegree * dδ : ℕ) : ℤ) - minInf mD.inf).toNat (wm.2 - minInf mD.inf).toNat r) r
            wm.1.μ (auxBranch (Nat.gcd C.n f.natDegree)
              ((List.range (C.n / Nat.gcd C.n f.natDegree)).foldl (fun a r => max a
                (costK (C.n / Nat.gcd C.n f.natDegree) (f.natDegree / Nat.gcd C.n f.natDegree)
                  (((C.n / Nat.gcd C.n f.natDegree * dδ : ℕ) : ℤ) - minInf mD.inf).toNat (wm.2 - minInf mD.inf).toNat r)) 0)
              wm.1.μ f (thetaW (C.n / Nat.gcd C.n f.natDegree) (infArith C.n f.natDegree).2.2.2 wm.1.μ wm.1.cinv wm.1.ys))
            c.1 c.2).getD j 0) := by
  simp only [condInfK3, hf, Option.getD_some]
  rfl

/-- `prinOfK3`'s `δ`, unknowns and column (proof devices; `prinOfK3` reads them literally). -/
abbrev δ3 (s : Risch.GC.K.WSuppK K W) (m : Mults) : Poly K :=
  piPow (s.fins.map (·.π)) ((s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2)
lemma δ3_eq (s : Risch.GC.K.WSuppK K W) (m : Mults) : δ3 s m = piPow (s.fins.map (·.π)) (aexpOfK s m) := rfl
abbrev us3 (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : List (ℕ × ℕ) :=
  M1.unknowns C.n ((Risch.GC.K.superF C).getD 0).natDegree (δ3 s m).natDegree
    (Nat.gcd C.n ((Risch.GC.K.superF C).getD 0).natDegree * minInf m.inf)
abbrev col3 (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : ℕ × ℕ → List K := fun c =>
  M2.condAllK C s m (M2.monoUK C.n c.1 c.2) ++ condInfK3 C s m (δ3 s m).natDegree c

/-- **`prinOfK3`'s kernel** (`r′ < #ys` and `e·dδ ≥ min m`): `v` is killed iff the finite conditions of
`combUK v` vanish and, at every listed place at infinity, `log v_w(combUK v) ≤ e·dδ − m_w`. -/
theorem ker3_iff (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hc : PowCtx3 C) {f : Poly K}
    (hf : Risch.GC.K.superF C = some f) (mD : Mults) (hm : Risch.GC.K.checkMults s mD = true)
    (hp : precPK3 C s mD = true)
    (hM : 0 ≤ (((C.n / Nat.gcd C.n f.natDegree * (δ3 s mD).natDegree : ℕ) : ℤ) - minInf mD.inf))
    (v : Fin (us3 C s mD).length → K)
    (hz0 : Risch.GC.K.vecL (powBK C.n) C (combUK C.n (us3 C s mD) (extVK v)) ≠ 0) :
    ((fun (r : Fin (col3 C s mD (0, 0)).length) (c : Fin (us3 C s mD).length) =>
        (((us3 C s mD).map (col3 C s mD)).getD c []).getD r 0) *ᵥ v) = 0 ↔
      (∀ r, (M2.condAllK C s mD (combUK C.n (us3 C s mD) (extVK v))).getD r 0 = 0) ∧
      ∀ i (hi : i < s.inf.places.length) (w : Risch.GC.K.InfPlace C),
        Risch.GC.K.PlaceIs C.atInf s.inf.places[i] w.1.asIdeal →
        Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL (powBK C.n) C (combUK C.n (us3 C s mD) (extVK v))) ≤
          WithZero.exp (((C.n / Nat.gcd C.n f.natDegree * (δ3 s mD).natDegree : ℕ) : ℤ) - mD.inf.getD i 0) := by
  classical
  have hpF : precPKFin s mD = true := by
    simp only [precPK3, Bool.and_eq_true] at hp; exact hp.1
  obtain ⟨hL1, hL⟩ := linL_condAllK hs hc.hmax mD hpF (us3 C s mD)
  obtain ⟨-, -, hlinf⟩ := Risch.GC.K.checkMults_spec hm
  have hn2 := Risch.G5.K.two_le_n_of_superFK hf
  set g := Nat.gcd C.n f.natDegree with hg
  set e := C.n / g with he
  set dδ := (δ3 s mD).natDegree with hdδ
  set mn := minInf mD.inf with hmn
  set M : ℕ := (((e * dδ : ℕ) : ℤ) - mn).toNat with hMdef
  have hA : ∀ c c' : ℕ × ℕ, (M2.condAllK C s mD (M2.monoUK C.n c.1 c.2)).length =
      (M2.condAllK C s mD (M2.monoUK C.n c'.1 c'.2)).length := fun c c' => hL1 _ _
  have hBlen : ∀ c c' : ℕ × ℕ, (condInfK3 C s mD dδ c).length = (condInfK3 C s mD dδ c').length := by
    intro c c'
    rw [condInfK3_eq hf, condInfK3_eq hf]
    simp [List.length_flatMap, Risch.GC.K.length_resCoords]
  have hlen : ∀ c, (col3 C s mD c).length = (col3 C s mD (0, 0)).length := fun c => by
    simp only [col3, List.length_append]
    rw [hA c (0, 0)]
    exact congrArg _ (hBlen c (0, 0))
  rw [mulVec_cols_zero_iff (us3 C s mD) (col3 C s mD) v hlen]
  rw [show col3 C s mD = fun c => M2.condAllK C s mD (M2.monoUK C.n c.1 c.2) ++ condInfK3 C s mD dδ c from rfl]
  rw [sumCol_append_iff (us3 C s mD) _ _ (extVK v) hA]
  refine and_congr (forall_congr' fun r => by rw [hL]; rfl) ?_
  -- the conditions at infinity
  have hU : ∀ kl ∈ (us3 C s mD), kl.1 < C.n ∧ e * kl.2 + (f.natDegree / g) * kl.1 ≤ M := by
    intro kl hkl
    obtain ⟨hk1, hk2⟩ := (M1.mem_unknowns _ _ _ _ _).1 hkl
    refine ⟨hk1, ?_⟩
    simp only [hf, Option.getD_some, M1.degBnd] at hk2
    have hn0 : (0 : ℤ) < C.n := by exact_mod_cast (show 0 < C.n by omega)
    rw [Int.le_ediv_iff_mul_le hn0] at hk2
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    have heg : g * e = C.n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hβg : g * (f.natDegree / g) = f.natDegree := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have key : ((g : ℤ)) * ((e * kl.2 + (f.natDegree / g) * kl.1 : ℕ) : ℤ) ≤ g * (((e * dδ : ℕ) : ℤ) - mn) := by
      have h1 : ((C.n : ℕ) : ℤ) = g * e := by exact_mod_cast heg.symm
      have h2 : ((f.natDegree : ℕ) : ℤ) = g * (f.natDegree / g : ℕ) := by exact_mod_cast hβg.symm
      push_cast at hk2 ⊢
      rw [h1, h2] at hk2
      nlinarith
    have := le_of_mul_le_mul_left key (by exact_mod_cast hg0)
    rw [hMdef]; omega
  rw [show condInfK3 C s mD dδ = _ from funext (condInfK3_eq hf mD dδ)]
  rw [sumCol_flatMap_iff (us3 C s mD) _ _ (extVK v) (fun wm _ c c' => by simp [List.length_flatMap, Risch.GC.K.length_resCoords]),
    M1.forall_mem_zip_iff (by omega)]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [sumCol_flatMap_iff (us3 C s mD) _ _ (extVK v) (fun r _ c c' => by simp [List.length_flatMap, Risch.GC.K.length_resCoords])]
  have hlenI := hlen_of_precPK3 hs hf hm hp i hi
  have hmi : mn ≤ mD.inf[i] := minInf_le _ _ (List.getElem_mem _)
  have hgetD : mD.inf.getD i 0 = mD.inf[i] := List.getD_eq_getElem _ _ _
  rw [hgetD]
  have hrows : (∀ r ∈ List.range e, ∀ r', sumCol (us3 C s mD) (fun c => (List.range (costK e (f.natDegree / g) M
        (mD.inf[i] - mn).toNat r)).flatMap fun j => resCoords (s.inf.places[i]).μ ((serInf e (f.natDegree / g) M
          (costK e (f.natDegree / g) M (mD.inf[i] - mn).toNat r) r (s.inf.places[i]).μ
          (auxBranch g ((List.range e).foldl (fun a r => max a (costK e (f.natDegree / g) M (mD.inf[i] - mn).toNat r)) 0)
            (s.inf.places[i]).μ f (thetaW e (infArith C.n f.natDegree).2.2.2 (s.inf.places[i]).μ
              (s.inf.places[i]).cinv (s.inf.places[i]).ys)) c.1 c.2).getD j 0)) (extVK v) r' = 0) ↔
      (∀ r < e, ∀ j < costK e (f.natDegree / g) M (mD.inf[i] - mn).toNat r, ∀ q, ∑ t : Fin (us3 C s mD).length, v t *
        (resCoords (s.inf.places[i]).μ ((serInf e (f.natDegree / g) M (costK e (f.natDegree / g) M (mD.inf[i] - mn).toNat r) r
          (s.inf.places[i]).μ (auxBranch g ((List.range e).foldl (fun a r => max a
            (costK e (f.natDegree / g) M (mD.inf[i] - mn).toNat r)) 0) (s.inf.places[i]).μ f
            (thetaW e (infArith C.n f.natDegree).2.2.2 (s.inf.places[i]).μ (s.inf.places[i]).cinv (s.inf.places[i]).ys))
          ((us3 C s mD).get t).1 ((us3 C s mD).get t).2).getD j 0)).getD q 0 = 0) := by
    refine forall_congr' fun r => ?_
    rw [List.mem_range]
    refine forall_congr' fun hr => ?_
    rw [sumCol_flatMap_iff (us3 C s mD) _ _ (extVK v) (fun j _ c c' => by simp [Risch.GC.K.length_resCoords])]
    simp only [List.mem_range]
    refine forall_congr' fun j => forall_congr' fun hj => forall_congr' fun q => ?_
    simp only [sumCol]
    rw [← Fin.sum_univ_eq_sum_range (fun c => extVK v c * _)]
    refine Iff.of_eq (congrArg (· = (0 : K)) (Finset.sum_congr rfl fun t _ => ?_))
    simp only [extVK, t.2, dite_true, Fin.eta, List.getD_eq_getElem _ _ t.2, List.get_eq_getElem]
  rw [hrows]
  obtain ⟨w0, -, -, -, huniq, -⟩ :=
    Risch.GC.K.val_bridge_inf_of C Bi mci hs.inf s.inf hs.piInf hs.fibInf ⟨i, hi⟩
  have hconv : ∀ w : Risch.GC.K.InfPlace C,
      ((((((mD.inf[i] - mn).toNat : ℕ) : ℤ) - M) : ℤ) : WithTop ℤ) ≤
        ((-(WithZero.log (Risch.GC.K.Place.val C (.inr w)
          (Risch.GC.K.vecL (powBK C.n) C (combUK C.n (us3 C s mD) (extVK v)))))) : ℤ) ↔
      Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL (powBK C.n) C (combUK C.n (us3 C s mD) (extVK v))) ≤
        WithZero.exp (((e * dδ : ℕ) : ℤ) - mD.inf[i]) := by
    intro w
    have hv0 : Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL (powBK C.n) C (combUK C.n (us3 C s mD) (extVK v))) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((RingEquiv.map_ne_zero_iff _).2 hz0)
    rw [WithTop.coe_le_coe, ← WithZero.log_le_iff_le_exp hv0, hMdef, Int.toNat_of_nonneg hM,
      Int.toNat_of_nonneg (by omega)]
    omega
  constructor
  · intro h w hw
    exact (hconv w).1 ((place_rows_iff hs hf i hi w hw hlenI M _ (us3 C s mD) hU v hz0).1 h)
  · intro h
    have hw0 := (huniq w0).2 rfl
    exact (place_rows_iff hs hf i hi w0 hw0 hlenI M _ (us3 C s mD) hU v hz0).2 ((hconv w0).2 (h w0 hw0))

end Supp

end Risch.AlgC.M3
