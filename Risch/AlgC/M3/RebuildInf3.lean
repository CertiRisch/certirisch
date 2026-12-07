import Risch.AlgC.M3.ResDivNF3Supp
import Risch.AlgC.M3.InfPrec3
import Risch.AlgC.M3.FacsX
import Risch.AlgC.M3.ResDivNF3Basic
import Risch.AlgC.M3.PrinOfInf3

/-!
# ADR 0060 stage S5b2: the fibre at infinity rebuilt at precision `N′` (`rebuildInfK3`, §11ac)

`rebuildInfK3` base-changes `fibreInfAt3 C₀ N′` exactly as `resDivNFU3'` base-changes `fibreInfOf3 C₀`. The two ℚ fibres
differ only in their places' expansions (`ys`, `M`, `z0`): `π`, the separators, and each place's `μ`, `α`, `resgen` are
the same. `plK` and `sepFK` read only those (`plK_congr`, `sepFK_congr`), so the rebuilt fibre has `resDivNFU3'`'s `π`
and separators and as many places (`rebuildInfK3_eq_rep`). It passes `checkFibreK` (the generalized M3-S10 through part
A's base change, `checkFibreK_rebuildInf3`), and every place has `#ys = max (infN3, N′)` (`rebuildInf3_places`).
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField

namespace Risch.AlgC.M3

section Congr

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma zipIdx_zip_proj {α α' β : Type*} (l : List α) (m : List β) (hm : m.length = l.length) (f : α → α') :
    ((l.zip m).zipIdx).map (fun pr => (f pr.1.1, pr.2)) = (l.map f).zipIdx := by
  refine List.ext_getElem (by simp [hm]) fun k h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip]

/-- `plK` reads only `π`, the places' `μ` and `α`, and the counts. -/
lemma plK_eq_proj (Fs : FactorSystem K) {W₀ : Type} (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ)
    (hl : z.2.length = z.1.places.length) (πj : Poly K) :
    plK Fs z πj = ((z.1.places.map fun w => (w.μ, w.α)).zipIdx).flatMap fun q =>
      ((b2_facs Fs (mapP q.1.1)).filter fun μk => decide (b2_piOf Fs z.1.π q.1.2 μk = πj)).map fun μk => (q.2, μk) := by
  rw [← zipIdx_zip_proj z.1.places z.2 hl (fun w => (w.μ, w.α)), List.flatMap_map]
  rfl

lemma plK_congr (Fs : FactorSystem K) {W₀ W₁ : Type} (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ)
    (z' : Risch.GC.K.FibreWK ℚ W₁ × List ℤ) (hπ : z.1.π = z'.1.π)
    (hpl : z.1.places.map (fun w => (w.μ, w.α)) = z'.1.places.map (fun w => (w.μ, w.α)))
    (hl : z.2.length = z.1.places.length) (hl' : z'.2.length = z'.1.places.length) (πj : Poly K) :
    plK Fs z πj = plK Fs z' πj := by
  rw [plK_eq_proj Fs z hl, plK_eq_proj Fs z' hl', hπ, hpl]

/-- `sepFK` reads only `π`, the separators, the places' `μ`, `α`, `resgen`, and the counts. -/
lemma sepFK_congr (Fs : FactorSystem K) (n : ℕ) (mc : MaxCert K) {W₀ W₁ : Type} [Inhabited W₀] [Inhabited W₁]
    (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (z' : Risch.GC.K.FibreWK ℚ W₁ × List ℤ) (hπ : z.1.π = z'.1.π)
    (hsep : z.1.sep = z'.1.sep)
    (hpl : z.1.places.map (fun w => (w.μ, w.α, w.resgen)) = z'.1.places.map (fun w => (w.μ, w.α, w.resgen)))
    (hl : z.2.length = z.1.places.length) (hl' : z'.2.length = z'.1.places.length) (πj : Poly K) :
    sepFK Fs n mc z πj = sepFK Fs n mc z' πj := by
  have hpl2 : z.1.places.map (fun w => (w.μ, w.α)) = z'.1.places.map (fun w => (w.μ, w.α)) := by
    have := congrArg (List.map fun t : PQ × PQ × List PQ => (t.1, t.2.1)) hpl
    simpa only [List.map_map, Function.comp_def] using this
  have hlen : z.1.places.length = z'.1.places.length := by
    have := congrArg List.length hpl; simpa using this
  have hrg : ∀ k, (z.1.places.getD k default).resgen = (z'.1.places.getD k default).resgen := by
    intro k
    by_cases hk : k < z.1.places.length
    · have h1 := congrArg (fun l => (l.getD k (0, 0, [])).2.2) hpl
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (hlen ▸ hk), Option.map_some, Option.getD_some] at h1 ⊢
      exact h1
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]; rfl
  unfold sepFK
  rw [plK_congr Fs z z' hπ hpl2 hl hl' πj, hsep, hlen]
  refine List.map_congr_left fun ab _ => ?_
  simp only [hrg]

end Congr

section At

/-- The places of `fibreInfAt3` have the same `μ`, `α`, `resgen` at every precision. -/
lemma fibreInfAt3_proj (C : Curve) (P P' : ℕ) :
    (fibreInfAt3 C P).places.map (fun w => (w.μ, w.α, w.resgen)) =
      (fibreInfAt3 C P').places.map (fun w => (w.μ, w.α, w.resgen)) := by
  simp only [fibreInfAt3, List.map_map]
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply, infWq3]
  split_ifs <;> rfl

lemma fibreInfAt3_pi (C : Curve) (P : ℕ) : (fibreInfAt3 C P).π = pX := rfl

lemma fibreInfAt3_sep (C : Curve) (P P' : ℕ) : (fibreInfAt3 C P).sep = (fibreInfAt3 C P').sep := rfl

lemma fibreInfAt3_length (C : Curve) (P P' : ℕ) : (fibreInfAt3 C P).places.length = (fibreInfAt3 C P').places.length := by
  simp [fibreInfAt3]

end At

/-- The ℚ fibre at infinity at precision `N′`, with zero multiplicities (`rebuildInfK3`'s input to `b2_H`). -/
noncomputable def zAt3 (C : Curve) (N' : ℕ) :
    Risch.GC.K.FibreWK ℚ (Risch.GC.IrrCert × Option NumField.ZCert) × List ℤ :=
  (Risch.GC.K.FibreW.toK (fibreInfAt3 C N'), (fibreInfAt3 C N').places.map fun _ => (0 : ℤ))

lemma toK_places_proj (fw : FibreW) :
    (Risch.GC.K.FibreW.toK fw).places.map (fun w => (w.μ, w.α, w.resgen)) = fw.places.map (fun w => (w.μ, w.α, w.resgen)) := by
  simp only [Risch.GC.K.FibreW.toK, List.map_map]; rfl

section Bound

/-- **An upper bound for `infReadK′`** (§11ac's bound): `K ≤ dδ + |min m| + E·(n − 1)`. -/
lemma infReadK'_le (n d E dδ : ℕ) (mn : ℤ) (hn : 0 < n) :
    infReadK' n d E dδ mn ≤ dδ + |mn| + E * (n - 1 : ℕ) := by
  have hg : (Nat.gcd n d : ℤ) ≤ n := by exact_mod_cast Nat.gcd_le_left d hn
  have hg0 : (0 : ℤ) ≤ Nat.gcd n d := by positivity
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  set U : ℤ := dδ + |mn| + E * (n - 1 : ℕ) with hU
  have hU0 : 0 ≤ U := by positivity
  have hb : ∀ j : ℤ, 0 ≤ j → j < n → (((n * dδ : ℕ) : ℤ) - Nat.gcd n d * mn - d * j) / n + E * j ≤ U := by
    intro j hj0 hj
    have h1 : ((n * dδ : ℕ) : ℤ) - Nat.gcd n d * mn - d * j ≤ n * (dδ + |mn|) := by
      have : -((Nat.gcd n d : ℤ) * mn) ≤ n * |mn| := by
        calc -((Nat.gcd n d : ℤ) * mn) ≤ Nat.gcd n d * |mn| := by
              rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs mn) hg0
          _ ≤ n * |mn| := mul_le_mul_of_nonneg_right hg (abs_nonneg _)
      have : (0 : ℤ) ≤ d * j := mul_nonneg (by positivity) hj0
      push_cast; nlinarith
    have h2 : (((n * dδ : ℕ) : ℤ) - Nat.gcd n d * mn - d * j) / n ≤ dδ + |mn| := by
      calc _ ≤ (n * (dδ + |mn|)) / n := Int.ediv_le_ediv hnZ h1
        _ = dδ + |mn| := Int.mul_ediv_cancel_left _ hnZ.ne'
    have h3 : (E : ℤ) * j ≤ E * (n - 1 : ℕ) := by
      have : j ≤ ((n - 1 : ℕ) : ℤ) := by push_cast [Nat.cast_sub (show 1 ≤ n by omega)]; omega
      exact mul_le_mul_of_nonneg_left this (by positivity)
    rw [hU]; linarith
  have hfold : infReadK n d E dδ mn ≤ U := by
    unfold infReadK
    dsimp only
    have key : ∀ (l : List ℤ) (a : ℤ), (∀ j ∈ l, 0 ≤ j ∧ j < n) → a ≤ U →
        l.foldl (fun a i =>
          if (((n * dδ : ℕ) : ℤ) - Nat.gcd n d * mn - d * i) / n < 0 then a
          else max a ((((n * dδ : ℕ) : ℤ) - Nat.gcd n d * mn - d * i) / n + E * i)) a ≤ U := by
      intro l
      induction l with
      | nil => intro a _ ha; simpa using ha
      | cons j l ih =>
        intro a hl ha
        rw [List.foldl_cons]
        refine ih _ (fun k hk => hl k (List.mem_cons_of_mem _ hk)) ?_
        obtain ⟨hj0, hj⟩ := hl j (List.mem_cons_self ..)
        split_ifs
        · exact ha
        · exact max_le ha (hb j hj0 hj)
    exact key _ 0 (fun j hj => by simp at hj; omega) hU0
  exact max_le hfold (by rw [hU]; have := abs_nonneg mn; push_cast; linarith)

end Bound

section Run

variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField3 inp i).poly)]
  [Fact (Irreducible (inp.C.baseChange (NF (resField3 inp i))).toPolyK)]

/-- `rebuildInfK3` on `resDivNFU3'`'s support: part A's base change of `fibreInfAt3 C N′` over `π = t`. -/
theorem rebuildInfK3_eq (N' : ℕ) :
    rebuildInfK3 (resField3 inp i) F (inp.C.baseChange (NF (resField3 inp i))) (resDivNFU3' F inp i).2.1.inf N' =
      ⟨pXK, (b2_H (F (resField3 inp i)).toIrrCert (F (resField3 inp i)) (zAt3 inp.C N') pXK).map Prod.fst,
        sepFK (F (resField3 inp i)) inp.C.n (MaxCert.bc (mcInf inp.C)) (zAt3 inp.C N') pXK⟩ := by
  unfold rebuildInfK3
  rw [descendC_bc, resDivNFU3'_inf F inp i]
  exact FibreWK.mapWit_unit _ _

lemma resDivOf3_inf_mults_length :
    (resDivOf3 F inp).2.2.inf.length = (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.places.length := by
  have hm : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1) (resDivOf3 F inp).2.2 = true := by
    rw [Risch.GC.K.checkMults_toK]; exact checkMults_resDivOf3 F inp
  simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq] at hm; exact hm.2

/-- **The rebuilt fibre's separators are `resDivNFU3'`'s** (`sepFK_congr`). -/
theorem sepFK_zAt3 (N' : ℕ) :
    sepFK (F (resField3 inp i)) inp.C.n (MaxCert.bc (mcInf inp.C)) (zAt3 inp.C N') pXK =
      sepFK (F (resField3 inp i)) inp.C.n (MaxCert.bc (mcInf inp.C))
        ((Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf, (resDivOf3 F inp).2.2.inf) pXK := by
  have hinf : (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf = Risch.GC.K.FibreW.toK (fibreInfAt3 inp.C 0) := by
    rw [resDivOf3_s, ← fibreInfOf3_eq_At]; rfl
  refine sepFK_congr _ _ _ _ _ (by rw [hinf]; show (fibreInfAt3 inp.C N').π = (fibreInfAt3 inp.C 0).π; rw [fibreInfAt3_pi, fibreInfAt3_pi])
    (by rw [hinf]; exact fibreInfAt3_sep inp.C N' 0) ?_ (by simp [zAt3, Risch.GC.K.FibreW.toK])
    (resDivOf3_inf_mults_length F inp) pXK
  rw [hinf]
  show (Risch.GC.K.FibreW.toK (fibreInfAt3 inp.C N')).places.map _ = _
  rw [toK_places_proj, toK_places_proj, fibreInfAt3_proj inp.C N' 0]

/-- **The rebuilt fibre has `resDivNFU3'`'s places count.** -/
theorem rebuildInf3_length (N' : ℕ) :
    ((b2_H (F (resField3 inp i)).toIrrCert (F (resField3 inp i)) (zAt3 inp.C N') pXK).map Prod.fst).length =
      (resDivNFU3' F inp i).2.1.inf.places.length := by
  have hinf : (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf = Risch.GC.K.FibreW.toK (fibreInfAt3 inp.C 0) := by
    rw [resDivOf3_s, ← fibreInfOf3_eq_At]; rfl
  rw [resDivNFU3'_inf F inp i]
  show _ = ((b2_H _ _ _ pXK).map Prod.fst).length
  rw [plK_ws, plK_ws, List.length_map, List.length_map]
  refine congrArg List.length (plK_congr _ _ _ (by rw [hinf]; show (fibreInfAt3 inp.C N').π = (fibreInfAt3 inp.C 0).π; rw [fibreInfAt3_pi, fibreInfAt3_pi]) ?_ (by simp [zAt3, Risch.GC.K.FibreW.toK])
    (resDivOf3_inf_mults_length F inp) pXK)
  rw [hinf]
  have := congrArg (List.map fun t : PQ × PQ × List PQ => (t.1, t.2.1))
    ((toK_places_proj (fibreInfAt3 inp.C N')).trans ((fibreInfAt3_proj inp.C N' 0).trans
      (toK_places_proj (fibreInfAt3 inp.C 0)).symm))
  simp only [List.map_map, Function.comp_def] at this
  exact this

/-- **The rebuilt fibre at infinity passes `checkFibreK`** (S3's `checkFibreK_infNF3` at precision `N′`). -/
theorem checkFibreK_rebuildInf3 (hS : S2K inp) (N' : ℕ) :
    Risch.GC.K.checkFibreK (F (resField3 inp i)).toIrrCert (inp.C.baseChange (NF (resField3 inp i))).atInf
      (OrderBasis.bc (biInf inp.C))
      ⟨pXK, (b2_H (F (resField3 inp i)).toIrrCert (F (resField3 inp i)) (zAt3 inp.C N') pXK).map Prod.fst,
        sepFK (F (resField3 inp i)) inp.C.n (MaxCert.bc (mcInf inp.C)) (zAt3 inp.C N') pXK⟩ = true := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS.1)⟩
  haveI : Fact (Irreducible (inp.C.atInf.baseChange (NF (resField3 inp i))).toPolyK) := by
    rw [← atInf_baseChange]; infer_instance
  obtain ⟨T, s0, t0, hT, -, hn2, -⟩ := kumSqf_data hS.1
  have hs := Risch.GC.suppFacts_toK inp.C (checkSuppP3_facts (checkSuppP3_resDivOf3 F hS.1 hS.2))
  have hlen : (zAt3 inp.C N').2.length = (zAt3 inp.C N').1.places.length := by
    simp [zAt3, Risch.GC.K.FibreW.toK]
  have hfw : Risch.GC.K.checkFibreK Risch.GC.K.irrQZ inp.C.atInf (biInf inp.C) (zAt3 inp.C N').1 = true := by
    show Risch.GC.K.checkFibreK _ _ _ (Risch.GC.K.FibreW.toK _) = true
    rw [← Risch.GC.K.checkFibre_toK]; exact checkFibre_fibreInfAt3 inp.C hS.1 N'
  have hπ : (zAt3 inp.C N').1.π = pX := fibreInfAt3_pi inp.C N'
  have hBK : Risch.GC.K.BasisFacts (inp.C.atInf.baseChange (NF (resField3 inp i)))
      (OrderBasis.bc (K := NF (resField3 inp i)) (biInf inp.C)) (MaxCert.bc (mcInf inp.C)) :=
    cb_basisFacts_transfer inp.C.atInf _ (bcMap _ inp.C.atInf) (bcMap_y _ inp.C.atInf)
      (bcMap_algebraMap _ inp.C.atInf) rfl rfl
      (Risch.K0.Wrap.basisFacts_toK (M1.checkC01_basis (checkC01_mcInf3 inp.C hS.1)))
  rw [atInf_baseChange]
  exact sepFK_fibre_named Risch.GC.K.irrQZ _ _ inp.C.atInf (by show 1 ≤ inp.C.n; omega) hs.inf hBK
    (zAt3 inp.C N') hlen hfw pXK (by rw [hπ, b2_facs_pX]; simp)
    (b2_sum_pX _ _ _ _ hlen hfw hπ)
    (fun w _ => by
      rw [show (pXK : Poly (NF (resField3 inp i))).natDegree = 1 by
        rw [CPolynomial.natDegree_toPoly, show CPolynomial.toPoly (pXK : Poly (NF (resField3 inp i))) = X
          from CPolynomial.X_toPoly, natDegree_X], Nat.mod_one])

/-- **The rebuilt places:** `#ys = max (infN3, N′)` and `e = e(D)`. -/
theorem rebuildInf3_places (N' : ℕ) :
    ∀ w ∈ (b2_H (F (resField3 inp i)).toIrrCert (F (resField3 inp i)) (zAt3 inp.C N') pXK).map Prod.fst,
      w.ys.length = max (infN3 (infData3 inp.C)) N' ∧ w.e = (infData3 inp.C).e := by
  intro w hw
  simp only [b2_H, List.map_flatMap, List.mem_flatMap, List.mem_map] at hw
  obtain ⟨p, hp, a, ⟨μk, -, rfl⟩, rfl⟩ := hw
  have hp1 := (List.of_mem_zip hp).1
  change p.1 ∈ (fibreInfAt3 inp.C N').places.map Risch.GC.K.PlaceW.toK at hp1
  obtain ⟨w₀, hw₀, hpw⟩ := List.mem_map.1 hp1
  simp only [fibreInfAt3, List.mem_map] at hw₀
  obtain ⟨q, -, rfl⟩ := hw₀
  have hys : (infWq3 (infData3 inp.C) (max (infN3 (infData3 inp.C)) N') q).ys.length =
      max (infN3 (infData3 inp.C)) N' := by
    unfold infWq3; split_ifs <;> exact infW3_ys_length _ _ _ _ _
  have he : (infWq3 (infData3 inp.C) (max (infN3 (infData3 inp.C)) N') q).e = (infData3 inp.C).e := by
    unfold infWq3; split_ifs <;> rfl
  simp only [PlaceWK.bcAt, List.length_map, ← hpw, Risch.GC.K.PlaceW.toK]
  exact ⟨hys, he⟩

end Run

end Risch.AlgC.M3
