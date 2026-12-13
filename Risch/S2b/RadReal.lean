import Risch.S2b.RadHyp

/-!
# ADR 0064 N1-S4: the radical route's realization without a split

`rad_setup0` is `rad_setup`'s first half (no split certificate, no generation hypothesis): the free
tower `T₀`, its differential realization `ρ₀`, and the walk's reading `F I.P`, which reads the free
tower through `ρ₀` and `R_D`'s constants through `ψ`. The split's success (N1-S4's (R1)) is argued
through it.
-/

namespace Risch.S2b
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
open LocalSpecF
open Risch.S2b.RadDyn

set_option maxHeartbeats 1600000 in
/-- **The radical route's realization, without a split** (`rad_setup`'s first half, for completeness):
the free tower `T₀`, its realization `ρ₀`, and the walk's reading `F I.P`, which reads the free tower
through `ρ₀` and `R_D`'s constants through `ψ`. -/
theorem rad_setup0 (rep : FQRep) {k : ℕ} (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hW : c.hasW = false) (dep : List ℕ)
    (htf : ∀ j ∈ dep, towerFreeOfVar canonRep (symVar k j) o.T = true)
    {C L : Type} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : FQ k →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L)
    (hX : X′ = 1) (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) (hreg : IsRegularTowerK o.T)
    (κ' : FQ (k + nEL e₀) →+* C) (ψ : radRing rep k (nEL e₀) dep →+* C)
    (hκ'ι : ∀ c₀, κ' ((cfFQ rep k (nEL e₀)).ι c₀) = κ c₀)
    (hψF : ∀ y (hy : y ∈ radRing rep k (nEL e₀) dep), y ∈ freeField rep k (nEL e₀) dep → ψ ⟨y, hy⟩ = κ' y)
    (hψL : ∀ ent ∈ o.ledger, ∃ (ha : ent.a (cfFQ rep k (nEL e₀)).σ ∈ radRing rep k (nEL e₀) dep)
        (hb : ent.b (cfFQ rep k (nEL e₀)).σ ∈ radRing rep k (nEL e₀) dep),
      algebraMap C L (ψ ⟨_, ha⟩) ∈ S.A ∧ match ent with
        | .logK _ _ _ true => S.E (2 * algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩) ^ 2
        | _ => S.E (algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩))
    (hψsh : ∀ y ∈ o.sh, ∃ hy : y ∈ radRing rep k (nEL e₀) dep, algebraMap C L (ψ ⟨y, hy⟩) ∈ S.A)
    (hdiv : ∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A) :
    ∃ (P0 : Const.LocalSpec (0 : Derivation ℤ (FQ (k + nEL e₀)) (FQ (k + nEL e₀))) L)
      (I : SpecInvC P0 (algebraMap C L).fieldRange ((algebraMap C L).comp κ) e₀ S X
        ⟨o.n, o.T, o.vals, o.sh⟩)
      (T₀ : TowerK (FQ.otherSubD (k + nEL e₀) (dep.map (symVar k))) o.n)
      (ρ₀ : LvlK (FQ.otherSubD (k + nEL e₀) (dep.map (symVar k))) o.n →+* L),
      TowerK.mapF (FQ.otherSubD (k + nEL e₀) (dep.map (symVar k))).subtype T₀ = o.T ∧
      IsRegularTowerK T₀ ∧ (∀ a, ρ₀ (T₀.D a) = (ρ₀ a)′) ∧
      (∀ c, ρ₀ (LvlK.cst o.n c) = algebraMap C L (κ' c)) ∧
      (∀ a, LvlK.mapRH (FQ.otherSubD (k + nEL e₀) (dep.map (symVar k))).subtype o.n a ∈ I.P.A ∧
        F I.P (LvlK.mapRH (FQ.otherSubD (k + nEL e₀) (dep.map (symVar k))).subtype o.n a) = ρ₀ a) ∧
      (∀ y (hy : y ∈ radRing rep k (nEL e₀) dep), LvlK.cst o.n y ∈ I.P.A ∧
        F I.P (LvlK.cst o.n y) = algebraMap C L (ψ ⟨y, hy⟩)) := by
  classical
  set σ := (cfFQ rep k (nEL e₀)).σ with hσ
  set ι := (cfFQ rep k (nEL e₀)).ι with hιdef
  set Dv := dep.map (symVar k) with hDv
  set K' := FQ.otherSubD (k + (nEL e₀)) Dv with hK'
  set ιK := K'.subtype
  have hιR : ∀ c₀, ι c₀ ∈ radRing rep k (nEL e₀) dep := fun c₀ =>
    freeField_le_radRing rep k (nEL e₀) dep (ι_mem_freeField rep k (nEL e₀) dep c₀)
  have hψι : ∀ c₀, ψ ⟨ι c₀, hιR c₀⟩ = κ c₀ := fun c₀ => by
    rw [hψF _ _ (ι_mem_freeField rep k (nEL e₀) dep c₀), hκ'ι]
  obtain ⟨P0, hP0, I, -, -, -⟩ := walk_topR ι (nEL e₀) σ e₀ c o h hW κ hconst S X hX
    (radRing rep k (nEL e₀) dep) ψ hιR hψι (fun ent hent => by
      obtain ⟨ha, hb, hA, hE⟩ := hψL ent hent
      refine ⟨ha, hb, hA, ?_⟩
      rcases ent with ⟨_, _, _, _ | _⟩ | ⟨_, _⟩ <;> exact hE) hψsh hdiv hdef
  have htfD : ∀ v ∈ Dv, towerFreeOfVar canonRep v o.T = true := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact htf j hj
  obtain ⟨T₀, hT₀, -, -⟩ := towerFreeOfVar_subOtherD canonRep Dv o.T htfD
  have hreg₀ : IsRegularTowerK T₀ := isRegular_descendTo K' T₀ o.T hT₀ hreg
  have hKF : K' ≤ freeField rep k (nEL e₀) dep := otherSubD_le_freeField rep k (nEL e₀) dep
  have hread : ∀ c ∈ K', c ∈ P0.A ∧ F P0 c = algebraMap C L (κ' c) := by
    refine otherSubD_read P0 κ' fun w hw => ?_
    have hwF : FQ.fvar (k + (nEL e₀)) w ∈ freeField rep k (nEL e₀) dep :=
      hKF (Subfield.subset_closure ⟨w, hw, rfl⟩)
    obtain ⟨h1, h2⟩ := hP0 _ (freeField_le_radRing rep k (nEL e₀) dep hwF)
    exact ⟨h1, by rw [h2, hψF _ _ hwF]⟩
  have hk : stepKinds (TowerK.mapF ιK T₀) = stepKinds o.T := by rw [hT₀]
  have hwq : ∀ i, (TowerK.mapF ιK T₀).w i = o.T.w i := by intro i; rw [hT₀]
  obtain ⟨ρ₀, hDρ, -, hcρ, hag⟩ := descend ιK (Ttop := o.T) I.P
    ((algebraMap C L).comp (κ'.comp ιK)) (fun c => hconst _) X hX I.hx
    (fun c₀ => by
      obtain ⟨h1, h2⟩ := hread _ c₀.2
      obtain ⟨h3, h4⟩ := I.hc _ h1
      exact ⟨h3, h4.trans h2⟩)
    T₀ o.T (RingHom.id _) hk hwq hreg₀ (fun a => rfl) rfl (fun c => rfl)
    (fun i => ⟨(I.hθ i).1, (I.hθ i).2.1, I.rad_ne_zero i⟩)
  simp only [RingHom.id_apply] at hag
  refine ⟨P0, I, T₀, ρ₀, hT₀, hreg₀, hDρ, fun c => ?_, fun a => ?_, fun y hy => ?_⟩
  · rw [hcρ]; rfl
  · rw [LvlK.mapRH_coe]; exact hag a
  · obtain ⟨h1, h2⟩ := hP0 _ hy
    obtain ⟨h3, h4⟩ := I.hc _ h1
    exact ⟨h3, h4.trans h2⟩

/-! ## The reading of a mirror pair -/

section FRead
variable {m : ℕ} {D : List ℕ}

theorem monE_zipD {R : Type} [CommRing R] (g : ℕ → R) : ∀ (e : List ℕ) (i : ℕ),
    monE (fun i => if h : i < D.length then g D[i] else 1) i e =
      (((D.drop i).zip e).map fun ve => g ve.1 ^ ve.2).prod
  | [], i => by simp [monE]
  | a :: e, i => by
    rw [monE, monE_zipD g e (i + 1)]
    by_cases hi : i < D.length
    · simp only [hi, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons hi, List.zip_cons_cons, List.map_cons, List.prod_cons]
    · have h1 : D.drop i = [] := List.drop_eq_nil_of_le (by omega)
      have h2 : D.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
      simp [hi, h1, h2]

end FRead
section FRead2
variable (rep : FQRep) (k J : ℕ) (dep : List ℕ)

/-- The free tower's coefficient change (`subD` and `FQ.otherSubD` have the same carrier). -/
noncomputable def eKD : ↥(subD (k + J) (dep.map (symVar k))) →+* ↥(FQ.otherSubD (k + J) (dep.map (symVar k))) :=
  (RingEquiv.subfieldCongr (subD_eq (k + J) (dep.map (symVar k)))).toRingHom

theorem mapF_subD_eq {n : ℕ} (f : LvlK ↥(subD (k + J) (dep.map (symVar k))) n) :
    LvlK.mapF (subD (k + J) (dep.map (symVar k))).subtype n f =
      LvlK.mapRH (FQ.otherSubD (k + J) (dep.map (symVar k))).subtype n (LvlK.mapRH (eKD k J dep) n f) := by
  rw [LvlK.mapRH_mapRH]
  have : (FQ.otherSubD (k + J) (dep.map (symVar k))).subtype.comp (eKD k J dep) =
      (subD (k + J) (dep.map (symVar k))).subtype := RingHom.ext fun _ => rfl
  rw [this, LvlK.mapRH_coe]

/-- **The walk's reading of a mirror pair is its evaluation**: coefficients through `ρ₀`, the
dependent symbols through `ψ` (the `T` part read as `1`, as `wpEmb` does). -/
theorem F_wpEmb {n : ℕ} {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L]
    {Dd : Derivation ℤ (LvlK (FQ (k + J)) n) (LvlK (FQ (k + J)) n)} (P : Const.LocalSpec Dd L)
    (ψ : radRing rep k J dep →+* C)
    (ρ₀ : LvlK ↥(FQ.otherSubD (k + J) (dep.map (symVar k))) n →+* L)
    (hagR : ∀ a, LvlK.mapRH (FQ.otherSubD (k + J) (dep.map (symVar k))).subtype n a ∈ P.A ∧
      F P (LvlK.mapRH (FQ.otherSubD (k + J) (dep.map (symVar k))).subtype n a) = ρ₀ a)
    (hyread : ∀ y (hy : y ∈ radRing rep k J dep), LvlK.cst n y ∈ P.A ∧
      F P (LvlK.cst n y) = algebraMap C L (ψ ⟨y, hy⟩))
    (g : ℕ → L) (hg : ∀ j ∈ dep, ∀ hj : fv (m := k + J) (symVar k j) ∈ radRing rep k J dep,
      g (symVar k j) = algebraMap C L (ψ ⟨_, hj⟩))
    (p : WP (k + J) (dep.map (symVar k)) n) :
    wpEmb p ∈ P.A ∧ F P (wpEmb p) = evalW ((ρ₀.comp (LvlK.mapRH (eKD k J dep) n)))
      (fun i => if h : i < (dep.map (symVar k)).length then g (dep.map (symVar k))[i] else 1) p := by
  have hfvR : ∀ v ∈ dep.map (symVar k), fv (m := k + J) v ∈ radRing rep k J dep := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    rw [← RadDyn.symsFQ_getD k J j]
    exact σ_mem_radRing rep k J dep hj
  have hterm : ∀ t : List ℕ × LvlK ↥(subD (k + J) (dep.map (symVar k))) n,
      LvlK.cst n (((dep.map (symVar k)).zip t.1).map fun ve =>
        (if h : ve.1 < k + J + 1 then FQ.fvar (k + J) ⟨ve.1, h⟩ else 0) ^ ve.2).prod *
        LvlK.mapF (subD (k + J) (dep.map (symVar k))).subtype n t.2 ∈ P.A ∧
      F P (LvlK.cst n (((dep.map (symVar k)).zip t.1).map fun ve =>
        (if h : ve.1 < k + J + 1 then FQ.fvar (k + J) ⟨ve.1, h⟩ else 0) ^ ve.2).prod *
        LvlK.mapF (subD (k + J) (dep.map (symVar k))).subtype n t.2) =
      ρ₀ (LvlK.mapRH (eKD k J dep) n t.2) *
        monE (fun i => if h : i < (dep.map (symVar k)).length then g (dep.map (symVar k))[i] else 1) 0 t.1 := by
    intro t
    rw [cst_prod_map, mapF_subD_eq]
    have hfac : ∀ x ∈ (((dep.map (symVar k)).zip t.1).map fun ve =>
        LvlK.cst n ((if h : ve.1 < k + J + 1 then FQ.fvar (k + J) ⟨ve.1, h⟩ else 0) ^ ve.2)), x ∈ P.A := by
      intro x hx
      obtain ⟨ve, hve, rfl⟩ := List.mem_map.mp hx
      rw [map_pow]
      exact (LocalSpecF.pow_mem (hyread _ (hfvR _ (List.of_mem_zip hve).1)).1 _).1
    obtain ⟨hp1, hp2⟩ := list_prod_memF _ hfac
    obtain ⟨hc1, hc2⟩ := hagR (LvlK.mapRH (eKD k J dep) n t.2)
    refine ⟨P.A.mul_mem hp1 hc1, ?_⟩
    rw [F_mul hp1 hc1, hp2, hc2, mul_comm, monE_zipD, List.drop_zero, List.map_map]
    congr 1
    refine congrArg List.prod (List.map_congr_left fun ve hve => ?_)
    obtain ⟨v, a⟩ := ve
    have hv := (List.of_mem_zip hve).1
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_apply, map_pow]
    show F P ((LvlK.cst n) (fv (m := k + J) (symVar k j)) ^ a) = _
    rw [(LocalSpecF.pow_mem (hyread _ (hfvR _ hv)).1 _).2, (hyread _ (hfvR _ hv)).2,
      hg j hj (hfvR _ hv)]
  unfold wpEmb evalW
  obtain ⟨hs1, hs2⟩ := list_sum_memF _ fun x hx => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx; exact (hterm t).1
  refine ⟨hs1, ?_⟩
  rw [hs2, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  rw [(hterm t).2]
  rfl

end FRead2


/-! ## Canonical denominators read as nonzero -/

section Den
open MvPolynomial
variable {m : ℕ}

theorem spToFQ_eq_evF (s : SP) : RadDyn.spToFQ (m := m) s = evF m (denK m s) := by
  apply FQ.toFrac_injective
  rw [RadDyn.toFrac_spToFQ]
  exact (toFrac_evF _).symm

/-- **The canonical denominator divides every denominator**: if `x = P/Q`, then `Q = c·d` with `d`
the canonical representative's denominator. -/
theorem canonDen_dvd {x : FQ m} {P Q : MvPolynomial (Fin (m + 1)) ℤ} (hQ0 : Q ≠ 0)
    (hx : evF m P / evF m Q = x) : ∃ c, Q = c * denK m (repCanon x).d.val := by
  classical
  obtain ⟨N, Dn, c', hrel, hN, hD⟩ := UniqueFactorizationMonoid.exists_reduced_factors' P Q hQ0
  have hc0 : c' ≠ 0 := by rintro rfl; rw [zero_mul] at hD; exact hQ0 hD.symm
  have hD0 : Dn ≠ 0 := by rintro rfl; rw [mul_zero] at hD; exact hQ0 hD.symm
  have hxND : evF m N / evF m Dn = x := by
    rw [← hx, ← hN, ← hD, map_mul, map_mul, mul_div_mul_left _ _ (evF_ne_zero hc0)]
  obtain ⟨n1, hn1, bn1, en1, -⟩ := exists_rep_free (m + 1) [] N (fun w _ h => by simp at h)
  obtain ⟨d1, hd1, bd1, ed1, -⟩ := exists_rep_free (m + 1) [] Dn (fun w _ h => by simp at h)
  have hd1z : d1.isZero = false := by
    cases h : d1.isZero
    · rfl
    · exfalso
      have := SP.den_isZero h
      rw [ed1] at this
      exact hD0 (rename_injective _ Fin.val_injective (by rw [this, map_zero]))
  obtain ⟨n, d, N', D', u, hn, bn, en, hd, bd, ed, hdz, hl, hrel', hxND', hu⟩ :
      ∃ (n d : SP) (N' D' u : MvPolynomial (Fin (m + 1)) ℤ), SP.WF n ∧ SP.varsBelow (m + 1) n ∧
        SP.den n = rename (fun i : Fin (m + 1) => (i : ℕ)) N' ∧ SP.WF d ∧ SP.varsBelow (m + 1) d ∧
        SP.den d = rename (fun i : Fin (m + 1) => (i : ℕ)) D' ∧
        d.isZero = false ∧ 0 < SP.lint d ∧ IsRelPrime N' D' ∧ evF m N' / evF m D' = x ∧ Dn = u * D' := by
    rcases lt_or_gt_of_ne (CanonProof.lint_ne_zero d1 hd1 hd1z) with hneg | hpos
    · refine ⟨SP.neg n1, SP.neg d1, -N, -Dn, -1, (SP.wf_neg hn1 bn1).1, (SP.wf_neg hn1 bn1).2,
        by rw [SP.den_neg, en1, map_neg], (SP.wf_neg hd1 bd1).1, (SP.wf_neg hd1 bd1).2,
        by rw [SP.den_neg, ed1, map_neg], by rw [SP.isZero_neg]; exact hd1z,
        by rw [CanonProof.lint_neg]; omega, hrel.neg_left.neg_right, ?_, by ring⟩
      rw [map_neg, map_neg, neg_div_neg_eq]; exact hxND
    · exact ⟨n1, d1, N, Dn, 1, hn1, bn1, en1, hd1, bd1, ed1, hd1z, hpos, hrel, hxND, by ring⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨n0, d0, c0, h0, e0⟩ := canonWith_spec canonFast a
  have dn : denK m n = N' := CanonProof.denK_of_rep hn bn en
  have dd : denK m d = D' := CanonProof.denK_of_rep hd bd ed
  have hD'0 : D' ≠ 0 := by
    rw [← dd]; intro h0'
    have := (denK_eq_zero_iff hd bd).mp h0'
    rw [hdz] at this; cases this
  have hAd : denK m a.d.val ≠ 0 := a.d.denK_ne_zero a.hd
  have hcls : denK m n * denK m a.d.val = denK m a.n.val * denK m d := by
    rw [dn, dd]
    apply evF_injective
    have hk : FQ.mk a = evF m (denK m a.n.val) / evF m (denK m a.d.val) := mk_eq_evF a
    have hx' : evF m N' / evF m D' = FQ.mk a := hxND'
    rw [hk, div_eq_div_iff (evF_ne_zero hD'0) (evF_ne_zero hAd)] at hx'
    rw [map_mul, map_mul, hx']
  obtain ⟨cert, hok⟩ := CanonProof.okCanon_of a hn bn hd bd hdz hl hcls (by rw [dn, dd]; exact hrel')
  obtain ⟨-, rd⟩ := okCanon_unique hok h0
  refine ⟨c' * u, ?_⟩
  show Q = c' * u * denK m (canon a).d.val
  unfold canon
  rw [e0]
  show Q = c' * u * denK m d0
  rw [← rd, dd, ← hD, hu]; ring

section Good
variable (rep : FQRep) (k J : ℕ) (dep : List ℕ) {C : Type} [Field C]

/-- A constant written over a denominator that `ψ` reads as nonzero. -/
def GoodC (ψ : radRing rep k J dep →+* C) (x : FQ (k + J)) : Prop :=
  ∃ P Q, Q ≠ 0 ∧ evF (k + J) P / evF (k + J) Q = x ∧ ψ ⟨_, evF_mem_radRing rep k J dep Q⟩ ≠ 0

variable {rep k J dep}

/-- **The canonical denominator of a good constant is read as nonzero.** -/
theorem GoodC.den_ne_zero {ψ : radRing rep k J dep →+* C} {x : FQ (k + J)} (h : GoodC rep k J dep ψ x) :
    ψ ⟨_, evF_mem_radRing rep k J dep (denK (k + J) (repCanon x).d.val)⟩ ≠ 0 := by
  obtain ⟨P, Q, hQ0, hx, hψ⟩ := h
  obtain ⟨c, hc⟩ := canonDen_dvd hQ0 hx
  intro h0
  apply hψ
  have : (⟨_, evF_mem_radRing rep k J dep Q⟩ : radRing rep k J dep) =
      ⟨_, evF_mem_radRing rep k J dep c⟩ * ⟨_, evF_mem_radRing rep k J dep (denK (k + J) (repCanon x).d.val)⟩ :=
    Subtype.ext (by simp only [hc, Subring.coe_mul]; exact map_mul _ _ _)
  rw [this, map_mul, h0, mul_zero]

theorem GoodC.mul {ψ : radRing rep k J dep →+* C} {x y : FQ (k + J)} (hx : GoodC rep k J dep ψ x)
    (hy : GoodC rep k J dep ψ y) : GoodC rep k J dep ψ (x * y) := by
  obtain ⟨P, Q, hQ0, rfl, hψ⟩ := hx
  obtain ⟨P', Q', hQ0', rfl, hψ'⟩ := hy
  refine ⟨P * P', Q * Q', mul_ne_zero hQ0 hQ0', by rw [map_mul, map_mul, div_mul_div_comm], ?_⟩
  have : (⟨_, evF_mem_radRing rep k J dep (Q * Q')⟩ : radRing rep k J dep) =
      ⟨_, evF_mem_radRing rep k J dep Q⟩ * ⟨_, evF_mem_radRing rep k J dep Q'⟩ :=
    Subtype.ext (by simp only [Subring.coe_mul]; exact map_mul _ _ _)
  rw [this, map_mul]; exact mul_ne_zero hψ hψ'

theorem GoodC.one {ψ : radRing rep k J dep →+* C} : GoodC rep k J dep ψ 1 :=
  ⟨1, 1, one_ne_zero, by simp, by
    have : (⟨_, evF_mem_radRing rep k J dep 1⟩ : radRing rep k J dep) = 1 := Subtype.ext (by simp)
    rw [this, map_one]; exact one_ne_zero⟩

/-- An element of `R_D` with nonzero reading is good, and so is its inverse. -/
theorem goodC_of_radRing {ψ : radRing rep k J dep →+* C} (κ' : FQ (k + J) →+* C)
    (hψF : ∀ y (hy : y ∈ radRing rep k J dep), y ∈ freeField rep k J dep → ψ ⟨y, hy⟩ = κ' y)
    {x : FQ (k + J)} (hx : x ∈ radRing rep k J dep) :
    GoodC rep k J dep ψ x ∧ (ψ ⟨x, hx⟩ ≠ 0 → GoodC rep k J dep ψ x⁻¹) := by
  obtain ⟨a, b, hb, hb0, rfl⟩ := radRing_rep rep k J dep hx
  have hbF := evF_mem_freeField rep k J dep hb
  have hψb : ψ ⟨_, evF_mem_radRing rep k J dep b⟩ ≠ 0 := by
    rw [hψF _ _ hbF]; exact (map_ne_zero κ').mpr (evF_ne_zero hb0)
  refine ⟨⟨a, b, hb0, rfl, hψb⟩, fun hne => ?_⟩
  have hmul : (⟨_, hx⟩ : radRing rep k J dep) * ⟨_, evF_mem_radRing rep k J dep b⟩ =
      ⟨_, evF_mem_radRing rep k J dep a⟩ :=
    Subtype.ext (by show _ * evF (k + J) b = evF (k + J) a; exact div_mul_cancel₀ _ (evF_ne_zero hb0))
  have hψa : ψ ⟨_, evF_mem_radRing rep k J dep a⟩ ≠ 0 := by
    rw [← hmul, map_mul]; exact mul_ne_zero hne hψb
  have ha0 : a ≠ 0 := by rintro rfl; apply hψa; rw [show (⟨_, evF_mem_radRing rep k J dep 0⟩ :
    radRing rep k J dep) = 0 from Subtype.ext (by simp), map_zero]
  exact ⟨b, a, ha0, by rw [inv_div], hψa⟩

theorem GoodC.zpow {ψ : radRing rep k J dep →+* C} (κ' : FQ (k + J) →+* C)
    (hψF : ∀ y (hy : y ∈ radRing rep k J dep), y ∈ freeField rep k J dep → ψ ⟨y, hy⟩ = κ' y)
    {x : FQ (k + J)} (hx : x ∈ radRing rep k J dep) (hne : ψ ⟨x, hx⟩ ≠ 0) :
    ∀ z : ℤ, GoodC rep k J dep ψ (x ^ z) := by
  obtain ⟨hg, hgi⟩ := goodC_of_radRing κ' hψF hx
  have hp : ∀ (y : FQ (k + J)), GoodC rep k J dep ψ y → ∀ n : ℕ, GoodC rep k J dep ψ (y ^ n) := by
    intro y hy n
    induction n with
    | zero => rw [pow_zero]; exact GoodC.one
    | succ n ih => rw [pow_succ]; exact ih.mul hy
  intro z
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]; exact hp x hg n
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hp _ (hgi hne) n

end Good

end Den

end Risch.S2b
