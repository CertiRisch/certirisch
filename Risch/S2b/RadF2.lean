import Risch.S2b.RadDen

/-!
# ADR 0064 N1-S4 (F2): the mirror's denominator for `top` reads as nonzero

At the realization (`rad_setup0`: the walk's reading `F I.P`, `ρ₀` on the free tower, `ψ` on `R_D`), the
constants the mirror reads are good (`goodC_consts`), so `den_read_ne_zero` applies with `Φ = F I.P`:
`mwalk_top_F`.
-/

namespace Risch.S2b
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b.RadDyn
open Risch.Build (ExpLog)
open scoped Differential
open LocalSpecF

section Consts
variable {rep : FQRep} {k J : ℕ} {dep : List ℕ} {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L]

theorem goodC_of_freeField {ψ : radRing rep k J dep →+* C} (κ' : FQ (k + J) →+* C)
    (hψF : ∀ y (hy : y ∈ radRing rep k J dep), y ∈ freeField rep k J dep → ψ ⟨y, hy⟩ = κ' y)
    {x : FQ (k + J)} (hx : x ∈ freeField rep k J dep) : GoodC rep k J dep ψ x := by
  obtain ⟨a, -, b, hb, hb0, rfl⟩ := freeField_rep rep k J dep hx
  refine ⟨a, b, hb0, rfl, ?_⟩
  rw [hψF _ _ (evF_mem_freeField rep k J dep hb)]
  exact (map_ne_zero κ').mpr (evF_ne_zero hb0)

/-- **The constants the mirror reads are good**: inputs' constants, `0`, the ledger's `combB`, and
`(combA − 0)/N`. -/
theorem goodC_consts {ψ : radRing rep k J dep →+* C} (κ' : FQ (k + J) →+* C)
    (hψF : ∀ y (hy : y ∈ radRing rep k J dep), y ∈ freeField rep k J dep → ψ ⟨y, hy⟩ = κ' y)
    (S : ExpLog L) (Lg : List (LedgerE (FQ (k + J))))
    (hψL : ∀ ent ∈ Lg, ∃ (ha : ent.a (cfFQ rep k J).σ ∈ radRing rep k J dep)
        (hb : ent.b (cfFQ rep k J).σ ∈ radRing rep k J dep),
      algebraMap C L (ψ ⟨_, ha⟩) ∈ S.A ∧ match ent with
        | .logK _ _ _ true => S.E (2 * algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩) ^ 2
        | _ => S.E (algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩))
    (y : FQ (k + J))
    (hy : (∃ c₀, y = (cfFQ rep k J).ι c₀) ∨ y = 0 ∨ (∃ mm, y = combB (cfFQ rep k J).σ Lg mm) ∨
      (∃ (mm : List ℤ) (N : ℕ), y = (combA (cfFQ rep k J).σ Lg mm - 0) / (N : FQ (k + J)))) :
    GoodC rep k J dep ψ y := by
  have hbne : ∀ ent ∈ Lg, ∃ hb : ent.b (cfFQ rep k J).σ ∈ radRing rep k J dep, ψ ⟨_, hb⟩ ≠ 0 := by
    intro ent he
    obtain ⟨ha, hb, hA, hE⟩ := hψL ent he
    refine ⟨hb, fun h0 => ?_⟩
    rcases ent with ⟨i, c, b, _ | _⟩ | ⟨i, a⟩
    · exact S.P_ne_zero _ (S.E_mem _ hA) (by rw [hE, h0, map_zero])
    · have h2 : (2 : L) * algebraMap C L (ψ ⟨_, ha⟩) ∈ S.A := by
        rw [two_mul]; exact S.A.add_mem hA hA
      exact S.P_ne_zero _ (S.E_mem _ h2) (by rw [hE, h0, map_zero, zero_pow two_ne_zero])
    · exact S.P_ne_zero _ (S.E_mem _ hA) (by rw [hE, h0, map_zero])
  rcases hy with ⟨c₀, rfl⟩ | rfl | ⟨mm, rfl⟩ | ⟨mm, N, rfl⟩
  · exact goodC_of_freeField κ' hψF (ι_mem_freeField rep k J dep c₀)
  · exact goodC_of_freeField κ' hψF (Subfield.zero_mem _)
  · unfold combB
    have key : ∀ l : List (LedgerE (FQ (k + J)) × ℤ), (∀ em ∈ l, em.1 ∈ Lg) →
        GoodC rep k J dep ψ (l.foldr (fun em acc => zpowB (em.1.b (cfFQ rep k J).σ) em.2 * acc) 1) := by
      intro l hl
      induction l with
      | nil => exact GoodC.one
      | cons em l ih =>
        rw [List.foldr_cons, zpowB_eq]
        obtain ⟨hb, hne⟩ := hbne em.1 (hl em List.mem_cons_self)
        exact (GoodC.zpow κ' hψF hb hne em.2).mul (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact key _ fun em hem => (List.of_mem_zip hem).1
  · have hA : combA (cfFQ rep k J).σ Lg mm - 0 ∈ radRing rep k J dep := by
      rw [sub_zero]
      unfold combA
      have key : ∀ l : List (LedgerE (FQ (k + J)) × ℤ), (∀ em ∈ l, em.1 ∈ Lg) →
          l.foldr (fun em acc => (em.2 : FQ (k + J)) * em.1.a (cfFQ rep k J).σ + acc) 0 ∈
            radRing rep k J dep := by
        intro l hl
        induction l with
        | nil => exact Subring.zero_mem _
        | cons em l ih =>
          rw [List.foldr_cons]
          obtain ⟨ha, -⟩ := hψL em.1 (hl em List.mem_cons_self)
          exact Subring.add_mem _ (Subring.mul_mem _ (intCast_mem _ _) ha)
            (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
      exact key _ fun em hem => (List.of_mem_zip hem).1
    rw [div_eq_mul_inv]
    exact (goodC_of_radRing κ' hψF hA).1.mul
      (goodC_of_freeField κ' hψF (Subfield.inv_mem _ (natCast_mem _ N)))

end Consts
set_option maxHeartbeats 800000 in
/-- **(F2): the mirror's pair for `top`, its denominator read as nonzero** at the realization. -/
theorem mwalk_top_F (rep : FQRep) {k : ℕ} (e₀ : ExprK (FQ k)) (c : RepCertC (FQ k) (FQ (k + nEL e₀)))
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hW : c.hasW = false) (dep : List ℕ)
    (hT : ∀ v ∈ dep.map (symVar k), towerFreeOfVar canonRep v o.T = true) (hsh : ∀ x ∈ o.sh, x = 0)
    {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L]
    (κ : FQ k →+* C) (S : ExpLog L) (X : L) (hdef : e₀.Defined ((algebraMap C L).comp κ) S X)
    (κ' : FQ (k + nEL e₀) →+* C) (ψ : radRing rep k (nEL e₀) dep →+* C)
    (hψF : ∀ y (hy : y ∈ radRing rep k (nEL e₀) dep), y ∈ freeField rep k (nEL e₀) dep → ψ ⟨y, hy⟩ = κ' y)
    (hψL : ∀ ent ∈ o.ledger, ∃ (ha : ent.a (cfFQ rep k (nEL e₀)).σ ∈ radRing rep k (nEL e₀) dep)
        (hb : ent.b (cfFQ rep k (nEL e₀)).σ ∈ radRing rep k (nEL e₀) dep),
      algebraMap C L (ψ ⟨_, ha⟩) ∈ S.A ∧ match ent with
        | .logK _ _ _ true => S.E (2 * algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩) ^ 2
        | _ => S.E (algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩))
    (P0 : Const.LocalSpec (0 : Derivation ℤ (FQ (k + nEL e₀)) (FQ (k + nEL e₀))) L)
    (I : SpecInvC P0 (algebraMap C L).fieldRange ((algebraMap C L).comp κ) e₀ S X
      ⟨o.n, o.T, o.vals, o.sh⟩)
    (ρ₀ : LvlK ↥(FQ.otherSubD (k + nEL e₀) (dep.map (symVar k))) o.n →+* L)
    (hagR : ∀ a, LvlK.mapRH (FQ.otherSubD (k + nEL e₀) (dep.map (symVar k))).subtype o.n a ∈ I.P.A ∧
      F I.P (LvlK.mapRH (FQ.otherSubD (k + nEL e₀) (dep.map (symVar k))).subtype o.n a) = ρ₀ a)
    (hyread : ∀ y (hy : y ∈ radRing rep k (nEL e₀) dep), LvlK.cst o.n y ∈ I.P.A ∧
      F I.P (LvlK.cst o.n y) = algebraMap C L (ψ ⟨y, hy⟩)) (G : ℕ) :
    ∃ A B, mwalkW (D := dep.map (symVar k)) canonRep G o.n (cfFQ rep k (nEL e₀)).σ c.ledger
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms c.visit = some (A, B) ∧
      WfV ((dep.map (symVar k)).length + G) A ∧ WfV ((dep.map (symVar k)).length + G) B ∧
      TZ A ∧ TZ B ∧ wpEmb B ≠ 0 ∧ o.top = wpEmb A / wpEmb B ∧ F I.P (wpEmb B) ≠ 0 := by
  classical
  have hι : Function.Injective (cfFQ rep k (nEL e₀)).ι := (liftHom k (nEL e₀)).injective
  have hW' := noW_of_hasW hW
  obtain ⟨-, -, -, s, hwk, -, v, dsc, hgv, rfl⟩ := repOfC_ok_walk h
  obtain ⟨n0, T0, val0, sh0⟩ := s
  have hvis := walk_val_visited hW' hwk
  have hcovC := repOfC_covers h hW
  have hinit : (StC.init : StC (FQ (k + nEL e₀))) =
      embSt (⟨0, .base, []⟩ : MSt (k + nEL e₀) (dep.map (symVar k))) [] := rfl
  unfold walkC at hwk
  rw [hinit] at hwk
  obtain ⟨s', hs', he, hG, hrel, hz⟩ := mwalk_rel G c.visit [] ⟨0, .base, []⟩ _ []
    (fun _ h => by simp at h) (fun _ h => by simp at h) hW' hwk hT hsh
  cases he
  have hTZ := mwalkW_TZ canonRep G _ _ _ c.visit _ s' (fun _ h => by simp at h) hs'
  obtain ⟨ab, hab, hvab, h1, h2, h3⟩ := embSt_get_some hG hgv
  set sub := (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms with hsubdef
  -- the readings
  set g : ℕ → L := fun v => if hv : fv (m := k + nEL e₀) v ∈ radRing rep k (nEL e₀) dep then
    algebraMap C L (ψ ⟨_, hv⟩) else 0 with hgdef
  have hg : ∀ j ∈ dep, ∀ hj : fv (m := k + nEL e₀) (symVar k j) ∈ radRing rep k (nEL e₀) dep,
      g (symVar k j) = algebraMap C L (ψ ⟨_, hj⟩) := fun j _ hj => by simp [hgdef, hj]
  have hFw := F_wpEmb rep k (nEL e₀) dep I.P ψ ρ₀ hagR hyread g hg
  have hval : ∀ q ab', s'.get q = some ab' →
      wpEmb ab'.1 / wpEmb ab'.2 ∈ I.P.A ∧ F I.P (wpEmb ab'.1 / wpEmb ab'.2) =
        (e₀.subterms.getD q .x).eval ((algebraMap C L).comp κ) S X := by
    intro q ab' hq
    have hget : (embSt s' sh0).get q = some (wpEmb ab'.1 / wpEmb ab'.2) := by
      rw [embSt_get, hq]; rfl
    exact I.hval _ (StC.mem_val_of_get hget)
  have hden := den_read_ne_zero (cfFQ rep k (nEL e₀)).σ c.ledger (cfFQ rep k (nEL e₀)).ι hι e₀ c.visit s' _
    hG (fun qa hqa => hrel qa (by simpa using hqa)) hz
    (fun t ht => by
      have hlt : posOf sub (t.mapC (cfFQ rep k (nEL e₀)).ι) < sub.length := by
        rw [hsubdef, subterms_mapC hι, posOf_map hι, List.length_map]
        exact List.idxOf_lt_length_of_mem ht
      obtain ⟨w, hw⟩ := hcovC _ (by simpa [hsubdef] using hlt)
      exact hvis _ (List.mem_map.mpr ⟨_, hw, rfl⟩))
    (fun t => t.eval ((algebraMap C L).comp κ) S X) I.P.A (F I.P) (fun P => (hFw P).1)
    (fun q ab' hq => (hval q ab' hq).1) (fun a ha b hb => I.P.A.mul_mem ha hb)
    (fun a ha b hb => F_mul ha hb) F_one (fun q ab' hq => (hval q ab' hq).2)
    (fun b hb => (Risch.Trig.ExprK.defined_of_mem_subterms hb hdef).2)
    (fun b z hb hz0 => (Risch.Trig.ExprK.defined_of_mem_subterms hb hdef).2 hz0)
    (fun y hy => by
      have hgood := goodC_consts κ' hψF S c.ledger (fun ent he => by
        obtain ⟨ha, hb, hA, hE⟩ := hψL ent he
        exact ⟨ha, hb, hA, by rcases ent with ⟨_, _, _, _ | _⟩ | ⟨_, _⟩ <;> exact hE⟩) y hy
      have hmem := evF_mem_radRing rep k (nEL e₀) dep (denK (k + nEL e₀) (repCanon y).d.val)
      rw [spToFQ_eq_evF, (hyread _ hmem).2]
      exact (map_ne_zero _).mpr hgood.den_ne_zero)
  have hlast : posOf sub (e₀.mapC (cfFQ rep k (nEL e₀)).ι) = sub.length - 1 := by
    have hl : sub[sub.length - 1]? = some (e₀.mapC (cfFQ rep k (nEL e₀)).ι) :=
      ExprK.getElem?_subterms_last _
    have hlen : sub.length - 1 < sub.length := by
      have : 0 < sub.length := List.length_pos_of_ne_nil (by intro h0; rw [h0] at hl; simp at hl)
      omega
    rw [List.getElem?_eq_getElem hlen, Option.some.injEq] at hl
    unfold posOf
    conv_lhs => rw [← hl]
    exact List.Nodup.idxOf_getElem (ExprK.nodup_subterms' _) _ hlen
  have hF := hden e₀ (List.mem_of_getElem? (ExprK.getElem?_subterms_last e₀)) ab (by rw [hlast]; exact hab)
  refine ⟨ab.1, ab.2, ?_, h1, h2, (hTZ.get hab).1, (hTZ.get hab).2, h3, hvab, hF⟩
  unfold mwalkW
  simp only [Option.bind_eq_bind, hs', Option.bind_some, hab, dite_true]
  rfl

/-- **(F1): evaluation is injective on box-reduced polynomials.** At a differential realization `ρ₀` of
a regular free tower with constants read by `κ'`, the radical monomials, independent over `κ'(F)`
(the degree clause), stay independent over `ρ₀`'s image (Kolchin's `linIndep_const_sub`). -/
theorem F1_inj {m n : ℕ} {Kp Fr : Subfield (FQ m)} (hKF : Kp ≤ Fr) {C L : Type} [Field C] [Field L]
    [Differential L] [Algebra C L] (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (T₀ : TowerK Kp n) (hreg₀ : IsRegularTowerK T₀) (ρ₀ : LvlK Kp n →+* L)
    (hDρ : ∀ a, ρ₀ (T₀.D a) = (ρ₀ a)′) (κ' : FQ m →+* C)
    (hcρ : ∀ c, ρ₀ (LvlK.cst n c) = algebraMap C L (κ' c)) (box : List (List ℕ)) (y : {e // e ∈ box} → C)
    (hli : LinearIndependent (κ'.comp Fr.subtype).fieldRange y) :
    ∀ c : {e // e ∈ box} → LvlK Kp n, ∑ e, ρ₀ (c e) * algebraMap C L (y e) = 0 → ∀ e, c e = 0 := by
  classical
  set M : Subfield L := ρ₀.fieldRange with hMdef
  have hM : ∀ x ∈ M, x′ ∈ M := by
    rintro _ ⟨a, rfl⟩; exact ⟨T₀.D a, hDρ a⟩
  set Kc : Subfield L := ((algebraMap C L).comp (κ'.comp Fr.subtype)).fieldRange with hKcdef
  have hKc : ∀ x ∈ M, x′ = 0 → x ∈ Kc := by
    rintro _ ⟨a, rfl⟩ h0
    have hD0 : T₀.D a = 0 := ρ₀.injective (by rw [hDρ, h0, map_zero])
    obtain ⟨c, rfl⟩ := hreg₀ a hD0
    exact ⟨⟨c, hKF c.2⟩, by rw [hcρ]; rfl⟩
  set yv : {e // e ∈ box} → L := fun e => algebraMap C L (y e) with hyv
  have hy : ∀ e, (yv e)′ = 0 := fun e => hconst _
  have hliK : ∀ c : {e // e ∈ box} → L, (∀ i, c i ∈ Kc) → ∑ i, c i * yv i = 0 → ∀ i, c i = 0 := by
    intro c hc hs i
    choose d hd using hc
    have hz := Fintype.linearIndependent_iff.mp hli
      (fun e => (⟨κ' (d e : FQ m), ⟨d e, rfl⟩⟩ : (κ'.comp Fr.subtype).fieldRange)) (by
        apply (algebraMap C L).injective
        rw [map_zero, ← hs, map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Subfield.smul_def, smul_eq_mul, map_mul, ← hd e]
        rfl) i
    rw [← hd i]
    have : κ' (d i : FQ m) = 0 := congrArg Subtype.val hz
    simp [this]
  have hkol := linIndep_const_sub M hM Kc hKc yv hy hliK
  intro c hs e
  have := hkol (fun e => ρ₀ (c e)) (fun e => ⟨c e, rfl⟩) hs e
  exact ρ₀.injective (by rw [this, map_zero])


end Risch.S2b
