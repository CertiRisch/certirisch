import Risch.S2b.BoxRed
import Risch.S2b.WPEval
import Risch.S2b.RadSound
import Risch.S2b.CompleteOn

/-!
# ADR 0064 §16.20: `HypRad`'s degree clause from `KummerRun`

The lead's condition on leaving the degree clause out of `S2bInN1` (2026-12-13): its derivation from
`KummerRun` is a proved lemma. `degClause_of_kummer`: if `F[T]/(T_g^{n_g} − w_g)` is a field (the body
of `KummerRun` for a certificate's generators) and a reading `κ'`, `ψ` reads the ledger consistently
(the body of `LedgerIndepN1`), then the radical monomials `Π ψ(θ_g)^{e_g}`, `e ∈ boxIdx`, are linearly
independent over `κ'(F)`: `HypRad`'s last clause, in its own form.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I MvPolynomial
open Risch.Build (ExpLog)

/-- The product over a zip of equal-length lists, as a product over `Fin`. -/
theorem prod_zip_pow_eq {E : Type*} [CommMonoid E] :
    ∀ (vs : List E) (e : List ℕ) (h : e.length = vs.length),
      ((vs.zip e).map fun te => te.1 ^ te.2).prod =
        ∏ g : Fin vs.length, vs.get g ^ e.getD g 0
  | [], e, _ => by simp
  | v :: vs, [], h => by simp at h
  | v :: vs, a :: e, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.zip_cons_cons, List.map_cons, List.prod_cons, prod_zip_pow_eq vs e h]
    show _ = ∏ g : Fin (vs.length + 1), (v :: vs).get g ^ (a :: e).getD g 0
    rw [Fin.prod_univ_succ]
    simp

/-- **Box-index families.** Linear independence over the `Fin`-indexed box carries to `boxIdx`. -/
theorem linIndep_boxIdx {E : Type*} [Field E] (R : Subfield E) (ns : List ℕ) (vs : List E)
    (hl : vs.length = ns.length)
    (h : LinearIndependent R (fun e : BoxRed.Box (fun g : Fin vs.length => ns.getD g 0) =>
      ∏ g, vs.get g ^ e.1 g)) :
    LinearIndependent R (fun e : {e // e ∈ boxIdx ns} =>
      ((vs.zip e.1).map fun te => te.1 ^ te.2).prod) := by
  let toB : {e // e ∈ boxIdx ns} → BoxRed.Box (fun g : Fin vs.length => ns.getD g 0) :=
    fun e => ⟨fun g => e.1.getD g 0, fun g => by
      obtain ⟨hlen, hlt⟩ := (RadDyn.mem_boxIdx ns e.1).mp e.2
      exact hlt g (by have := g.2; omega)⟩
  have hinj : Function.Injective toB := by
    intro a b hab
    have ha := ((RadDyn.mem_boxIdx ns a.1).mp a.2).1
    have hb := ((RadDyn.mem_boxIdx ns b.1).mp b.2).1
    apply Subtype.ext
    apply List.ext_getElem (by omega)
    intro i hi1 hi2
    have := congrFun (congrArg Subtype.val hab) ⟨i, by omega⟩
    simp only [toB] at this
    rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at this
    exact this
  have := h.comp toB hinj
  convert this using 1
  funext e
  have hlen := ((RadDyn.mem_boxIdx ns e.1).mp e.2).1
  rw [Function.comp_apply, prod_zip_pow_eq vs e.1 (by omega)]

variable {k : ℕ}

set_option maxHeartbeats 1600000 in
/-- **`HypRad`'s degree clause from `KummerRun`** (ADR 0064 §16.20, the lead's condition). Given a
checked certificate, the Kummer field of its generators over `F` (`KummerRun`'s body), and a reading
`κ'`, `ψ` agreeing on `F` that reads every ledger entry consistently (`LedgerIndepN1`'s body), the
radical monomials are linearly independent over `κ'(F)`. -/
theorem degClause_of_kummer (rep : FQRep) (k J : ℕ) (Lg : List (LedgerE (FQ (k + J))))
    (rc : RadCert) (hc : rc.check rep k (cfFQ rep k J).σ Lg = true)
    (w : Fin rc.gens.length → freeField rep k J rc.dep)
    (hw : ∀ g, (w g : FQ (k + J)) = freeMono (cfFQ rep k J).σ Lg (rc.gens.get g).ns)
    (hF : IsField (MvPolynomial (Fin rc.gens.length) (freeField rep k J rc.dep) ⧸
      Ideal.span (Set.range fun g : Fin rc.gens.length =>
        MvPolynomial.X (R := freeField rep k J rc.dep) g ^ (rc.gens.get g).n -
          MvPolynomial.C (σ := Fin rc.gens.length) (w g))))
    {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L] (S : ExpLog L)
    (κ' : FQ (k + J) →+* C) (ψ : radRing rep k J rc.dep →+* C)
    (hψF : ∀ y (hy : y ∈ radRing rep k J rc.dep), y ∈ freeField rep k J rc.dep → ψ ⟨y, hy⟩ = κ' y)
    (hcons : ∀ ent ∈ Lg, ∃ (ha : ent.a (cfFQ rep k J).σ ∈ radRing rep k J rc.dep)
        (hb : ent.b (cfFQ rep k J).σ ∈ radRing rep k J rc.dep),
      algebraMap C L (ψ ⟨_, ha⟩) ∈ S.A ∧ match ent with
        | .logK _ _ _ true => S.E (2 * algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩) ^ 2
        | _ => S.E (algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩))
    (hθ : ∀ g ∈ rc.gens, g.mono (cfFQ rep k J).σ Lg ∈ radRing rep k J rc.dep) :
    LinearIndependent (κ'.comp (freeField rep k J rc.dep).subtype).fieldRange
      (fun e : {e // e ∈ boxIdx (rc.gens.map (·.n))} =>
        (((rc.gens.attach.zip e.1).map fun ge =>
          ψ ⟨ge.1.1.mono (cfFQ rep k J).σ Lg, hθ ge.1.1 ge.1.2⟩ ^ ge.2).prod : C)) := by
  classical
  have hFR : ∀ y ∈ freeField rep k J rc.dep, y ∈ radRing rep k J rc.dep := fun y hy => Subring.subset_closure (Or.inl hy)
  -- the ledger read for `radGen_sound`
  choose ha hb hAE using hcons
  have hE : ∀ ent (he : ent ∈ Lg), algebraMap C L (ψ ⟨_, ha ent he⟩) ∈ S.A ∧
      ((∀ i c b, ent ≠ .logK i c b true) →
        S.E (algebraMap C L (ψ ⟨_, ha ent he⟩)) = algebraMap C L (ψ ⟨_, hb ent he⟩)) := by
    intro ent he
    refine ⟨(hAE ent he).1, fun hne => ?_⟩
    have h2 := (hAE ent he).2
    cases ent with
    | logK i c b ab =>
      cases ab with
      | true => exact absurd rfl (hne i c b)
      | false => exact h2
    | expK i c => exact h2
  have hgc : ∀ g ∈ rc.gens, g.check rep k rc.dep (cfFQ rep k J).σ Lg = true := by
    have := hc
    unfold RadCert.check at this
    simp only [Bool.and_eq_true, List.all_eq_true] at this
    exact this.1.1.2
  -- the values
  let ρ : Fin rc.gens.length → C := fun g => ψ ⟨(rc.gens.get g).mono (cfFQ rep k J).σ Lg, hθ _ (List.get_mem rc.gens g)⟩
  have hn : ∀ g : Fin rc.gens.length, 0 < (rc.gens.get g).n := fun g => by
    have := hgc _ (List.get_mem rc.gens g)
    unfold RadGen.check at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    omega
  have hρ : ∀ g : Fin rc.gens.length, ρ g ^ (rc.gens.get g).n = (κ'.comp (freeField rep k J rc.dep).subtype) (w g) := by
    intro g
    have hwR : freeMono (cfFQ rep k J).σ Lg (rc.gens.get g).ns ∈ radRing rep k J rc.dep := by
      rw [← hw g]; exact hFR _ (w g).2
    rw [radGen_sound rep (cfFQ rep k J).σ Lg rc.dep _ (hgc _ (List.get_mem rc.gens g)) S (radRing rep k J rc.dep) ψ (fun e he => ha e he)
      (fun e he => hb e he) hE _ hwR]
    have : (⟨_, hwR⟩ : radRing rep k J rc.dep) = ⟨(w g : FQ (k + J)), hFR _ (w g).2⟩ := Subtype.ext (hw g).symm
    rw [this, hψF _ _ (w g).2]
    rfl
  have hli := BoxRed.linIndep_box_of_isField (fun g : Fin rc.gens.length => (rc.gens.get g).n) w hn hF
    (κ'.comp (freeField rep k J rc.dep).subtype) ρ hρ
  -- to the `boxIdx` form
  let vs : List C := rc.gens.attach.map fun g => ψ ⟨g.1.mono (cfFQ rep k J).σ Lg, hθ g.1 g.2⟩
  have hvl : vs.length = (rc.gens.map (·.n)).length := by simp [vs]
  have hvG : vs.length = rc.gens.length := by simp [vs]
  have key := linIndep_boxIdx _ (rc.gens.map (·.n)) vs hvl (by
    have hcast : ∀ g : Fin vs.length, vs.get g = ρ (g.cast hvG) := by
      intro g; simp [vs, ρ]
    have hns : ∀ g : Fin vs.length, (rc.gens.map (·.n)).getD g 0 = (rc.gens.get (g.cast hvG)).n := by
      intro g
      have hg : (g : ℕ) < rc.gens.length := by have := g.2; omega
      simp [List.getElem?_eq_getElem hg]
    let eB : BoxRed.Box (fun g : Fin vs.length => (rc.gens.map (·.n)).getD g 0) →
        BoxRed.Box (fun g : Fin rc.gens.length => (rc.gens.get g).n) :=
      fun e => ⟨fun g => e.1 (g.cast hvG.symm), fun g => by
        have := e.2 (g.cast hvG.symm)
        have h2 := hns (g.cast hvG.symm)
        simp only at this h2 ⊢
        rw [h2] at this; simpa using this⟩
    have hinj : Function.Injective eB := by
      intro a b h
      apply Subtype.ext; funext g
      have := congrFun (congrArg Subtype.val h) (g.cast hvG)
      simpa [eB] using this
    convert hli.comp eB hinj using 1
    funext e
    simp only [Function.comp_apply, eB]
    rw [← (finCongr hvG).prod_comp]
    refine Finset.prod_congr rfl fun g _ => ?_
    rw [hcast]; rfl)
  convert key using 2 with e
  simp only [vs]
  rw [List.zip_map_left, List.map_map]
  rfl

end Risch.S2b
