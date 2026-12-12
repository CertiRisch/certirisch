import Risch.S2b.RanRelWalk

/-!
# ADR 0064 N1.1: the ψ-walk over any subring (N6 for the radical route)

ADR 0051's ψ-walk (`walk_specInvψ`, `walk_topψ`) reads the certificate through a specialization of
`ι(K₀)[σ]`. The radical route's reading `ψ` is defined on `R_D = F[σ_D]` (N1-D6), which also contains
exponents like `1/σ₀`. The walk needs only a subring `R` containing `ι(K₀)`, the ledger's data and the
shifts, a reading of it that is `κ` on `ι(K₀)` and consistent with the ledger, and the scales'
division clause: `walk_specInvR`, `walk_topR`.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
open LocalSpecF

universe u

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **N6 over a subring `R`.** -/
theorem walk_specInvR (ι : K₀ → K) (J : ℕ) (σ : List K) (e₀ : ExprK K₀) (c : RepCertC K₀ K)
    (o : RepOutC K₀ K) (h : repOfC ι J σ (e₀.mapC ι) c = .ok o) (hW : c.hasW = false)
    {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L)
    (hX : X′ = 1) (R : Subring K) (ψ : R →+* C) (hιR : ∀ c₀, ι c₀ ∈ R)
    (hψι : ∀ c₀, ψ ⟨ι c₀, hιR c₀⟩ = κ c₀)
    (hL : ∀ ent ∈ o.ledger, ∃ (ha : ent.a σ ∈ R) (hb : ent.b σ ∈ R),
      algebraMap C L (ψ ⟨_, ha⟩) ∈ S.A ∧ match ent with
        | .logK _ _ _ true => S.E (2 * algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩) ^ 2
        | _ => S.E (algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩))
    (hsh : ∀ y ∈ o.sh, ∃ hy : y ∈ R, algebraMap C L (ψ ⟨y, hy⟩) ∈ S.A)
    (hdiv : ∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :
    Function.Injective ι ∧ ∃ P0 : Const.LocalSpec (0 : Derivation ℤ K K) L,
      (∀ a (ha : a ∈ R), a ∈ P0.A ∧ F P0 a = algebraMap C L (ψ ⟨a, ha⟩)) ∧
      (∀ c ∈ P0.A, F P0 c ∈ (algebraMap C L).fieldRange) ∧
      Nonempty (SpecInvC P0 (algebraMap C L).fieldRange ((algebraMap C L).comp κ) e₀ S X
        ⟨o.n, o.T, o.vals, o.sh⟩) := by
  obtain ⟨hσJ, hok, -, st, hw, -, v, dsc, -, rfl⟩ := repOfC_ok_walk h
  set κ'' : K₀ →+* L := (algebraMap C L).comp κ
  have hι : Function.Injective ι := by
    intro a b hab
    apply κ.injective
    rw [← hψι a, ← hψι b]
    congr 1; exact Subtype.ext hab
  obtain ⟨P0, hP0, hP0K⟩ := exists_locSpec R ((algebraMap C L).comp ψ) (fun a => hconst _)
    (algebraMap C L).fieldRange (fun a => ⟨ψ a, rfl⟩)
  have hP0Kc : ∀ c ∈ P0.A, F P0 c ∈ (algebraMap C L).fieldRange := fun c hc => by
    rw [F_of hc]; exact hP0K c hc
  have hP0F : ∀ a (ha : a ∈ R), a ∈ P0.A ∧ F P0 a = algebraMap C L (ψ ⟨a, ha⟩) := by
    intro a ha
    obtain ⟨h, hv⟩ := hP0 a ha
    exact ⟨h, by rw [F_of h]; exact hv⟩
  have hP0ι : ∀ c₀, ι c₀ ∈ P0.A ∧ F P0 (ι c₀) = κ'' c₀ := by
    intro c₀
    obtain ⟨h, hv⟩ := hP0F _ (hιR c₀)
    exact ⟨h, by rw [hv, hψι]; rfl⟩
  have hL' : ∀ ent ∈ c.ledger, ent.a σ ∈ P0.A ∧ ent.b σ ∈ P0.A ∧ F P0 (ent.a σ) ∈ S.A ∧
      FlagId S ent (F P0 (ent.a σ)) (F P0 (ent.b σ)) := by
    intro ent hent
    obtain ⟨ha, hb, hA', hE⟩ := hL ent hent
    obtain ⟨ha0, haF⟩ := hP0F _ ha
    obtain ⟨hb0, hbF⟩ := hP0F _ hb
    refine ⟨ha0, hb0, by rw [haF]; exact hA', ?_⟩
    rw [haF, hbF]
    rcases ent with ⟨_, _, _, _ | _⟩ | ⟨_, _⟩ <;> exact hE
  have hshP : ∀ y ∈ st.sh, y ∈ P0.A ∧ F P0 y ∈ S.A := by
    intro y hy
    obtain ⟨hyC, hyA⟩ := hsh y hy
    obtain ⟨h0, hF⟩ := hP0F _ hyC
    exact ⟨h0, by rw [hF]; exact hyA⟩
  have hW' : ∀ pa ∈ c.visit, ∀ u h, pa.2 ≠ .genW u h := by
    intro pa hpa u h' heq
    have : c.hasW = true := List.any_eq_true.mpr ⟨pa, hpa, by rw [heq]⟩
    rw [hW] at this; cases this
  have hloc := (ExprK.defined_iff κ'' S X e₀).mp hdef
  have key := walkC_induction' (σ := σ) (L := c.ledger) (sub := (e₀.mapC ι).subterms)
    (fun s => s.sh.length = s.n ∧ ((∀ y ∈ s.sh, y ∈ P0.A ∧ F P0 y ∈ S.A) →
      Nonempty (SpecInvC P0 (algebraMap C L).fieldRange κ'' e₀ S X s))) ⟨rfl, fun _ => SpecInvC.init hX⟩ ?_ hW' hw
  · exact ⟨hι, P0, hP0F, hP0Kc, key.2 hshP⟩
  · intro s' p a s'' hmem _ hv ⟨hs', ih⟩
    refine ⟨hv.len hs', fun hsh'' => ?_⟩
    obtain ⟨I⟩ := ih (fun y hy => hsh'' y (hv.sh_sub y hy))
    refine SpecInvC.visit hι hloc hP0ι hP0Kc hL' hv hs' (fun j => hsh'' _ (hv.sh_sub _ ?_))
      (fun h' ha => hsh'' _ (hv.genL_mem h' ha)) (fun d cv q m ha => hdiv _ hmem d cv q m ha) I
    simp only [StC.shF]
    rw [List.getD_eq_getElem _ _ (by rw [hs']; exact j.isLt)]
    exact List.getElem_mem _

/-- **N6 over a subring `R`, at the top.** -/
theorem walk_topR (ι : K₀ → K) (J : ℕ) (σ : List K) (e₀ : ExprK K₀) (c : RepCertC K₀ K)
    (o : RepOutC K₀ K) (h : repOfC ι J σ (e₀.mapC ι) c = .ok o) (hW : c.hasW = false)
    {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L)
    (hX : X′ = 1) (R : Subring K) (ψ : R →+* C) (hιR : ∀ c₀, ι c₀ ∈ R)
    (hψι : ∀ c₀, ψ ⟨ι c₀, hιR c₀⟩ = κ c₀)
    (hL : ∀ ent ∈ o.ledger, ∃ (ha : ent.a σ ∈ R) (hb : ent.b σ ∈ R),
      algebraMap C L (ψ ⟨_, ha⟩) ∈ S.A ∧ match ent with
        | .logK _ _ _ true => S.E (2 * algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩) ^ 2
        | _ => S.E (algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩))
    (hsh : ∀ y ∈ o.sh, ∃ hy : y ∈ R, algebraMap C L (ψ ⟨y, hy⟩) ∈ S.A)
    (hdiv : ∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :
    ∃ P0 : Const.LocalSpec (0 : Derivation ℤ K K) L,
      (∀ a (ha : a ∈ R), a ∈ P0.A ∧ F P0 a = algebraMap C L (ψ ⟨a, ha⟩)) ∧
      ∃ I : SpecInvC P0 (algebraMap C L).fieldRange ((algebraMap C L).comp κ) e₀ S X
        ⟨o.n, o.T, o.vals, o.sh⟩,
        o.top ∈ I.P.A ∧ F I.P o.top = e₀.eval ((algebraMap C L).comp κ) S X ∧
        ∀ p < e₀.subterms.length, ∃ w, (e₀.subterms.getD p .x).eval ((algebraMap C L).comp κ) S X =
          F I.P w ∧ F I.P w ∈ FldC (algebraMap C L).fieldRange X I.P := by
  obtain ⟨hιi, P0, hP0, -, ⟨I⟩⟩ := walk_specInvR ι J σ e₀ c o h hW κ hconst S X hX R ψ hιR hψι hL
    hsh hdiv hdef
  obtain ⟨-, -, -, st, -, -, v, dsc, hv, ho⟩ := repOfC_ok_walk h
  have hcov := repOfC_covers h hW
  have htopmem : ((e₀.mapC ι).subterms.length - 1, o.top) ∈ o.vals := by
    subst ho; exact StC.mem_val_of_get hv
  refine ⟨P0, hP0, I, (I.hval _ htopmem).1, ?_, fun p hp => ?_⟩
  · rw [(I.hval _ htopmem).2, subterms_mapC hιi, List.length_map,
      getD_of_getElem?K (ExprK.getElem?_subterms_last e₀)]
  · obtain ⟨w, hw⟩ := hcov p (by rw [subterms_mapC hιi, List.length_map]; exact hp)
    obtain ⟨-, hwF⟩ := I.hval _ hw
    exact ⟨w, hwF.symm, I.hfv _ hw⟩

end Risch.S2b
