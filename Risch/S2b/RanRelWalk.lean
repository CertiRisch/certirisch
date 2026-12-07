import Risch.S2b.Meaning
import Risch.TB.Spec2b

/-!
# ADR 0051 S2b-C1: the ψ-walk (the spike's N6)

TB-S2a's walk (`walk_specInv`) builds, from a checked certificate without witness generators, a local
specialization of the tower's top level that sends each visited value to its subterm's evaluation.
Its base specialization `P0` of `K'` is `CertInA`'s `ψ` localized; TB reads the ledger's identities
under `P0` from `LedgerDefined` and `LedgerValues`. `ranRel`'s `Hyp` gives instead the ledger read
by a named `ψ` (`LedgerInAψ`); this is the same walk with the ledger's identities taken from it.
`CertInA`'s own specialization agrees with that `ψ` on the generators of `ι(K₀)[σ]`, hence everywhere
(`subR_hom_ext`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
open LocalSpecF

universe u

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem mem_subR_ι (ι : K₀ → K) (σ : List K) (c₀ : K₀) : ι c₀ ∈ SubR ι σ :=
  Subring.subset_closure (Or.inl ⟨c₀, rfl⟩)

theorem mem_subR_σ (ι : K₀ → K) (σ : List K) (i : ℕ) : σ.getD i 0 ∈ SubR ι σ := by
  by_cases hi : i < σ.length
  · rw [List.getD_eq_getElem _ _ hi]; exact Subring.subset_closure (Or.inr (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by omega)]; exact (SubR ι σ).zero_mem

/-- Two specializations of `ι(K₀)[σ]` that agree on `ι(K₀)` and on the symbols agree. -/
theorem subR_hom_ext {C : Type u} [CommRing C] (ι : K₀ → K) (σ : List K) (ψ₁ ψ₂ : SubR ι σ →+* C)
    (hι : ∀ c₀, ψ₁ ⟨ι c₀, mem_subR_ι ι σ c₀⟩ = ψ₂ ⟨ι c₀, mem_subR_ι ι σ c₀⟩)
    (hσ : ∀ i < σ.length, ψ₁ ⟨σ.getD i 0, mem_subR_σ ι σ i⟩ = ψ₂ ⟨σ.getD i 0, mem_subR_σ ι σ i⟩) :
    ψ₁ = ψ₂ := by
  ext ⟨a, ha⟩
  induction ha using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c₀, rfl⟩ | hx
    · exact hι c₀
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have := hσ i hi
      rwa [show (⟨σ.getD i 0, mem_subR_σ ι σ i⟩ : SubR ι σ) = ⟨σ[i], Subring.subset_closure
        (Or.inr (List.getElem_mem hi))⟩ from Subtype.ext (List.getD_eq_getElem _ _ hi)] at this
  | zero => exact (map_zero ψ₁).trans (map_zero ψ₂).symm
  | one => exact (map_one ψ₁).trans (map_one ψ₂).symm
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, add_mem hx hy⟩ : SubR ι σ) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, map_add, ihx, ihy]
  | neg x hx ih =>
    have e : (⟨-x, neg_mem hx⟩ : SubR ι σ) = -⟨x, hx⟩ := rfl
    rw [e, map_neg, map_neg, ih]
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, mul_mem hx hy⟩ : SubR ι σ) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, map_mul, map_mul, ihx, ihy]

/-- **N6, the ψ-walk.** TB-S2a's walk (`walk_specInv`) with the ledger read by `ranRel`'s named
`ψ` (`LedgerInAψ`) instead of `LedgerDefined`/`LedgerValues`: a local base specialization `P0` of
`K'` extending `ψ`, and the walk's invariant at the certificate's end state. -/
theorem walk_specInvψ (ι : K₀ → K) (J : ℕ) (σ : List K) (e₀ : ExprK K₀) (c : RepCertC K₀ K)
    (o : RepOutC K₀ K) (h : repOfC ι J σ (e₀.mapC ι) c = .ok o) (hW : c.hasW = false)
    {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L)
    (hX : X′ = 1) (s : List C) (ψ : SubR ι σ →+* C) (hA : CertInA ι σ c o κ s S)
    (hψ : LedgerInAψ ι σ o.ledger κ s S ψ)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :
    Function.Injective ι ∧ ∃ P0 : Const.LocalSpec (0 : Derivation ℤ K K) L,
      (∀ a (ha : a ∈ SubR ι σ), a ∈ P0.A ∧ F P0 a = algebraMap C L (ψ ⟨a, ha⟩)) ∧
      (∀ c ∈ P0.A, F P0 c ∈ (algebraMap C L).fieldRange) ∧
      Nonempty (SpecInvC P0 (algebraMap C L).fieldRange ((algebraMap C L).comp κ) e₀ S X
        ⟨o.n, o.T, o.vals, o.sh⟩) := by
  obtain ⟨hσJ, hok, -, st, hw, -, v, dsc, -, rfl⟩ := repOfC_ok_walk h
  obtain ⟨ψ₁, h1, h2, h3, h4⟩ := hA
  obtain ⟨hψι, hψσ, hψL⟩ := hψ
  set κ'' : K₀ →+* L := (algebraMap C L).comp κ
  have hψeq : ψ₁ = ψ := subR_hom_ext ι σ ψ₁ ψ
    (fun c₀ => (h1 c₀ _).trans (hψι c₀ _).symm)
    (fun i hi => (h2 i hi _).trans (hψσ i hi _).symm)
  subst hψeq
  have hι : Function.Injective ι := by
    intro a b hab
    apply κ.injective
    rw [← h1 a (mem_subR_ι ι σ a), ← h1 b (mem_subR_ι ι σ b)]
    congr 1; exact Subtype.ext hab
  -- the base specialization of `K'`
  obtain ⟨P0, hP0, hP0K⟩ := exists_locSpec (SubR ι σ)
    ((algebraMap C L).comp ψ₁) (fun a => hconst _) (algebraMap C L).fieldRange
    (fun a => ⟨ψ₁ a, rfl⟩)
  have hP0Kc : ∀ c ∈ P0.A, F P0 c ∈ (algebraMap C L).fieldRange := fun c hc => by
    rw [F_of hc]; exact hP0K c hc
  have hP0F : ∀ a (ha : a ∈ SubR ι σ), a ∈ P0.A ∧ F P0 a = algebraMap C L (ψ₁ ⟨a, ha⟩) := by
    intro a ha
    obtain ⟨h, hv⟩ := hP0 a ha
    exact ⟨h, by rw [F_of h]; exact hv⟩
  have hP0ι : ∀ c₀, ι c₀ ∈ P0.A ∧ F P0 (ι c₀) = κ'' c₀ := by
    intro c₀
    obtain ⟨h, hv⟩ := hP0F _ (mem_subR_ι ι σ c₀)
    exact ⟨h, by rw [hv, h1]; rfl⟩
  -- the ledger's identities under `P0`, read from `LedgerInAψ`
  have hL : ∀ ent ∈ c.ledger, ent.a σ ∈ P0.A ∧ ent.b σ ∈ P0.A ∧ F P0 (ent.a σ) ∈ S.A ∧
      FlagId S ent (F P0 (ent.a σ)) (F P0 (ent.b σ)) := by
    intro ent hent
    obtain ⟨ha, hb, hA', hE⟩ := hψL ent hent
    obtain ⟨ha0, haF⟩ := hP0F _ ha
    obtain ⟨hb0, hbF⟩ := hP0F _ hb
    refine ⟨ha0, hb0, by rw [haF]; exact hA', ?_⟩
    rw [haF, hbF]
    rcases ent with ⟨_, _, _, _ | _⟩ | ⟨_, _⟩ <;> exact hE
  have hshP : ∀ y ∈ st.sh, y ∈ P0.A ∧ F P0 y ∈ S.A := by
    intro y hy
    obtain ⟨hyC, hyA⟩ := h3 y (List.mem_append_left _ hy)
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
    refine SpecInvC.visit hι hloc hP0ι hP0Kc hL hv hs' (fun j => hsh'' _ (hv.sh_sub _ ?_))
      (fun h' ha => hsh'' _ (hv.genL_mem h' ha)) (fun d cv q m ha => h4 _ hmem d cv q m ha) I
    simp only [StC.shF]
    rw [List.getD_eq_getElem _ _ (by rw [hs']; exact j.isLt)]
    exact List.getElem_mem _

/-- **N6, at the top:** the walk's specialization `P` of the top level sends the top value to `e₀`'s
evaluation, and reads the constants of `ι(K₀)[σ]` through `ψ`. -/
theorem walk_topψ (ι : K₀ → K) (J : ℕ) (σ : List K) (e₀ : ExprK K₀) (c : RepCertC K₀ K)
    (o : RepOutC K₀ K) (h : repOfC ι J σ (e₀.mapC ι) c = .ok o) (hW : c.hasW = false)
    {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L)
    (hX : X′ = 1) (s : List C) (ψ : SubR ι σ →+* C) (hA : CertInA ι σ c o κ s S)
    (hψ : LedgerInAψ ι σ o.ledger κ s S ψ)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :
    ∃ P0 : Const.LocalSpec (0 : Derivation ℤ K K) L,
      (∀ a (ha : a ∈ SubR ι σ), a ∈ P0.A ∧ F P0 a = algebraMap C L (ψ ⟨a, ha⟩)) ∧
      ∃ I : SpecInvC P0 (algebraMap C L).fieldRange ((algebraMap C L).comp κ) e₀ S X
        ⟨o.n, o.T, o.vals, o.sh⟩,
        o.top ∈ I.P.A ∧ F I.P o.top = e₀.eval ((algebraMap C L).comp κ) S X ∧
        ∀ p < e₀.subterms.length, ∃ w, (e₀.subterms.getD p .x).eval ((algebraMap C L).comp κ) S X =
          F I.P w ∧ F I.P w ∈ FldC (algebraMap C L).fieldRange X I.P := by
  obtain ⟨hιi, P0, hP0, -, ⟨I⟩⟩ := walk_specInvψ ι J σ e₀ c o h hW κ hconst S X hX s ψ hA hψ hdef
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
