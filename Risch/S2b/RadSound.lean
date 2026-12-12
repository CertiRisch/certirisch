import Risch.S2b.RelSound
import Risch.S2b.Rad

/-!
# ADR 0064 N1-S1: a checked radical generator holds under every consistent reading

`radGen_sound` (C-S4 for a generator): `ψ(θ)ⁿ = ψ(w)` for `θ = σ_j`, `n·a_j = Σ nᵢ·aᵢ` over the free
entries, `w = Π bᵢ^{nᵢ}`, under every reading `ψ` of a subring containing the ledger's data that is
consistent with the entries. `ψ(w)` is read through the positive and negative parts of the exponents
(`map_foldr_zpow`): a base `b` need not have its inverse in the subring (`log(1 + √2)`), but every base
read is nonzero (it is a value of `E`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

variable {k : ℕ}

section ZpowRead

variable {K C : Type*} [Field K] [Field C]

theorem zpow_eq_pos_div_neg {x : K} (hx : x ≠ 0) (n : ℤ) :
    x ^ n = x ^ n.toNat / x ^ (-n).toNat := by
  rw [eq_div_iff (pow_ne_zero _ hx), ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hx]
  congr 1; omega

theorem foldr_zpow_mul_neg {ι : Type*} (b : ι → K) (l : List (ι × ℤ))
    (hne : ∀ en ∈ l, en.2 ≠ 0 → b en.1 ≠ 0) :
    l.foldr (fun en acc => b en.1 ^ en.2 * acc) 1 *
        l.foldr (fun en acc => b en.1 ^ (-en.2).toNat * acc) 1 =
      l.foldr (fun en acc => b en.1 ^ en.2.toNat * acc) 1 := by
  induction l with
  | nil => simp
  | cons en l ih =>
    simp only [List.foldr_cons]
    have ih' := ih fun e he => hne e (List.mem_cons_of_mem _ he)
    by_cases h0 : en.2 = 0
    · simp only [h0, zpow_zero, one_mul, Int.toNat_zero, neg_zero, pow_zero]; exact ih'
    · have hx := hne en List.mem_cons_self h0
      have hpn : b en.1 ^ en.2 * b en.1 ^ (-en.2).toNat = b en.1 ^ en.2.toNat := by
        rw [zpow_eq_pos_div_neg hx, div_mul_cancel₀ _ (pow_ne_zero _ hx)]
      rw [← ih', ← hpn]
      ring

/-- **Reading `Π b^n` through a ring hom of a subring.** Every base in the subring, nonzero readings
where the exponent is nonzero, and the product itself in the subring: its reading is the product of
the readings. -/
theorem map_foldr_zpow (R : Subring K) (ψ : R →+* C) {ι : Type*} (b : ι → K) (hb : ∀ x, b x ∈ R)
    (l : List (ι × ℤ)) (hne : ∀ en ∈ l, en.2 ≠ 0 → ψ ⟨b en.1, hb _⟩ ≠ 0)
    (hw : l.foldr (fun en acc => b en.1 ^ en.2 * acc) 1 ∈ R) :
    ψ ⟨_, hw⟩ = l.foldr (fun en acc => ψ ⟨b en.1, hb _⟩ ^ en.2 * acc) 1 := by
  have hpart : ∀ (f : ℤ → ℕ) (l' : List (ι × ℤ)),
      ∃ h : l'.foldr (fun en acc => b en.1 ^ f en.2 * acc) 1 ∈ R,
        ψ ⟨_, h⟩ = l'.foldr (fun en acc => ψ ⟨b en.1, hb _⟩ ^ f en.2 * acc) 1 := by
    intro f l'
    induction l' with
    | nil => exact ⟨R.one_mem, map_one ψ⟩
    | cons en l' ih =>
      obtain ⟨h, hψ⟩ := ih
      refine ⟨R.mul_mem (R.pow_mem (hb en.1) _) h, ?_⟩
      have : (⟨_, R.mul_mem (R.pow_mem (hb en.1) _) h⟩ : R) = ⟨b en.1, hb _⟩ ^ f en.2 * ⟨_, h⟩ :=
        Subtype.ext (by rw [Subring.coe_mul, SubmonoidClass.coe_pow])
      simp only [List.foldr_cons]
      rw [this, map_mul, map_pow, hψ]
  obtain ⟨hP, hψP⟩ := hpart Int.toNat l
  obtain ⟨hN, hψN⟩ := hpart (fun n => (-n).toNat) l
  have hne' : ∀ en ∈ l, en.2 ≠ 0 → b en.1 ≠ 0 := fun en h h0 h1 =>
    hne en h h0 (by rw [show (⟨b en.1, hb _⟩ : R) = 0 from Subtype.ext h1, map_zero])
  have hid := foldr_zpow_mul_neg b l hne'
  have hmul : ψ ⟨_, hw⟩ * ψ ⟨_, hN⟩ = ψ ⟨_, hP⟩ := by
    rw [← map_mul]; congr 1; exact Subtype.ext hid
  have hC : ∀ l' : List (ι × ℤ), (∀ en ∈ l', en.2 ≠ 0 → ψ ⟨b en.1, hb _⟩ ≠ 0) →
      l'.foldr (fun en acc => ψ ⟨b en.1, hb _⟩ ^ en.2 * acc) 1 *
        l'.foldr (fun en acc => ψ ⟨b en.1, hb _⟩ ^ (-en.2).toNat * acc) 1 =
      l'.foldr (fun en acc => ψ ⟨b en.1, hb _⟩ ^ en.2.toNat * acc) 1 ∧
      l'.foldr (fun en acc => ψ ⟨b en.1, hb _⟩ ^ (-en.2).toNat * acc) 1 ≠ 0 := by
    intro l' hl'
    induction l' with
    | nil => simp
    | cons en l' ih =>
      obtain ⟨ih1, ih2⟩ := ih fun e he => hl' e (List.mem_cons_of_mem _ he)
      simp only [List.foldr_cons]
      by_cases h0 : en.2 = 0
      · simp only [h0, zpow_zero, one_mul, Int.toNat_zero, neg_zero, pow_zero]
        exact ⟨ih1, ih2⟩
      · have hx := hl' en List.mem_cons_self h0
        refine ⟨?_, mul_ne_zero (pow_ne_zero _ hx) ih2⟩
        have hpn : ψ ⟨b en.1, hb _⟩ ^ en.2 * ψ ⟨b en.1, hb _⟩ ^ (-en.2).toNat =
            ψ ⟨b en.1, hb _⟩ ^ en.2.toNat := by
          rw [zpow_eq_pos_div_neg hx, div_mul_cancel₀ _ (pow_ne_zero _ hx)]
        rw [← ih1, ← hpn]
        ring
  obtain ⟨h1, h2⟩ := hC l hne
  have hψN' : ψ ⟨_, hN⟩ ≠ 0 := by rw [hψN]; exact h2
  rw [eq_div_of_mul_eq hψN' hmul, hψP, hψN, div_eq_iff h2]
  exact h1.symm

end ZpowRead

/-- **N1-S1 (C-S4 for generators; signed off 2026-12-11).** A checked generator exponentiates to
`θⁿ = w` under any reading consistent with the ledger. -/
theorem radGen_sound (rep : FQRep) {m : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (dep : List ℕ) (g : RadGen) (hc : g.check rep k dep σ Lg = true)
    {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L] (S : ExpLog L)
    (R : Subring (FQ m)) (ψ : R →+* C)
    (ha : ∀ ent ∈ Lg, ent.a σ ∈ R) (hb : ∀ ent ∈ Lg, ent.b σ ∈ R)
    (hE : ∀ ent (he : ent ∈ Lg), algebraMap C L (ψ ⟨_, ha ent he⟩) ∈ S.A ∧
      ((∀ i c b, ent ≠ .logK i c b true) →
        S.E (algebraMap C L (ψ ⟨_, ha ent he⟩)) = algebraMap C L (ψ ⟨_, hb ent he⟩)))
    (hσ : σ.getD g.j 0 ∈ R) (hw : g.w σ Lg ∈ R) :
    ψ ⟨_, hσ⟩ ^ g.n = ψ ⟨_, hw⟩ := by
  classical
  unfold RadGen.check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨_hn, hlen⟩, hzero⟩, hfind⟩, -⟩ := hc
  -- `j`'s entry and the exponent identity
  obtain ⟨i, aj, hmemj, hij, hrel⟩ : ∃ i aj, LedgerE.expK i aj ∈ Lg ∧ i = g.j ∧
      (g.n : FQ m) * aj = (Lg.zip g.ns).foldr (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0 := by
    revert hfind
    cases hf : Lg.find? (fun e => e.idx == g.j) with
    | none => simp
    | some e =>
      rcases e with ⟨_, _, _, _⟩ | ⟨i, aj⟩
      · simp
      · intro h
        simp only [decide_eq_true_eq] at h
        refine ⟨i, aj, List.mem_of_find?_eq_some hf, ?_, h⟩
        have := List.find?_some hf
        simpa [LedgerE.idx] using this
  set ψL : R →+* L := (algebraMap C L).comp ψ with hψL
  obtain ⟨hAj, hEj⟩ := hE _ hmemj
  have haj : aj ∈ R := ha _ hmemj
  have hAj' : ψL ⟨aj, haj⟩ ∈ S.A := hAj
  have h1 := hEj (fun _ _ _ h => by cases h)
  have hσj : algebraMap C L (ψ ⟨_, hσ⟩) = S.E (ψL ⟨aj, haj⟩) := by
    calc algebraMap C L (ψ ⟨_, hσ⟩)
        = algebraMap C L (ψ ⟨(LedgerE.expK i aj).b σ, hb _ hmemj⟩) := by
          congr 2; exact Subtype.ext (by simp [LedgerE.b, hij])
      _ = S.E (ψL ⟨aj, haj⟩) := h1.symm
  -- the attached list
  set l₀ := Lg.attach.zip g.ns with hl₀
  have hzip : Lg.zip g.ns = l₀.map (fun en => (en.1.1, en.2)) := by
    conv_lhs => rw [← List.attach_map_subtype_val Lg]
    rw [List.zip_map_left]
    rfl
  have hmem₀ : ∀ en ∈ l₀, (en.1.1, en.2) ∈ Lg.zip g.ns := fun en hen => by
    rw [hzip]; exact List.mem_map_of_mem hen
  -- the sum, in the subring
  have hsum : ∀ l : List ({x // x ∈ Lg} × ℤ), ∃ hs : l.foldr
      (fun en acc => (en.2 : FQ m) * en.1.1.a σ + acc) 0 ∈ R,
      ψL ⟨_, hs⟩ = l.foldr (fun en acc => (en.2 : L) * ψL ⟨en.1.1.a σ, ha _ en.1.2⟩ + acc) 0 := by
    intro l
    induction l with
    | nil => exact ⟨R.zero_mem, by simp only [List.foldr_nil]; exact map_zero ψL⟩
    | cons en l ih =>
      obtain ⟨hs, hψs⟩ := ih
      have hmem : (en.2 : FQ m) * en.1.1.a σ ∈ R := R.mul_mem (intCast_mem R _) (ha _ en.1.2)
      refine ⟨R.add_mem hmem hs, ?_⟩
      have : (⟨_, R.add_mem hmem hs⟩ : R) = (en.2 : R) * ⟨_, ha _ en.1.2⟩ + ⟨_, hs⟩ :=
        Subtype.ext (by simp)
      simp only [List.foldr_cons]
      rw [this, map_add, map_mul, map_intCast, hψs]
  obtain ⟨hs, hψs⟩ := hsum l₀
  have hpaj : (⟨_, hs⟩ : R) = (g.n : R) * ⟨aj, haj⟩ := Subtype.ext (by
    simp only [Subring.coe_mul, Subring.coe_natCast]
    rw [hrel, hzip, List.foldr_map])
  -- every entry with `nᵢ ≠ 0` is read
  have hread : ∀ en ∈ l₀, en.2 ≠ 0 → ψL ⟨en.1.1.a σ, ha _ en.1.2⟩ ∈ S.A ∧
      S.E (ψL ⟨en.1.1.a σ, ha _ en.1.2⟩) = ψL ⟨en.1.1.b σ, hb _ en.1.2⟩ := by
    intro en hen h0
    have hz := hzero _ (hmem₀ en hen)
    have hnz : ¬ (en.2 == 0) = true := by simpa using h0
    simp only [hnz, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hz
    obtain ⟨hA, hEe⟩ := hE _ en.1.2
    refine ⟨hA, hEe fun i' c b h => ?_⟩
    rw [h] at hz
    simp at hz
  have key := ExpLog.E_foldr S (fun e : {x // x ∈ Lg} => ψL ⟨e.1.a σ, ha _ e.2⟩)
    (fun e : {x // x ∈ Lg} => ψL ⟨e.1.b σ, hb _ e.2⟩) l₀ hread
  -- the radicand, read
  have hwl : g.w σ Lg = l₀.foldr (fun en acc => (fun x : {x // x ∈ Lg} => x.1.b σ) en.1 ^ en.2 * acc) 1 := by
    rw [RadGen.w, hzip, List.foldr_map]
  have hne : ∀ en ∈ l₀, en.2 ≠ 0 → ψ ⟨(fun x : {x // x ∈ Lg} => x.1.b σ) en.1, hb _ en.1.2⟩ ≠ 0 := by
    intro en hen h0 h1
    obtain ⟨hA, hEe⟩ := hread en hen h0
    have : ψL ⟨en.1.1.b σ, hb _ en.1.2⟩ = 0 := by
      show algebraMap C L _ = 0; rw [h1, map_zero]
    rw [← hEe] at this
    exact S.P_ne_zero _ (S.E_mem _ hA) this
  have hw' : l₀.foldr (fun en acc => (fun x : {x // x ∈ Lg} => x.1.b σ) en.1 ^ en.2 * acc) 1 ∈ R :=
    hwl ▸ hw
  have hψw := map_foldr_zpow R ψ (fun x : {x // x ∈ Lg} => x.1.b σ) (fun x => hb _ x.2) l₀ hne hw'
  apply (algebraMap C L).injective
  rw [map_pow, hσj, ← ExpLog.E_nsmul' S hAj', nsmul_eq_mul, ← map_natCast ψL, ← map_mul, ← hpaj,
    hψs, key.2]
  have : (⟨_, hw⟩ : R) = ⟨_, hw'⟩ := Subtype.ext hwl
  rw [this, hψw]
  -- both sides are products of the readings
  have hmap : ∀ l : List ({x // x ∈ Lg} × ℤ), l.foldr (fun en acc => ψL ⟨en.1.1.b σ, hb _ en.1.2⟩ ^ en.2 * acc) 1 =
      algebraMap C L (l.foldr (fun en acc => ψ ⟨en.1.1.b σ, hb _ en.1.2⟩ ^ en.2 * acc) 1) := by
    intro l
    induction l with
    | nil => simp
    | cons en l ih => simp only [List.foldr_cons, map_mul, map_zpow₀, ih]; rfl
  exact hmap l₀

end Risch.S2b
