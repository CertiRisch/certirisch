import Risch.S2b.Rel

/-!
# ADR 0051 S2b-R: C-S4 (`relCert_sound`)

**C-S4** (signed text, v3.4, moved verbatim): a checked relation `σ_j^p = Π_{i ≠ j} bᵢ^{nᵢ}` holds
under every specialization `ψ` of `ι(K₀)[σ]` that reads the entries it uses (`hE`). Proof: `ψ(σ_j) =
E(ψ a_j)` (`hE` at `j`'s entry), so `ψ(σ_j)^p = E(p·ψ a_j) = E(Σ nᵢ·ψ aᵢ) = Π E(ψ aᵢ)^{nᵢ} = Π ψ(bᵢ)^{nᵢ}`,
the entries with `nᵢ = 0` contributing nothing on either side (`E_foldr`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe v

variable {k : ℕ}

section ExpLogZ

variable {L : Type v} [Field L] [Differential L] (S : ExpLog L)

/-- `E(n·a) = E(a)^n` for `n : ℕ` and `a ∈ A` (no characteristic hypothesis). -/
theorem ExpLog.E_nsmul' {a : L} (ha : a ∈ S.A) : ∀ n : ℕ, S.E (n • a) = S.E a ^ n
  | 0 => by rw [zero_smul, pow_zero, S.E_zero]
  | n + 1 => by
    rw [succ_nsmul, S.E_add _ (S.A.nsmul_mem ha n) _ ha, ExpLog.E_nsmul' ha n, pow_succ]

/-- `E(n·a) = E(a)^n` for `n : ℤ` and `a ∈ A` (no characteristic hypothesis). -/
theorem ExpLog.E_zsmul' {a : L} (ha : a ∈ S.A) (n : ℤ) : S.E (n • a) = S.E a ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [natCast_zsmul, ExpLog.E_nsmul' S ha m, zpow_natCast]
  · have hm := S.A.nsmul_mem ha m
    have h1 := ExpLog.E_neg_mul S hm
    rw [ExpLog.E_nsmul' S ha m] at h1
    rw [neg_smul, natCast_zsmul, zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left h1

/-- **The exponential of an integer combination** (the entries with `n = 0` contribute nothing). -/
theorem ExpLog.E_foldr {ι : Type*} (a b : ι → L) :
    ∀ l : List (ι × ℤ), (∀ en ∈ l, en.2 ≠ 0 → a en.1 ∈ S.A ∧ S.E (a en.1) = b en.1) →
      l.foldr (fun en acc => (en.2 : L) * a en.1 + acc) 0 ∈ S.A ∧
      S.E (l.foldr (fun en acc => (en.2 : L) * a en.1 + acc) 0) =
        l.foldr (fun en acc => b en.1 ^ en.2 * acc) 1
  | [], _ => ⟨S.A.zero_mem, by simp [S.E_zero]⟩
  | en :: l, h => by
    obtain ⟨hA, hE⟩ := ExpLog.E_foldr a b l fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.foldr_cons]
    by_cases h0 : en.2 = 0
    · simp only [h0, Int.cast_zero, zero_mul, zero_add, zpow_zero, one_mul]
      exact ⟨hA, hE⟩
    · obtain ⟨haA, haE⟩ := h en List.mem_cons_self h0
      have hz : (en.2 : L) * a en.1 = en.2 • a en.1 := (zsmul_eq_mul _ _).symm
      rw [hz]
      refine ⟨S.A.add_mem (S.A.zsmul_mem haA _) hA, ?_⟩
      rw [S.E_add _ (S.A.zsmul_mem haA _) _ hA, ExpLog.E_zsmul' S haA, haE, hE]

end ExpLogZ

/-- An element of the first list appears in the zip with a list at least as long. -/
theorem exists_mem_zip_of_mem {α β : Type*} {l : List α} {l' : List β} {x : α} (hx : x ∈ l)
    (hlen : l.length ≤ l'.length) : ∃ y, (x, y) ∈ l.zip l' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine ⟨l'[i]'(by omega), ?_⟩
  rw [List.mem_iff_getElem]
  exact ⟨i, by simp [List.length_zip]; omega, by simp⟩

/-- **C-S4 (v3, re-review N-5). A checked relation holds under every specialization that
reads the entries it uses:** `ψ(σ_j)^p = Π_{i ≠ j} ψ(bᵢ)^{nᵢ}`. `hE` is assumed only on `j`'s entry
and the entries with `nᵢ ≠ 0` (no absolute log entry among them, by the check), in `LedgerInAψ`'s
form, so C-S2's proof discharges it from `LedgerInAψ` whatever absolute entries the ledger has. -/
theorem relCert_sound (rep : FQRep) {m : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (rc : RelCert) (hc : rc.check rep (symVar k rc.j) σ Lg = true) {K₀ : Type} [Field K₀]
    {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L] (ι : K₀ → FQ m)
    (S : ExpLog L) (ψ : SubR ι σ →+* C)
    (ha : ∀ ent ∈ Lg, ent.a σ ∈ SubR ι σ) (hb : ∀ ent ∈ Lg, ent.b σ ∈ SubR ι σ)
    (hE : ∀ en (hz : en ∈ Lg.zip rc.ns), (en.2 ≠ 0 ∨ en.1.idx = rc.j) →
      algebraMap C L (ψ ⟨_, ha en.1 (List.of_mem_zip hz).1⟩) ∈ S.A ∧ match en.1 with
        | .logK _ _ _ true =>
          S.E (2 * algebraMap C L (ψ ⟨_, ha en.1 (List.of_mem_zip hz).1⟩)) =
            algebraMap C L (ψ ⟨_, hb en.1 (List.of_mem_zip hz).1⟩) ^ 2
        | _ => S.E (algebraMap C L (ψ ⟨_, ha en.1 (List.of_mem_zip hz).1⟩)) =
            algebraMap C L (ψ ⟨_, hb en.1 (List.of_mem_zip hz).1⟩))
    (hj : σ.getD rc.j 0 ∈ SubR ι σ) :
    algebraMap C L (ψ ⟨_, hj⟩) ^ rc.p =
      ((Lg.attach.zip rc.ns).filter (fun en => en.1.1.idx ≠ rc.j)).foldr
        (fun en acc => algebraMap C L (ψ ⟨en.1.1.b σ, hb _ en.1.2⟩) ^ en.2 * acc) 1 := by
  classical
  unfold RelCert.check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨_hp, hlen⟩, habs⟩, hfind⟩, -⟩ := hc
  -- `j`'s entry and the exponent identity
  obtain ⟨i, aj, hmemj, hij, hrel⟩ : ∃ i aj, LedgerE.expK i aj ∈ Lg ∧ i = rc.j ∧
      (rc.p : FQ m) * aj = ((Lg.zip rc.ns).filter (fun en => en.1.idx ≠ rc.j)).foldr
        (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0 := by
    revert hfind
    cases hf : Lg.find? (fun e => e.idx == rc.j) with
    | none => simp
    | some e =>
      rcases e with ⟨_, _, _, _⟩ | ⟨i, aj⟩
      · simp
      · intro h
        simp only [decide_eq_true_eq] at h
        refine ⟨i, aj, List.mem_of_find?_eq_some hf, ?_, h⟩
        have := List.find?_some hf
        simpa [LedgerE.idx] using this
  set ψL : SubR ι σ →+* L := (algebraMap C L).comp ψ with hψL
  -- `j`'s entry is read: `ψ(σ_j) = E(ψ a_j)`
  obtain ⟨n, hzn⟩ := exists_mem_zip_of_mem hmemj (by rw [hlen])
  obtain ⟨hAj, hEj⟩ := hE _ hzn (Or.inr (by simp [LedgerE.idx, hij]))
  have haj : aj ∈ SubR ι σ := ha _ hmemj
  have hAj' : ψL ⟨aj, haj⟩ ∈ S.A := hAj
  have hσj : algebraMap C L (ψ ⟨_, hj⟩) = S.E (ψL ⟨aj, haj⟩) := by
    calc algebraMap C L (ψ ⟨_, hj⟩)
        = algebraMap C L (ψ ⟨(LedgerE.expK i aj).b σ, hb _ hmemj⟩) := by
          congr 2; exact Subtype.ext (by simp [LedgerE.b, hij])
      _ = S.E (ψL ⟨aj, haj⟩) := hEj.symm
  -- the filtered, attached list and its image
  set l₀ := (Lg.attach.zip rc.ns).filter (fun en => en.1.1.idx ≠ rc.j) with hl₀
  have hzip : Lg.zip rc.ns = (Lg.attach.zip rc.ns).map (fun en => (en.1.1, en.2)) := by
    conv_lhs => rw [← List.attach_map_subtype_val Lg]
    rw [List.zip_map_left]
    rfl
  have hfil : (Lg.zip rc.ns).filter (fun en => en.1.idx ≠ rc.j) =
      l₀.map (fun en => (en.1.1, en.2)) := by
    rw [hzip, List.filter_map]
    rfl
  have hmem₀ : ∀ en ∈ l₀, (en.1.1, en.2) ∈ Lg.zip rc.ns := fun en hen => by
    rw [hzip]
    exact List.mem_map_of_mem (List.mem_of_mem_filter hen)
  -- the sum, in the subring
  have hsum : ∀ l : List ({x // x ∈ Lg} × ℤ), ∃ hs : l.foldr
      (fun en acc => (en.2 : FQ m) * en.1.1.a σ + acc) 0 ∈ SubR ι σ,
      ψL ⟨_, hs⟩ = l.foldr (fun en acc => (en.2 : L) * ψL ⟨en.1.1.a σ, ha _ en.1.2⟩ + acc) 0 := by
    intro l
    induction l with
    | nil =>
      refine ⟨zero_mem _, ?_⟩
      have : (⟨_, zero_mem _⟩ : SubR ι σ) = 0 := rfl
      simp only [List.foldr_nil]
      rw [this, map_zero]
    | cons en l ih =>
      obtain ⟨hs, hψs⟩ := ih
      have hmem : (en.2 : FQ m) * en.1.1.a σ ∈ SubR ι σ :=
        mul_mem (intCast_mem _ _) (ha _ en.1.2)
      refine ⟨add_mem hmem hs, ?_⟩
      have : (⟨_, add_mem hmem hs⟩ : SubR ι σ) =
          (en.2 : SubR ι σ) * ⟨_, ha _ en.1.2⟩ + ⟨_, hs⟩ := Subtype.ext (by simp)
      simp only [List.foldr_cons]
      rw [this, map_add, map_mul, map_intCast, hψs]
  obtain ⟨hs, hψs⟩ := hsum l₀
  have hpaj : (⟨_, hs⟩ : SubR ι σ) = (rc.p : SubR ι σ) * ⟨aj, haj⟩ := Subtype.ext (by
    simp only [Subring.coe_mul, Subring.coe_natCast]
    rw [hrel, hfil, List.foldr_map])
  -- every entry with `nᵢ ≠ 0` is read (and is not an absolute log entry)
  have hread : ∀ en ∈ l₀, en.2 ≠ 0 → ψL ⟨en.1.1.a σ, ha _ en.1.2⟩ ∈ S.A ∧
      S.E (ψL ⟨en.1.1.a σ, ha _ en.1.2⟩) = ψL ⟨en.1.1.b σ, hb _ en.1.2⟩ := by
    intro en hen h0
    have hz := hmem₀ en hen
    obtain ⟨hA, hEe⟩ := hE _ hz (Or.inl h0)
    have hab := habs _ hz
    refine ⟨hA, ?_⟩
    obtain ⟨⟨e, he⟩, z⟩ := en
    simp only at h0 hab hEe ⊢
    rcases e with ⟨i', c, b, _ | _⟩ | ⟨i', a⟩
    · exact hEe
    · simp [h0] at hab
    · exact hEe
  have key := ExpLog.E_foldr S (fun e : {x // x ∈ Lg} => ψL ⟨e.1.a σ, ha _ e.2⟩)
    (fun e : {x // x ∈ Lg} => ψL ⟨e.1.b σ, hb _ e.2⟩) l₀ hread
  rw [hσj, ← ExpLog.E_nsmul' S hAj', nsmul_eq_mul, ← map_natCast ψL, ← map_mul, ← hpaj, hψs]
  exact key.2

end Risch.S2b
