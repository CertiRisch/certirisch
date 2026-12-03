/-!
# ADR 0051, S2b-R: the signed statements (not compiled)

C-S4 `relCert_sound` and C-S5 `kummer_elem_iff`: signed in v3.4 (the lead, 2026-12-01), verbatim from
`notes/decisions/0051-draft/v3.4/Draft.lean` at `9fb54fa2` (branch `s2b-m`), where they were last `sorry`
statements; the draft dropped them when their proofs landed (S2b-R).

**Signed off by the lead, 2026-12-03 (new in S2b-R):** C-D16's lemma `towerFreeOfVar_sub` (the draft had no Lean text
for it) and the definition it depends on, `FQ.freeSub` (the fixed field of the shift `c_v ↦ c_v + 1`, with
`shiftP`, `shiftF`, `toFracRH`, which fix its meaning and are pinned with it), from `Risch/S2b/RelFree.lean`.
`scripts/gen_s2b_statements.py` pins each. Proofs elided.
-/

/-- **C-S4 (goal; v3, re-review N-5). A checked relation holds under every specialization that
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
  sorry

/-- **C-S5 (goal; v2, H-3; the spike's W-2). The Kummer descent:** with `X^p − β` irreducible
(`irrCheck`, `X_pow_sub_C_irreducible_of_prime`) and `f = Σ αⁱ fᵢ` over a differential field `F₀`
with `α^p = β`, `α′ = 0`: `f` has an elementary integral (new constants allowed) iff every `fᵢ`
does. Its call site needs `F₀ ∌ σ_j` as a differential subfield: C-D16 (v3, N-1). -/
theorem kummer_elem_iff {F₀ : Type} [Field F₀] [CharZero F₀] [Differential F₀] (p : ℕ)
    (hp : p.Prime) (β : F₀) (hβ : β′ = 0) (hirr : ∀ b : F₀, b ^ p ≠ β)
    {F : Type} [Field F] [Differential F] [Algebra F₀ F] [DifferentialAlgebra F₀ F]
    [FiniteDimensional F₀ F] (α : F) (hα : α ^ p = algebraMap F₀ F β) (hα' : α′ = 0)
    (fs : Fin p → F₀) :
    HasElementaryIntegralAnyConstants F (∑ i : Fin p, α ^ (i : ℕ) * algebraMap F₀ F (fs i)) ↔
      ∀ i, HasElementaryIntegralAnyConstants F₀ (fs i) := by
  sorry

-- signed off 2026-12-03 (new in S2b-R)
/-- **The elements of `FQ m` free of `c_v`** (semantically): fixed by the shift `c_v ↦ c_v + 1`. -/
noncomputable def FQ.freeSub : Subfield (FQ m) :=
  ((shiftF m v).comp (toFracRH m)).eqLocusField (toFracRH m)

/-- **C-D16's lemma (new statement, for the lead's sign-off). A tower free of `σ_v` gives a
differential subfield `F₀ ∌ σ_v`:** `F₀ = LvlK K_v n`, `K_v = FQ.freeSub m v`, with the descended
tower's derivation `T₀.D`, maps into `LvlK (FQ m) n` along the coefficient inclusion as a
differential ring map (so its image is a differential subfield); the image contains every element
whose coefficients pass `freeOfVar` (the split's parts `fᵢ` and `β`, by `SplitCert.check` and
`RelCert.check`) and not the symbol `σ_v` (`v < m + 1`). -/
theorem towerFreeOfVar_sub (rep : FQRep) {m n : ℕ} {v : ℕ} (hv : v < m + 1)
    (T : TowerK (FQ m) n) (hT : towerFreeOfVar rep v T = true) :
    ∃ T₀ : TowerK (FQ.freeSub m v) n,
      TowerK.mapF (FQ.freeSub m v).subtype T₀ = T ∧
      (∀ y, LvlK.mapRH (FQ.freeSub m v).subtype n (T₀.D y) =
        T.D (LvlK.mapRH (FQ.freeSub m v).subtype n y)) ∧
      (∀ x : LvlK (FQ m) n, (coeffsF n x).all (freeOfVar rep v) = true →
        x ∈ (LvlK.mapRH (FQ.freeSub m v).subtype n).fieldRange) ∧
      LvlK.cst n (FQ.fvar m ⟨v, hv⟩) ∉ (LvlK.mapRH (FQ.freeSub m v).subtype n).fieldRange := by
  sorry
