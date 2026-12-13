import Risch.S2b.RadPsi
import Risch.S2b.RadDeg
import Risch.S2b.CompleteOn
import Risch.S2b.RadRun
/-!
# ADR 0064 N1-S4: `HypRad` at a reached pass of an N1 input

From the signed class: `LedgerIndepN1` gives the values `s` (κ' by `NL.exists_ext`, ψ by `psi_exists`)
and the ledger's consistency; `KummerRun` gives `HypRad`'s degree clause (`degClause_of_kummer`);
the shifts are `0` and `cS r`'s exponents are closed under the scales.
-/

namespace Risch.S2b
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.Analytic
variable {k : ℕ}

/-- **`HypRad` at a reached pass of an N1 input** (with the run's Smith-form certificate): from
`LedgerIndepN1` (κ' by `NL.exists_ext`, ψ by `psi_exists`) and `KummerRun` (the degree clause). -/
theorem hypRad_of_N1 (rep : FQRep) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hLI : LedgerIndepN1 rep e₀ κ r) (hK : KummerRun rep e₀)
    {rn : BRun (FQ (k + nEL e₀))}
    (hrn : Reached (cfFQ rep k (nEL e₀)) ((e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms) e₀.subterms rn)
    {b1 : BSt (FQ k) (FQ (k + nEL e₀))}
    (hbp : bpass (cfFQ rep k (nEL e₀)) rn ((e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms) e₀.subterms
      [] [] (some []) = .go b1)
    {gens : List RadGen} {ders : List RadDer}
    (hg : RadDyn.gensOf b1.L (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ b1.L).1
      (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ b1.L).2 = some (gens, ders))
    (hrc : (RadCert.mk gens ders).check rep k (cfFQ rep k (nEL e₀)).σ b1.L = true)
    (hsh : ∀ y ∈ b1.s.sh, y = 0) :
    HypRad rep k (nEL e₀) κ (cS r) b1.L ⟨gens, ders⟩ b1.s.sh b1.anns := by
  have hdep := RadDyn.gensOf_dep b1.L hg
  obtain ⟨hLlen, hidx, -, -⟩ := linv_of_bpass _ rn e₀ hbp
  have hidxJ : ∀ ent ∈ b1.L, ent.idx < nEL e₀ := by
    intro ent he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hJ : (cfFQ rep k (nEL e₀)).J = nEL e₀ := rfl
    rw [hidx i _ (List.getElem?_eq_getElem hi)]; rw [hJ] at hLlen; omega
  obtain ⟨s, hs⟩ := hLI
  have hst : BR.st (bpass (cfFQ rep k (nEL e₀)) rn ((e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms)
      e₀.subterms [] [] (some [])) = b1 := by rw [hbp]; rfl
  have hs1 := hs rn hrn
  dsimp only at hs1
  rw [hst] at hs1
  obtain ⟨hind, hcons⟩ := hs1
  obtain ⟨κ', hκι, hκU⟩ := NL.exists_ext k (nEL e₀) κ _ (fun i hi => by
    obtain ⟨⟨ent, he, rfl⟩, -⟩ := hi
    exact hidxJ ent he) s hind
  set D0 := (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ b1.L).2.map
    fun d => (b1.L.getD d.1 (.expK 0 0)).idx with hD0
  have hD0J : ∀ j ∈ D0, j < nEL e₀ := by
    intro j hj
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hj
    have := (RadDyn.splitLedger_spec (cfFQ rep k (nEL e₀)).σ b1.L).deps_lt d hd
    have hJ : (cfFQ rep k (nEL e₀)).J = nEL e₀ := rfl
    rw [List.getD_eq_getElem _ _ this, hidx _ _ (List.getElem?_eq_getElem this)]
    rw [hJ] at hLlen; omega
  rw [← hdep] at hcons hD0J
  obtain ⟨ψ, hψF, hψσ⟩ := psi_exists rep k (nEL e₀) (RadCert.mk gens ders).dep κ' s
  have hc := hcons κ' ψ hκι (fun i hi => hκU i (hdep ▸ hi)) hψF (fun j hj hjr => hψσ j hj (hD0J j hj) hjr)
  have hK1 := hK rn hrn
  dsimp only at hK1
  rw [hst] at hK1
  have hK2 := hK1 gens ders hg
  rw [← hD0, ← hdep] at hK2
  obtain ⟨w, hw, hF⟩ := hK2
  have hθ : ∀ g ∈ (RadCert.mk gens ders).gens,
      g.mono (cfFQ rep k (nEL e₀)).σ b1.L ∈ radRing rep k (nEL e₀) (RadCert.mk gens ders).dep := by
    intro g hgm
    simp only [RadCert.check, Bool.and_eq_true, List.all_eq_true] at hrc
    have hgc := hrc.1.1.2 g hgm
    simp only [RadGen.check, Bool.and_eq_true, List.all_eq_true] at hgc
    have hus := hgc.1.1.1.2
    unfold RadGen.mono
    have hus' : ∀ eu ∈ b1.L.zip g.us, eu.2 = 0 ∨
        (eu.1.idx ∈ (RadCert.mk gens ders).dep ∧ ∃ i a, eu.1 = .expK i a) := by
      intro eu heu
      rcases Bool.or_eq_true_iff.mp (hus eu heu) with h0 | h1
      · exact Or.inl (by simpa using h0)
      · right
        rw [Bool.and_eq_true] at h1
        refine ⟨List.contains_iff_mem.mp h1.1, ?_⟩
        revert h1; rcases eu.1 with ⟨i, c, b, ab⟩ | ⟨i, a⟩ <;> intro h1
        · simp at h1
        · exact ⟨i, a, rfl⟩
    have key : ∀ l : List (LedgerE (FQ (k + nEL e₀)) × ℕ), (∀ eu ∈ l, eu.2 = 0 ∨
        (eu.1.idx ∈ (RadCert.mk gens ders).dep ∧ ∃ i a, eu.1 = .expK i a)) →
        l.foldr (fun eu acc => eu.1.b (cfFQ rep k (nEL e₀)).σ ^ eu.2 * acc) 1 ∈
          radRing rep k (nEL e₀) (RadCert.mk gens ders).dep := by
      intro l hl
      induction l with
      | nil => exact Subring.one_mem _
      | cons eu l ih =>
        rw [List.foldr_cons]
        refine Subring.mul_mem _ ?_ (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
        rcases hl eu List.mem_cons_self with h0 | ⟨hmem, i, a, hea⟩
        · rw [h0, pow_zero]; exact Subring.one_mem _
        · refine Subring.pow_mem _ ?_ _
          rw [hea]
          rw [hea] at hmem
          exact σ_mem_radRing rep k (nEL e₀) _ hmem
    exact key _ hus'
  refine ⟨κ', ψ, hκι, hψF, fun ent he => ?_, fun y hy => ?_, fun pa _ d cv q m _ a ha => ?_, hθ,
    degClause_of_kummer rep k (nEL e₀) b1.L _ hrc w hw hF (cS r) κ' ψ hψF (fun ent he => ?_) hθ⟩
  · obtain ⟨ha, hb, hA, hE⟩ := hc ent he
    refine ⟨ha, hb, hA, ?_⟩
    rcases ent with ⟨i, c, b, _ | _⟩ | ⟨i, a⟩ <;> exact hE
  · obtain rfl := hsh y hy
    refine ⟨Subring.zero_mem _, ?_⟩
    have h0 : ψ ⟨0, Subring.zero_mem _⟩ = 0 := map_zero ψ
    rw [h0, map_zero]; exact (cS r).A.zero_mem
  · by_cases hd : d = 0
    · subst hd; simp only [Nat.cast_zero, div_zero]; exact (cS r).A.zero_mem
    · exact cS_div r d (Nat.pos_of_ne_zero hd) a ha
  · obtain ⟨ha, hb, hA, hE⟩ := hc ent he
    refine ⟨ha, hb, hA, ?_⟩
    rcases ent with ⟨i, c, b, _ | _⟩ | ⟨i, a⟩ <;> exact hE
end Risch.S2b
