import Risch.TB.NL.FreeFQ
import Risch.S2b.NoWitCert

/-!
# ADR 0063 step 4.3: a realized ledger in symbol order is free (S4-S5's core)

Let the ledger be in order (`LedOK`) and realized (`LReal`, through an injective `κ''`), and let no
nonzero power of symbol `ℓ` lie over the first `ℓ` symbols. Then an integer relation among the
entries' exponents is trivial (`rel_zero`), by the last entry with a nonzero coefficient: for a log
entry its exponent is its own symbol, which would lie over the earlier ones; for an exp entry the
relation exponentiates (`E`, read by `κ''`) to a multiplicative one, in which its symbol's power would
lie over the earlier ones. Both halves of `LedgerFree` follow (`ledgerFree_of_ord`): the exponents'
`ℚ`-independence directly, the log arguments' independence through their exponents.
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I Risch.Analytic
open Risch.Build (ExpLog)

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K] {cf : BCfg K₀ K} {z₀ : ℂ} {κ'' : K →+* M z₀}
  {S : ExpLog (M z₀)}

/-- Entry `i`'s exponent and value (`0`, `0` past the end). -/
def aOf (σ : List K) (L : List (LedgerE K)) (i : ℕ) : K := (L.getD i (.expK 0 0)).a σ
def bOf (σ : List K) (L : List (LedgerE K)) (i : ℕ) : K := (L.getD i (.expK 0 0)).b σ

theorem getD_lt {L : List (LedgerE K)} {i : ℕ} (h : i < L.length) (d : LedgerE K) : L.getD i d = L[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- Entry `i < ℓ`'s exponent and value lie over the first `ℓ` symbols. -/
theorem aOf_mem {L : List (LedgerE K)} (hL : LedOK cf L) {i ℓ : ℕ} (hi : i < ℓ) (hℓ : ℓ ≤ L.length) :
    aOf cf.σ L i ∈ SymF cf ℓ ∧ bOf cf.σ L i ∈ SymF cf ℓ := by
  have hiL : i < L.length := lt_of_lt_of_le hi hℓ
  have hE := hL i hiL
  unfold aOf bOf
  rw [getD_lt hiL]
  cases hc : L[i] with
  | logK j c b ab =>
    rw [hc] at hE
    obtain ⟨rfl, rfl, hb, -⟩ := hE
    exact ⟨by simp only [LedgerE.a, one_mul]; exact σ_mem_SymF hi, SymF_mono (le_of_lt hi) hb⟩
  | expK j a =>
    rw [hc] at hE
    obtain ⟨rfl, ha⟩ := hE
    exact ⟨SymF_mono (le_of_lt hi) ha, σ_mem_SymF hi⟩

theorem sum_mem_SymF {L : List (LedgerE K)} (hL : LedOK cf L) {ℓ : ℕ} (hℓ : ℓ ≤ L.length) (c : ℕ → ℤ) :
    ∑ i ∈ Finset.range ℓ, (c i : K) * aOf cf.σ L i ∈ SymF cf ℓ :=
  Subfield.sum_mem _ fun _ hi =>
    (SymF cf ℓ).mul_mem ((SymF cf ℓ).intCast_mem _) (aOf_mem hL (Finset.mem_range.mp hi) hℓ).1

theorem prod_mem_SymF {L : List (LedgerE K)} (hL : LedOK cf L) {ℓ : ℕ} (hℓ : ℓ ≤ L.length) (c : ℕ → ℤ) :
    ∏ i ∈ Finset.range ℓ, bOf cf.σ L i ^ c i ∈ SymF cf ℓ :=
  Subfield.prod_mem _ fun _ hi => (SymF cf ℓ).zpow_mem (aOf_mem hL (Finset.mem_range.mp hi) hℓ).2 _

/-- **An integer relation among the realized exponents exponentiates.** -/
theorem rel_exp {L : List (LedgerE K)} (hR : LReal κ'' S cf.σ L) (hinj : Function.Injective κ'')
    {ℓ : ℕ} (hℓ : ℓ ≤ L.length) (c : ℕ → ℤ)
    (h : ∑ i ∈ Finset.range ℓ, (c i : K) * aOf cf.σ L i = 0) :
    ∏ i ∈ Finset.range ℓ, bOf cf.σ L i ^ c i = 1 := by
  have hent : ∀ i ∈ Finset.range ℓ, κ'' (aOf cf.σ L i) ∈ S.A ∧
      S.E (κ'' (aOf cf.σ L i)) = κ'' (bOf cf.σ L i) := by
    intro i hi
    have hiL : i < L.length := lt_of_lt_of_le (Finset.mem_range.mp hi) hℓ
    unfold aOf bOf
    rw [getD_lt hiL]
    exact hR _ (List.getElem_mem hiL)
  apply hinj
  rw [map_one, map_prod]
  have h1 : κ'' (∑ i ∈ Finset.range ℓ, (c i : K) * aOf cf.σ L i) =
      ∑ i ∈ Finset.range ℓ, c i • κ'' (aOf cf.σ L i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_intCast, zsmul_eq_mul]
  have h2 := E_zsum S (Finset.range ℓ) c (fun i => κ'' (aOf cf.σ L i)) (fun i hi => (hent i hi).1)
  rw [← h1, h, map_zero, S.E_zero] at h2
  rw [h2]
  exact Finset.prod_congr rfl fun i hi => by rw [map_zpow₀, (hent i hi).2]

/-- **An integer relation among the exponents of a realized ledger in symbol order is trivial.** -/
theorem rel_zero {L : List (LedgerE K)} (hL : LedOK cf L) (hR : LReal κ'' S cf.σ L)
    (hinj : Function.Injective κ'')
    (hnot : ∀ ℓ < L.length, ∀ z : ℤ, z ≠ 0 → cf.σ.getD ℓ 0 ^ z ∉ SymF cf ℓ) :
    ∀ ℓ ≤ L.length, ∀ c : ℕ → ℤ, ∑ i ∈ Finset.range ℓ, (c i : K) * aOf cf.σ L i = 0 →
      ∀ i < ℓ, c i = 0 := by
  intro ℓ
  induction ℓ with
  | zero => intro _ _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ ℓ ih =>
    intro hℓ c h
    have hℓL : ℓ < L.length := hℓ
    have hcℓ : c ℓ = 0 := by
      by_contra hne
      have hE := hL ℓ hℓL
      rw [Finset.sum_range_succ] at h
      have hS := sum_mem_SymF hL (le_of_lt hℓL) c
      cases hc : L[ℓ] with
      | logK j c' b ab =>
        rw [hc] at hE
        obtain ⟨rfl, rfl, -, -⟩ := hE
        have ha : aOf cf.σ L j = cf.σ.getD j 0 := by
          unfold aOf; rw [getD_lt hℓL, hc]; simp [LedgerE.a]
        rw [ha] at h
        have hc0 : (c j : K) ≠ 0 := by exact_mod_cast hne
        have hσ : cf.σ.getD j 0 = -(∑ i ∈ Finset.range j, (c i : K) * aOf cf.σ L i) / (c j : K) := by
          field_simp; linear_combination h
        apply hnot j hℓL 1 one_ne_zero
        rw [zpow_one, hσ]
        exact (SymF cf j).div_mem ((SymF cf j).neg_mem hS) ((SymF cf j).intCast_mem _)
      | expK j a =>
        rw [hc] at hE
        obtain ⟨rfl, -⟩ := hE
        have hP := rel_exp hR hinj hℓ c (by rw [Finset.sum_range_succ]; exact h)
        rw [Finset.prod_range_succ] at hP
        have hb : bOf cf.σ L j = cf.σ.getD j 0 := by
          unfold bOf; rw [getD_lt hℓL, hc]; rfl
        rw [hb] at hP
        have hQ := prod_mem_SymF hL (le_of_lt hℓL) c
        have hQ0 : ∏ i ∈ Finset.range j, bOf cf.σ L i ^ c i ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hP; exact zero_ne_one hP
        apply hnot j hℓL (c j) hne
        have : cf.σ.getD j 0 ^ c j = (∏ i ∈ Finset.range j, bOf cf.σ L i ^ c i)⁻¹ := by
          exact eq_inv_of_mul_eq_one_right hP
        rw [this]; exact (SymF cf j).inv_mem hQ
    rw [Finset.sum_range_succ, hcℓ, Int.cast_zero, zero_mul, add_zero] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih (le_of_lt hℓL) c h i hi
    · exact hcℓ

/-- Positions of a `filterMap`'s outputs, strictly increasing. -/
theorem filterMap_pos {α β : Type} (f : α → Option β) : ∀ (l : List α),
    ∃ p : Fin (l.filterMap f).length → ℕ, StrictMono p ∧
      ∀ t, ∃ h : p t < l.length, f l[p t] = some ((l.filterMap f).get t)
  | [] => ⟨fun t => absurd t.2 (by simp), fun t => absurd t.2 (by simp), fun t => absurd t.2 (by simp)⟩
  | a :: l => by
    obtain ⟨p, hp, hf⟩ := filterMap_pos f l
    cases ha : f a with
    | none =>
      have e : (a :: l).filterMap f = l.filterMap f := by simp [ha]
      refine ⟨fun t => p (Fin.cast (by rw [e]) t) + 1, fun t t' htt => ?_, fun t => ?_⟩
      · exact Nat.succ_lt_succ (hp (by simpa using htt))
      · obtain ⟨h, h'⟩ := hf (Fin.cast (by rw [e]) t)
        refine ⟨by simpa using h, ?_⟩
        simp only [List.getElem_cons_succ]
        rw [h']; congr 1; simp [e]
    | some b =>
      have e : (a :: l).filterMap f = b :: l.filterMap f := by simp [ha]
      have hlen : ((a :: l).filterMap f).length = (l.filterMap f).length + 1 := by rw [e]; rfl
      let q : Fin ((a :: l).filterMap f).length → ℕ := fun t =>
        if h : t.val = 0 then 0 else p ⟨t.val - 1, by have := lt_of_lt_of_eq t.2 hlen; omega⟩ + 1
      refine ⟨q, ?_, fun t => ?_⟩
      · intro t t' htt
        simp only [Fin.lt_def] at htt
        simp only [q]
        split_ifs with h1 h2 h2
        · omega
        · omega
        · omega
        · exact Nat.succ_lt_succ (hp (by simp only [Fin.mk_lt_mk]; omega))
      · by_cases h1 : t.val = 0
        · have hq : q t = 0 := by simp [q, h1]
          refine ⟨by rw [hq]; simp, ?_⟩
          have ht : ((a :: l).filterMap f).get t = b := by
            rw [List.get_eq_getElem, List.getElem_of_eq e]
            obtain ⟨tv, htv⟩ := t
            simp only at h1; subst h1; rfl
          simp only [hq, List.getElem_cons_zero, ha, ht]
        · obtain ⟨h, h'⟩ := hf ⟨t.val - 1, by have := lt_of_lt_of_eq t.2 hlen; omega⟩
          have hq : q t = p ⟨t.val - 1, by have := lt_of_lt_of_eq t.2 hlen; omega⟩ + 1 := by simp [q, h1]
          refine ⟨by rw [hq]; simpa using h, ?_⟩
          have ht : ((a :: l).filterMap f).get t =
              (l.filterMap f).get ⟨t.val - 1, by have := lt_of_lt_of_eq t.2 hlen; omega⟩ := by
            rw [List.get_eq_getElem, List.getElem_of_eq e]
            obtain ⟨tv, htv⟩ := t
            cases tv with
            | zero => exact absurd rfl h1
            | succ tv => rfl
          simp only [hq, List.getElem_cons_succ, ht]
          exact h'

theorem lg_entry {L : List (LedgerE K)} (hL : LedOK cf L) {i : ℕ} (hi : i < L.length) {b : K}
    (h : (match L[i] with | .logK _ _ b _ => some b | _ => none) = some b) :
    L[i] = .logK i 1 b false := by
  have hE := hL i hi
  cases hc : L[i] with
  | logK j c b' ab =>
    rw [hc] at hE h
    obtain ⟨rfl, rfl, -, rfl⟩ := hE
    simp only [Option.some.injEq] at h
    rw [h]
  | expK j a => rw [hc] at h; cases h

/-- **S4-S5's core: a realized ledger in symbol order is free.** -/
theorem ledgerFree_of_ord {L : List (LedgerE K)} (hL : LedOK cf L) (hR : LReal κ'' S cf.σ L)
    (hinj : Function.Injective κ'')
    (hnot : ∀ ℓ < L.length, ∀ z : ℤ, z ≠ 0 → cf.σ.getD ℓ 0 ^ z ∉ SymF cf ℓ) :
    LedgerFree cf.σ L := by
  classical
  have hrel := rel_zero hL hR hinj hnot L.length le_rfl
  refine ⟨fun m hm => ?_, fun r hr => ?_⟩
  · have hpos : ∃ p : Fin (logBs L).length → ℕ, StrictMono p ∧ ∀ t, ∃ h : p t < L.length,
        (match L[p t] with | .logK _ _ b _ => some b | _ => none) = some ((logBs L).get t) :=
      filterMap_pos (fun e : LedgerE K => match e with | .logK _ _ b _ => some b | _ => none) L
    obtain ⟨p, hp, hpf⟩ := hpos
    have hent : ∀ t, p t < L.length ∧ aOf cf.σ L (p t) = cf.σ.getD (p t) 0 ∧
        κ'' (cf.σ.getD (p t) 0) ∈ S.A ∧ S.E (κ'' (cf.σ.getD (p t) 0)) = κ'' ((logBs L).get t) := by
      intro t
      obtain ⟨h, h'⟩ := hpf t
      have he := lg_entry hL h h'
      have hR' := hR _ (List.getElem_mem h)
      rw [he] at hR'
      simp only [LedgerE.a, LedgerE.b, one_mul] at hR'
      refine ⟨h, ?_, hR'.1, hR'.2⟩
      unfold aOf; rw [getD_lt h, he]; simp [LedgerE.a]
    -- the additive relation in `K`
    have hsum : ∑ t, ((2 * m t : ℤ) : K) * cf.σ.getD (p t) 0 = 0 := by
      apply hinj
      rw [map_zero, map_sum]
      have hA : ∀ t ∈ Finset.univ, κ'' (cf.σ.getD (p t) 0) ∈ S.A := fun t _ => (hent t).2.2.1
      have hE := E_zsum S Finset.univ (fun t => 2 * m t) (fun t => κ'' (cf.σ.getD (p t) 0)) hA
      have hP : ∏ t, S.E (κ'' (cf.σ.getD (p t) 0)) ^ (2 * m t) = 1 := by
        have : ∏ t, S.E (κ'' (cf.σ.getD (p t) 0)) ^ (2 * m t) =
            κ'' ((∏ t, (logBs L).get t ^ m t) ^ 2) := by
          rw [map_pow, map_prod, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun t _ => ?_
          rw [(hent t).2.2.2, map_zpow₀, ← zpow_natCast, ← zpow_mul, mul_comm]; norm_num
        rw [this, hm, map_one]
      replace hE := hE.trans hP
      have hmem : ∑ t, (2 * m t) • κ'' (cf.σ.getD (p t) 0) ∈ S.A :=
        S.A.sum_mem fun t _ => S.A.zsmul_mem (hA t (Finset.mem_univ t)) _
      have h0 : ∑ t, (2 * m t) • κ'' (cf.σ.getD (p t) 0) = 0 := by
        rw [← S.Lg_E _ hmem, hE, ← S.E_zero, S.Lg_E _ S.A.zero_mem]
      rw [← h0]
      exact Finset.sum_congr rfl fun t _ => by rw [map_mul, map_intCast, zsmul_eq_mul]
    -- through the positions, an integer relation among the exponents
    let c : ℕ → ℤ := fun i => ∑ t ∈ Finset.univ.filter (fun t => p t = i), 2 * m t
    have hc : ∑ i ∈ Finset.range L.length, (c i : K) * aOf cf.σ L i = 0 := by
      rw [← hsum]
      have hmaps : ∀ t ∈ (Finset.univ : Finset (Fin (logBs L).length)), p t ∈ Finset.range L.length :=
        fun t _ => Finset.mem_range.mpr (hent t).1
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hpt : p t = i := (Finset.mem_filter.mp ht).2
      rw [← hpt, (hent t).2.1]
    funext t
    have h0 := hrel c hc (p t) (hent t).1
    have hfib : Finset.univ.filter (fun t' => p t' = p t) = {t} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp, fun t' ht' => ?_⟩
      exact hp.injective (Finset.mem_filter.mp ht').2
    simp only [c, hfib, Finset.sum_singleton] at h0
    simp only [Pi.zero_apply]
    omega
  · obtain ⟨N, hN, a, ha⟩ := Risch.TB.L5.common_den r
    have hlen : (L.map (·.a cf.σ)).length = L.length := List.length_map _
    let c : ℕ → ℤ := fun i => if h : i < (L.map (·.a cf.σ)).length then a ⟨i, h⟩ else 0
    have hc : ∑ i ∈ Finset.range L.length, (c i : K) * aOf cf.σ L i = 0 := by
      rw [← hlen, ← Fin.sum_univ_eq_sum_range (fun i => (c i : K) * aOf cf.σ L i)]
      have : ∀ j : Fin (L.map (·.a cf.σ)).length,
          (c j : K) * aOf cf.σ L j = (N : K) * ((r j : K) * (L.map (·.a cf.σ)).get j) := by
        intro j
        have hj : j.val < L.length := lt_of_lt_of_eq j.2 hlen
        simp only [c, j.2, ↓reduceDIte, Fin.eta]
        have haj : (a j : K) = (N : K) * (r j : K) := by exact_mod_cast ha j
        rw [haj]
        unfold aOf
        rw [getD_lt hj, List.get_eq_getElem, List.getElem_map]
        ring
      rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.mul_sum, hr, mul_zero]
    funext j
    have hj : j.val < L.length := lt_of_lt_of_eq j.2 hlen
    have h0 := hrel c hc j hj
    simp only [c, j.2, ↓reduceDIte, Fin.eta] at h0
    have := ha j
    rw [h0, Int.cast_zero] at this
    simp only [Pi.zero_apply]
    have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
    exact (mul_eq_zero.mp this.symm).resolve_left hN'

section FQ

theorem symsFQ_ne_zero {k J j : ℕ} (hj : j < J) : (symsFQ k J).getD j 0 ≠ 0 := by
  rw [symsFQ_getD hj]; exact (fvar_algIndep _).ne_zero _

theorem symsFQ_not_mem (rep : FQRep) {k J ℓ : ℕ} (hℓ : ℓ < J) {z : ℤ} (hz : z ≠ 0) :
    (symsFQ k J).getD ℓ 0 ^ z ∉ SymF (cfFQ rep k J) ℓ := by
  intro h
  rw [symsFQ_getD hℓ] at h
  exact fvar_zpow_not_mem (m := k + 1 + ℓ) _ (le_refl _) hz (SymF_le_GF rep ℓ h)

set_option linter.unusedVariables false in
/-- **(ADR 0063 S4-S5) Independent ledger constants make a built certificate's ledger free when it
has no descent.** The certificate's ledger is a reached pass-1 ledger (S4-S4), in symbol order
(`bpass_OI`) and realized by the extension `κ'` of `κ` that `LedgerIndep` gives (S4-S0's direction
`→`, `lreal_of_consistent`); so it is free (`ledgerFree_of_ord`). -/
theorem _root_.Risch.TB.ledgerFree_of_indep (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (κ : FQ k →+* ℂ) (r : ℝ)
    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀) (hi : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) (hd : c.descent = none) :
    LedgerFree (symsFQ k (nEL e₀)) c.ledger := by
  obtain ⟨-, rn, hr, hL⟩ := Risch.S2b.buildFQ_noWit_cert_nodesc rep k e₀ hw hb hd
  obtain ⟨κ', -, hcons⟩ := indepRun_of_ledgerIndep rep e₀ κ r hi
  have hW := NoWitRun.reached hw hr
  rw [stOf_eq] at hW
  have hO := bpass_OI (cf := cfFQ rep k (nEL e₀)) (liftHom k (nEL e₀)).injective
    (fun j hj => symsFQ_ne_zero hj) (reached_shift hr) hW
  rw [hL]
  obtain ⟨hLed, hlen, -⟩ := hO
  have hab : ∀ ent ∈ (BR.st (bpass (cfFQ rep k (nEL e₀)) rn
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms [] [] (some []))).L, ent.abF := by
    intro ent he
    obtain ⟨i, -, hE⟩ := hLed.mem he
    cases ent with
    | logK j c b ab => exact hE.2.2.2
    | expK j a => trivial
  exact ledgerFree_of_ord (cf := cfFQ rep k (nEL e₀)) (κ'' := (algebraMap ℂ (M (r : ℂ))).comp κ')
    (S := cS r) hLed (lreal_of_consistent (hcons rn hr) hab) ((algebraMap ℂ (M (r : ℂ))).comp κ').injective
    (fun ℓ hℓ z hz => symsFQ_not_mem rep (lt_of_lt_of_le hℓ hlen) hz)

end FQ

end Risch.TB.NL
