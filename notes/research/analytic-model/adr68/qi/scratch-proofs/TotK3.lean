
namespace Risch.M2I

open Risch Risch.Run Risch.Exp Risch.P11b Risch.S2 Risch.TB
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

theorem St.get_isSome_iffQ {s : St K} {q : ℕ} : (s.get q).isSome ↔ q ∈ s.val.map Prod.fst := by
  unfold St.get
  rw [Option.isSome_map, List.find?_isSome]
  simp

theorem St.get_eq_none_ofQ {s : St K} {q : ℕ} (h : q ∉ s.val.map Prod.fst) : s.get q = none := by
  cases hq : s.get q with
  | none => rfl
  | some v => exact absurd (St.get_isSome_iffQ.mp (by rw [hq]; rfl)) h

theorem walk_snoc_okQ {sub : List (ExprK K)} {acc : List (ℕ × Ann)} {s s' : St K} {p : ℕ} {a : Ann}
    (hw : walk sub acc = .ok s) (hv : visitOne sub s p a = .ok s') :
    walk sub (acc ++ [(p, a)]) = .ok s' := by
  unfold walk at hw ⊢
  rw [List.foldlM_append, hw]
  simp [List.foldlM_cons, hv, bind, Except.bind, pure, Except.pure]

set_option maxHeartbeats 400000 in
/-- **The builder's loop** (ADR 0008 S5's `go_spec` over `K`, reports not checked): along `visitOrderK e`, nothing
fails, and a finished run's walk reaches a regular tower covering every position. -/
theorem goK_spec (e : ExprK K) : ∀ (ps : List ℕ) (s : St K) (acc : List (ℕ × Ann)),
    walk e.subterms acc = .ok s → IsRegularTowerK s.T →
    s.val.map Prod.fst = acc.map Prod.fst →
    acc.map Prod.fst ++ ps = visitOrderK e →
    (∀ m, buildK.go e.subterms ps s acc ≠ .failed m) ∧
    (∀ c, buildK.go e.subterms ps s acc = .rep c →
      ∃ s', walk e.subterms c.visit = .ok s' ∧ IsRegularTowerK s'.T ∧
        s'.val.map Prod.fst = visitOrderK e) := by
  intro ps
  induction ps with
  | nil =>
    intro s acc hw hT hpos hO
    rw [List.append_nil] at hO
    refine ⟨(fun m h => by simp [buildK.go] at h), (fun c h => ?_)⟩
    simp only [buildK.go, BuildOut.rep.injEq] at h
    subst h
    exact ⟨s, hw, hT, hpos.trans hO⟩
  | cons p ps ih =>
    intro s acc hw hT hpos hO
    have hnd := visitOrderK_nodup e true
    have hcf := visitOrderK_childrenFirst e true
    rw [← hO] at hnd hcf
    have hpnot : p ∉ acc.map Prod.fst := by
      intro hp
      have := (List.nodup_append.mp hnd).2.2 p hp p (List.mem_cons_self ..)
      exact this rfl
    have hp : s.get p = none := St.get_eq_none_ofQ (hpos ▸ hpnot)
    have hplt : p < e.subterms.length :=
      (visitOrderK_mem e true p).mp (hO ▸ List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨node, hn⟩ : ∃ node, e.subterms[p]? = some node :=
      ⟨_, List.getElem?_eq_getElem hplt⟩
    have hch : ∀ c ∈ node.children, ∃ v, s.get (posOf e.subterms c) = some v := by
      intro c hc
      have hi : (acc.map Prod.fst).length < (acc.map Prod.fst ++ p :: ps).length := by simp
      have := hcf _ hi c (by
        rw [List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [getD_of_getElem?K hn]; exact hc)
      rw [List.take_append_of_le_length (le_refl _), List.take_length, ← hpos] at this
      have hs := St.get_isSome_iffQ.mpr this
      exact Option.isSome_iff_exists.mp hs
    have hgood := decideK_good hT hp hn hch
    have hgo : buildK.go e.subterms (p :: ps) s acc = match decideK e.subterms s p with
        | .error (some r) => .report ⟨acc, p, r⟩
        | .error none => .failed s!"internal at position {p}"
        | .ok a =>
          match visitOne e.subterms s p a with
          | .ok s' => buildK.go e.subterms ps s' (acc ++ [(p, a)])
          | .error m => .failed m := rfl
    rw [hgo]
    revert hgood
    cases decideK e.subterms s p with
    | error r =>
      cases r with
      | none => intro h; exact h.elim
      | some r =>
        intro _
        exact ⟨(fun m h => by cases h), (fun c h => by cases h)⟩
    | ok a =>
      rintro ⟨s', hv, hT'⟩
      simp only [hv]
      have hw' : walk e.subterms (acc ++ [(p, a)]) = .ok s' := walk_snoc_okQ hw hv
      have hpos' : s'.val.map Prod.fst = (acc ++ [(p, a)]).map Prod.fst := by
        rw [(Visited.fst_eqK (visitOne_ok hv).2).1, hpos]; simp
      have hO' : (acc ++ [(p, a)]).map Prod.fst ++ ps = visitOrderK e := by
        rw [← hO]; simp
      exact ih s' _ hw' hT' hpos' hO'

set_option linter.unusedSimpArgs false in
/-- A walk over all positions to a regular tower makes `repOfK` succeed. -/
theorem repOfK_of_walk {e : ExprK K} {c : RepCertK} {s : St K} (hw : walk e.subterms c.visit = .ok s)
    (hT : IsRegularTowerK s.T) (hpos : s.val.map Prod.fst = visitOrderK e) :
    ∃ o, repOfK e c = .ok o := by
  have hl : s.val.length = e.subterms.length := by
    rw [← List.length_map (f := Prod.fst), hpos, visitOrderK_length]
  have hr : regularB s.T = true := (regularB_iffK _).mpr hT
  obtain ⟨l, hlast⟩ := ExprK.subterms_last e
  have hlen : 0 < e.subterms.length := by rw [hlast]; simp
  have hmem : e.subterms.length - 1 ∈ s.val.map Prod.fst := by
    rw [hpos, visitOrderK_mem]; omega
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (St.get_isSome_iffQ.mpr hmem)
  unfold repOfK
  simp [hw, bind, Except.bind, hl, hr, St.getE, hv, pure, Except.pure]

/-- **`buildK` never fails, and its representations pass `repOfK`** (ADR 0008 S5 over any `ConstCoords` field). -/
theorem buildK_total (e : ExprK K) :
    (∀ m, buildK e ≠ .failed m) ∧ ∀ c, buildK e = .rep c → ∃ o, repOfK e c = .ok o := by
  obtain ⟨hf, hrep⟩ := goK_spec e (visitOrderK e) St.init [] rfl IsRegularTowerK.base rfl rfl
  refine ⟨hf, fun c hc => ?_⟩
  obtain ⟨s, hw, hT, hpos⟩ := hrep c hc
  exact repOfK_of_walk hw hT hpos

end Risch.M2I
