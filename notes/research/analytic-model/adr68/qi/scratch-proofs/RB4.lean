
/-! # Scratch: QI-RB v2, part 4: nonvanishing after rebasing, and `rebase_germ` -/

namespace Risch.Analytic.QI

open Filter Topology
open Risch Risch.M2I Risch.Analytic Risch.Analytic.A6b
open scoped Differential

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

theorem each_foldr_add {P : ExprK K → Prop} (l : List (ExprK K)) (hl : ∀ d ∈ l, Each P d)
    (hadd : ∀ a b, P (.add a b)) (hcst : ∀ c, P (.cst c)) : Each P (l.foldr ExprK.add (ExprK.cst 0)) := by
  induction l with
  | nil => exact each_cst _ (hcst _)
  | cons d l ih =>
    exact each_add (hl d (List.mem_cons_self ..)) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx)) (hadd _ _)

theorem mem_foldr_add {l : List (ExprK K)} {d : ExprK K} (hd : d ∈ l) : d ∈ (l.foldr ExprK.add (ExprK.cst 0)).subterms := by
  induction l with
  | nil => cases hd
  | cons x l ih =>
    rcases List.mem_cons.1 hd with rfl | h
    · exact subG_add_left (selfG _)
    · exact subG_add_right (ih h)

theorem lookup_mem' {α β : Type} [DecidableEq α] {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) :
    (a, b) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons xy l ih =>
    obtain ⟨x, y⟩ := xy
    simp only [List.lookup] at h
    split at h
    · rename_i hx
      have : a = x := by simpa using hx
      subst this; cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

variable (κ : K →+* ℂ) (z₀ : ℂ) (D : ExpDomain z₀)

theorem nz_exp {b : ExprK K} (hb : evQ κ z₀ D b ∈ AnG z₀) :
    ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, evQ κ z₀ D (.exp b) = mk z₀ f hf.meromorphicAt ∧ f z₀ ≠ 0 := by
  obtain ⟨g, hg, e⟩ := hb
  refine ⟨Complex.exp ∘ g, hg.cexp, ?_, Complex.exp_ne_zero _⟩
  show expAn z₀ (evQ κ z₀ D b) = _
  rw [e, expAn_mk hg]

/-- **Nonvanishing after rebasing.** -/
theorem rebase_nz (w : RebaseW K)
    (hA : ∀ b ∈ basW w, evQ κ z₀ D b ∈ D.A) (hD : ∀ b ∈ basW w, Each (LOK κ z₀ D) b)
    (hNb : ∀ b ∈ basW w, Each (NZ κ z₀ D) b)
    (hid : ∀ am ∈ w.coords, evQ κ z₀ D am.1 = evQ κ z₀ D (linW w am.2)) :
    ∀ s : ExprK K, Each (LOK κ z₀ D) s → Each (NZ κ z₀ D) s → Each (NZ κ z₀ D) (rebase w s) := by
  have RE := rebase_eval κ z₀ D w hA hD hid
  intro s
  induction s with
  | x => intro _ h; exact h
  | cst c => intro _ h; exact h
  | add a b iha ihb =>
    intro hl h
    exact each_add (iha (each_sub hl (subG_add_left (selfG a))) (each_sub h (subG_add_left (selfG a))))
      (ihb (each_sub hl (subG_add_right (selfG b))) (each_sub h (subG_add_right (selfG b)))) trivial
  | mul a b iha ihb =>
    intro hl h
    exact each_mul (iha (each_sub hl (subG_mul_left (selfG a))) (each_sub h (subG_mul_left (selfG a))))
      (ihb (each_sub hl (subG_mul_right (selfG b))) (each_sub h (subG_mul_right (selfG b)))) trivial
  | neg a ih =>
    intro hl h
    exact each_unary (f := .neg) rfl (ih (each_sub hl (subG_unary (f := .neg) rfl (selfG a)))
      (each_sub h (subG_unary (f := .neg) rfl (selfG a)))) trivial
  | inv a ih =>
    intro hl h
    have hla := each_sub hl (subG_unary (f := .inv) rfl (selfG a))
    refine each_unary (f := .inv) rfl (ih hla (each_sub h (subG_unary (f := .inv) rfl (selfG a)))) ?_
    show ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, evQ κ z₀ D (rebase w a) = mk z₀ f hf.meromorphicAt ∧ f z₀ ≠ 0
    rw [(RE a hla).2]; exact h _ (selfG _)
  | zpow a k ih =>
    intro hl h
    have hla := each_sub hl (subG_unary (f := (.zpow · k)) rfl (selfG a))
    refine each_unary (f := (.zpow · k)) rfl (ih hla (each_sub h (subG_unary (f := (.zpow · k)) rfl (selfG a)))) ?_
    show k < 0 → ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, evQ κ z₀ D (rebase w a) = mk z₀ f hf.meromorphicAt ∧ f z₀ ≠ 0
    rw [(RE a hla).2]; exact h _ (selfG _)
  | exp a ih =>
    intro hl h
    have hla := each_sub hl (subG_unary (f := .exp) rfl (selfG a))
    cases hm : w.coords.lookup a with
    | none =>
      have hr : rebase w (.exp a) = .exp (rebase w a) := by simp [rebase, hm]
      rw [hr]
      exact each_unary (f := .exp) rfl (ih hla (each_sub h (subG_unary (f := .exp) rfl (selfG a)))) trivial
    | some m =>
      have hr : rebase w (.exp a) = monoW w m := by simp [rebase, hm]
      have hzip : ∀ bk ∈ (basW w).zip m, bk.1 ∈ basW w := fun bk hbk => (List.of_mem_zip hbk).1
      rw [hr, monoW_eq]
      exact each_mf _ (fun bk hbk => hNb _ (hzip bk hbk)) (fun _ _ => trivial)
        (fun bk hbk _ => nz_exp κ z₀ D (D.an _ (hA _ (hzip bk hbk)))) (fun _ _ => trivial) (fun _ => trivial)
  | log a ih =>
    intro hl h
    exact each_unary (f := .log) rfl (ih (each_sub hl (subG_unary (f := .log) rfl (selfG a)))
      (each_sub h (subG_unary (f := .log) rfl (selfG a)))) trivial

variable [ConstCoords K]

/-- **QI-RB v2 (`rebase_germ`), proved.** -/
theorem rebase_germ_proof (w : RebaseW K) (k : ExprK K) (hco : coordsIn w k = true) (rc : RepCertK)
    (o : RepOutK K) (h : repOfK (chkQ w) rc = .ok o) (hz : idsZero w (chkQ w) o = true)
    (L : ExprK K → ℂ → ℂ) (hk : KHypsκ κ k z₀ L D) :
    ∃ (L' : ExprK K → ℂ → ℂ), KHypsκ κ (rebase w k) z₀ L' D ∧ ∀ᶠ z in 𝓝 z₀,
      cvalκ κ L' (rebase w k) z = cvalκ κ L k z := by
  have G := kbridgeκ_sub κ z₀ L D k hk
  -- every subterm of `k` is defined, with nonvanishing inverted arguments
  have hDk : Each (LOK κ z₀ D) k := (defined_iffQ κ z₀ D k).1 (G k (selfG k)).1
  have hNk : Each (NZ κ z₀ D) k := by
    intro t ht
    cases t with
    | inv a =>
      obtain ⟨-, hF, e⟩ := G a (subG_trans (subG_unary (f := .inv) rfl (selfG a)) ht)
      exact ⟨_, hF, e, hk.hnz a (List.mem_filterMap.2 ⟨.inv a, ht, rfl⟩)⟩
    | zpow a j =>
      intro hj
      obtain ⟨-, hF, e⟩ := G a (subG_trans (subG_unary (f := (.zpow · j)) rfl (selfG a)) ht)
      exact ⟨_, hF, e, hk.hnz a (List.mem_filterMap.2 ⟨.zpow a j, ht, by simp [hj]⟩)⟩
    | _ => trivial
  -- the listed arguments: `exp` arguments of `k`
  have hco' : ∀ am ∈ w.coords, ExprK.exp am.1 ∈ k.subterms := by
    intro am ham
    have := List.all_eq_true.1 hco am ham
    simpa using this
  have hArg : ∀ am ∈ w.coords, am.1 ∈ k.subterms := fun am ham =>
    subG_trans (subG_unary (f := .exp) rfl (selfG _)) (hco' am ham)
  have hArgA : ∀ am ∈ w.coords, evQ κ z₀ D am.1 ∈ D.A := fun am ham => hDk _ (hco' am ham)
  -- the basis
  have hbas : ∀ b ∈ basW w, ∃ n : List ℤ, b = cf ((w.coords.map (·.1)).zip n) := by
    intro b hb
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hb
    exact ⟨n, rfl⟩
  have hzipArg : ∀ n : List ℤ, ∀ an ∈ (w.coords.map (·.1)).zip n, ∃ am ∈ w.coords, am.1 = an.1 := by
    intro n an han
    obtain ⟨am, ham, e⟩ := List.mem_map.1 (List.of_mem_zip han).1
    exact ⟨am, ham, e⟩
  have hA : ∀ b ∈ basW w, evQ κ z₀ D b ∈ D.A := by
    intro b hb
    obtain ⟨n, rfl⟩ := hbas b hb
    exact evQ_cf_mem κ z₀ D _ fun an han => by
      obtain ⟨am, ham, e⟩ := hzipArg n an han; rw [← e]; exact hArgA am ham
  have hD : ∀ b ∈ basW w, Each (LOK κ z₀ D) b := by
    intro b hb
    obtain ⟨n, rfl⟩ := hbas b hb
    exact each_cf _ (fun an han => by
      obtain ⟨am, ham, e⟩ := hzipArg n an han; rw [← e]; exact each_sub hDk (hArg am ham))
      (fun _ _ => trivial) (fun _ _ => trivial) (fun _ => trivial)
  have hNb : ∀ b ∈ basW w, Each (NZ κ z₀ D) b := by
    intro b hb
    obtain ⟨n, rfl⟩ := hbas b hb
    exact each_cf _ (fun an han => by
      obtain ⟨am, ham, e⟩ := hzipArg n an han; rw [← e]; exact each_sub hNk (hArg am ham))
      (fun _ _ => trivial) (fun _ _ => trivial) (fun _ => trivial)
  -- the identities, from the tower built from `chkQ w`
  have hlin : ∀ m, Each (LOK κ z₀ D) (linW w m) := fun m =>
    each_cf _ (fun bk hbk => hD _ (List.of_mem_zip hbk).1) (fun _ _ => trivial) (fun _ _ => trivial)
      (fun _ => trivial)
  have hDc : Each (LOK κ z₀ D) (chkQ w) := by
    refine each_foldr_add _ (fun d hd => ?_) (fun _ _ => trivial) (fun _ => trivial)
    obtain ⟨am, ham, rfl⟩ := List.mem_map.1 hd
    exact each_add (each_sub hDk (hArg am ham)) (each_unary (f := .neg) rfl (hlin am.2) trivial) trivial
  obtain ⟨-, -, hrep⟩ := repOfK_sound (L := M z₀) (chkQ w) rc o h
  obtain ⟨φ, ⟨-, -, -, hvals⟩, -⟩ := hrep ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) (X_deriv z₀)
    ((defined_iffQ κ z₀ D _).2 hDc)
  have hid : ∀ am ∈ w.coords, evQ κ z₀ D am.1 = evQ κ z₀ D (linW w am.2) := by
    intro am ham
    have hd : ExprK.add am.1 (.neg (linW w am.2)) ∈ idsW w := List.mem_map.2 ⟨am, ham, rfl⟩
    have hz1 := List.all_eq_true.1 hz _ hd
    have hl : o.vals.lookup ((chkQ w).subterms.idxOf (.add am.1 (.neg (linW w am.2)))) = some 0 := by
      simpa using hz1
    have hv := hvals _ (lookup_mem' hl)
    have hmem : ExprK.add am.1 (.neg (linW w am.2)) ∈ (chkQ w).subterms := mem_foldr_add hd
    have hg : (chkQ w).subterms.getD ((chkQ w).subterms.idxOf (.add am.1 (.neg (linW w am.2)))) .x =
        .add am.1 (.neg (linW w am.2)) := getD_of_getElem?K (getElem?_posOf hmem)
    dsimp only at hv
    rw [hg, map_zero] at hv
    have h0 : evQ κ z₀ D am.1 + -evQ κ z₀ D (linW w am.2) = 0 := hv.symm
    linear_combination h0
  -- rebasing preserves definedness, the value and nonvanishing; the canonical branches then meet `KHypsκ`
  obtain ⟨hDr, her⟩ := rebase_eval κ z₀ D w hA hD hid k hDk
  have hNr := rebase_nz κ z₀ D w hA hD hNb hid k hDk hNk
  obtain ⟨hkr, R⟩ := khyps_of_each κ z₀ D (rebase w k) hDr hNr
  refine ⟨Lc κ z₀ D, hkr, ?_⟩
  obtain ⟨hF', e'⟩ := R _ (selfG _)
  obtain ⟨-, hF, e⟩ := G k (selfG k)
  exact eq_nhds_of_mk hF' hF (e'.symm.trans (her.trans e))

end

end Risch.Analytic.QI
