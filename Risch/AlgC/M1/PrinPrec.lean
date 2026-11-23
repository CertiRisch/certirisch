import Risch.AlgC.M1.PrinDefs

/-!
# ADR 0054 amendment D: `checkPrinP_prec` (the finite clause of `precP` is necessary)

A certificate passing `checkPrinP` against the zero divisor reads, at each listed finite place `w`
over `πₖ`, the order `k = d + oδ` of `u`'s numerator, with `finBand`'s `ok` (`oδ + e ≤ N′`) and
`k < N′`. **The semantic lemma:** `oδ`, the `sord` reading of `δ = Π πⱼ^{aⱼ}` at `w`, is `e·aₖ`
(`order_rhoW_piPow`, `sord_eq_order_of_lt`): `ρ(πₖ)` has order `e` and every other `πⱼ` is
coprime to `πₖ`, so a unit at `w`. Since `k ≥ 0` at every place of the fibre, `aₖ ≥ clearExp`, and
the two bounds follow.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Polynomial

local notation "tp" => CPolynomial.toPoly

section Orders
variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {π : PQ} {w : PlaceW}

/-- `ρ(π)` has order `e` at a checked place over `π`. -/
lemma order_rhoW_pi [Fact (Irreducible (tp w.μ))] (pc : PlaceCheck C B π w) :
    (rhoW w (tp π)).order = (w.e : ℕ∞) := by
  refine PowerSeries.order_eq_nat.2 ⟨fun h0 => ?_, fun i hi => ?_⟩
  · have hdvd : PowerSeries.X ^ (w.e + 1) ∣ rhoW w (tp π) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · exact PowerSeries.X_pow_dvd_iff.1 ((X_pow_dvd_rho_pi pc w.e).2 le_rfl) i hlt
      · exact h0
    exact absurd ((X_pow_dvd_rho_pi pc (w.e + 1)).1 hdvd) (by omega)
  · exact PowerSeries.X_pow_dvd_iff.1 ((X_pow_dvd_rho_pi pc w.e).2 le_rfl) i hi

/-- A polynomial coprime to `π` is a unit at a checked place over `π`. -/
lemma order_rhoW_coprime [Fact (Irreducible (tp w.μ))] (pc : PlaceCheck C B π w) {p : ℚ[X]}
    (hcop : IsCoprime p (tp π)) : (rhoW w p).order = 0 := by
  obtain ⟨u, v, huv⟩ := hcop
  have hπ := ev2_pi (monic_of_checkIrrQZ pc.μIrr) pc.α_root
  have h := congrArg (ev2 w) huv
  simp only [ev2, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one] at h hπ
  rw [hπ, mul_zero, add_zero] at h
  have hp : ev2 w p ≠ 0 := fun h0 => by
    rw [ev2] at h0; rw [h0, mul_zero] at h; exact zero_ne_one h
  refine PowerSeries.order_eq_nat.2 ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_rhoW pc.e_pos]
  exact hp

/-- **The semantic lemma:** at a checked place over `πₖ`, with the other `πⱼ` coprime to `πₖ`,
`ρ(Π πⱼ^{aⱼ})` has order `e·aₖ`. -/
lemma order_rhoW_piPow [Fact (Irreducible (tp w.μ))] (fins : List FibreW) (ex : List ℕ)
    (hex : ex.length = fins.length) (k : ℕ) (hk : k < fins.length) (pc : PlaceCheck C B fins[k].π w)
    (hcop : ∀ j : Fin fins.length, j.1 ≠ k → IsCoprime (tp fins[j].π) (tp fins[k].π)) :
    (rhoW w (tp (piPow (fins.map (·.π)) ex))).order = ((w.e * ex.getD k 0 : ℕ) : ℕ∞) := by
  classical
  rw [toPoly_piPow fins ex hex]
  set f : Fin fins.length → ℚ[X] := fun j => tp fins[j].π ^ ex.getD j 0 with hf
  have hsplit := Finset.mul_prod_erase Finset.univ f (Finset.mem_univ ⟨k, hk⟩)
  rw [← hsplit, map_mul, PowerSeries.order_mul, map_pow, PowerSeries.order_pow]
  simp only [hf, Fin.getElem_fin]
  rw [order_rhoW_pi pc]
  have hR : (rhoW w (∏ x ∈ Finset.univ.erase ⟨k, hk⟩, f x)).order = 0 :=
    order_rhoW_coprime pc (IsCoprime.prod_left fun j hj => (hcop j (fun h => (Finset.mem_erase.1 hj).1
      (Fin.ext h))).pow_left)
  simp only [hf, Fin.getElem_fin] at hR
  rw [hR, add_zero]
  rw [nsmul_eq_mul, mul_comm]; push_cast; rfl

end Orders

/-- A `sord` reading below `T` is the true order. -/
lemma sord_eq_order_of_lt {μ : PQ} (hμ : (tp μ).Monic) {T : ℕ} {s : List PQ} {S : PowerSeries (Kμ μ)}
    (hS : Approx μ T s S) (hlt : sord μ T s < T) : S.order = (sord μ T s : ℕ∞) := by
  obtain ⟨h0, h1⟩ := sord_spec μ T s
  refine PowerSeries.order_eq_nat.2 ⟨fun hc => h1 hlt ?_, fun i hi => ?_⟩
  · rw [← ev_nred_eq_zero hμ, ev_nred hμ, hS _ hlt, hc]
  · rw [← hS i (by omega), ← ev_nred hμ, h0 i hi, map_zero]

lemma zip_zip_map {α β γ : Type*} (g : α → γ) : ∀ (l : List α) (m : List β),
    (l.zip m).zip (l.map g) = (l.zip m).map fun p => (p, g p.1)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: m => by simp [zip_zip_map g l m]

/-- What an `ordFin` reading gives (`finBand` with `m = 0`). -/
lemma ordFin_facts {C : Curve} {B : OrderBasis} {δ : PQ} {w : PlaceW} {u : List PQ} {v : ℤ}
    (h : ordFin C B δ w u = some v) :
    sord w.μ (max (w.M + 1) (w.ys.length + 1))
        (sevalQ w.μ (max (w.M + 1) (w.ys.length + 1)) (denExcept B C.n C.n) (w.xs (max (w.M + 1) (w.ys.length + 1))))
        < max (w.M + 1) (w.ys.length + 1) ∧
    sord w.μ (max (w.M + 1) (w.ys.length + 1))
        (sevalQ w.μ (max (w.M + 1) (w.ys.length + 1)) δ (w.xs (max (w.M + 1) (w.ys.length + 1))))
        < max (w.M + 1) (w.ys.length + 1) ∧
    ∃ k : ℕ, k < w.ys.length ∧
      sord w.μ (max (w.M + 1) (w.ys.length + 1))
        (sevalQ w.μ (max (w.M + 1) (w.ys.length + 1)) (denExcept B C.n C.n) (w.xs (max (w.M + 1) (w.ys.length + 1)))) +
      sord w.μ (max (w.M + 1) (w.ys.length + 1))
        (sevalQ w.μ (max (w.M + 1) (w.ys.length + 1)) δ (w.xs (max (w.M + 1) (w.ys.length + 1)))) + w.e ≤ w.ys.length ∧
      (k : ℤ) - (sord w.μ (max (w.M + 1) (w.ys.length + 1))
        (sevalQ w.μ (max (w.M + 1) (w.ys.length + 1)) (denExcept B C.n C.n) (w.xs (max (w.M + 1) (w.ys.length + 1)))) +
      sord w.μ (max (w.M + 1) (w.ys.length + 1))
        (sevalQ w.μ (max (w.M + 1) (w.ys.length + 1)) δ (w.xs (max (w.M + 1) (w.ys.length + 1)))) : ℕ) = v := by
  unfold ordFin finBand at h
  simp only [sub_zero] at h
  split_ifs at h with hok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
    refine ⟨h1, h2, _, h4, ?_, Option.some.inj h⟩
    have : ((sord w.μ (max (w.M + 1) (w.ys.length + 1))
        (sevalQ w.μ (max (w.M + 1) (w.ys.length + 1)) (denExcept B C.n C.n) (w.xs (max (w.M + 1) (w.ys.length + 1)))) +
      sord w.μ (max (w.M + 1) (w.ys.length + 1))
        (sevalQ w.μ (max (w.M + 1) (w.ys.length + 1)) δ (w.xs (max (w.M + 1) (w.ys.length + 1)))) : ℕ) : ℤ) + w.e ≤
        w.ys.length := h3
    exact_mod_cast this

/-- `clearExp ≤ a` when `a` clears every multiplicity of the fibre. -/
lemma clearExp_le (fw : FibreW) (ds : List ℤ) (a : ℕ)
    (h : ∀ wd ∈ fw.places.zip ds, 1 ≤ wd.1.e ∧ 0 ≤ wd.2 + (wd.1.e : ℤ) * a) : clearExp fw ds ≤ a := by
  unfold clearExp
  have key : ∀ (l : List (PlaceW × ℤ)) (init : ℕ), init ≤ a → (∀ wd ∈ l, 1 ≤ wd.1.e ∧ 0 ≤ wd.2 + (wd.1.e : ℤ) * a) →
      (l.map fun wd => (((wd.1.e : ℤ) - 1 - wd.2) / (wd.1.e : ℤ)).toNat).foldl max init ≤ a := by
    intro l
    induction l with
    | nil => intro init hi _; simpa using hi
    | cons wd l ih =>
      intro init hi hl
      simp only [List.map_cons, List.foldl_cons]
      refine ih _ (max_le hi ?_) fun x hx => hl x (List.mem_cons_of_mem _ hx)
      obtain ⟨he, hd⟩ := hl wd List.mem_cons_self
      have hep : (0 : ℤ) < wd.1.e := by exact_mod_cast he
      rw [Int.toNat_le]
      have : ((wd.1.e : ℤ) - 1 - wd.2) / wd.1.e < a + 1 := by
        rw [Int.ediv_lt_iff_lt_mul hep]; nlinarith
      omega
  exact key _ 0 (Nat.zero_le _) h

/-- **The finite clause is necessary (review N-1).** Any certificate passing `checkPrinP` against
the zero divisor meets `precPFin`. -/
theorem checkPrinP_prec (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp) (mD : Mults) (pc : PCert)
    (h : checkPrinP C s mD (Mults.zeroOn s) pc = true) : precPFin s mD = true := by
  classical
  simp only [checkPrinP, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, -⟩, -⟩, -⟩, -⟩, haexp⟩, -⟩, -⟩, hfin⟩, -⟩ := h
  have hF := checkSuppP_facts hs
  have hsup : superM1 C = true := by
    simp only [checkSuppP, Bool.and_eq_true] at hs; exact hs.1.1.1.1.1.1
  obtain ⟨T0, -, hn2, -⟩ := infData_facts hsup
  set δ := piPow (s.fins.map (·.π)) pc.aexp with hδ
  have hlenA : pc.aexp.length = s.fins.length := by rw [haexp, List.length_map]
  -- the readings, with the zero divisor
  have hread : ∀ fd ∈ s.fins.zip mD.fin, ∀ wd ∈ fd.1.places.zip fd.2,
      ordFin C (powB C.n) δ wd.1 pc.u = some wd.2 := by
    intro fd hfd wd hwd
    have h1 := hfin (fd, fd.1.places.map fun _ => (0 : ℤ))
      (by rw [show (Mults.zeroOn s).fin = s.fins.map (fun fw => fw.places.map fun _ => (0 : ℤ)) from rfl,
        zip_zip_map]; exact List.mem_map_of_mem hfd) (wd, 0)
      (by rw [zip_zip_map]; exact List.mem_map_of_mem hwd)
    simpa using h1
  -- every fibre's `π` is monic irreducible (every checked fibre has a place)
  have hpi : ∀ j (hj : j < s.fins.length), (tp s.fins[j].π).Monic ∧ Irreducible (tp s.fins[j].π) := by
    intro j hj
    have hf := hF.fibs _ (List.getElem_mem hj)
    obtain ⟨hpl, hsum, -⟩ := checkFibre_spec hf
    obtain ⟨w, hw⟩ : ∃ w, w ∈ s.fins[j].places := by
      by_contra hno
      push_neg at hno
      rw [List.eq_nil_iff_forall_not_mem.2 hno, List.map_nil, List.sum_nil] at hsum
      omega
    have pc' := placeCheck_of (hpl w hw)
    exact ⟨monic_of_checkIrrQZ pc'.πIrr, irreducible_of_checkIrrQZ _ _ _ pc'.πIrr⟩
  have hcop : ∀ k (hk : k < s.fins.length) (j : Fin s.fins.length), j.1 ≠ k →
      IsCoprime (tp s.fins[j].π) (tp s.fins[k].π) := by
    intro k hk j hjk
    refine ((hpi j j.2).2.coprime_iff_not_dvd).2 fun hd => ?_
    have heq := Polynomial.eq_of_monic_of_associated (hpi j j.2).1 (hpi k hk).1
      ((hpi j j.2).2.associated_of_dvd (hpi k hk).2 hd)
    apply hF.dist j k j.2 hk hjk
    simp only [List.getElem?_eq_getElem j.2, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
    exact CPolynomial.toPoly_injective heq
  -- at a place of fibre `k`: `oD = 0`, `oδ = e·aₖ`
  have hplace : ∀ k (hk : k < s.fins.length), ∀ wd ∈ s.fins[k].places.zip (mD.fin.getD k []),
      1 ≤ wd.1.e ∧ 0 ≤ wd.2 + (wd.1.e : ℤ) * pc.aexp.getD k 0 ∧
      wd.2 + (wd.1.e : ℤ) * pc.aexp.getD k 0 < wd.1.ys.length ∧
      wd.1.e * pc.aexp.getD k 0 + wd.1.e ≤ wd.1.ys.length := by
    intro k hk wd hwd
    have hkm : k < mD.fin.length := by
      by_contra hc
      rw [List.getD_eq_default _ _ (by omega), List.zip_nil_right] at hwd
      simp at hwd
    have hfd : (s.fins[k], mD.fin.getD k []) ∈ s.fins.zip mD.fin := by
      rw [List.getD_eq_getElem _ _ hkm, List.mem_iff_getElem]
      exact ⟨k, by simp [hk, hkm], by simp⟩
    obtain ⟨hoD, hoδ, kk, hkN, hok, hkv⟩ := ordFin_facts (hread _ hfd wd hwd)
    have hw := (checkFibre_spec (hF.fibs _ (List.getElem_mem hk))).1 wd.1 (List.of_mem_zip hwd).1
    have pcw := placeCheck_of hw
    have : Fact (Irreducible (tp wd.1.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pcw.μIrr⟩
    have hμm := monic_of_checkIrrQZ pcw.μIrr
    set Tw := max (wd.1.M + 1) (wd.1.ys.length + 1) with hTw
    -- `oD = 0`
    have hD0 : sord wd.1.μ Tw (sevalQ wd.1.μ Tw (denExcept (powB C.n) C.n C.n) (wd.1.xs Tw)) = 0 := by
      rw [denExcept_powB] at hoD ⊢
      have hA := approx_sevalQ hμm le_rfl (1 : PQ) (approx_xs wd.1 Tw)
      have ho := sord_eq_order_of_lt hμm hA hoD
      rw [CPolynomial.toPoly_one, map_one, PowerSeries.order_one] at ho
      exact_mod_cast ho.symm
    -- `oδ = e·aₖ`
    have hDδ : sord wd.1.μ Tw (sevalQ wd.1.μ Tw δ (wd.1.xs Tw)) = wd.1.e * pc.aexp.getD k 0 := by
      have hA := approx_sevalQ hμm le_rfl δ (approx_xs wd.1 Tw)
      have ho := sord_eq_order_of_lt hμm hA hoδ
      have ho' := order_rhoW_piPow s.fins pc.aexp hlenA k hk pcw (hcop k hk)
      have ho2 : (rhoW wd.1 (tp δ)).order = _ := ho
      rw [ho'] at ho2
      exact_mod_cast ho2.symm
    rw [hD0, hDδ] at hok hkv
    refine ⟨pcw.e_pos, ?_, ?_, by omega⟩
    · push_cast at hkv; omega
    · push_cast at hkv; have : (kk : ℤ) < wd.1.ys.length := by exact_mod_cast hkN
      omega
  -- the goal
  simp only [precPFin, List.all_eq_true, decide_eq_true_eq]
  intro fd hfd wd hwd
  obtain ⟨k, hk, hfk⟩ := List.getElem_of_mem (List.of_mem_zip hfd).1
  obtain ⟨i, hi, hfi⟩ := List.mem_iff_getElem.1 hfd
  have hik : i = k := by
    by_contra hne
    have h1 : s.fins[i]'(by simp at hi; omega) = s.fins[k] := by
      rw [hfk]; have := congrArg Prod.fst hfi; simpa using this
    apply hF.dist i k (by simp at hi; omega) hk hne
    simp only [List.getElem?_eq_getElem (show i < s.fins.length by simp at hi; omega),
      List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, h1]
  subst hik
  have hfd' : fd = (s.fins[i], mD.fin.getD i []) := by
    rw [← hfi]; simp at hi ⊢; simp [List.getElem?_eq_getElem (show i < mD.fin.length by omega)]
  subst hfd'
  dsimp only
  have hall := fun wd' hwd' => hplace i hk wd' hwd'
  have hA := clearExp_le s.fins[i] (mD.fin.getD i []) (pc.aexp.getD i 0) fun wd' hwd' =>
    ⟨(hall wd' hwd').1, (hall wd' hwd').2.1⟩
  obtain ⟨-, -, h3, h4⟩ := hall wd hwd
  have hA' : ((clearExp s.fins[i] (mD.fin.getD i []) * wd.1.e : ℕ) : ℤ) ≤ (wd.1.e : ℤ) * pc.aexp.getD i 0 := by
    push_cast; rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hA) (by positivity)
  refine ⟨by omega, ?_⟩
  calc clearExp s.fins[i] (mD.fin.getD i []) * wd.1.e + wd.1.e ≤ wd.1.e * pc.aexp.getD i 0 + wd.1.e := by
        have := Nat.mul_le_mul_right wd.1.e hA; rw [mul_comm wd.1.e]; omega
    _ ≤ wd.1.ys.length := h4

end Risch.AlgC.M1
