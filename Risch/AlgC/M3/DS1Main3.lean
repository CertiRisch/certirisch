import Risch.AlgC.M3.DS1Aff3
import Risch.AlgC.M3.Spec3
import Risch.G5.Base.RedBridge

/-!
# ADR 0060 stage S4: D-S1 at the points at infinity, assembled (`ds1inf_plan.md`)

At `.inr ū` on the reduced curve: `ord(z̄) = Σ ord(z)` over the `𝕂`-points reducing to `.inr ū`. Both sides go to
the auxiliary curve `wᵍ = rev f(T)`: the left by identity (1) over `𝓀`, the right by identities (1) and (2) over
`𝕂` (`regroup_inf`), and milestone 2's `spec_disc` there at `(0, ū)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial Risch.JacK Valued

section Lemmas

lemma reverse_map_of_natDegree {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (P : A[X])
    (h : (P.map φ).natDegree = P.natDegree) : (P.map φ).reverse = P.reverse.map φ := by
  rw [Polynomial.reverse, Polynomial.reverse, h, reflect_map]


variable {L : Type} [Field L]

/-- **The auxiliary norm of `c` is nonzero.** If it vanished, at an auxiliary point over `ξ⁻¹` (`ξ ≠ 0`,
`F(ξ) ≠ 0`) one conjugate series would vanish, so the auxiliary order there would be `⊤`; by identity (2) it is
a sum of orders of `z` at affine points, finite since `nrmK n F b ≠ 0`. -/
theorem aux_nrm_ne_zero [IsAlgClosed L] (n : ℕ) (hn : (n : L) ≠ 0) (F : L[X])
    (hd1 : 1 ≤ F.natDegree) (b : Fin n → L[X]) (hN : Risch.G5.nrmK n F b ≠ 0) (M : ℕ)
    (hM : ∀ m : Fin (Nat.gcd n F.natDegree),
      ((pnRem n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) F b).coeff m).natDegree +
        F.natDegree / Nat.gcd n F.natDegree * m ≤ M) :
    Risch.G5.nrmK (Nat.gcd n F.natDegree) F.reverse
      (pnC n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) (F.natDegree / Nat.gcd n F.natDegree) M F b) ≠ 0 := by
  classical
  set g := Nat.gcd n F.natDegree with hgdef
  set e := n / g with hedef
  set β := F.natDegree / g with hβdef
  set c := pnC n e g β M F b with hc
  have hF0 : F ≠ 0 := fun h => by rw [h, natDegree_zero] at hd1; omega
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn0)
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hβg : β * g = F.natDegree := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at heg; exact hn0 heg.symm
  have hgL : (g : L) ≠ 0 := by intro h0; apply hn; rw [← heg, Nat.cast_mul, h0, mul_zero]
  have heL : (e : L) ≠ 0 := by intro h0; apply hn; rw [← heg, Nat.cast_mul, h0, zero_mul]
  haveI : NeZero (g : L) := ⟨hgL⟩
  haveI : NeZero (e : L) := ⟨heL⟩
  obtain ⟨ζg, hζg⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L g
  obtain ⟨ζe, hζe⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L e
  -- a point `ξ ≠ 0` with `F(ξ) ≠ 0`
  obtain ⟨ξ, hξ⟩ : ∃ ξ : L, ξ ∉ (X * F).roots.toFinset := Infinite.exists_notMem_finset _
  have hXF : X * F ≠ 0 := mul_ne_zero X_ne_zero hF0
  rw [Multiset.mem_toFinset, mem_roots hXF, IsRoot, eval_mul, eval_X] at hξ
  have hξ0 : ξ ≠ 0 := fun h => hξ (by rw [h, zero_mul])
  have hFξ : F.eval ξ ≠ 0 := fun h => hξ (by rw [h, mul_zero])
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (F.eval ξ) (Nat.pos_of_ne_zero hn0)
  have hη0 : η ≠ 0 := by rintro rfl; rw [zero_pow hn0] at hη; exact hFξ hη.symm
  set w₀ := η ^ e * ξ⁻¹ ^ β with hw₀
  have hw₀0 : w₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ hη0) (pow_ne_zero _ (inv_ne_zero hξ0))
  letI : Invertible ξ := invertibleOfNonzero hξ0
  have hrev : F.reverse.eval ξ⁻¹ * ξ ^ F.natDegree = F.eval ξ := by
    have := Polynomial.eval₂_reverse_mul_pow (RingHom.id L) ξ F
    simpa [invOf_eq_inv] using this
  have hw₀g : w₀ ^ g = F.reverse.eval ξ⁻¹ := by
    rw [hw₀, mul_pow, ← pow_mul, heg, ← pow_mul, hβg, hη, ← hrev, inv_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hξ0), mul_one]
  obtain ⟨hW, hW0⟩ := Risch.G5.brK_spec' g hgL F.reverse ξ⁻¹ w₀ hw₀0 hw₀g
  set W := Risch.G5.brK g F.reverse ξ⁻¹ w₀ with hWdef
  intro h0
  have hprod := Risch.G5.shiftK_nrmK g F.reverse c ξ⁻¹ ζg hζg W hW (by rw [hW0]; exact hw₀0)
  rw [h0] at hprod
  have hz : Risch.G5.shiftK (0 : L[X]) ξ⁻¹ = 0 := by simp [Risch.G5.shiftK]
  rw [hz] at hprod
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hprod.symm
  -- the auxiliary point `(ξ⁻¹, ζgʲ w₀)` has order `⊤`
  set w' := ζg ^ (j : ℕ) * w₀ with hw'
  have hw'0 : w' ≠ 0 := mul_ne_zero (pow_ne_zero _ (hζg.ne_zero hg.ne')) hw₀0
  have hbr' : Risch.G5.brK g F.reverse ξ⁻¹ w' = PowerSeries.C (ζg ^ (j : ℕ)) * W := by
    refine Risch.G5.brK_eq g hgL F.reverse ξ⁻¹ w' hw'0 _ ?_ ?_
    · rw [mul_pow, hW, ← map_pow, ← pow_mul, mul_comm (j : ℕ) g, pow_mul, hζg.pow_eq_one, one_pow, map_one,
        one_mul]
    · rw [map_mul, PowerSeries.constantCoeff_C, hW0]
  have htop : Risch.G5.ordK g F.reverse c (some (ξ⁻¹, w')) = ⊤ := by
    rw [Risch.G5.ordK, if_pos hw'0, hbr', map_pow, hj]
    simp [Risch.G5.ofENat]
    rfl
  -- identity (2) at a point over it
  obtain ⟨η', hη'⟩ := IsAlgClosed.exists_pow_nat_eq (w' * ξ ^ β) he0
  have hη'0 : η' ≠ 0 := by
    rintro rfl; rw [zero_pow he0.ne'] at hη'
    exact mul_ne_zero hw'0 (pow_ne_zero _ hξ0) hη'.symm
  have hwη : η' ^ e * ξ⁻¹ ^ β = w' := by
    rw [hη', mul_assoc, ← mul_pow, mul_inv_cancel₀ hξ0, one_pow, mul_one]
  have hP' : η' ^ n = F.eval ξ := by
    rw [← heg, pow_mul, hη', mul_pow, hw', mul_pow, ← pow_mul, mul_comm (j : ℕ) g, pow_mul,
      hζg.pow_eq_one, one_pow, one_mul, hw₀g, ← pow_mul, hβg, hrev]
  have hid := ordK_aux_affine n hn F hF0 b M hM ξ η' hξ0 hη'0 hP' ζe hζe
  rw [hwη, htop] at hid
  have hfin : ∀ i : Fin e, Risch.G5.ordK n F b (some (ξ, ζe ^ (i : ℕ) * η')) ≠ ⊤ := fun i =>
    Risch.G5.ordK_ne_top_aff n hn F b hN ξ _ (by
      rw [mul_pow, hP', ← pow_mul, show (i : ℕ) * n = e * ((i : ℕ) * g) by rw [← heg]; ring, pow_mul,
        hζe.pow_eq_one, one_pow, one_mul])
  exact (WithTop.sum_ne_top.2 fun i _ => hfin i) hid

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **Exactly one point at infinity over `ū`.** The roots of `Yᵍ − lc F` (norm `1`) reduce bijectively onto
those of `Yᵍ − lc F̄` (separable: `g ≠ 0` in `𝓀`). -/
lemma unique_root_over (g : ℕ) (hg : 0 < g) (hgk : (g : 𝓀[𝕂]) ≠ 0) (a : 𝕂) (ha : ‖a‖ = 1) (ub : 𝓀[𝕂])
    (hub : ub ^ g = rd a) :
    ∃ u : 𝕂, u ^ g = a ∧ rd u = ub ∧ ∀ u' : 𝕂, u' ^ g = a → rd u' = ub → u' = u := by
  classical
  set Rk : 𝕂[X] := X ^ g - Polynomial.C a with hRk
  have hRm : Rk.Monic := monic_X_pow_sub_C a hg.ne'
  have hR0 : Rk ≠ 0 := hRm.ne_zero
  have hmem : ∀ u, u ∈ Rk.roots ↔ u ^ g = a := fun u => by
    rw [mem_roots hR0, IsRoot, hRk, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
  have hnorm : ∀ u ∈ Rk.roots, ‖u‖ = 1 := fun u hu => by
    have h := congrArg norm ((hmem u).1 hu)
    rw [norm_pow, ha] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) hg.ne').1 h
  have hRi : IntPoly Rk := fun k => by
    rw [hRk, coeff_sub, coeff_X_pow, coeff_C]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [ha]
  have hrd0 : rd (0 : 𝕂) = 0 := by simpa using rd_natCast (p := p) 0
  have hRb : redP Rk = X ^ g - Polynomial.C (rd a) := by
    ext k
    rw [coeff_redP, hRk, coeff_sub, coeff_sub, coeff_X_pow, coeff_X_pow, coeff_C, coeff_C]
    have h1 : ‖(if k = g then (1 : 𝕂) else 0)‖ ≤ 1 := by split_ifs <;> simp
    have h2 : ‖(if k = 0 then a else 0)‖ ≤ 1 := by split_ifs <;> simp [ha]
    rw [rd_sub h1 h2]
    congr 1
    · split_ifs
      · exact rd_one
      · exact hrd0
    · split_ifs
      · rfl
      · exact hrd0
  have hroots : (redP Rk).roots = Rk.roots.map rd := by
    rw [Unram.redP_eq_finRed hRm hRi, finRed_roots, finRoots, Multiset.filter_eq_self.2]
    intro u hu; exact (hnorm u hu).le
  have ha0 : rd a ≠ 0 := by rw [Ne, rd_eq_zero_iff ha.le, ha]; exact lt_irrefl 1
  have hsepb : (X ^ g - Polynomial.C (rd a) : 𝓀[𝕂][X]).Separable := separable_X_pow_sub_C _ hgk ha0
  have hnd : (Rk.roots.map rd).Nodup := by rw [← hroots, hRb]; exact nodup_roots hsepb
  have hub' : ub ∈ (redP Rk).roots := by
    rw [hRb, mem_roots (monic_X_pow_sub_C _ hg.ne').ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, hub,
      sub_self]
  rw [hroots, Multiset.mem_map] at hub'
  obtain ⟨u, hu, hru⟩ := hub'
  refine ⟨u, (hmem u).1 hu, hru, fun u' hu' hru' => ?_⟩
  exact Multiset.inj_on_of_nodup_map hnd u' ((hmem u').2 hu') u hu (hru'.trans hru.symm)

/-- The map to the auxiliary curve: `(ξ, η) ↦ (ξ⁻¹, ηᵉξ^{−β})`, `.inr u ↦ (0, u)`. -/
noncomputable def auxPt (e β : ℕ) : PtK3 𝕂 → Risch.G5.PtK 𝕂
  | .inl (ξ, η) => some (ξ⁻¹, η ^ e * ξ⁻¹ ^ β)
  | .inr u => some (0, u)

/-- **The regrouping over `𝕂`.** -/
theorem regroup_inf [DecidableEq 𝕂] (n : ℕ) (F : 𝕂[X])
    (hlc : ‖F.leadingCoeff‖ = 1) (hn : (n : 𝕂) ≠ 0)
    (hgk : ((Nat.gcd n F.natDegree : ℕ) : 𝓀[𝕂]) ≠ 0) (b : Fin n → 𝕂[X]) (hN : Risch.G5.nrmK n F b ≠ 0) (M : ℕ)
    (hM : ∀ m : Fin (Nat.gcd n F.natDegree),
      ((pnRem n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) F b).coeff m).natDegree +
        F.natDegree / Nat.gcd n F.natDegree * m ≤ M)
    (ub : 𝓀[𝕂]) (hub : ub ^ Nat.gcd n F.natDegree = rd F.leadingCoeff) :
    ∑ᶠ (Q : Risch.G5.PtK 𝕂) (_ : Risch.G5.onCurveK (Nat.gcd n F.natDegree) F.reverse Q ∧
        Risch.G5.redPt Q = some (0, ub)),
      Risch.G5.ordK (Nat.gcd n F.natDegree) F.reverse
        (pnC n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) (F.natDegree / Nat.gcd n F.natDegree) M F b) Q =
      ((M : ℤ) : WithTop ℤ) + ∑ᶠ (P : PtK3 𝕂) (_ : onCurveK3 n F P ∧ redPt3 n F.natDegree P = .inr ub),
        ordK3 n F b P := by
  classical
  set d := F.natDegree with hd
  set g := Nat.gcd n d with hgdef
  set e := n / g with hedef
  set β := d / g with hβdef
  set V := F.reverse with hV
  set c := pnC n e g β M F b with hc
  set A : PtK3 𝕂 → Prop := fun P => onCurveK3 n F P ∧ redPt3 n d P = .inr ub with hA
  set B : Risch.G5.PtK 𝕂 → Prop := fun Q => Risch.G5.onCurveK g V Q ∧ Risch.G5.redPt Q = some (0, ub) with hB
  set h : PtK3 𝕂 → WithTop ℤ := fun P => ordK3 n F b P with hh
  set fQ : Risch.G5.PtK 𝕂 → WithTop ℤ := fun Q => Risch.G5.ordK g V c Q with hfQ
  have hn0 : n ≠ 0 := fun h0 => hn (by rw [h0, Nat.cast_zero])
  have hlc0 : F.leadingCoeff ≠ 0 := fun h0 => by rw [h0, norm_zero] at hlc; exact zero_ne_one hlc
  have hF0 : F ≠ 0 := fun h0 => hlc0 (by rw [h0, leadingCoeff_zero])
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn0)
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hβg : β * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at heg; exact hn0 heg.symm
  have heK : (e : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 he0.ne'
  haveI : NeZero (e : 𝕂) := ⟨heK⟩
  haveI : NeZero e := ⟨he0.ne'⟩
  obtain ⟨ζe, hζe⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot 𝕂 e
  have hrd0 : rd (0 : 𝕂) = 0 := by simpa using rd_natCast (p := p) 0
  have hub0 : ub ≠ 0 := by
    rintro rfl
    rw [zero_pow hg.ne', eq_comm, rd_eq_zero_iff hlc.le, hlc] at hub
    exact lt_irrefl 1 hub
  -- the unique point at infinity over `ū`
  obtain ⟨us, husg, husr, husu⟩ := unique_root_over g hg hgk F.leadingCoeff hlc ub hub
  have hA_inr : ∀ u, A (.inr u) ↔ u ^ g = F.leadingCoeff ∧ rd u = ub := by
    intro u
    simp only [hA, onCurveK3, redPt3, Sum.inr.injEq]
    show (X ^ Nat.gcd n F.natDegree - Polynomial.C F.leadingCoeff).IsRoot u ∧ _ ↔ _
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
  have hA_inl : ∀ ξ η, A (.inl (ξ, η)) → ξ ≠ 0 ∧ η ≠ 0 ∧ η ^ n = F.eval ξ ∧ 1 < ‖ξ‖ ∧
      rd (η ^ e * ξ⁻¹ ^ β) = ub := by
    intro ξ η ⟨hon, hred⟩
    simp only [redPt3] at hred
    split_ifs at hred with hξ1
    simp only [Sum.inr.injEq, zExpK1] at hred
    have hξ : 1 < ‖ξ‖ := not_le.1 hξ1
    have hξ0 : ξ ≠ 0 := by rintro rfl; rw [norm_zero] at hξ; linarith
    have hw : η ^ e * ξ⁻¹ ^ β = η ^ e / ξ ^ β := by rw [div_eq_mul_inv, inv_pow]
    rw [← hw] at hred
    refine ⟨hξ0, ?_, hon, hξ, hred⟩
    rintro rfl
    rw [zero_pow he0.ne', zero_mul, hrd0] at hred
    exact hub0 hred.symm
  -- the auxiliary side
  have hV0 : V.eval 0 = F.leadingCoeff := by rw [hV, ← coeff_zero_eq_eval_zero, coeff_zero_reverse]
  have hB_some : ∀ T₀ w₀, B (some (T₀, w₀)) ↔ w₀ ^ g = V.eval T₀ ∧ ‖T₀‖ ≤ 1 ∧ rd T₀ = 0 ∧ rd w₀ = ub := by
    intro T₀ w₀
    simp only [hB, Risch.G5.onCurveK, Risch.G5.redPt]
    split_ifs with h1
    · simp [h1]
    · simp [h1]
  have hrev : ∀ ξ : 𝕂, ξ ≠ 0 → V.eval ξ⁻¹ * ξ ^ d = F.eval ξ := fun ξ hξ => by
    letI : Invertible ξ := invertibleOfNonzero hξ
    have := Polynomial.eval₂_reverse_mul_pow (RingHom.id 𝕂) ξ F
    simpa [invOf_eq_inv] using this
  -- `A`-points map to `B`-points
  have hmaps : ∀ P, A P → B (auxPt e β P) := by
    rintro (⟨ξ, η⟩ | u) hP
    · obtain ⟨hξ0, -, hon, hξ1, hrd⟩ := hA_inl ξ η hP
      refine (hB_some _ _).2 ⟨?_, ?_, ?_, hrd⟩
      · rw [mul_pow, ← pow_mul, heg, ← pow_mul, hβg, hon, ← hrev ξ hξ0, inv_pow, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hξ0), mul_one]
      · rw [norm_inv]; exact inv_le_one_of_one_le₀ hξ1.le
      · rw [rd_eq_zero_iff (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hξ1.le), norm_inv]
        exact inv_lt_one_of_one_lt₀ hξ1
    · obtain ⟨hu1, hu2⟩ := (hA_inr u).1 hP
      refine (hB_some _ _).2 ⟨by rw [hV0, hu1], by simp, hrd0, hu2⟩
  -- the fibre over an auxiliary point with `T₀ ≠ 0`: `e` points, carrying its order (identity (2))
  have hfib : ∀ T₀ w₀, B (some (T₀, w₀)) → T₀ ≠ 0 → ∃ Pf : Fin e → PtK3 𝕂, Function.Injective Pf ∧
      (∀ i, A (Pf i) ∧ auxPt e β (Pf i) = some (T₀, w₀)) ∧
      (∀ P, A P → auxPt e β P = some (T₀, w₀) → ∃ i, P = Pf i) ∧
      fQ (some (T₀, w₀)) = ∑ i, h (Pf i) := by
    intro T₀ w₀ hQ hT0
    obtain ⟨hw, hT1, hTr, hwr⟩ := (hB_some T₀ w₀).1 hQ
    have hw0 : w₀ ≠ 0 := by rintro rfl; rw [hrd0] at hwr; exact hub0 hwr.symm
    have hTlt : ‖T₀‖ < 1 := (rd_eq_zero_iff hT1).1 hTr
    set ξ := T₀⁻¹ with hξdef
    have hξ0 : ξ ≠ 0 := inv_ne_zero hT0
    have hξ1 : 1 < ‖ξ‖ := by
      rw [hξdef, norm_inv]; exact one_lt_inv₀ (norm_pos_iff.2 hT0) |>.2 hTlt
    obtain ⟨η₀, hη₀⟩ := IsAlgClosed.exists_pow_nat_eq (w₀ * ξ ^ β) he0
    have hη₀0 : η₀ ≠ 0 := by
      rintro rfl; rw [zero_pow he0.ne'] at hη₀; exact mul_ne_zero hw0 (pow_ne_zero _ hξ0) hη₀.symm
    have hwη : ∀ i : ℕ, (ζe ^ i * η₀) ^ e * ξ⁻¹ ^ β = w₀ := by
      intro i
      rw [mul_pow, ← pow_mul, mul_comm i e, pow_mul, hζe.pow_eq_one, one_pow, one_mul, hη₀, mul_assoc,
        ← mul_pow, mul_inv_cancel₀ hξ0, one_pow, mul_one]
    have hξT : ξ⁻¹ = T₀ := inv_inv T₀
    have hη₀n : η₀ ^ n = F.eval ξ := by
      rw [← heg, pow_mul, hη₀, mul_pow, ← pow_mul, hβg, hw, ← hξT, hrev ξ hξ0]
    set Pf : Fin e → PtK3 𝕂 := fun i => .inl (ξ, ζe ^ (i : ℕ) * η₀) with hPf
    have hAi : ∀ i : Fin e, A (Pf i) := by
      intro i
      refine ⟨?_, ?_⟩
      · show (ζe ^ (i : ℕ) * η₀) ^ n = F.eval ξ
        rw [mul_pow, hη₀n, ← pow_mul, show (i : ℕ) * n = e * ((i : ℕ) * g) by rw [← heg]; ring, pow_mul,
          hζe.pow_eq_one, one_pow, one_mul]
      · show redPt3 n d (.inl (ξ, ζe ^ (i : ℕ) * η₀)) = .inr ub
        simp only [redPt3, zExpK1]
        rw [if_neg (not_le.2 hξ1), div_eq_mul_inv, ← inv_pow, ← hedef, ← hβdef, hwη, hwr]
    refine ⟨Pf, fun i j hij => ?_, fun i => ⟨hAi i, ?_⟩, fun P hP hPQ => ?_, ?_⟩
    · simp only [hPf, Sum.inl.injEq, Prod.mk.injEq, true_and] at hij
      exact Fin.ext (hζe.pow_inj i.2 j.2 (mul_right_cancel₀ hη₀0 hij))
    · show some (ξ⁻¹, (ζe ^ (i : ℕ) * η₀) ^ e * ξ⁻¹ ^ β) = some (T₀, w₀)
      rw [hwη, hξT]
    · rcases P with ⟨ξ', η'⟩ | u
      · simp only [auxPt, Option.some.injEq, Prod.mk.injEq] at hPQ
        have hξ' : ξ' = ξ := by rw [hξdef, ← hPQ.1, inv_inv]
        subst hξ'
        obtain ⟨-, hη'0, -, -, -⟩ := hA_inl _ η' hP
        have he' : (η' * η₀⁻¹) ^ e = 1 := by
          have h2 := hPQ.2
          rw [← hwη 0, pow_zero, one_mul] at h2
          have h3 := mul_right_cancel₀ (pow_ne_zero β (inv_ne_zero hξ0)) h2
          rw [mul_pow, h3, ← mul_pow, mul_inv_cancel₀ hη₀0, one_pow]
        obtain ⟨i, hi, hie⟩ := hζe.eq_pow_of_pow_eq_one he'
        refine ⟨⟨i, hi⟩, ?_⟩
        show (Sum.inl (_, η') : PtK3 𝕂) = Sum.inl (ξ, ζe ^ i * η₀)
        rw [hie, mul_assoc, inv_mul_cancel₀ hη₀0, mul_one]
      · simp only [auxPt, Option.some.injEq, Prod.mk.injEq] at hPQ
        exact absurd hPQ.1.symm hT0
    · have hid := ordK_aux_affine n hn F hF0 b M hM ξ η₀ hξ0 hη₀0 hη₀n ζe hζe
      have h0 : η₀ ^ (n / Nat.gcd n F.natDegree) * ξ⁻¹ ^ (F.natDegree / Nat.gcd n F.natDegree) = w₀ := by
        have := hwη 0; rw [pow_zero, one_mul] at this; exact this
      rw [h0, hξT] at hid
      exact hid.symm
  -- a finite set carrying the support of `h` on `A`
  set N := Risch.G5.nrmK n F b with hNdef
  set Saff : Finset (PtK3 𝕂) := N.roots.toFinset.biUnion fun ξ =>
    ((X ^ n - Polynomial.C (F.eval ξ)).roots.toFinset).image fun η => (.inl (ξ, η) : PtK3 𝕂) with hSaff
  set S : Finset (PtK3 𝕂) := insert (.inr us) Saff with hSdef
  have hS : ∀ P, A P → h P ≠ 0 → P ∈ S := by
    rintro (⟨ξ, η⟩ | u) hP hh
    · obtain ⟨-, hη0, hon, -, -⟩ := hA_inl ξ η hP
      have hNξ : N.eval ξ = 0 := by
        by_contra hne
        exact hh (Risch.G5.ordK_eq_zero_of_not_root n hn F b hN ξ η hon hne)
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨ξ, ?_, Finset.mem_image.2 ⟨η, ?_, rfl⟩⟩)
      · rw [Multiset.mem_toFinset, mem_roots hN, IsRoot]; exact hNξ
      · rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn0) _), IsRoot,
          eval_sub, eval_pow, eval_X, eval_C, hon, sub_self]
    · obtain ⟨hu1, hu2⟩ := (hA_inr u).1 hP
      rw [husu u hu1 hu2]; exact Finset.mem_insert_self _ _
  have hRHS : ∑ᶠ (P : PtK3 𝕂) (_ : A P), h P = ∑ P ∈ S.filter A, h P := by
    rw [finsum_eq_sum_of_support_subset (s := S) (fun P => ∑ᶠ (_ : A P), h P) (fun P hP => by
      rw [Function.mem_support, finsum_eq_if] at hP
      split_ifs at hP with hA'
      · exact Finset.mem_coe.2 (hS P hA' hP)
      · exact absurd rfl hP), Finset.sum_filter]
    exact Finset.sum_congr rfl fun P _ => finsum_eq_if
  -- the auxiliary side, on `T = auxPt(S)`
  set T : Finset (Risch.G5.PtK 𝕂) := S.image (auxPt e β) with hTdef
  set Qs : Risch.G5.PtK 𝕂 := some (0, us) with hQs
  have hB0 : ∀ w, B (some (0, w)) → w = us := by
    intro w hw
    obtain ⟨h1, -, -, h2⟩ := (hB_some 0 w).1 hw
    exact husu w (by rw [h1, hV0]) h2
  have hT : ∀ Q, B Q → fQ Q ≠ 0 → Q ∈ T := by
    rintro (_ | ⟨T₀, w₀⟩) hQ hf
    · simp [hB, Risch.G5.redPt] at hQ
    · by_cases hT0 : T₀ = 0
      · subst hT0
        rw [hB0 w₀ hQ]
        exact Finset.mem_image.2 ⟨.inr us, Finset.mem_insert_self _ _, rfl⟩
      · obtain ⟨Pf, -, hPfA, -, hsum⟩ := hfib T₀ w₀ hQ hT0
        rw [hsum] at hf
        obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
        exact Finset.mem_image.2 ⟨Pf i, hS _ (hPfA i).1 hi, (hPfA i).2⟩
  have hLHS : ∑ᶠ (Q : Risch.G5.PtK 𝕂) (_ : B Q), fQ Q = ∑ Q ∈ T.filter B, fQ Q := by
    rw [finsum_eq_sum_of_support_subset (s := T) (fun Q => ∑ᶠ (_ : B Q), fQ Q) (fun Q hQ => by
      rw [Function.mem_support, finsum_eq_if] at hQ
      split_ifs at hQ with hB'
      · exact Finset.mem_coe.2 (hT Q hB' hQ)
      · exact absurd rfl hQ), Finset.sum_filter]
    exact Finset.sum_congr rfl fun Q _ => finsum_eq_if
  -- each auxiliary point: its fibre's orders, plus `M` at `(0, u*)`
  have hus : onCurveK3 n F (.inr us) := ((hA_inr us).2 ⟨husg, husr⟩).1
  have hpt : ∀ Q ∈ T.filter B, fQ Q =
      ∑ P ∈ (S.filter A).filter (fun P => auxPt e β P = Q), h P + (if Q = Qs then ((M : ℤ) : WithTop ℤ) else 0) := by
    rintro (_ | ⟨T₀, w₀⟩) hQ
    · simp [hB, Risch.G5.redPt] at hQ
    have hQB := (Finset.mem_filter.1 hQ).2
    by_cases hT0 : T₀ = 0
    · subst hT0
      have hw := hB0 w₀ hQB
      rw [hw]
      have hfibre : (S.filter A).filter (fun P => auxPt e β P = some (0, us)) = {.inr us} := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨-, hP⟩, hPQ⟩
          rcases P with ⟨ξ, η⟩ | u
          · obtain ⟨hξ0, -⟩ := hA_inl ξ η hP
            simp only [auxPt, Option.some.injEq, Prod.mk.injEq, inv_eq_zero] at hPQ
            exact absurd hPQ.1 hξ0
          · simp only [auxPt, Option.some.injEq, Prod.mk.injEq, true_and] at hPQ
            rw [hPQ]
        · rintro rfl
          exact ⟨⟨Finset.mem_insert_self _ _, (hA_inr us).2 ⟨husg, husr⟩⟩, rfl⟩
      rw [hfibre, Finset.sum_singleton, if_pos rfl]
      have h1 := ordK3_inr_add_M n hn F hF0 b M hM us hus
      exact h1.symm
    · obtain ⟨Pf, hPfi, hPfA, hPfall, hsum⟩ := hfib T₀ w₀ hQB hT0
      have hne : (some (T₀, w₀) : Risch.G5.PtK 𝕂) ≠ Qs := by
        rw [hQs]; simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, not_and]; exact fun h => absurd h hT0
      rw [if_neg hne, add_zero, hsum]
      symm
      rw [← Finset.sum_image (fun i _ j _ hij => hPfi hij)]
      refine Finset.sum_subset (fun P hP => ?_) (fun P hP hP' => ?_)
      · rw [Finset.mem_filter, Finset.mem_filter] at hP
        obtain ⟨i, rfl⟩ := hPfall P hP.1.2 hP.2
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hP
        by_contra hh
        exact hP' (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hS _ (hPfA i).1 hh, (hPfA i).1⟩, (hPfA i).2⟩)
  -- regroup
  rw [hLHS, hRHS, Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
    Finset.sum_fiberwise_of_maps_to (fun P hP => Finset.mem_filter.2
      ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.1 hP).1, hmaps P (Finset.mem_filter.1 hP).2⟩),
    Finset.sum_ite_eq' (T.filter B) Qs, if_pos, add_comm]
  exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨.inr us, Finset.mem_insert_self _ _, rfl⟩,
    hmaps _ ((hA_inr us).2 ⟨husg, husr⟩)⟩

end Lemmas

end Risch.AlgC.M3

namespace Risch.G5.K

open Polynomial Valued Risch.GC Risch.GC.K CompPoly Risch.JacK Risch.JacK.Unram Risch.AlgC.M3

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section DS1Inf

variable (R : DegOnePrime K) [hp : Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p
local notation "ψ" => algebraMap ℤ_[R.p] (PadicAlgCl R.p)
local notation "red" => (PadicInt.toZMod : ℤ_[R.p] →+* ZMod R.p)

variable {n : ℕ} {f : Poly K} {gw : GoodWK K} (hgood : goodRed5K R n f gw = true)
  (hd1 : 1 ≤ f.natDegree) (b : Fin n → Polynomial K)
  (hb : ∀ k i, pIntK R ((b k).coeff i) = true) (hb0 : ∃ k i, pUnitK R ((b k).coeff i) = true)
include hR hgood hd1 hb hb0

/-- **D-S1 at a point at infinity `.inr ū` of `C̄`** (K1). -/
theorem specialization_inf3 (ub : 𝓀[𝕂])
    (hPb : onCurveK3 n (redPolyσ σ₀ (CPolynomial.toPoly f)) (.inr ub)) :
    ordK3 n (redPolyσ σ₀ (CPolynomial.toPoly f)) (fun k => redPolyσ σ₀ (b k)) (.inr ub) =
      ∑ᶠ (P : PtK3 𝕂) (_ : onCurveK3 n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) P ∧
          redPt3 n f.natDegree P = .inr ub),
        ordK3 n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (b k)) P := by
  classical
  obtain ⟨hmod, hf, -, -, hlc, -⟩ := goodRed5_unpackK R hgood
  have hn2 := G5.two_le_of_mod n hmod
  have hnK := G5.natCast_ne_zero_K (p := R.p) n hmod
  have hnk := G5.natCast_ne_zero_res (p := R.p) n hmod
  have hfi := qInt_toPolyσ R hR f hf
  have hbi : ∀ k, QIntσ σ₀ (b k) := fun k => qInt_of_pIntσ R hR _ (hb k)
  obtain ⟨hN, hNb, -, -⟩ := ds1_normsσ_d1 R hR hgood hd1 b hb hb0
  set fP := CPolynomial.toPoly f with hfP
  set F := toKKσ (embσ σ₀) fP with hFdef
  set Fb := redPolyσ σ₀ fP with hFbdef
  set fZ := zLiftσ σ₀ fP hfi with hfZ
  set bZ : Fin n → ℤ_[R.p][X] := fun k => zLiftσ σ₀ (b k) (hbi k) with hbZ
  set φr : ℤ_[R.p] →+* 𝓀[𝕂] := zmodK.comp red with hφr
  have hFZ : F = fZ.map ψ := (zLift_psiσ σ₀ fP hfi).symm
  have hBZ : (fun k => toKKσ (embσ σ₀) (b k)) = fun k => (bZ k).map ψ :=
    funext fun k => (zLift_psiσ σ₀ (b k) (hbi k)).symm
  have hFbZ : Fb = fZ.map φr := by rw [hFbdef, redPoly_zLiftσ σ₀ fP hfi, Polynomial.map_map]
  have hBbZ : (fun k => redPolyσ σ₀ (b k)) = fun k => (bZ k).map φr :=
    funext fun k => by rw [redPoly_zLiftσ σ₀ (b k) (hbi k), Polynomial.map_map]
  -- degrees
  have hlc' : pUnitK R (fP.coeff fP.natDegree) = true := by
    rw [hfP, ← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hFbd : Fb.natDegree = f.natDegree := by
    rw [hFbdef, natDegree_redPoly_eqσ R hR _ hlc', hfP, CPolynomial.natDegree_toPoly]
  have hψinj : Function.Injective ψ := by
    intro x y h
    rw [IsScalarTower.algebraMap_eq ℤ_[R.p] ℚ_[R.p] (PadicAlgCl R.p), RingHom.comp_apply,
      RingHom.comp_apply] at h
    exact FaithfulSMul.algebraMap_injective ℤ_[R.p] ℚ_[R.p] ((algebraMap ℚ_[R.p] _).injective h)
  have hFd : F.natDegree = f.natDegree := by
    rw [hFdef, toKKσ, natDegree_map_eq_of_injective (embσ σ₀).injective, hfP, CPolynomial.natDegree_toPoly]
  have hfZd : fZ.natDegree = f.natDegree := by
    rw [← hFd, hFZ, natDegree_map_eq_of_injective hψinj]
  set d := f.natDegree with hd
  set g := Nat.gcd n d with hgdef
  set e := n / g with hedef
  set β := d / g with hβdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  -- the shift `M`, from the `ℤ_p`-level data
  set M : ℕ := Finset.univ.sup fun m : Fin g => ((pnRem n e g fZ bZ).coeff m).natDegree + β * m with hMdef
  have hMZ : ∀ m : Fin g, ((pnRem n e g fZ bZ).coeff m).natDegree + β * m ≤ M := fun m =>
    Finset.le_sup (f := fun m : Fin g => ((pnRem n e g fZ bZ).coeff m).natDegree + β * m) (Finset.mem_univ m)
  have hMφ : ∀ {B : Type} [CommRing B] (φ : ℤ_[R.p] →+* B) (m : Fin g),
      ((pnRem n e g (fZ.map φ) (fun k => (bZ k).map φ)).coeff m).natDegree + β * m ≤ M := by
    intro B _ φ m
    rw [pnRem_map φ n e g hg, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
    exact le_trans (Nat.add_le_add_right (natDegree_map_le) _) (hMZ m)
  -- the left side, over `𝓀`
  have hFb0 : Fb ≠ 0 := fun h => by rw [h, natDegree_zero] at hFbd; omega
  have hMk : ∀ m : Fin (Nat.gcd n Fb.natDegree),
      ((pnRem n (n / Nat.gcd n Fb.natDegree) (Nat.gcd n Fb.natDegree) Fb (fun k => redPolyσ σ₀ (b k))).coeff m).natDegree +
        Fb.natDegree / Nat.gcd n Fb.natDegree * m ≤ M := by
    rw [hFbd, hFbZ, hBbZ]; exact hMφ φr
  have hL := ordK3_inr_add_M n hnk Fb hFb0 (fun k => redPolyσ σ₀ (b k)) M hMk ub hPb
  rw [hFbd] at hL
  -- the point `(0, ū)` of the reduced auxiliary curve
  have hPb' : ub ^ g = Fb.leadingCoeff := by
    have h := hPb
    change (X ^ Nat.gcd n Fb.natDegree - Polynomial.C Fb.leadingCoeff).IsRoot ub at h
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero, hFbd] at h
    exact h
  have hub0 : ub ≠ 0 := by
    rintro rfl; rw [zero_pow hg.ne'] at hPb'; exact leadingCoeff_ne_zero.2 hFb0 hPb'.symm
  set VZ := fZ.reverse with hVZ
  have hfZb : (fZ.map φr).natDegree = fZ.natDegree := by rw [← hFbZ, hFbd, hfZd]
  have hfZk : (fZ.map ψ).natDegree = fZ.natDegree := natDegree_map_eq_of_injective hψinj _
  have hVb : Fb.reverse = VZ.map φr := by rw [hFbZ, reverse_map_of_natDegree φr fZ hfZb]
  have hVk : F.reverse = VZ.map ψ := by rw [hFZ, reverse_map_of_natDegree ψ fZ hfZk]
  have hpt : ub ^ g = ((VZ.map red).map zmodK).eval 0 := by
    rw [Polynomial.map_map, ← hφr, ← hVb, ← coeff_zero_eq_eval_zero, coeff_zero_reverse, hPb']
  have hξ : ∃ q : (ZMod R.p)[X], q.Monic ∧ (q.map zmodK).eval (0 : 𝓀[𝕂]) = 0 :=
    ⟨X, monic_X, by simp⟩
  have hη := G5.integral_nthRoot g hg hξ (VZ.map red) hpt
  have hgn : g ∣ n := Nat.gcd_dvd_left _ _
  have hgk : (g : 𝓀[𝕂]) ≠ 0 := by
    obtain ⟨k, hk⟩ := hgn; intro h0; apply hnk; rw [hk, Nat.cast_mul, h0, zero_mul]
  have hgK : (g : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 hg.ne'
  obtain ⟨r, G, c0, Y, hc0, hY, hY0, hYr⟩ := G5.exists_centre_n g hgk VZ hξ hη hub0 hpt
  obtain ⟨ζZ, hζZ, hζr⟩ : ∃ ζ : ℤ_[R.p], IsPrimitiveRoot ζ g ∧ IsPrimitiveRoot (zmodK (red ζ)) g := by
    by_cases hg1 : g = 1
    · rw [hg1]; exact ⟨1, IsPrimitiveRoot.one, by rw [map_one, map_one]; exact IsPrimitiveRoot.one⟩
    · refine G5.exists_primitiveRoot_padic' g hg ?_
      rw [← Nat.mod_mod_of_dvd R.p hgn, hmod]
      exact Nat.mod_eq_of_lt (by omega)
  have hS := G.intSub
  have hzp_inj : Function.Injective G.zp := fun x y h => by
    have := congrArg (fun z : G.R => (z : 𝕂)) h
    simp only [Gen.coe_zp] at this
    exact hψinj this
  have hrdS : (rdS hS).comp G.zp = φr := RingHom.ext fun z => by
    simp only [RingHom.comp_apply, rdS_apply, Gen.coe_zp, rd_psi, hφr]
  have hsub : ∀ Q : ℤ_[R.p][X], (Q.map G.zp).map G.R.subtype = Q.map ψ := fun Q => by
    rw [Polynomial.map_map]; rfl
  have hrd : ∀ Q : ℤ_[R.p][X], (Q.map G.zp).map (rdS hS) = Q.map φr := fun Q => by
    rw [Polynomial.map_map, hrdS]
  have hζ : IsPrimitiveRoot (G.zp ζZ) g := hζZ.map_of_injective hzp_inj
  have hζk : IsPrimitiveRoot (rdS hS (G.zp ζZ)) g := by
    rw [← RingHom.comp_apply, hrdS]; exact hζr
  -- `c` over `ℤ_p`, `𝕂` and `𝓀`
  set cZ : Fin g → ℤ_[R.p][X] := pnC n e g β M fZ bZ with hcZ
  have hcK : pnC n e g β M F (fun k => toKKσ (embσ σ₀) (b k)) = fun m => (cZ m).map ψ := by
    rw [hFZ, hBZ]; funext m; exact pnC_map ψ n e g β M hg fZ bZ m
  have hck : pnC n e g β M Fb (fun k => redPolyσ σ₀ (b k)) = fun m => (cZ m).map φr := by
    rw [hFbZ, hBbZ]; funext m; exact pnC_map φr n e g β M hg fZ bZ m
  have hNbaux := aux_nrm_ne_zero n hnk Fb (by rw [hFbd]; exact hd1) _ hNb M hMk
  rw [hFbd, hck, hVb] at hNbaux
  have hNb' : G5.nrmK g ((VZ.map G.zp).map (rdS hS)) (fun m => ((cZ m).map G.zp).map (rdS hS)) ≠ 0 := by
    simp only [hrd]; exact hNbaux
  have key := G5.spec_disc hS g hgK hgk (VZ.map G.zp) (fun m => (cZ m).map G.zp) c0 Y hY hY0 (G.zp ζZ) hζ hζk hNb'
  have hc0' : rdS hS c0 = 0 := hc0
  have hY0' : rdS hS (PowerSeries.constantCoeff Y) = ub := hYr
  simp only [hrd, hsub, hc0', hY0'] at key
  rw [← hVb, ← hVk] at key
  rw [show (fun m => (cZ m).map φr) = pnC n e g β M Fb (fun k => redPolyσ σ₀ (b k)) from hck.symm,
    show (fun m => (cZ m).map ψ) = pnC n e g β M F (fun k => toKKσ (embσ σ₀) (b k)) from hcK.symm] at key
  -- the regrouping over `𝕂`
  have hlcF : ‖F.leadingCoeff‖ = 1 := by
    rw [hFdef, toKKσ, leadingCoeff_map_of_injective (embσ σ₀).injective, Polynomial.leadingCoeff]
    exact norm_eq_one_of_pUnitσ R hR _ hlc'
  have hub' : ub ^ Nat.gcd n F.natDegree = rd F.leadingCoeff := by
    rw [hFd, hPb', Polynomial.leadingCoeff, Polynomial.leadingCoeff, hFbd, hFd, hFbdef, redPolyσ, coeff_redP]
  have hMK : ∀ m : Fin (Nat.gcd n F.natDegree),
      ((pnRem n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) F
        (fun k => toKKσ (embσ σ₀) (b k))).coeff m).natDegree + F.natDegree / Nat.gcd n F.natDegree * m ≤ M := by
    rw [hFd, hFZ, hBZ]; exact hMφ ψ
  have hgk' : ((Nat.gcd n F.natDegree : ℕ) : 𝓀[𝕂]) ≠ 0 := by rw [hFd]; exact hgk
  have hreg := regroup_inf n F hlcF hnK hgk' _ hN M hMK ub hub'
  rw [hFd] at hreg
  rw [← key, ← hL] at hreg
  rw [add_comm (ordK3 _ _ _ _)] at hreg
  exact WithTop.add_left_cancel WithTop.coe_ne_top hreg

/-- **D-S1 (C2, specialization) on the K1 model**, at every point of `C̄`: affine points by milestone 2's
cases (`Spec3`, transported from `PtK` to `PtK3`), points at infinity by `specialization_inf3`. -/
theorem specialization_cases3 (Pb : PtK3 𝓀[𝕂])
    (hPb : onCurveK3 n (redPolyσ σ₀ (CPolynomial.toPoly f)) Pb) :
    ordK3 n (redPolyσ σ₀ (CPolynomial.toPoly f)) (fun k => redPolyσ σ₀ (b k)) Pb =
      ∑ᶠ (P : PtK3 𝕂) (_ : onCurveK3 n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) P ∧
          redPt3 n f.natDegree P = Pb),
        ordK3 n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (b k)) P := by
  classical
  rcases Pb with ⟨ξb, ηb⟩ | ub
  swap
  · exact specialization_inf3 R hR hgood hd1 b hb hb0 ub hPb
  have hM2 : G5.ordK n (redPolyσ σ₀ (CPolynomial.toPoly f)) (fun k => redPolyσ σ₀ (b k)) (some (ξb, ηb)) =
      ∑ᶠ (P : G5.PtK 𝕂) (_ : G5.onCurveK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) P ∧
          G5.redPt P = some (ξb, ηb)),
        G5.ordK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (b k)) P := by
    by_cases hη : ηb = 0
    · subst hη; exact specialization_branchσ_d1 R hR hgood hd1 b hb hb0 ξb hPb
    · exact specialization_nonbranchσ_d1 R hR hgood hd1 b hb hb0 ξb ηb hη hPb
  show G5.ordK n _ _ (some (ξb, ηb)) = _
  rw [hM2]
  set e3 : PtK3 𝕂 → G5.PtK 𝕂 := Sum.elim some (fun _ => none) with he3
  have hc : ∀ x : 𝕂 × 𝕂, (onCurveK3 n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (.inl x) ∧
      redPt3 n f.natDegree (.inl x) = .inl (ξb, ηb)) ↔
      (G5.onCurveK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (some x) ∧ G5.redPt (some x) = some (ξb, ηb)) := by
    rintro ⟨ξ, η⟩
    simp only [onCurveK3, G5.onCurveK, redPt3, G5.redPt]
    split_ifs <;> simp
  have hbij : Set.BijOn e3
      {P : PtK3 𝕂 | onCurveK3 n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) P ∧ redPt3 n f.natDegree P = .inl (ξb, ηb)}
      {P : G5.PtK 𝕂 | G5.onCurveK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) P ∧ G5.redPt P = some (ξb, ηb)} := by
    refine ⟨fun P hP => ?_, fun P hP Q hQ hPQ => ?_, fun Q hQ => ?_⟩
    · rcases P with x | u
      · exact (hc x).1 hP
      · exact absurd hP.2 (by simp [redPt3])
    · rcases P with x | u
      · rcases Q with y | v
        · simp only [he3, Sum.elim_inl, Option.some.injEq] at hPQ; rw [hPQ]
        · exact absurd hQ.2 (by simp [redPt3])
      · exact absurd hP.2 (by simp [redPt3])
    · rcases Q with _ | x
      · exact absurd hQ.2 (by simp [G5.redPt])
      · exact ⟨.inl x, (hc x).2 hQ, rfl⟩
  refine (finsum_mem_eq_of_bijOn e3 hbij fun P hP => ?_).symm
  rcases P with x | u
  · rfl
  · exact absurd hP.2 (by simp [redPt3])

end DS1Inf

end Risch.G5.K
