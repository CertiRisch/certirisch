import Risch.AlgC.M3.SumInf3
import Risch.AlgC.M3.RiemDA3
import Risch.AlgC.M3.InfWdeg3
import Risch.AlgC.M3.OrdInfExact3
import Risch.AlgC.M3.GCertG1
import Risch.AlgC.M3.PrinCleared3
import Risch.AlgC.M3.InfMatch3
import Risch.AlgC.M3.NonWeier3
import Risch.AlgC.M3.PrinOfQ3

/-!
# ADR 0060 stage S5b2: `P₁(r)` suffices for `dInf`'s exact readings (§11aj, condition 2)

`dInf` reads `ord_w r` through `ordInf` at every listed place at infinity. `ordInf_exact3` returns the exact
order once `e·(K − deg δ) + ord_w(vecL c/δ) < #ys`. The order is bounded above here, on the K1 model over an
algebraic closure:
* every point at infinity has `ord ≥ −M` once the weights `e·deg bₖ + β·k` are `≤ M`
  (`ordK3_inr_ge_weight`);
* the orders at the `g` points at infinity sum to `−deg N(b) ≤ 0` (`sum_ordInfDatum`), so one point has
  `ord ≤ (g − 1)·M` (`ordK3_inr_le`).
At a place `w` over `.inr u` (`ordK3_bridge_inf_gen`), with `M = e·K`, this gives `ord_w(vecL c) ≤ n·K`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial

section Pts

variable {L : Type*} [Field L]

/-- **A lower bound at every point at infinity**, from the weights. -/
theorem ordK3_inr_ge_weight (n : ℕ) (hn : 0 < n) (F : L[X]) (b : Fin n → L[X]) (M : ℕ)
    (hw : ∀ k, b k ≠ 0 → (n / Nat.gcd n F.natDegree) * (b k).natDegree +
      (F.natDegree / Nat.gcd n F.natDegree) * (k : ℕ) ≤ M) (u : L) :
    ((-(M : ℤ) : ℤ) : WithTop ℤ) ≤ ordK3 n F b (.inr u) := by
  classical
  have hg0 : 0 < Nat.gcd n F.natDegree := Nat.gcd_pos_of_pos_left _ hn
  have he0 : 0 < n / Nat.gcd n F.natDegree := Nat.div_pos (Nat.gcd_le_left _ hn) hg0
  show _ ≤ (evalBr b ((infDatumK1 n F).br u)).orderTop
  set x := evalBr b ((infDatumK1 n F).br u) with hx
  have hc : ∀ j : ℤ, j < -(M : ℤ) → x.coeff j = 0 := by
    intro j hj
    simp only [hx, infDatumK1, evalBr]
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [evalBr_term he0, coeff_single_mul_ofPS]
    by_cases hbk : b k = 0
    · rw [hbk, revSer, Polynomial.reverse_zero, Polynomial.zero_comp, Polynomial.coe_zero,
        zero_mul, map_zero]
      split_ifs <;> rfl
    · rw [if_neg]
      have h1 := hw k hbk
      have h2 : ((n / Nat.gcd n F.natDegree * (b k).natDegree +
          F.natDegree / Nat.gcd n F.natDegree * (k : ℕ) : ℕ) : ℤ) ≤ M := by exact_mod_cast h1
      omega
  by_cases hx0 : x = 0
  · rw [hx0, HahnSeries.orderTop_zero]; exact le_top
  · obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (HahnSeries.orderTop_ne_top.2 hx0)
    rw [← hg]
    have hne := HahnSeries.coeff_orderTop_ne hg.symm
    refine WithTop.coe_le_coe.2 ?_
    by_contra hlt
    push_neg at hlt
    exact hne (hc g hlt)

/-- **An upper bound at one point at infinity**: the `g` orders sum to `−deg N(b) ≤ 0`. -/
theorem ordK3_inr_le [IsAlgClosed L] [DecidableEq L] (n : ℕ) (hn : 2 ≤ n) (hnL : (n : L) ≠ 0) (F : L[X])
    (hF0 : F ≠ 0) (b : Fin n → L[X]) (hN : Risch.G5.nrmK n F b ≠ 0) (M : ℕ)
    (hlow : ∀ u, (infDatumK1 n F).R.IsRoot u → ((-(M : ℤ) : ℤ) : WithTop ℤ) ≤ ordK3 n F b (.inr u))
    (u0 : L) (hu0 : (infDatumK1 n F).R.IsRoot u0) :
    ordK3 n F b (.inr u0) ≤ ((((Nat.gcd n F.natDegree - 1) * M : ℕ) : ℤ) : WithTop ℤ) := by
  classical
  set S := (infDatumK1 n F).R.roots.toFinset with hS
  set f : L → WithTop ℤ := fun u => ordInfDatum (infDatumK1 n F) b u with hf
  have hsum : ∑ u ∈ S, f u = _ := sum_ordInfDatum n hn hnL F hF0 b hN
  have hR0 : (infDatumK1 n F).R ≠ 0 := by
    show X ^ Nat.gcd n F.natDegree - C F.leadingCoeff ≠ 0
    exact X_pow_sub_C_ne_zero (Nat.gcd_pos_of_pos_left _ (by omega)) _
  have hmem : ∀ u ∈ S, (infDatumK1 n F).R.IsRoot u := fun u hu => by
    rw [hS, Multiset.mem_toFinset, mem_roots hR0] at hu; exact hu
  have hu0S : u0 ∈ S := by rw [hS, Multiset.mem_toFinset, mem_roots hR0]; exact hu0
  have hcard : S.card ≤ Nat.gcd n F.natDegree := by
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    show (X ^ Nat.gcd n F.natDegree - C F.leadingCoeff : L[X]).natDegree ≤ _
    rw [natDegree_X_pow_sub_C]
  rw [← Finset.add_sum_erase S _ hu0S] at hsum
  have hrest : (((S.erase u0).card • (-(M : ℤ)) : ℤ) : WithTop ℤ) ≤ ∑ u ∈ S.erase u0, f u := by
    rw [WithTop.coe_nsmul]
    exact Finset.card_nsmul_le_sum _ _ _ fun u hu => hlow u (hmem u (Finset.mem_of_mem_erase hu))
  have ha : f u0 ≠ ⊤ := fun h => by rw [h, top_add] at hsum; exact WithTop.top_ne_coe hsum
  have hb : ∑ u ∈ S.erase u0, f u ≠ ⊤ := fun h => by rw [h, add_top] at hsum; exact WithTop.top_ne_coe hsum
  obtain ⟨a, ha'⟩ := WithTop.ne_top_iff_exists.1 ha
  obtain ⟨c, hc'⟩ := WithTop.ne_top_iff_exists.1 hb
  show f u0 ≤ _
  rw [← ha'] at hsum ⊢
  rw [← hc'] at hsum hrest
  rw [← WithTop.coe_add] at hsum
  have h1 : a + c = -((Risch.G5.nrmK n F b).natDegree : ℤ) := WithTop.coe_injective hsum
  have h2 : ((S.erase u0).card • (-(M : ℤ)) : ℤ) ≤ c := WithTop.coe_le_coe.1 hrest
  have h3 : (S.erase u0).card + 1 = S.card := Finset.card_erase_add_one hu0S
  refine WithTop.coe_le_coe.2 ?_
  rw [nsmul_eq_mul] at h2
  have h4 : ((S.erase u0).card : ℤ) ≤ (Nat.gcd n F.natDegree : ℤ) - 1 := by omega
  have h5 : ((((Nat.gcd n F.natDegree - 1) * M : ℕ) : ℤ)) = ((Nat.gcd n F.natDegree : ℤ) - 1) * M := by
    have : 1 ≤ Nat.gcd n F.natDegree := Nat.gcd_pos_of_pos_left _ (by omega)
    push_cast [Nat.cast_sub this]; ring
  rw [h5]
  have h6 : (0 : ℤ) ≤ M := by positivity
  nlinarith
end Pts

section Place

open CompPoly Risch.GC Risch.AlgC.M2

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K} [Fact (Irreducible C.toPolyK)]

/-- **The order of an integral element at a place at infinity is at most `n·K`**, once
`deg uⱼ + E·j ≤ K` for every nonzero coordinate. -/
theorem ord_inf_le3 {f : Poly K} (hf : Risch.GC.K.superF C = some f) (hsq : Squarefree (tp f))
    (hd1 : 1 ≤ f.natDegree) (u : List (Poly K)) (hu0 : Risch.GC.K.vecL (powBK C.n) C u ≠ 0) (Kb : ℕ)
    (hKb : ∀ j < C.n, lget u j ≠ 0 → (lget u j).natDegree + C.infExp * j ≤ Kb)
    (w : Risch.GC.K.InfPlace C) :
    -(WithZero.log (Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL (powBK C.n) C u))) ≤ (C.n * Kb : ℕ) := by
  classical
  have hn2 : 2 ≤ C.n := Risch.G5.K.two_le_n_of_superFK hf
  set Ck := AlgebraicClosure K
  set σ : K →+* Ck := algebraMap K Ck
  have hf0 := superF_ne_zero3 hf
  have htp0 : tp f ≠ 0 := fun h => hf0 (CPolynomial.toPoly_injective (h.trans CPolynomial.toPoly_zero.symm))
  set F := (tp f).map σ with hF
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 htp0
  have hFd : F.natDegree = f.natDegree := by
    rw [hF, natDegree_map_eq_of_injective σ.injective, CPolynomial.natDegree_toPoly]
  have hnL : (C.n : Ck) ≠ 0 := by exact_mod_cast (show C.n ≠ 0 by omega)
  set b : Fin C.n → Ck[X] := fun k => (tp (lget u k)).map σ with hb
  obtain ⟨u0, hu⟩ := exists_over_inr σ hf w
  have hbr := ordK3_bridge_inf_gen σ hf hf0 w _ _ (inRK_vecL3 u) hu0 u0 hu
  -- the root `u₀`
  have hR' : (infDatumK1 C.n F).R.IsRoot u0 := by
    have h1 : (infDatumK1 C.n F).R = ((infDatumK1 C.n (tp f)).R).map σ := by
      show X ^ Nat.gcd C.n F.natDegree - Polynomial.C F.leadingCoeff = _
      rw [show (infDatumK1 C.n (tp f)).R =
        X ^ Nat.gcd C.n (tp f).natDegree - Polynomial.C (tp f).leadingCoeff from rfl,
        Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hF,
        natDegree_map_eq_of_injective σ.injective, leadingCoeff_map_of_injective σ.injective]
    rw [h1]; exact hu.1
  -- the weights
  set g := Nat.gcd C.n f.natDegree with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  set e := C.n / g with he
  have heg : e * g = C.n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hβg : f.natDegree / g * g = f.natDegree := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hE := infExp_eq_of_superF hf
  have hdE : f.natDegree ≤ C.n * C.infExp := by
    rw [hE]
    have h1 := Nat.div_add_mod (f.natDegree + C.n - 1) C.n
    have h2 := Nat.mod_lt (f.natDegree + C.n - 1) (show 0 < C.n by omega)
    omega
  have hβ : f.natDegree / g ≤ e * C.infExp := by
    have : f.natDegree / g * g ≤ e * C.infExp * g := by
      rw [hβg, show e * C.infExp * g = e * g * C.infExp by ring, heg]
      exact hdE
    exact Nat.le_of_mul_le_mul_right this hg0
  have hw : ∀ k, b k ≠ 0 → (C.n / Nat.gcd C.n F.natDegree) * (b k).natDegree +
      (F.natDegree / Nat.gcd C.n F.natDegree) * (k : ℕ) ≤ e * Kb := by
    intro k hk
    rw [hFd]
    have hk0 : lget u k ≠ 0 := by
      intro h0; apply hk; simp [hb, h0]
    have hdk : (b k).natDegree = (lget u k).natDegree := by
      rw [hb]; simp only; rw [natDegree_map_eq_of_injective σ.injective, CPolynomial.natDegree_toPoly]
    rw [hdk]
    have h1 := hKb k k.2 hk0
    calc e * (lget u k).natDegree + f.natDegree / g * (k : ℕ)
        ≤ e * (lget u k).natDegree + e * C.infExp * (k : ℕ) := by gcongr
      _ = e * ((lget u k).natDegree + C.infExp * k) := by ring
      _ ≤ e * Kb := by gcongr
  have hlow := fun u' (_ : (infDatumK1 C.n F).R.IsRoot u') =>
    ordK3_inr_ge_weight C.n (by omega) F b (e * Kb) hw u'
  -- the norm is nonzero
  have hbne : b ≠ 0 := by
    intro h0
    apply hu0
    rw [Risch.GC.K.vecL_powB]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hbi := congrFun h0 ⟨i, Finset.mem_range.1 hi⟩
    simp only [hb, Pi.zero_apply] at hbi
    rw [Polynomial.map_eq_zero_iff σ.injective] at hbi
    rw [hbi, map_zero, zero_mul]
  have hsqF : Squarefree F := by
    have hsep : (tp f).Separable := PerfectField.separable_iff_squarefree.2 hsq
    exact (hsep.map (f := σ)).squarefree
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root F (by
    rw [Polynomial.degree_eq_natDegree hF0, hFd]; exact_mod_cast (show f.natDegree ≠ 0 by omega))
  have hdvd : X - Polynomial.C a ∣ F := Polynomial.dvd_iff_isRoot.2 ha
  have hdvd2 : ¬ (X - Polynomial.C a) ^ 2 ∣ F := by
    intro h2
    rw [sq] at h2
    exact Polynomial.not_isUnit_X_sub_C a (hsqF _ h2)
  have hN := Risch.G5.nrmK_ne_zero C.n (by omega) F a hdvd hdvd2 b hbne
  have hup := ordK3_inr_le C.n hn2 hnL F hF0 b hN (e * Kb) hlow u0 hR'
  rw [hbr] at hup
  have hup' := WithTop.coe_le_coe.1 hup
  have hgF : Nat.gcd C.n F.natDegree = g := by rw [hFd]
  rw [hgF] at hup'
  have hle : (g - 1) * (e * Kb) ≤ C.n * Kb := by
    rw [← heg]
    have : (g - 1) * (e * Kb) ≤ g * (e * Kb) := Nat.mul_le_mul_right _ (Nat.sub_le g 1)
    calc (g - 1) * (e * Kb) ≤ g * (e * Kb) := this
      _ = e * g * Kb := by ring
  exact hup'.trans (by exact_mod_cast hle)

end Place

section Exact

open CompPoly Risch.GC Risch.AlgC.M2

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
  {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : Risch.GC.K.WSuppK K W}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- **`P₁` suffices**: at precision `≥ n²K + n·deg δ + n·K + 1`, `ordInf` reads the exact order of
`vecL u / δ` at a listed place at infinity. -/
theorem ordInf_precR3 (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    (hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowK C)) {f : Poly K} (hf : Risch.GC.K.superF C = some f)
    (hsq : Squarefree (tp f)) (hd1 : 1 ≤ f.natDegree)
    (i : ℕ) (hi : i < s.inf.places.length) (δ : Poly K) (hδ : tp δ ≠ 0) (u : List (Poly K))
    (hu0 : Risch.GC.K.vecL (powBK C.n) C u ≠ 0) (Kb : ℕ) (hKE : C.infExp * (C.n - 1) ≤ Kb)
    (hKb : ∀ j < C.n, lget u j ≠ 0 → (lget u j).natDegree + C.infExp * j ≤ Kb)
    (hN : C.n * C.n * Kb + C.n * δ.natDegree + C.n * Kb + 1 ≤ (s.inf.places[i]).ys.length) :
    ∃ d : ℤ, Risch.GC.K.ordInf C (powBK C.n) δ (s.inf.places[i]) u = some d ∧
      ∀ w : Risch.GC.K.InfPlace C, Risch.GC.K.PlaceIs C.atInf (s.inf.places[i]) w.1.asIdeal →
        Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL (powBK C.n) C u / ιA (tp δ)) = WithZero.exp (-d) := by
  classical
  have hn2 : 2 ≤ C.n := Risch.G5.K.two_le_n_of_superFK hf
  obtain ⟨w, ε, hε, hv, huniq, hbr⟩ :=
    Risch.GC.K.val_bridge_inf_of C Bi mci hs.inf s.inf hs.piInf hs.fibInf ⟨i, hi⟩
  simp only [List.get_eq_getElem] at hε huniq
  have pc := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hs.fibInf).1 _ (List.getElem_mem hi))
  have hX : tp s.inf.π = X := by rw [hs.piInf, pXK, CPolynomial.X_toPoly]
  have : Fact (Irreducible (tp (s.inf.places[i]).μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have he : ((s.inf.places[i]).e : ℤ) = ((C.n / Nat.gcd C.n f.natDegree : ℕ) : ℤ) :=
    (log_val_x_listed hε pc hX w hbr).symm.trans (log_val_x_inf3 hs hf w)
  have hδA : ιA (tp δ) ≠ 0 := fun h => hδ (Risch.GC.K.algebraMap_injective C (h.trans (map_zero _).symm))
  set z := Risch.GC.K.vecL (powBK C.n) C u with hz
  have hvz : Risch.GC.K.Place.val C (.inr w) z ≠ 0 := (Valuation.ne_zero_iff _).2 (by
    show Risch.GC.K.phiInf C z ≠ 0
    exact (RingEquiv.map_ne_zero_iff _).2 hu0)
  have hvδ := val_poly_inf3 hs hf w (tp δ) hδ
  set d : ℤ := -WithZero.log (Risch.GC.K.Place.val C (.inr w) z) +
    ((C.n / Nat.gcd C.n f.natDegree : ℕ) : ℤ) * (tp δ).natDegree with hd
  have hval : Risch.GC.K.Place.val C (.inr w) (z / ιA (tp δ)) = WithZero.exp (-d) := by
    have hdiv : Risch.GC.K.Place.val C (.inr w) (z / ιA (tp δ)) =
        Risch.GC.K.Place.val C (.inr w) z / Risch.GC.K.Place.val C (.inr w) (ιA (tp δ)) := by
      show w.1.valuation _ (Risch.GC.K.phiInf C (z / ιA (tp δ))) =
        w.1.valuation _ (Risch.GC.K.phiInf C z) / w.1.valuation _ (Risch.GC.K.phiInf C (ιA (tp δ)))
      rw [map_div₀, map_div₀]
    rw [hdiv, hvδ, ← WithZero.exp_log hvz, ← WithZero.exp_sub, hd]
    congr 1; ring
  have hord := ord_inf_le3 hf hsq hd1 u hu0 Kb hKb w
  have hgle : C.n / Nat.gcd C.n f.natDegree ≤ C.n := Nat.div_le_self _ _
  have hdδ : (tp δ).natDegree = δ.natDegree := (CPolynomial.natDegree_toPoly δ).symm
  refine ⟨d, ordInf_exact3 hs hmax (by omega) i hi δ hδ u Kb hKE hKb d (fun w' hw' => ?_) ?_, fun w' hw' => ?_⟩
  · rw [(huniq w').1 hw']; exact hval
  · rw [he]
    have hord' : -WithZero.log (Risch.GC.K.Place.val C (.inr w) z) ≤ (C.n * Kb : ℕ) := hord
    have h8 : (((tp δ).natDegree : ℕ) : ℤ) = (δ.natDegree : ℤ) := by exact_mod_cast hdδ
    have h1 : ((C.n / Nat.gcd C.n f.natDegree : ℕ) : ℤ) ≤ C.n := by exact_mod_cast hgle
    have h3 : (0 : ℤ) ≤ Kb := by positivity
    have h4 : ((C.n * C.n * Kb + C.n * δ.natDegree + C.n * Kb + 1 : ℕ) : ℤ) ≤ (s.inf.places[i]).ys.length := by
      exact_mod_cast hN
    push_cast at h4 hord'
    have h5 : (C.n : ℤ) * Kb ≤ C.n * C.n * Kb := by
      have h1n : (1 : ℤ) ≤ C.n := by omega
      have h0 : (0 : ℤ) ≤ C.n * Kb := by positivity
      calc (C.n : ℤ) * Kb = C.n * Kb * 1 := by ring
        _ ≤ C.n * Kb * C.n := mul_le_mul_of_nonneg_left h1n h0
        _ = C.n * C.n * Kb := by ring
    have h6 : ((C.n / Nat.gcd C.n f.natDegree : ℕ) : ℤ) * Kb ≤ C.n * Kb := mul_le_mul_of_nonneg_right h1 h3
    have h7 : (0 : ℤ) ≤ C.n * δ.natDegree := by positivity
    rw [hd, h8]
    linarith
  · rw [(huniq w').1 hw']; exact hval

end Exact

section PrecR

open CompPoly Risch.GC Risch.GCInt Risch.AlgC.M2

local notation "tp" => CPolynomial.toPoly

lemma foldl_max_ge (l : List ℕ) (g : ℕ → ℕ) :
    ∀ a, a ≤ l.foldl (fun a i => max a (g i)) a ∧ ∀ i ∈ l, g i ≤ l.foldl (fun a i => max a (g i)) a := by
  induction l with
  | nil => intro a; simp
  | cons x l ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (max a (g x))
    refine ⟨(le_max_left _ _).trans h1, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact (le_max_right _ _).trans h1
    · exact h2 i hi

/-- `precR`'s `K` bounds every weight `deg cᵢ + E·i` (`i < n`) and `E·(n − 1)`. -/
lemma precR_K_ge (C : Curve) (r : BElt) (hn : 0 < C.n) :
    let K := (List.range C.n).foldl (fun a i => max a ((lget r.c i).natDegree + C.infExp * i)) 0
    C.infExp * (C.n - 1) ≤ K ∧ ∀ j < C.n, (lget r.c j).natDegree + C.infExp * j ≤ K := by
  intro K
  have h := (foldl_max_ge (List.range C.n) (fun i => (lget r.c i).natDegree + C.infExp * i) 0).2
  refine ⟨?_, fun j hj => h j (List.mem_range.2 hj)⟩
  have := h (C.n - 1) (List.mem_range.2 (by omega))
  omega

/-- **`P₁(r)` suffices for `dInf`'s readings of `r`** (§11aj, condition 2): at a listed place at infinity of a
checked support whose witness carries `≥ precR C r` coefficients, `ordInf` returns the exact order of `r`. -/
theorem ordInf_precR {W : Type} [Inhabited W] {S : IrrCertSystem ℚ W} {C : Curve} [Fact (Irreducible C.toPolyK)]
    (h : kumSqf C = true) {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert}
    {s : Risch.GC.K.WSuppK ℚ W} (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (r : BElt)
    (hd0 : tp r.d ≠ 0) (hu0 : Risch.GC.K.vecL (powBK C.n) C r.c ≠ 0)
    (i : ℕ) (hi : i < s.inf.places.length) (hN : precR C r ≤ (s.inf.places[i]).ys.length) :
    ∃ d : ℤ, Risch.GC.K.ordInf C (powBK C.n) r.d (s.inf.places[i]) r.c = some d ∧
      ∀ w : Risch.GC.K.InfPlace C, Risch.GC.K.PlaceIs C.atInf (s.inf.places[i]) w.1.asIdeal →
        Risch.GC.K.Place.val C (.inr w)
          (Risch.GC.K.vecL (powBK C.n) C r.c / algebraMap (Polynomial ℚ) (FF C) (tp r.d)) =
            WithZero.exp (-d) := by
  obtain ⟨f, hf, hsq⟩ := squarefree_of_kumSqf h
  obtain ⟨hn2, -, hd2⟩ := kumSqf_shape h hf
  have hmax0 := Risch.K0.Wrap.basisFacts_toK (M1.checkC01_basis (Risch.AlgC.M1.checkC01_mcPow3 C h))
  have hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowK C) := by rw [← mcPow_eq3]; exact hmax0
  obtain ⟨hKE, hKb⟩ := precR_K_ge C r (by omega)
  exact ordInf_precR3 hs hmax hf hsq (by omega) i hi r.d hd0 r.c hu0 _ hKE (fun j hj _ => hKb j hj) hN

end PrecR

end Risch.AlgC.M3
