import Risch.AlgC.M1.PrinInf

/-!
# ADR 0054 stage M1e: valuations of the clearing denominator (M1-S11 completeness)

- `clearExp_ge`: the clearing exponent clears, `d_w + e_w·A ≥ 0` at every place of the fibre.
- `val_eq_of_bridge`: a valuation read through a bridge with a finite order is `exp (−order)`.
- `val_piPow_listed`: `v(Π π_j^{A_j}) = exp (−e_w·A_k)` at a listed place of fibre `k`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

/-- **The clearing exponent clears.** -/
lemma clearExp_ge (fw : FibreW) (ds : List ℤ) (wd : PlaceW × ℤ) (hwd : wd ∈ fw.places.zip ds)
    (he : 1 ≤ wd.1.e) : 0 ≤ wd.2 + (wd.1.e : ℤ) * clearExp fw ds := by
  have h := (le_foldl_max' (fw.places.zip ds)
    (fun wd => (((wd.1.e : ℤ) - 1 - wd.2) / (wd.1.e : ℤ)).toNat) 0).2 wd hwd
  rw [← List.foldl_map] at h
  change _ ≤ clearExp fw ds at h
  set e : ℤ := (wd.1.e : ℤ) with hedef
  have he' : 0 < e := by rw [hedef]; exact_mod_cast he
  have hq := Int.self_le_toNat ((e - 1 - wd.2) / e)
  have hqA : (e - 1 - wd.2) / e ≤ (clearExp fw ds : ℤ) := hq.trans (by exact_mod_cast h)
  have hdiv := Int.mul_ediv_add_emod (e - 1 - wd.2) e
  have hmod := Int.emod_lt_of_pos (e - 1 - wd.2) he'
  have : e * ((e - 1 - wd.2) / e) ≤ e * (clearExp fw ds : ℤ) := mul_le_mul_of_nonneg_left hqA he'.le
  linarith

/-- A valuation read through a bridge with a finite order `d` is `exp (−d)`. -/
lemma val_eq_of_bridge {x : WithZero (Multiplicative ℤ)} {o : WithTop ℤ} (d : ℤ) (ho : o = d)
    (hbr : ∀ k : ℤ, x ≤ WithZero.exp k ↔ ((-k : ℤ) : WithTop ℤ) ≤ o) : x = WithZero.exp (-d) := by
  subst ho
  have hx0 : x ≠ 0 := by
    intro h
    have := (hbr (-d - 1)).1 (by rw [h]; exact zero_le)
    rw [WithTop.coe_le_coe] at this; omega
  rw [← WithZero.exp_log hx0] at hbr ⊢
  congr 1
  have h1 := (hbr (-d)).2 (by rw [neg_neg])
  have h2 : ¬ WithZero.exp (WithZero.log x) ≤ WithZero.exp (-d - 1) := fun h => by
    have := (hbr _).1 h; rw [WithTop.coe_le_coe] at this; omega
  rw [WithZero.exp_le_exp] at h1 h2
  omega

/-- `val_piPow_listed` from the facts it reads (generalized in place, ADR 0060 S3). -/
lemma val_piPow_listed_of {C : Curve} [Fact (Irreducible C.toPolyK)] (hn2 : 2 ≤ C.n) (hfin : BasisFacts C (powB C.n) (mcPow C))
    (s : WSupp) (hfibs : ∀ fw ∈ s.fins, checkFibre C (powB C.n) fw = true)
    (hdist : ∀ i j, i < s.fins.length → j < s.fins.length → i ≠ j → (s.fins[i]?.map (·.π)).getD 0 ≠
      (s.fins[j]?.map (·.π)).getD 0)
    (k : ℕ) (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length)
    (aexp : List ℕ) (hlen : aexp.length = s.fins.length) (v : HeightOneSpectrum (OC C))
    (hv : PlaceIs C (s.fins[k].places[i]) v.asIdeal) :
    Place.val C (.inl v) (algebraMap (Polynomial ℚ) (FF C) (tp (piPow (s.fins.map (·.π)) aexp))) =
      WithZero.exp (-(((s.fins[k].places[i]).e * aexp.getD k 0 : ℕ) : ℤ)) := by
  have hfw := hfibs _ (List.getElem_mem hk)
  have hw := (checkFibre_spec hfw).1 _ (List.getElem_mem hi)
  have pcw := placeCheck_of hw
  have : Fact (Irreducible (tp (s.fins[k].places[i]).μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pcw.μIrr⟩
  obtain ⟨v0, ε, hε, -, huniq, hbr⟩ := val_bridge_of C (powB C.n) (mcPow C) hfin s.fins[k] hfw ⟨i, hi⟩
  have hvv : v = v0 := (huniq v).1 hv
  subst hvv
  have hεw : IsExpansion C (s.fins[k].places[i]) (RingEquiv.refl _) ε := hε
  have hδo := order_rhoW_piPow s.fins aexp hlen k hk pcw (pi_coprime_of_facts hn2 s hfibs hdist k hk)
  refine val_eq_of_bridge _ ?_ (hbr _)
  rw [eps_algebraMap hεw, orderTop_ofPS hδo]

/-- **`δ`'s valuation at a listed place.** -/
lemma val_piPow_listed {C : Curve} [Fact (Irreducible C.toPolyK)] (hS : superM1 C = true) (s : WSupp)
    (hs : checkSuppP C s = true) (k : ℕ) (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length)
    (aexp : List ℕ) (hlen : aexp.length = s.fins.length) (v : HeightOneSpectrum (OC C))
    (hv : PlaceIs C (s.fins[k].places[i]) v.asIdeal) :
    Place.val C (.inl v) (algebraMap (Polynomial ℚ) (FF C) (tp (piPow (s.fins.map (·.π)) aexp))) =
      WithZero.exp (-(((s.fins[k].places[i]).e * aexp.getD k 0 : ℕ) : ℤ)) :=
  val_piPow_listed_of (infData_facts hS).choose_spec.2.1 (checkSuppP_facts hs).fin s (checkSuppP_facts hs).fibs (checkSuppP_facts hs).dist
    k hk i hi aexp hlen v hv

end Risch.AlgC.M1
