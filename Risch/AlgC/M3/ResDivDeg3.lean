import Risch.AlgC.M3.ResDivAll3

/-!
# ADR 0060 stage S3: `degW = 0` for `resDivOf3` (M3-D14), on `S₁`

The finite part is milestone 1's (`fibre_res_sum_of`, in a realization over `ℚ̄`: `exists_algRealK1`).
At infinity (cyclic-specific): the place of the factor `q` has residue degree `deg q` and reading
`resInfQ3 q = β(θ)` at every root `θ` of `q` (`resInfQ3_read`, `beta_rat3`), so the weighted sum is
`Σ_{θᵍ = ℓ} β(θ) = Σᵢ β(ζⁱu₀) = g·β₀ = 0` (`sum_evalU`; `β₀ = 0`), over the roots of `Π q = Yᵍ − ℓ`
(`inf_sum_zero3`).
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Polynomial

local notation "tp" => CPolynomial.toPoly

/-- Roots of a product of nonzero polynomials, summed. -/
lemma sum_roots_list_prod {K M : Type*} [Field K] [AddCommMonoid M] (f : K → M) (l : List K[X])
    (hl : ∀ p ∈ l, p ≠ 0) : (l.prod.roots.map f).sum = (l.map fun p => (p.roots.map f).sum).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp : p ≠ 0 := hl p List.mem_cons_self
    have hl' : ∀ q ∈ l, q ≠ 0 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hprod : l.prod ≠ 0 := List.prod_ne_zero fun h0 => hl' 0 h0 rfl
    rw [List.prod_cons, roots_mul (mul_ne_zero hp hprod), Multiset.map_add, Multiset.sum_add, ih hl',
      List.map_cons, List.sum_cons]

/-- **The readings at infinity sum to zero** (weighted by the residue degrees), on `S₁`. -/
lemma inf_sum_zero3 {inp : AlgInput} (hk : kumSqf inp.C = true) (hR : resRational3 inp = true) :
    ((infFactors3 (infData3 inp.C)).map fun q => resInfQ3 inp q * (q.natDegree : ℚ)).sum = 0 := by
  classical
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hk
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hk hT
  obtain ⟨T', hT', -, -, -, hD3⟩ := infData3_facts hk
  obtain rfl : T' = T := Option.some.inj (hT'.symm.trans hT)
  have hDg : (infData3 inp.C).g = Nat.gcd inp.C.n T'.natDegree := by rw [hD3]
  have hDℓ : (infData3 inp.C).ℓ = T'.leadingCoeff := by rw [hD3]
  obtain ⟨hfac, -, hprod⟩ := infFactors3_facts hk
  have hg1 : 1 ≤ Nat.gcd inp.C.n T'.natDegree := Nat.gcd_pos_of_pos_left _ (by omega)
  have hℓ0 : T'.leadingCoeff ≠ 0 := by
    intro h0
    rw [CPolynomial.leadingCoeff_toPoly, Polynomial.leadingCoeff_eq_zero] at h0
    have := congrArg Polynomial.natDegree h0
    rw [← CPolynomial.natDegree_toPoly, Polynomial.natDegree_zero] at this
    omega
  let Ck := AlgebraicClosure ℚ
  let f : Ck → Ck := fun θ => cval θ (ofList (betaInf3 inp))
  -- each factor: `deg q · resInfQ3 q = Σ_{q(θ) = 0} β(θ)`
  have hfac_sum : ∀ q ∈ infFactors3 (infData3 inp.C), algebraMap ℚ Ck (resInfQ3 inp q * (q.natDegree : ℚ)) =
      (((tp q).map (algebraMap ℚ Ck)).roots.map f).sum := by
    intro q hq
    obtain ⟨hqlc, hqirr, hqK⟩ := hfac q hq
    have hroots : ∀ θ ∈ ((tp q).map (algebraMap ℚ Ck)).roots, f θ = algebraMap ℚ Ck (resInfQ3 inp q) := by
      intro θ hθ
      have hθ' : (tp q).eval₂ (algebraMap ℚ Ck) θ = 0 := by
        rw [mem_roots', IsRoot, eval_map] at hθ; exact hθ.2
      have hθg : θ ^ Nat.gcd inp.C.n T'.natDegree = algebraMap ℚ Ck T'.leadingCoeff := by
        obtain ⟨c, hc⟩ := hqK
        have := congrArg (Polynomial.eval₂ (algebraMap ℚ Ck) θ) hc
        rw [eval₂_mul, hθ', zero_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hDg, hDℓ] at this
        exact sub_eq_zero.1 this
      exact (resInfQ3_read (monic_of_lc hqlc) hqirr hθ' (betaInf3 inp) (beta_rat3 hk hR hT' hθg)).symm
    rw [Multiset.map_congr rfl hroots, Multiset.map_const', Multiset.sum_replicate, (roots_irr hqirr).2,
      nsmul_eq_mul, map_mul, map_natCast, mul_comm]
  apply (algebraMap ℚ Ck).injective
  rw [map_zero, map_list_sum, List.map_map]
  rw [show (List.map (⇑(algebraMap ℚ Ck) ∘ fun q => resInfQ3 inp q * (q.natDegree : ℚ)) (infFactors3 (infData3 inp.C))) =
    (infFactors3 (infData3 inp.C)).map (fun q => (((tp q).map (algebraMap ℚ Ck)).roots.map f).sum) from
    List.map_congr_left fun q hq => hfac_sum q hq]
  -- the roots of `Π q = Yᵍ − ℓ`
  have hmap : ((infFactors3 (infData3 inp.C)).map fun q => (((tp q).map (algebraMap ℚ Ck)).roots.map f).sum) =
      (((infFactors3 (infData3 inp.C)).map tp).map (Polynomial.map (algebraMap ℚ Ck))).map
        fun p => (p.roots.map f).sum := by
    rw [List.map_map, List.map_map]; rfl
  rw [hmap, ← sum_roots_list_prod f _ (fun p hp => by
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
      exact Polynomial.map_ne_zero (hfac q hq).2.1.ne_zero),
    ← Polynomial.map_list_prod, hprod, hDg, hDℓ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  -- `nthRoots g ℓ = {ζⁱ u₀}`
  haveI : NeZero ((Nat.gcd inp.C.n T'.natDegree : ℕ) : Ck) :=
    ⟨by exact_mod_cast (show Nat.gcd inp.C.n T'.natDegree ≠ 0 by omega)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ck (Nat.gcd inp.C.n T'.natDegree)
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Ck T'.leadingCoeff) (by omega : 0 < Nat.gcd inp.C.n T'.natDegree)
  have hroots := hζ.nthRoots_eq hu₀
  rw [nthRoots] at hroots
  rw [hroots, Multiset.map_map]
  have hlen : (betaInf3 inp).length = Nat.gcd inp.C.n T'.natDegree := by
    rw [betaInf3_eq hT', List.length_map, List.length_range]
  have hsum := sum_evalU (Ck := Ck) _ hg1 hζ u₀ (betaInf3 inp)
  have hβ0 : sget (betaInf3 inp) 0 = 0 := by
    rw [betaInf3_eq hT']
    simp [sget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg1]
  rw [hβ0, map_zero, mul_zero] at hsum
  rw [← hsum, Finset.sum_eq_multiset_sum, Finset.range_val]
  congr 1
  exact Multiset.map_congr rfl fun i _ => (evalU_eq_cval _ _ hlen _).symm

/-- The residue degree of the place at infinity of `q` is `deg q`. -/
lemma infWq3_natDegree {C : Curve} (h : kumSqf C = true) {q : PQ} (hq : q ∈ infFactors3 (infData3 C)) :
    (infWq3 (infData3 C) (infN3 (infData3 C)) q).μ.natDegree = q.natDegree := by
  obtain ⟨hn2, hDn, he1, heg, -⟩ := inf3_ctx h
  have hg1 : 0 < (infData3 C).g := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at heg; omega)
  obtain ⟨hqlc, hqirr, hqK⟩ := (infFactors3_facts h).1 q hq
  obtain ⟨μ, B, rg, heq, -, -, hμd, -⟩ := infWq3_spec (C := C) (infN3 (infData3 C)) q hqlc hqirr hqK hDn hg1
  rw [heq]; exact hμd

/-- **`degW = 0`** for K1's residue divisor, on `S₁`. -/
theorem degW_resDivOf3 (F : FactorDeliverable) {inp : AlgInput} (hS1 : S1K inp)
    (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)] :
    Risch.G5.degW (resDivOf3 F inp).2.1 (resDivOf3 F inp).2.2 = 0 := by
  classical
  obtain ⟨⟨hS, hd⟩, hres⟩ := hS1
  have hR : resRational3 inp = true := (resRational3_iff inp hS hd).2 hres
  obtain ⟨T, s', t', hT, hbT, hn2, hd2⟩ := kumSqf_data hS
  obtain ⟨T', hT', hsq⟩ := squarefree_of_kumSqf hS
  obtain rfl : T' = T := Option.some.inj (hT'.symm.trans hT)
  have hd1 : 1 ≤ T'.natDegree := by omega
  obtain ⟨L, _, _, _, _, ⟨R0⟩⟩ := exists_algRealK1 inp.C hS
  set R : AlgReal inp (AlgebraicClosure ℚ) L := AlgReal.recast (inp := ⟨inp.C, [], 1⟩) (inp' := inp) rfl R0
  have hresR := hres (AlgebraicClosure ℚ) L R
  set HW := hermOf inp.C (gOf inp) with hHW
  set s := (resDivOf3 F inp).2.1 with hs
  set m := (resDivOf3 F inp).1 with hm
  have hm1 : m = denLcmL ((s.fins.map fun fw => fw.places.map (resAt inp.C.n HW)).flatten ++
      (infFactors3 (infData3 inp.C)).map (resInfQ3 inp)) := rfl
  -- a reading whose denominator divides `m` is read exactly
  have hnum : ∀ q : ℚ, q.den ∣ m → (((q * (m : ℚ)).num : ℤ) : ℚ) = (m : ℚ) * q := by
    intro q hq
    obtain ⟨c, hc⟩ := hq
    have hden : (q * (m : ℚ)).den = 1 := by
      rw [hc, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num,
        show (q.num : ℚ) * (c : ℚ) = ((q.num * c : ℤ) : ℚ) by push_cast; ring]
      exact Rat.den_intCast _
    rw [Rat.coe_int_num_of_den_eq_one hden]; ring
  unfold degW
  have hfin0 : degE s (resDivOf3 F inp).2.2 = 0 := by
    set h : FibreW → List ℤ := fun fw => fw.places.map fun w => (resAt inp.C.n HW w * (m : ℚ)).num with hh
    have hfin : (resDivOf3 F inp).2.2.fin = s.fins.map h := by
      simp only [hh, hs, hm, resDivOf3, List.map_map, Function.comp_def]
      rfl
    unfold degE
    rw [hfin, zip_map_self, List.flatMap_map, sum_flatMap_int]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨fw, hfw, rfl⟩ := List.mem_map.1 hx
    dsimp only
    rw [hh, zip_map_self, List.map_map]
    obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 (by rw [hs, resDivOf3_s] at hfw; exact hfw)
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero, Int.cast_list_sum, List.map_map]
    have hdvd : ∀ w ∈ (fibreOf F inp.C pe.1).places, (resAt inp.C.n HW w).den ∣ m := by
      intro w hw
      rw [hm1]
      exact den_dvd_denLcmL _ (List.mem_append_left _
        (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, hfw, rfl⟩, List.mem_map.2 ⟨w, hw, rfl⟩⟩))
    have hterm : ∀ w ∈ (fibreOf F inp.C pe.1).places,
        (Int.cast ∘ (fun wk : PlaceW × ℤ => wk.2 * (wk.1.μ.natDegree : ℤ)) ∘
          fun a => (a, (resAt inp.C.n HW a * (m : ℚ)).num)) w =
        (m : ℚ) * (resAt inp.C.n HW w * (w.μ.natDegree : ℚ)) := by
      intro w hw
      simp only [Function.comp_apply, Int.cast_mul, Int.cast_natCast]
      rw [hnum _ (hdvd w hw)]; ring
    rw [List.map_congr_left hterm, List.sum_map_mul_left,
      ← Fin.sum_univ_fun_getElem (fibreOf F inp.C pe.1).places (fun w => resAt inp.C.n HW w * (w.μ.natDegree : ℚ))]
    have := fibre_res_sum_of F hT' hsq hd1 hbT hd hlen R (fK_irreducible3 R hS) hresR pe hpe
    simp only [List.get_eq_getElem] at this
    rw [this, mul_zero]
  have hinf0 : ((s.inf.places.zip (resDivOf3 F inp).2.2.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum = 0 := by
    have hpl : s.inf.places = (infFactors3 (infData3 inp.C)).map (infWq3 (infData3 inp.C) (infN3 (infData3 inp.C))) := rfl
    have hmi : (resDivOf3 F inp).2.2.inf =
        (infFactors3 (infData3 inp.C)).map fun q => (resInfQ3 inp q * (m : ℚ)).num := by
      simp only [hm, resDivOf3, List.map_map, Function.comp_def]
    rw [hpl, hmi, List.zip_map', List.map_map]
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero, Int.cast_list_sum, List.map_map]
    have hterm : ∀ q ∈ infFactors3 (infData3 inp.C),
        (Int.cast ∘ (fun wk : PlaceW × ℤ => wk.2 * (wk.1.μ.natDegree : ℤ)) ∘
          fun q => (infWq3 (infData3 inp.C) (infN3 (infData3 inp.C)) q, (resInfQ3 inp q * (m : ℚ)).num)) q =
        (m : ℚ) * (resInfQ3 inp q * (q.natDegree : ℚ)) := by
      intro q hq
      simp only [Function.comp_apply, Int.cast_mul, Int.cast_natCast, infWq3_natDegree hS hq]
      have hdvd : (resInfQ3 inp q).den ∣ m := by
        rw [hm1]; exact den_dvd_denLcmL _ (List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩))
      rw [hnum _ hdvd]; ring
    rw [List.map_congr_left hterm, List.sum_map_mul_left, inf_sum_zero3 hS hR, mul_zero]
  rw [hfin0, hinf0, add_zero]

end Risch.AlgC.M3
