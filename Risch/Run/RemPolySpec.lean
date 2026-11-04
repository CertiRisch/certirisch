import Risch.Run.LogPartSpec
import Risch.Run.LeafSpec
import Risch.Monomial.RTSum
import Risch.Run.RischSound

/-!
# M-3 (a): the remainder after the log part is a polynomial in the model
(ADR 0005 P10c, Appendix I v2 §6, revised in status 9: regularity of the new step)
-/

namespace Risch.Run

open Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

section Gcd

variable {F E : Type*} [Field F] [Field E] [DecidableEq F] [DecidableEq E]

/-- Normalization commutes with a field map. -/
theorem map_normalize (f : F →+* E) (P : F[X]) : (normalize P).map f = normalize (P.map f) := by
  rw [normalize_apply, normalize_apply, coe_normUnit, coe_normUnit, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.leadingCoeff_map_of_injective f.injective]
  by_cases hP : P.leadingCoeff = 0
  · simp [hP]
  · simp [hP, normUnit, map_inv₀]

/-- A monic common divisor that every common divisor divides is the normalized gcd. -/
theorem eq_normalize_gcd {p q G : F[X]} (hG : G.Monic) (hp : G ∣ p) (hq : G ∣ q)
    (hu : ∀ w, w ∣ p → w ∣ q → w ∣ G) : G = normalize (EuclideanDomain.gcd p q) := by
  have hassoc : Associated G (EuclideanDomain.gcd p q) :=
    associated_of_dvd_dvd (EuclideanDomain.dvd_gcd hp hq)
      (hu _ (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
  rw [← normalize_eq_normalize_iff_associated.mpr hassoc, hG.normalize_eq_self]

end Gcd

/-- `pm` of a `gcdU` is the normalized gcd of the images. -/
theorem pm_gcdU {K L : Type*} [Field K] [DecidableEq K] [Field L] [DecidableEq L] (φ : K →+* L)
    (x y : Poly K) :
    pm φ (CompPoly.CPolynomial.gcdU x y) = normalize (EuclideanDomain.gcd (pm φ x) (pm φ y)) := by
  rw [pm, CompPoly.CPolynomial.gcdU_eq, CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd,
    map_normalize, ← Polynomial.gcd_map]
  rfl

section Roots

variable {E : Type*} [Field E] [CharZero E] [DecidableEq E] {M : Type*} [AddCommMonoid M]

/-- **A sum over the roots of a squarefree product splits over the factors.** -/
theorem sum_roots_prod (F : E → M) :
    ∀ Ps : List ℚ[X], Squarefree Ps.prod →
      ∑ γ ∈ (Ps.prod.map (algebraMap ℚ E)).roots.toFinset, F γ =
        (Ps.map fun P => ∑ γ ∈ (P.map (algebraMap ℚ E)).roots.toFinset, F γ).sum
  | [], _ => by simp
  | P :: Ps, hsq => by
    rw [List.prod_cons] at hsq
    have hP0 : P ≠ 0 := fun h => hsq.ne_zero (by rw [h, zero_mul])
    have hQ0 : Ps.prod ≠ 0 := fun h => hsq.ne_zero (by rw [h, mul_zero])
    have hsqE : Squarefree ((P * Ps.prod).map (algebraMap ℚ E)) :=
      (PerfectField.separable_iff_squarefree.mpr hsq).map.squarefree
    have hPE : P.map (algebraMap ℚ E) ≠ 0 := Polynomial.map_ne_zero hP0
    have hQE : Ps.prod.map (algebraMap ℚ E) ≠ 0 := Polynomial.map_ne_zero hQ0
    rw [List.prod_cons, Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero hPE hQE),
      Multiset.toFinset_add, Finset.sum_union, List.map_cons, List.sum_cons,
      sum_roots_prod F Ps (hsq.squarefree_of_dvd (dvd_mul_left _ _))]
    rw [Finset.disjoint_left]
    intro γ hγP hγQ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPE] at hγP
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQE] at hγQ
    rw [Polynomial.map_mul] at hsqE
    have h := hsqE (X - Polynomial.C γ) (mul_dvd_mul (Polynomial.dvd_iff_isRoot.mpr hγP)
      (Polynomial.dvd_iff_isRoot.mpr hγQ))
    exact Polynomial.not_isUnit_X_sub_C γ h

end Roots

/-- In a primitive extension with no new constants, a reduced element is a polynomial. -/
theorem reduced_mem_range {k : Type*} [Field k] [CharZero k] [Differential k] (η₀ : k)
    (hnc : ModelNoNewConstants (Polynomial.C η₀)) (x : RatFunc k)
    (hx : IsReducedElt (Polynomial.C η₀) x) : x ∈ (algebraMap k[X] (RatFunc k)).range :=
  ⟨x.num, (Risch.Rde.eq_algebraMap_num_of_denom_eq_one (Risch.Rde.denom_eq_one_of_special
    (fun _ hp hp0 => Risch.Rde.natDegree_eq_zero_of_isSpecialPoly_prim η₀ hnc hp0 hp) hx)).symm⟩

/-- A successful `mapM` in `Option` pairs each entry with its value. -/
theorem List.forall₂_of_mapM_eq_some {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys → List.Forall₂ (fun x y => f x = some y) l ys
  | [], ys, h => by cases h; exact List.Forall₂.nil
  | a :: l, ys, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => rw [ha] at h; cases h
    | some b =>
      rw [ha] at h
      cases hl : l.mapM f with
      | none => rw [hl] at h; cases h
      | some bs =>
        rw [hl] at h
        cases h
        exact List.Forall₂.cons ha (List.forall₂_of_mapM_eq_some f l bs hl)

/-- `toPoly` of a list product. -/
theorem toPoly_list_prod (l : List (Poly ℚ)) :
    CompPoly.CPolynomial.toPoly l.prod = (l.map CompPoly.CPolynomial.toPoly).prod := by
  induction l with
  | nil => simp [CompPoly.CPolynomial.toPoly_one]
  | cons a l ih =>
    rw [List.prod_cons, CompPoly.CPolynomial.toPoly_mul, ih, List.map_cons, List.prod_cons]

section Leaves

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] [Differential K]

/-- **The leaves of the factor loop** multiply to the product of the factors, and each comes from a
successful `rootSumsB`. -/
theorem mapM_rootSumsB_spec (η₀ : K) (a B d : Poly K) (Fs : List (Poly ℚ))
    (rss : List (List (RootSumG (Frac K)))) (hm : ∀ Ri ∈ Fs, Ri.leadingCoeff = 1)
    (h : Fs.mapM (fun Ri => rootSumsB η₀ a B d Ri.natDegree Ri) = some rss) :
    (rss.flatten.map (·.R)).prod = Fs.prod ∧
      ∀ r ∈ rss.flatten, ∃ fuel R rs, rootSumsB η₀ a B d fuel R = some rs ∧ r ∈ rs := by
  have h2 := List.forall₂_of_mapM_eq_some _ Fs rss h
  clear h
  induction h2 with
  | nil => simp
  | @cons Ri rs Fs rss hRi _ ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun R hR => hm R (List.mem_cons_of_mem _ hR))
    obtain ⟨p, -⟩ := rootSumsB_prod η₀ a B d _ Ri (hm Ri List.mem_cons_self) rs hRi
    refine ⟨by rw [List.flatten_cons, List.map_append, List.prod_append, ih1, p, List.prod_cons],
      fun r hr => ?_⟩
    rw [List.flatten_cons] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨_, _, _, hRi, hr⟩
    · exact ih2 r hr

/-- The root sums of a successful log part: none for a constant rest, else the leaves of the
factor loop. -/
theorem logPartB_roots (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (a B d R : Poly K)
    (logs : List (ℚ × Frac K)) (roots : List (RootSumG (Frac K)))
    (h : logPartB η₀ Rs a B d R = some (logs, roots)) (Rm : Poly ℚ) (hRm : readMonic R = some Rm) :
    ((restQ (sqfreeQ Rm)).natDegree = 0 ∧ roots = []) ∨
      (restQ (sqfreeQ Rm)).natDegree ≠ 0 ∧ ∃ rss, (factorsOf (restQ (sqfreeQ Rm)) (Rs (restQ (sqfreeQ Rm)))).mapM
        (fun Ri => rootSumsB η₀ a B d Ri.natDegree Ri) = some rss ∧ roots = rss.flatten := by
  unfold logPartB at h
  rw [hRm] at h
  simp only at h
  split_ifs at h with h0
  · cases h; exact Or.inl ⟨h0, rfl⟩
  · obtain ⟨rss, hrss, hr⟩ := Option.map_eq_some_iff.mp h
    cases hr
    exact Or.inr ⟨h0, rss, hrss, rfl⟩

end Leaves


section Gen

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] [Differential K]
  {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k]

local notation "𝒟" η => Differential.implicitDeriv η
local notation "ι" => algebraMap k[X] (RatFunc k)

/-- The Rothstein–Trager term at `c` (with the monic gcd), as in `rothsteinTrager_sum_normalize`. -/
noncomputable def rtTerm (η a d : k[X]) (c : k) : RatFunc k :=
  RatFunc.C c * (monomialDerivation (ι η)
    (ι (normalize (EuclideanDomain.gcd d (a - Polynomial.C c * (𝒟 η) d)))) /
      ι (normalize (EuclideanDomain.gcd d (a - Polynomial.C c * (𝒟 η) d))))

/-- **A leaf's contribution** in the model is the sum of the Rothstein–Trager terms over the roots
of its modulus in the constants. -/
theorem psiF_contribG_leaf (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (hC : ConstantsAlgClosed k)
    (η₀ : K) (a B d : Poly K) (hB : pm φ B = (𝒟 (Polynomial.C (φ η₀))) (pm φ d))
    (fuel : ℕ) (R : Poly ℚ) (rs : List (RootSumG (Frac K)))
    (h : rootSumsB η₀ a B d fuel R = some rs) (r : RootSumG (Frac K)) (hr : r ∈ rs)
    (hok : letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      rootOkG r = true) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    psiF φ (contribG r) = ∑ γ ∈ ((CompPoly.CPolynomial.toPoly r.R).map
      (algebraMap ℚ (Constants k))).roots.toFinset,
        rtTerm (Polynomial.C (φ η₀)) (pm φ a) (pm φ d) (γ : k) := by
  let _ : Differential (RatFunc k) := ⟨monomialDerivation (RatFunc.C (φ η₀))⟩
  let _ : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  have : IsAlgClosed (Constants k) := hC
  have hψ : ∀ x : Frac K, psiF φ (x′) = (psiF φ x)′ := fun x => psiF_deriv φ hD η₀ x
  have hconst : ∀ c : Constants k, (algebraMap (Constants k) (RatFunc k) c)′ = 0 := fun c => by
    change monomialDerivation _ (algebraMap k (RatFunc k) (c : k)) = 0
    rw [monomialDerivation_algebraMap, mem_constants_iff.mp c.2, map_zero]
  rw [contribG_sound (psiF φ) hψ hconst r hok]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hα : ((CompPoly.CPolynomial.toPoly r.R).map (Rat.castHom k)).IsRoot (γ : k) := by
    have h1 := (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hγ)).2
    have h2 := h1.map (f := (Constants k).subtype)
    rwa [Polynomial.map_map, show (Constants k).subtype.comp (algebraMap ℚ (Constants k)) =
      Rat.castHom k from RingHom.ext_rat _ _] at h2
  obtain ⟨G, hGm, hGd, hGa, hGu, hev⟩ := rootSumsB_root_gcd φ η₀ a B d fuel R rs h r hr (γ : k) hα
  rw [hB] at hGa hGu
  have hGN := eq_normalize_gcd hGm hGd hGa hGu
  change RatFunc.C (γ : k) * Differential.logDeriv
    (((CompPoly.CPolynomial.toPoly r.S).map (psiF φ)).eval (algebraMap k (RatFunc k) (γ : k))) = _
  rw [hev, Differential.logDeriv, hGN, rtTerm, RatFunc.algebraMap_C]
  rfl

/-- **A rational log's contribution** in the model is the Rothstein–Trager term at `c`. -/
theorem psiF_logTerm (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K) (a B d : Poly K)
    (hB : pm φ B = (𝒟 (Polynomial.C (φ η₀))) (pm φ d)) (c : ℚ) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    psiF φ ((c : Frac K) *
      ((Frac.mk (RatFn.ofPoly (CompPoly.CPolynomial.gcdU d (a - CompPoly.CPolynomial.C (c : K) * B))))′ /
        Frac.mk (RatFn.ofPoly (CompPoly.CPolynomial.gcdU d (a - CompPoly.CPolynomial.C (c : K) * B))))) =
      rtTerm (Polynomial.C (φ η₀)) (pm φ a) (pm φ d) (c : k) := by
  let _ : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  generalize hu : Frac.mk (RatFn.ofPoly (CompPoly.CPolynomial.gcdU d
    (a - CompPoly.CPolynomial.C (c : K) * B))) = u
  have e : psiF φ (u′) = monomialDerivation (RatFunc.C (φ η₀)) (psiF φ u) := psiF_deriv φ hD η₀ u
  rw [map_mul, map_ratCast, map_div₀, e, ← hu]
  simp only [psiF_mk, rm_ofPoly]
  rw [pm_gcdU, pm_sub, pm_mul, pm_C, map_ratCast φ c, hB, rtTerm,
    RatFunc.algebraMap_C, map_ratCast (RatFunc.C (K := k)) c]

/-- **M-3 (a), generic model**: for a sound reader and a differential embedding into a field `k`
with algebraically closed constants and no new constants in `k(t)`, the remainder after the log
part is a polynomial. -/
theorem logRem_mem_range_gen [FastResultant K] (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (hC : ConstantsAlgClosed k) (η₀ : K)
    (hnc : ModelNoNewConstants (Polynomial.C (φ η₀))) (f : Frac K)
    (Rs : Poly ℚ → List (Poly ℚ)) (logs : List (ℚ × Frac K)) (roots : List (RootSumG (Frac K)))
    (hmon : 0 < (logInputs η₀ f).2.2.1.natDegree → monicConstB (logInputs η₀ f).2.2.2 = true)
    (h : logPartB η₀ Rs (logInputs η₀ f).1 (logInputs η₀ f).2.1 (logInputs η₀ f).2.2.1
      (logInputs η₀ f).2.2.2 = some (logs, roots)) :
    psiF φ (logRem η₀ f logs roots) ∈ (algebraMap k[X] (RatFunc k)).range := by
  let _ : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  have : IsAlgClosed (Constants k) := hC
  have hroots := logPartB_roots_ok hread η₀ f Rs logs roots h
  obtain ⟨Rm, hRm, hlogs⟩ := logPartB_logs η₀ Rs _ _ _ _ logs roots h
  obtain ⟨hrm, -, -, hRq0, -⟩ := logPart_data hread η₀ f Rm hRm
  obtain ⟨hR0, -⟩ := logInputs_R_ne η₀ f
  set η : Poly K := CompPoly.CPolynomial.C η₀ with hη
  have hpmη : pm φ η = Polynomial.C (φ η₀) := pm_C φ η₀
  obtain ⟨hf, -, hred⟩ := hermiteReduceM_map φ hD η f.1
  obtain ⟨hh, hdn, -, -⟩ := residueInputsX_spec φ hD η f.1
  rw [hpmη, RatFunc.algebraMap_C] at hf
  rw [hpmη] at hdn hred
  replace hdn : IsNormalPoly (Polynomial.C (φ η₀)) (pm φ (logInputs η₀ f).2.2.1) := hdn
  replace hh : rm φ (RatFn.hermiteReduceM η f.1).2.1 =
      algebraMap k[X] (RatFunc k) (pm φ (residueInputsX (RatFn.hermiteReduceM η f.1).2.1).1) +
        algebraMap k[X] (RatFunc k) (pm φ (logInputs η₀ f).1) /
          algebraMap k[X] (RatFunc k) (pm φ (logInputs η₀ f).2.2.1) := hh
  have hB : pm φ (logInputs η₀ f).2.1 = (𝒟 (Polynomial.C (φ η₀))) (pm φ (logInputs η₀ f).2.2.1) := by
    rw [← hpmη]; exact pm_polyDM φ hD η _
  -- `Rm` is monic and nonzero; `Rq` is squarefree with the roots of `Rm`
  have hspec := readMonic_spec hread _ Rm hRm
  have hRP0 : CompPoly.CPolynomial.toPoly (logInputs η₀ f).2.2.2 ≠ 0 := Poly.toPoly_ne_zero hR0
  have hRP : (CompPoly.CPolynomial.toPoly Rm).map (Rat.castHom K) =
      Polynomial.C (logInputs η₀ f).2.2.2.leadingCoeff⁻¹ *
        CompPoly.CPolynomial.toPoly (logInputs η₀ f).2.2.2 := by
    rw [← toPoly_toK, hspec, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly]
  have hlc : (logInputs η₀ f).2.2.2.leadingCoeff ≠ 0 := by
    rw [CompPoly.CPolynomial.leadingCoeff_toPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hRP0
  have hRmlc : Rm.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hRP
    rw [Polynomial.leadingCoeff_map_of_injective (Rat.castHom K).injective,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      ← CompPoly.CPolynomial.leadingCoeff_toPoly (logInputs η₀ f).2.2.2, inv_mul_cancel₀ hlc,
      ← CompPoly.CPolynomial.leadingCoeff_toPoly Rm] at this
    exact (Rat.castHom K).injective (this.trans (map_one _).symm)
  have hRm0 : Rm ≠ 0 := fun h0 => by
    rw [h0, CompPoly.CPolynomial.leadingCoeff_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.leadingCoeff_zero] at hRmlc
    exact zero_ne_one hRmlc
  obtain ⟨hRqsq, hRqm, -, -, hRmdvd⟩ := sqfreeQ_spec Rm hRm0
  obtain ⟨-, -, -, hlin⟩ := restQ_spec (sqfreeQ Rm) (hRqm hRmlc) hRqsq
  have hRqP0 : CompPoly.CPolynomial.toPoly (sqfreeQ Rm) ≠ 0 := hRqsq.ne_zero
  -- the model's sums
  set F : k → RatFunc k := rtTerm (Polynomial.C (φ η₀)) (pm φ (logInputs η₀ f).1)
    (pm φ (logInputs η₀ f).2.2.1) with hF
  set rootsC : ℚ[X] → Finset (Constants k) := fun P =>
    (P.map (algebraMap ℚ (Constants k))).roots.toFinset with hrootsC
  have elogs : (logs.map fun cu => psiF φ ((cu.1 : Frac K) * (cu.2′ / cu.2))).sum =
      ((Poly.fastRationalRoots (sqfreeQ Rm)).map fun c : ℚ => F (c : k)).sum := by
    rw [hlogs, List.map_map]
    congr 1
    exact List.map_congr_left fun c _ => psiF_logTerm φ hD η₀ _ _ _ hB c
  have eroots : (roots.map fun r => psiF φ (contribG r)).sum =
        (roots.map fun r => ∑ γ ∈ rootsC (CompPoly.CPolynomial.toPoly r.R), F (γ : k)).sum ∧
      (roots.map fun r => CompPoly.CPolynomial.toPoly r.R).prod =
        CompPoly.CPolynomial.toPoly (restQ (sqfreeQ Rm)) := by
    rcases logPartB_roots η₀ Rs _ _ _ _ logs roots h Rm hRm with ⟨h0, rfl⟩ | ⟨h0, rss, hrss, rfl⟩
    · refine ⟨rfl, ?_⟩
      have hm : (CompPoly.CPolynomial.toPoly (restQ (sqfreeQ Rm))).Monic := by
        rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hrm
      exact (Polynomial.eq_one_of_monic_natDegree_zero hm
        (by rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact h0)).symm
    · obtain ⟨hFm, hFprod⟩ := factorsOf_spec (restQ (sqfreeQ Rm)) hrm (Nat.one_le_iff_ne_zero.mpr h0) (Rs (restQ (sqfreeQ Rm)))
      obtain ⟨hp, hl⟩ := mapM_rootSumsB_spec η₀ _ _ _ _ rss (fun Ri hRi => (hFm Ri hRi).1) hrss
      refine ⟨?_, ?_⟩
      · congr 1
        refine List.map_congr_left fun r hr => ?_
        obtain ⟨fuel, R', rs, hrs, hrr⟩ := hl r hr
        exact psiF_contribG_leaf φ hD hC η₀ _ _ _ hB fuel R' rs hrs r hrr (hroots r hr)
      · have := congrArg CompPoly.CPolynomial.toPoly (hp.trans hFprod)
        rw [toPoly_list_prod, List.map_map] at this
        exact this
  -- the covering set
  set S : Finset k := (rootsC (CompPoly.CPolynomial.toPoly (sqfreeQ Rm))).image Subtype.val with hS
  have hsplit : ∑ c ∈ S, F c = ((Poly.fastRationalRoots (sqfreeQ Rm)).map fun c : ℚ => F (c : k)).sum +
      (roots.map fun r => ∑ γ ∈ rootsC (CompPoly.CPolynomial.toPoly r.R), F (γ : k)).sum := by
    rw [hS, Finset.sum_image (fun x _ y _ hxy => Subtype.val_injective hxy)]
    have hPs : ((Poly.fastRationalRoots (sqfreeQ Rm)).map (fun c => Polynomial.X - Polynomial.C c) ++
        roots.map (fun r : RootSumG (Frac K) => CompPoly.CPolynomial.toPoly r.R)).prod =
          CompPoly.CPolynomial.toPoly (sqfreeQ Rm) := by
      rw [List.prod_append, ← toPoly_linQ, eroots.2, ← CompPoly.CPolynomial.toPoly_mul, hlin]
    have := sum_roots_prod (E := Constants k) (fun γ => F (γ : k)) _ (hPs ▸ hRqsq)
    rw [hPs] at this
    simp only [hrootsC]
    rw [this, List.map_append, List.sum_append, List.map_map, List.map_map]
    refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun c _ => ?_)) rfl
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.roots_X_sub_C, Multiset.toFinset_singleton, Finset.sum_singleton,
      eq_ratCast, SubfieldClass.coe_ratCast]
  -- every pole's residue is in `S`
  have hcov : ∀ q : k[X], Irreducible q → q ∣ pm φ (logInputs η₀ f).2.2.1 →
      ∃ c ∈ S, q ∣ pm φ (logInputs η₀ f).1 -
        Polynomial.C c * (𝒟 (Polynomial.C (φ η₀))) (pm φ (logInputs η₀ f).2.2.1) := by
    intro q hq hqd
    have hdpos : 0 < (logInputs η₀ f).2.2.1.natDegree := by
      by_contra h0
      have hm : (pm φ (logInputs η₀ f).2.2.1).Monic := by
        rw [Polynomial.Monic, leadingCoeff_pm, logInputs_den_monic, map_one]
      have h1 := Polynomial.eq_one_of_monic_natDegree_zero hm (by rw [natDegree_pm]; omega)
      rw [h1] at hqd
      exact hq.not_isUnit (isUnit_of_dvd_one hqd)
    have hmc := (monicConstB_iff _).mp (hmon hdpos)
    set M := monoRTResultant (Polynomial.C (φ η₀)) (pm φ (logInputs η₀ f).1)
      (pm φ (logInputs η₀ f).2.2.1) with hMdef
    have hM : pm φ (logInputs η₀ f).2.2.2 = M := by
      rw [pm, (logInputs_res η₀ f).1, monoRTResultant_map φ φ.injective hD, Polynomial.map_C]
      rfl
    have hMc : MonicConstCoeffs M := by
      rw [← hM]; exact (monicConstCoeffs_map_iff φ φ.injective hD _).mpr hmc
    have hM0 : M ≠ 0 := by
      rw [← hM, Ne, pm_eq_zero_iff]; exact hR0
    obtain ⟨QC, -, hQC⟩ := exists_monic_lift hMc hM0
    obtain ⟨c, hc, hcq⟩ := exists_root_dvd (η := Polynomial.C (φ η₀))
      (a := pm φ (logInputs η₀ f).1) (d := pm φ (logInputs η₀ f).2.2.1) hC hdn hM0 hQC hq hqd
    refine ⟨(c : k), Finset.mem_image.mpr ⟨c, ?_, rfl⟩, hcq⟩
    have hQ : QC = (CompPoly.CPolynomial.toPoly Rm).map (algebraMap ℚ (Constants k)) := by
      apply Polynomial.map_injective (Constants k).subtype Subtype.val_injective
      rw [← hQC, Polynomial.map_map, show (Constants k).subtype.comp (algebraMap ℚ (Constants k)) =
        φ.comp (Rat.castHom K) from RingHom.ext_rat _ _, ← Polynomial.map_map, hRP,
        Polynomial.map_mul, Polynomial.map_C, ← hM, pm,
        Polynomial.leadingCoeff_map_of_injective φ.injective,
        ← CompPoly.CPolynomial.leadingCoeff_toPoly, map_inv₀ φ]
    have hcR : ((CompPoly.CPolynomial.toPoly Rm).map (algebraMap ℚ (Constants k))).IsRoot c :=
      (Polynomial.mem_roots'.mp (hQ ▸ hc)).2
    have hRqc : ((CompPoly.CPolynomial.toPoly (sqfreeQ Rm)).map
        (algebraMap ℚ (Constants k))).IsRoot c := by
      obtain ⟨w, hw⟩ := hRmdvd
      have h1 : (((CompPoly.CPolynomial.toPoly (sqfreeQ Rm)).map
          (algebraMap ℚ (Constants k))) ^ Rm.natDegree).IsRoot c := by
        rw [← Polynomial.map_pow, hw, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul,
          hcR.eq_zero, zero_mul]
      by_contra hne
      exact pow_ne_zero _ hne (by rw [Polynomial.IsRoot, Polynomial.eval_pow] at h1; exact h1)
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (Polynomial.map_ne_zero hRqP0)).mpr hRqc)
  -- assemble
  have hRT := rothsteinTrager_sum_normalize (Polynomial.C (φ η₀)) hdn S hcov
  have hr := reduced_mem_range (φ η₀) hnc _ hred
  have e0 : psiF φ (logRem η₀ f logs roots) = psiF φ f -
      monomialDerivation (RatFunc.C (φ η₀)) (rm φ (RatFn.hermiteReduceM η f.1).1) -
      (logs.map fun cu => psiF φ ((cu.1 : Frac K) * (cu.2′ / cu.2))).sum -
      (roots.map fun r => psiF φ (contribG r)).sum := by
    unfold logRem logRemH
    simp only [map_sub, map_list_sum, List.map_map]
    rw [psiF_deriv φ hD η₀, psiF_mk]
    rfl
  rw [e0, elogs, eroots.1, psiF_apply, hf, hh]
  have key : monomialDerivation (RatFunc.C (φ η₀)) (rm φ (RatFn.hermiteReduceM η f.1).1) +
      (algebraMap k[X] (RatFunc k) (pm φ (residueInputsX (RatFn.hermiteReduceM η f.1).2.1).1) +
        algebraMap k[X] (RatFunc k) (pm φ (logInputs η₀ f).1) /
          algebraMap k[X] (RatFunc k) (pm φ (logInputs η₀ f).2.2.1)) +
      rm φ (RatFn.hermiteReduceM η f.1).2.2 -
      monomialDerivation (RatFunc.C (φ η₀)) (rm φ (RatFn.hermiteReduceM η f.1).1) -
      ((Poly.fastRationalRoots (sqfreeQ Rm)).map fun c : ℚ => F (c : k)).sum -
      (roots.map fun r => ∑ γ ∈ rootsC (CompPoly.CPolynomial.toPoly r.R), F (γ : k)).sum =
      algebraMap k[X] (RatFunc k) (pm φ (residueInputsX (RatFn.hermiteReduceM η f.1).2.1).1) +
        rm φ (RatFn.hermiteReduceM η f.1).2.2 +
        (algebraMap k[X] (RatFunc k) (pm φ (logInputs η₀ f).1) /
          algebraMap k[X] (RatFunc k) (pm φ (logInputs η₀ f).2.2.1) - ∑ c ∈ S, F c) := by
    rw [hsplit]; ring
  rw [key]
  exact add_mem (add_mem ⟨_, rfl⟩ hr) hRT

end Gen


universe u

/-- **M-3 (a)** (Appendix I v2 §6, signed off; status 9, second revision: `hreg'`): after the log
part, the remainder is a polynomial in the model. `logRem_mem_range_gen` with `φ = emb C n`, the
model's algebraically closed constants (`constantsAlgClosed_MO`) and no new constants in the new
step (`MO_log_noNewConstants hreg'`). -/
theorem logPartB_rem_poly {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (u : Lvl n)
    (hu : u ≠ 0) (hreg' : IsRegularTower (T.snoc (.log u hu))) (f : Lvl (n + 1))
    (Rs : Poly ℚ → List (Poly ℚ)) (logs : List (ℚ × Lvl (n + 1)))
    (roots : List (RootSumX (n + 1))) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    letI : Differential (Lvl n) := ⟨T.D⟩
    (0 < (logInputs (T.D u / u) f).2.2.1.natDegree →
        monicConstB (logInputs (T.D u / u) f).2.2.2 = true) →
      logPartB (T.D u / u) Rs (logInputs (T.D u / u) f).1 (logInputs (T.D u / u) f).2.1
        (logInputs (T.D u / u) f).2.2.1 (logInputs (T.D u / u) f).2.2.2 = some (logs, roots) →
      psiF (emb C n) (logRem (T.D u / u) f logs roots) ∈
        (algebraMap (MO C n)[X] (RatFunc (MO C n))).range := by
  classical
  let _ : Differential (Lvl n) := ⟨T.D⟩
  let _ : Differential (MO C n) := ⟨MD C T⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  intro hmon h
  exact logRem_mem_range_gen (fun x q hx => lvlToRat_sound n x q hx) (emb C n)
    (fun a => emb_D C T a) (constantsAlgClosed_MO hreg C) (T.D u / u)
    (MO_log_noNewConstants hreg' C) f Rs logs roots hmon h

end Risch.Run
