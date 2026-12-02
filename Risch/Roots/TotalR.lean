import Risch.Roots.Producer
import Risch.Run.SplitWitSpec
import Risch.Run.RemPolySpec

/-!
# ADR 0059 Part P: totality of the log stage with explicit roots (R-S16)

`logStageK_ok_gen` (ADR 0039) for a producer with explicit roots (`DynLikeR`): the squarefree part
`Rq` splits as `linK rts · rest` (`restK_spec`), the factor loop runs on `rest`, each explicit root
`c` gives the log `(c, gcd(d, a − ι(c)·B))`, whose model contribution is the Rothstein–Trager term
at `c` (`psiF_logTermK`), so the model's sum still covers every root of `Rq`.
-/

set_option autoImplicit false

namespace Risch.Roots

open CompPoly Risch.S2
open Risch.S2b (rootSumsBTK logPartBTK logPartFTK logPartBodyBTK logPartBodyFTK)
open scoped Differential

section Rest
variable {K₀ : Type} [Field K₀] [DecidableEq K₀]

theorem toPoly_linK (rts : List K₀) :
    CPolynomial.toPoly (linK rts) = (rts.map fun c => Polynomial.X - Polynomial.C c).prod := by
  rw [linK_eq_prod, toPoly_list_prodK, List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp [CPolynomial.toPoly_sub, CPolynomial.X_toPoly, CPolynomial.C_toPoly]

/-- **What is left of `Rq` after explicit roots** (`restQ_spec` over `K₀`, for any sound
duplicate-free roots). -/
theorem restK_spec (Rq : Poly K₀) (hm : Rq.leadingCoeff = 1)
    (hsq : Squarefree (CPolynomial.toPoly Rq)) (rts : List K₀) (hnd : rts.Nodup)
    (hmem : ∀ r ∈ rts, (CPolynomial.toPoly Rq).eval r = 0) :
    (CPolynomial.divR Rq (linK rts)).leadingCoeff = 1 ∧
      Squarefree (CPolynomial.toPoly (CPolynomial.divR Rq (linK rts))) ∧
      (Rq.eval 0 ≠ 0 → (CPolynomial.divR Rq (linK rts)).eval 0 ≠ 0) ∧
      linK rts * CPolynomial.divR Rq (linK rts) = Rq := by
  have hRm : (CPolynomial.toPoly Rq).Monic := by
    rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hm
  have hR0 : CPolynomial.toPoly Rq ≠ 0 := hRm.ne_zero
  have hle : (rts : Multiset K₀) ≤ (CPolynomial.toPoly Rq).roots := by
    rw [Multiset.le_iff_subset (Multiset.coe_nodup.mpr hnd)]
    intro r hr
    exact (Polynomial.mem_roots hR0).mpr (hmem r hr)
  have hlin : CPolynomial.toPoly (linK rts) ∣ CPolynomial.toPoly Rq := by
    rw [toPoly_linK]
    have := (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map
      (f := fun a => Polynomial.X - Polynomial.C a) hle)).trans
        (Polynomial.prod_multiset_X_sub_C_dvd (CPolynomial.toPoly Rq))
    simpa using this
  have hlinm : (CPolynomial.toPoly (linK rts)).Monic := by
    rw [toPoly_linK]
    have := Polynomial.monic_multiset_prod_of_monic (rts : Multiset K₀)
      (fun c => Polynomial.X - Polynomial.C c) fun c _ => Polynomial.monic_X_sub_C c
    simpa using this
  have heq : linK rts * CPolynomial.divR Rq (linK rts) = Rq :=
    (Risch.Run.eq_mul_divR_of_dvd hlin).symm
  have hP : CPolynomial.toPoly Rq =
      CPolynomial.toPoly (linK rts) * CPolynomial.toPoly (CPolynomial.divR Rq (linK rts)) := by
    rw [← CPolynomial.toPoly_mul, heq]
  refine ⟨?_, hsq.squarefree_of_dvd ⟨_, by rw [hP, mul_comm]⟩, fun h0 hs => h0 ?_, heq⟩
  · rw [CPolynomial.leadingCoeff_toPoly]
    have := congrArg Polynomial.leadingCoeff hP
    rw [Polynomial.leadingCoeff_mul, hlinm.leadingCoeff, one_mul, hRm.leadingCoeff] at this
    exact this.symm
  · rw [CPolynomial.eval_toPoly] at hs ⊢
    rw [hP, Polynomial.eval_mul, hs, mul_zero]

end Rest

section DynR
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The producer without its explicit roots. -/
def noRootsFP (fp : FactorProducer K₀ K) : FactorProducer K₀ K :=
  { fp with roots := fun _ => [] }

omit [CharZero K₀] [CharZero K] in
/-- Without its roots, a `DynLikeR` producer is `dyn`-like (so ADR 0039's lemmas about its reads
and squarefree parts apply). -/
theorem DynLikeR.noRoots {ι : K₀ →+* K} {fp : FactorProducer K₀ K} (h : DynLikeR ι fp) :
    DynLike ι (noRootsFP fp) :=
  ⟨h.sound, h.readQ, fun _ => rfl, h.sqfree⟩

end DynR

/-- A nonzero polynomial's fraction is nonzero. -/
theorem frac_mk_ofPoly_ne_zero {K : Type} [Field K] [DecidableEq K] {p : Poly K} (hp : p ≠ 0) :
    Frac.mk (RatFn.ofPoly p) ≠ 0 := by
  intro h
  have := congrArg (Risch.Run.psiF (RingHom.id K)) h
  rw [Risch.Run.psiF_mk, Risch.Run.rm_ofPoly, map_zero] at this
  exact hp ((Risch.Run.pm_eq_zero_iff (RingHom.id K) p).1
    ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 this))

section LogPartR

attribute [local instance] dumToRat genFastRes
open Risch.Run

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
variable {ι : K₀ →+* K} {fp : FactorProducer K₀ K}

/-- The data of the log part (`logPart_dataTK` through `noRootsFP`), for the derivation `tp`. -/
theorem logPart_dataTR (h : DynLikeR ι fp) (tp : Poly K) (f : Frac K) (Rm : Poly K₀)
    (hRm : fp.read (Risch.Exp.xI tp f).2.2.2 = some Rm) :
    Rm ≠ 0 ∧ Rm.leadingCoeff = 1 ∧
      (CompPoly.CPolynomial.toPoly Rm).map ι =
        Polynomial.C (Risch.Exp.xI tp f).2.2.2.leadingCoeff⁻¹ *
          CompPoly.CPolynomial.toPoly (Risch.Exp.xI tp f).2.2.2 ∧
      (fp.sqfree Rm).leadingCoeff = 1 ∧ Squarefree (CompPoly.CPolynomial.toPoly (fp.sqfree Rm)) ∧
      (fp.sqfree Rm).eval 0 ≠ 0 ∧
      CompPoly.CPolynomial.toPoly Rm ∣ (CompPoly.CPolynomial.toPoly (fp.sqfree Rm)) ^ Rm.natDegree ∧
      (1 ≤ (fp.sqfree Rm).natDegree → 1 ≤ (Risch.Exp.xI tp f).2.2.1.natDegree) :=
  logPart_dataTK h.noRoots tp f Rm hRm

/-- The instance at `tp = C η₀` (ADR 0059's statement). -/
theorem logPart_dataR (h : DynLikeR ι fp) (η₀ : K) (f : Frac K) (Rm : Poly K₀)
    (hRm : fp.read (Risch.Run.logInputs η₀ f).2.2.2 = some Rm) :
    Rm ≠ 0 ∧ Rm.leadingCoeff = 1 ∧
      (CompPoly.CPolynomial.toPoly Rm).map ι =
        Polynomial.C (Risch.Run.logInputs η₀ f).2.2.2.leadingCoeff⁻¹ *
          CompPoly.CPolynomial.toPoly (Risch.Run.logInputs η₀ f).2.2.2 ∧
      (fp.sqfree Rm).leadingCoeff = 1 ∧ Squarefree (CompPoly.CPolynomial.toPoly (fp.sqfree Rm)) ∧
      (fp.sqfree Rm).eval 0 ≠ 0 ∧
      CompPoly.CPolynomial.toPoly Rm ∣ (CompPoly.CPolynomial.toPoly (fp.sqfree Rm)) ^ Rm.natDegree ∧
      (1 ≤ (fp.sqfree Rm).natDegree → 1 ≤ (Risch.Run.logInputs η₀ f).2.2.1.natDegree) :=
  logPart_dataTR h (CompPoly.CPolynomial.C η₀) f Rm hRm

omit [CharZero K₀] [CharZero K] [Differential K] in
/-- The explicit roots' logs are nonzero, with nonzero arguments. -/
theorem logs_ne_zero (h : DynLikeR ι fp) (a B d : Poly K) (hd : d ≠ 0) (Rq : Poly K₀) :
    ∀ cu ∈ (fp.roots Rq).map (logOfRootK ι a B d), cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  intro cu hcu
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcu
  refine ⟨h.roots_ne Rq c hc, frac_mk_ofPoly_ne_zero ?_⟩
  rw [CompPoly.CPolynomial.gcdU_eq]
  intro h0
  have := CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd d (a - CompPoly.CPolynomial.C (ι c) * B)
  rw [h0, CompPoly.CPolynomial.toPoly_zero, eq_comm, normalize_eq_zero,
    EuclideanDomain.gcd_eq_zero_iff] at this
  exact toPoly_ne_zero' hd this.1

/-- **The log part succeeds** with explicit roots (`logPartBK_isSomeK`, the factor loop on `rest`), for the derivation `tp` with
`deg B ≤ deg d` (`hBd`; the exp stage's shape). -/
theorem logPartBTK_isSomeR (h : DynLikeR ι fp)
    (hrat : ∀ R : Poly K₀, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 →
      G ∣ CompPoly.CPolynomial.mapRingHom ι R → ∃ Gq : Poly K₀, G = CompPoly.CPolynomial.mapRingHom ι Gq)
    (hreadM : ∀ R : Poly K, R ≠ 0 → monicConstB R = true → (fp.read R).isSome)
    (tp : Poly K) (f : Frac K)
    (hBd : 1 ≤ (Risch.Exp.xI tp f).2.2.1.natDegree →
      (Risch.Exp.xI tp f).2.1.natDegree ≤ (Risch.Exp.xI tp f).2.2.1.natDegree) :
    (0 < (Risch.Exp.xI tp f).2.2.1.natDegree →
        monicConstB (Risch.Exp.xI tp f).2.2.2 = true) →
      (logPartBTK ι fp tp (Risch.Exp.xI tp f).1 (Risch.Exp.xI tp f).2.1
        (Risch.Exp.xI tp f).2.2.1 (Risch.Exp.xI tp f).2.2.2).isSome := by
  intro hres
  obtain ⟨hR0, -⟩ := Risch.Exp.xI_R_ne tp f
  have hmc : monicConstB (Risch.Exp.xI tp f).2.2.2 = true := by
    by_cases hd : 0 < (Risch.Exp.xI tp f).2.2.1.natDegree
    · exact hres hd
    · obtain ⟨h0, hdeg⟩ := Risch.Exp.xI_deg_zero tp f (by omega)
      exact Risch.Run.monicConstB_of_natDegree_eq_zero _ h0 hdeg
  obtain ⟨Rm, hRm⟩ := Option.isSome_iff_exists.mp (hreadM _ hR0 hmc)
  obtain ⟨-, -, -, hrm, hrsq, hr0, -, hdeg⟩ := logPart_dataTR h tp f Rm hRm
  unfold logPartBTK
  rw [hRm, Option.bind_some]
  unfold logPartBodyBTK
  dsimp only
  obtain ⟨hrm', hrsq', -, heq⟩ := restK_spec (fp.sqfree Rm) hrm hrsq (fp.roots (fp.sqfree Rm))
    (h.roots_nodup _) fun r hr => h.roots_sound _ r hr
  set rest := CompPoly.CPolynomial.divR (fp.sqfree Rm) (linK (fp.roots (fp.sqfree Rm)))
  split_ifs with hrest
  · rfl
  rw [Option.isSome_map]
  have h1 : 1 ≤ rest.natDegree := by omega
  have hRq0 : CompPoly.CPolynomial.toPoly (fp.sqfree Rm) ≠ 0 := hrsq.ne_zero
  have hle : rest.natDegree ≤ (fp.sqfree Rm).natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly (fp.sqfree Rm)]
    exact Polynomial.natDegree_le_of_dvd ⟨CompPoly.CPolynomial.toPoly (linK (fp.roots (fp.sqfree Rm))),
      by rw [← CompPoly.CPolynomial.toPoly_mul, mul_comm, heq]⟩ hRq0
  have hd1 := hdeg (by omega)
  have ha := Risch.Exp.xI_a_lt tp f hd1
  have hB := hBd hd1
  refine List.mapM_isSome_of_forall _ _ fun Ri hRi => ?_
  obtain ⟨hall, -⟩ := factorsOf_specK _ hrm' h1 (fp.factors rest)
  obtain ⟨hRim, hRi1⟩ := hall Ri hRi
  exact rootSumsBT_isSome_genK hrat h.readQ h.sound tp _ _ _ (Risch.Exp.xI_den_monic tp f) hd1
    ha hB Ri hRim hRi1 (hrsq'.squarefree_of_dvd (factorsOfK_dvd _ hrm' h1 _ Ri hRi)) _ le_rfl

/-- The instance at `tp = C η₀` (ADR 0059's statement). -/
theorem logPartBK_isSomeR (h : DynLikeR ι fp)
    (hrat : ∀ R : Poly K₀, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 →
      G ∣ CompPoly.CPolynomial.mapRingHom ι R → ∃ Gq : Poly K₀, G = CompPoly.CPolynomial.mapRingHom ι Gq)
    (hreadM : ∀ R : Poly K, R ≠ 0 → monicConstB R = true → (fp.read R).isSome)
    (η₀ : K) (f : Frac K) :
    (0 < (Risch.Run.logInputs η₀ f).2.2.1.natDegree →
        monicConstB (Risch.Run.logInputs η₀ f).2.2.2 = true) →
      (logPartBK ι fp η₀ (Risch.Run.logInputs η₀ f).1 (Risch.Run.logInputs η₀ f).2.1
        (Risch.Run.logInputs η₀ f).2.2.1 (Risch.Run.logInputs η₀ f).2.2.2).isSome := by
  rw [Risch.S2b.logPartBK_eq_T]
  exact logPartBTK_isSomeR h hrat hreadM (CompPoly.CPolynomial.C η₀) f (fun hd1 => (Risch.Run.logInputs_deg_lt η₀ f hd1).2.le)

omit [CharZero K₀] [CharZero K] in
/-- **The shape of a successful log part** with explicit roots: the logs are the explicit roots'
ones, and the root sums are none (constant `rest`) or the factor loop's leaves on `rest`. -/
theorem logPartBTK_shapeR (tp : Poly K) (a B d R : Poly K)
    (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))
    (hp : logPartBTK ι fp tp a B d R = some (logs, roots)) (Rm : Poly K₀)
    (hRm : fp.read R = some Rm) :
    logs = (fp.roots (fp.sqfree Rm)).map (logOfRootK ι a B d) ∧
    (((CompPoly.CPolynomial.divR (fp.sqfree Rm) (linK (fp.roots (fp.sqfree Rm)))).natDegree = 0 ∧
        roots = []) ∨
      (CompPoly.CPolynomial.divR (fp.sqfree Rm) (linK (fp.roots (fp.sqfree Rm)))).natDegree ≠ 0 ∧
        ∃ rss, (factorsOfK (CompPoly.CPolynomial.divR (fp.sqfree Rm) (linK (fp.roots (fp.sqfree Rm))))
          (fp.factors (CompPoly.CPolynomial.divR (fp.sqfree Rm) (linK (fp.roots (fp.sqfree Rm)))))).mapM
            (fun Ri => rootSumsBTK ι fp tp a B d Ri.natDegree Ri) = some rss ∧
          roots = rss.flatten) := by
  unfold logPartBTK at hp
  rw [hRm, Option.bind_some] at hp
  unfold logPartBodyBTK at hp
  dsimp only at hp
  split_ifs at hp with h0
  · cases hp; exact ⟨rfl, Or.inl ⟨h0, rfl⟩⟩
  · obtain ⟨rss, hrss, hr⟩ := Option.map_eq_some_iff.mp hp
    cases hr
    exact ⟨rfl, Or.inr ⟨h0, rss, hrss, rfl⟩⟩

omit [CharZero K₀] [CharZero K] in
/-- The instance at `tp = C η₀` (ADR 0059's statement). -/
theorem logPartBK_shapeR (η₀ : K) (a B d R : Poly K)
    (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))
    (hp : logPartBK ι fp η₀ a B d R = some (logs, roots)) (Rm : Poly K₀)
    (hRm : fp.read R = some Rm) :
    logs = (fp.roots (fp.sqfree Rm)).map (logOfRootK ι a B d) ∧
    (((CompPoly.CPolynomial.divR (fp.sqfree Rm) (linK (fp.roots (fp.sqfree Rm)))).natDegree = 0 ∧
        roots = []) ∨
      (CompPoly.CPolynomial.divR (fp.sqfree Rm) (linK (fp.roots (fp.sqfree Rm)))).natDegree ≠ 0 ∧
        ∃ rss, (factorsOfK (CompPoly.CPolynomial.divR (fp.sqfree Rm) (linK (fp.roots (fp.sqfree Rm))))
          (fp.factors (CompPoly.CPolynomial.divR (fp.sqfree Rm) (linK (fp.roots (fp.sqfree Rm)))))).mapM
            (fun Ri => rootSumsBK ι fp η₀ a B d Ri.natDegree Ri) = some rss ∧
          roots = rss.flatten) := by
  rw [Risch.S2b.logPartBK_eq_T] at hp
  have := logPartBTK_shapeR (CompPoly.CPolynomial.C η₀) a B d R logs roots hp Rm hRm
  rwa [← Risch.S2b.rootSumsBK_eq_T' ι fp η₀ a B d] at this

/-- **The log part's root sums pass `rootOkC`, and its logs are the explicit roots' ones**
(`logPartBK_roots_okK` with explicit roots). -/
theorem logPartBTK_roots_okR (h : DynLikeR ι fp) (tp : Poly K) (f : Frac K)
    (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))
    (hp : logPartBTK ι fp tp (Risch.Exp.xI tp f).1 (Risch.Exp.xI tp f).2.1 (Risch.Exp.xI tp f).2.2.1
      (Risch.Exp.xI tp f).2.2.2 = some (logs, roots)) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    (∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0) ∧
      ∀ r ∈ roots, rootOkC ((Frac.C : K →+* Frac K).comp ι) r = true := by
  have hRm' : (fp.read (Risch.Exp.xI tp f).2.2.2).isSome := by
    unfold logPartBTK at hp
    cases hr : fp.read (Risch.Exp.xI tp f).2.2.2 with
    | none => rw [hr] at hp; cases hp
    | some _ => rfl
  obtain ⟨Rm, hRm⟩ := Option.isSome_iff_exists.mp hRm'
  obtain ⟨-, -, -, hrm, hrsq, hr0, -, hdeg⟩ := logPart_dataTR h tp f Rm hRm
  obtain ⟨hrm', hrsq', hr0', heq⟩ := restK_spec (fp.sqfree Rm) hrm hrsq (fp.roots (fp.sqfree Rm))
    (h.roots_nodup _) fun r hr => h.roots_sound _ r hr
  obtain ⟨hlogs, hsh⟩ := logPartBTK_shapeR tp _ _ _ _ logs roots hp Rm hRm
  have hd0 : (Risch.Exp.xI tp f).2.2.1 ≠ 0 := fun h0 => by
    have := Risch.Exp.xI_den_monic tp f
    rw [h0, CompPoly.CPolynomial.leadingCoeff_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.leadingCoeff_zero] at this
    exact zero_ne_one this
  refine ⟨by rw [hlogs]; exact logs_ne_zero h _ _ _ hd0 _, ?_⟩
  rcases hsh with ⟨-, rfl⟩ | ⟨h0, rss, hrss, rfl⟩
  · intro r hr; cases hr
  · intro r hr
    set rest := CompPoly.CPolynomial.divR (fp.sqfree Rm) (linK (fp.roots (fp.sqfree Rm)))
    obtain ⟨l, hl, hrl⟩ := List.mem_flatten.mp hr
    obtain ⟨Ri, hRi, hRil⟩ := List.mem_of_mapM_eq_some _ _ rss hrss l hl
    have h1 : 1 ≤ rest.natDegree := by omega
    have hRq0 : CompPoly.CPolynomial.toPoly (fp.sqfree Rm) ≠ 0 := hrsq.ne_zero
    have hle : rest.natDegree ≤ (fp.sqfree Rm).natDegree := by
      rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly (fp.sqfree Rm)]
      exact Polynomial.natDegree_le_of_dvd ⟨CompPoly.CPolynomial.toPoly (linK (fp.roots (fp.sqfree Rm))),
        by rw [← CompPoly.CPolynomial.toPoly_mul, mul_comm, heq]⟩ hRq0
    obtain ⟨hall, -⟩ := factorsOf_specK _ hrm' h1 (fp.factors rest)
    obtain ⟨hRim, hRi1⟩ := hall Ri hRi
    have hdvd := factorsOfK_dvd _ hrm' h1 _ Ri hRi
    have hRi0 : Ri.eval 0 ≠ 0 := fun h0 => hr0' hr0 (by
      obtain ⟨c, hc⟩ := hdvd
      rw [CompPoly.CPolynomial.eval_toPoly] at h0 ⊢
      rw [hc, Polynomial.eval_mul, h0, zero_mul])
    exact rootSumsBT_rootOkK tp _ _ _ (Risch.Exp.xI_den_monic tp f) (hdeg (by omega)) _ Ri hRim hRi1
      hRi0 (hrsq'.squarefree_of_dvd hdvd) l hRil r hrl

/-- The instance at `tp = C η₀` (ADR 0059's statement). -/
theorem logPartBK_roots_okR (h : DynLikeR ι fp) (η₀ : K) (f : Frac K)
    (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))
    (hp : logPartBK ι fp η₀ (logInputs η₀ f).1 (logInputs η₀ f).2.1 (logInputs η₀ f).2.2.1
      (logInputs η₀ f).2.2.2 = some (logs, roots)) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    (∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0) ∧
      ∀ r ∈ roots, rootOkC ((Frac.C : K →+* Frac K).comp ι) r = true := by
  rw [Risch.S2b.logPartBK_eq_T] at hp
  exact logPartBTK_roots_okR h (CompPoly.CPolynomial.C η₀) f logs roots hp

end LogPartR

section RemPolyR

attribute [local instance] dumToRat genFastRes
open Risch.Run Polynomial

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
variable {ι : K₀ →+* K} {fp : FactorProducer K₀ K}
variable {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k]

local notation "𝒟" η => Differential.implicitDeriv η

omit [DecidableEq K₀] [CharZero K₀] [CharZero K] [CharZero k] in
/-- **An explicit root's log contributes the Rothstein–Trager term at `c`** in the model
(`psiF_logTerm` over `K₀`, derivation `tp`). -/
theorem psiF_logTermTK (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (tp : Poly K) (a B d : Poly K)
    (hB : pm φ B = (𝒟 (pm φ tp)) (pm φ d)) (c : K₀) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    psiF φ (Frac.C (ι c) * ((logOfRootK ι a B d c).2′ / (logOfRootK ι a B d c).2)) =
      rtTerm (pm φ tp) (pm φ a) (pm φ d) (φ (ι c)) := by
  let _ : Differential (Frac K) := ⟨Frac.derivation tp⟩
  generalize hu : (logOfRootK ι a B d c).2 = u
  have e : psiF φ (u′) = monomialDerivation (algebraMap k[X] (RatFunc k) (pm φ tp)) (psiF φ u) :=
    Risch.Exp.psiF_derivT φ hD tp u
  rw [map_mul, map_div₀, e, ← hu, psiF_C]
  simp only [logOfRootK, psiF_mk, rm_ofPoly]
  rw [pm_gcdU, pm_sub, pm_mul, pm_C, hB, rtTerm]
  rfl

omit [DecidableEq K₀] [CharZero K₀] [CharZero K] [CharZero k] in
/-- The instance at `tp = C η₀` (ADR 0059's statement). -/
theorem psiF_logTermK (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K) (a B d : Poly K)
    (hB : pm φ B = (𝒟 (Polynomial.C (φ η₀))) (pm φ d)) (c : K₀) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    psiF φ (Frac.C (ι c) * ((logOfRootK ι a B d c).2′ / (logOfRootK ι a B d c).2)) =
      rtTerm (Polynomial.C (φ η₀)) (pm φ a) (pm φ d) (φ (ι c)) := by
  have := psiF_logTermTK (ι := ι) φ hD (CompPoly.CPolynomial.C η₀) a B d (by rw [pm_C]; exact hB) c
  rwa [pm_C] at this

/-- **The remainder after the log part, less Hermite's reduced part, is a polynomial** in the model,
for the derivation `tp` (`remK_mem_range_genR` without its last step): the Rothstein–Trager sum over
the roots of `Rq` (explicit roots' logs and the factor loop's root sums) covers every pole of
`a/d`. The log stage adds the reduced part by `reduced_mem_range`, the exp stage by its Laurent
bound. -/
theorem remTK_sub_mem_range_genR (h : DynLikeR ι fp) (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′)
    (hC : ConstantsAlgClosed k) (hιc : ∀ c, (φ (ι c))′ = 0) (tp : Poly K) (f : Frac K)
    (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))
    (hmon : 0 < (Risch.Exp.xI tp f).2.2.1.natDegree →
      monicConstB (Risch.Exp.xI tp f).2.2.2 = true)
    (hp : logPartBTK ι fp tp (Risch.Exp.xI tp f).1 (Risch.Exp.xI tp f).2.1
      (Risch.Exp.xI tp f).2.2.1 (Risch.Exp.xI tp f).2.2.2 = some (logs, roots)) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    psiF φ (f - (Frac.mk (RatFn.hermiteReduceM tp f.1).1)′ -
        (logs.map fun cu => Frac.C (ι cu.1) * (cu.2′ / cu.2)).sum -
        (roots.map (contribK ((Frac.C : K →+* Frac K).comp ι))).sum) -
      rm φ (RatFn.hermiteReduceM tp f.1).2.2 ∈ (algebraMap k[X] (RatFunc k)).range := by
  let _ : Differential (Frac K) := ⟨Frac.derivation tp⟩
  have : IsAlgClosed (Constants k) := hC
  set I := Risch.Exp.xI tp f with hIdef
  obtain ⟨-, hroots⟩ := logPartBTK_roots_okR h tp f logs roots hp
  have hRm' : (fp.read I.2.2.2).isSome := by
    unfold logPartBTK at hp
    cases hr : fp.read I.2.2.2 with
    | none => rw [hr] at hp; cases hp
    | some _ => rfl
  obtain ⟨Rm, hRm⟩ := Option.isSome_iff_exists.mp hRm'
  obtain ⟨-, -, hRP, hrm, hRqsq, -, hRmdvd, -⟩ := logPart_dataTR h tp f Rm hRm
  obtain ⟨hrestm, hrestsq, -, hheq⟩ := restK_spec (fp.sqfree Rm) hrm hRqsq (fp.roots (fp.sqfree Rm))
    (h.roots_nodup _) fun r hr => h.roots_sound _ r hr
  obtain ⟨hlogs, hsh⟩ := logPartBTK_shapeR tp _ _ _ _ logs roots hp Rm hRm
  set rest := CompPoly.CPolynomial.divR (fp.sqfree Rm) (linK (fp.roots (fp.sqfree Rm))) with hrestdef
  obtain ⟨hR0, -⟩ := Risch.Exp.xI_R_ne tp f
  obtain ⟨hf, -, -⟩ := hermiteReduceM_map φ hD tp f.1
  obtain ⟨hh, hdn, -, -⟩ := residueInputsX_spec φ hD tp f.1
  replace hdn : IsNormalPoly (pm φ tp) (pm φ I.2.2.1) := hdn
  replace hh : rm φ (RatFn.hermiteReduceM tp f.1).2.1 =
      algebraMap k[X] (RatFunc k) (pm φ (residueInputsX (RatFn.hermiteReduceM tp f.1).2.1).1) +
        algebraMap k[X] (RatFunc k) (pm φ I.1) / algebraMap k[X] (RatFunc k) (pm φ I.2.2.1) := hh
  have hB : pm φ I.2.1 = (𝒟 (pm φ tp)) (pm φ I.2.2.1) := pm_polyDM φ hD tp _
  have hRqP0 : CompPoly.CPolynomial.toPoly (fp.sqfree Rm) ≠ 0 := hRqsq.ne_zero
  set κc := constMapK φ ι hιc with hκcdef
  -- the model's sums
  set F : k → RatFunc k := rtTerm (pm φ tp) (pm φ I.1) (pm φ I.2.2.1) with hF
  set rootsC : K₀[X] → Finset (Constants k) := fun P => (P.map κc).roots.toFinset with hrootsC
  have eroots : (roots.map fun r => psiF φ (contribK ((Frac.C : K →+* Frac K).comp ι) r)).sum =
        (roots.map fun r => ∑ γ ∈ rootsC (CompPoly.CPolynomial.toPoly r.R), F (γ : k)).sum ∧
      (roots.map fun r => CompPoly.CPolynomial.toPoly r.R).prod =
        CompPoly.CPolynomial.toPoly rest := by
    rcases hsh with ⟨h0, rfl⟩ | ⟨h0, rss, hrss, rfl⟩
    · refine ⟨rfl, ?_⟩
      have hm : (CompPoly.CPolynomial.toPoly rest).Monic := by
        rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hrestm
      exact (Polynomial.eq_one_of_monic_natDegree_zero hm
        (by rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact h0)).symm
    · obtain ⟨hFm, hFprod⟩ := factorsOf_specK rest hrestm
        (Nat.one_le_iff_ne_zero.mpr h0) (fp.factors rest)
      obtain ⟨hp', hl⟩ := mapM_rootSumsBT_specK tp _ _ _ _ rss (fun Ri hRi => (hFm Ri hRi).1) hrss
      refine ⟨?_, ?_⟩
      · congr 1
        refine List.map_congr_left fun r hr => ?_
        obtain ⟨fuel, R', rs, hrs, hrr⟩ := hl r hr
        exact psiF_contribTK_leaf φ hD hC hιc tp _ _ _ hB fuel R' rs hrs r hrr (hroots r hr)
      · have := congrArg CompPoly.CPolynomial.toPoly (hp'.trans hFprod)
        rw [toPoly_list_prodK, List.map_map] at this
        exact this
  -- the covering set
  set S : Finset k := (rootsC (CompPoly.CPolynomial.toPoly (fp.sqfree Rm))).image Subtype.val
    with hS
  have elogs : (logs.map fun cu => psiF φ (Frac.C (ι cu.1) * (cu.2′ / cu.2))).sum =
      ((fp.roots (fp.sqfree Rm)).map fun c => F (φ (ι c))).sum := by
    rw [hlogs, List.map_map]
    congr 1
    exact List.map_congr_left fun c _ => psiF_logTermTK φ hD tp _ _ _ hB c
  have hsplit : ∑ c ∈ S, F c = ((fp.roots (fp.sqfree Rm)).map fun c => F (φ (ι c))).sum +
      (roots.map fun r => ∑ γ ∈ rootsC (CompPoly.CPolynomial.toPoly r.R), F (γ : k)).sum := by
    rw [hS, Finset.sum_image (fun x _ y _ hxy => Subtype.val_injective hxy)]
    have hPs : ((fp.roots (fp.sqfree Rm)).map (fun c => Polynomial.X - Polynomial.C c) ++
        roots.map (fun r : RootSumC K₀ (Frac K) => CompPoly.CPolynomial.toPoly r.R)).prod =
          CompPoly.CPolynomial.toPoly (fp.sqfree Rm) := by
      rw [List.prod_append, ← toPoly_linK, eroots.2, ← CompPoly.CPolynomial.toPoly_mul, hheq]
    have := sum_roots_prodK κc (fun γ => F (γ : k)) _ (hPs ▸ hRqsq)
    rw [hPs] at this
    simp only [hrootsC]
    rw [this, List.map_append, List.sum_append, List.map_map, List.map_map]
    refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun c _ => ?_)) rfl
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.roots_X_sub_C, Multiset.toFinset_singleton, Finset.sum_singleton]
    rfl
  -- every pole's residue is in `S`
  have hcov : ∀ q : k[X], Irreducible q → q ∣ pm φ I.2.2.1 →
      ∃ c ∈ S, q ∣ pm φ I.1 - Polynomial.C c * (𝒟 (pm φ tp)) (pm φ I.2.2.1) := by
    intro q hq hqd
    have hdpos : 0 < I.2.2.1.natDegree := by
      by_contra h0
      have hm : (pm φ I.2.2.1).Monic := by
        rw [Polynomial.Monic, leadingCoeff_pm, Risch.Exp.xI_den_monic, map_one]
      have h1 := Polynomial.eq_one_of_monic_natDegree_zero hm (by rw [natDegree_pm]; omega)
      rw [h1] at hqd
      exact hq.not_isUnit (isUnit_of_dvd_one hqd)
    have hmc := (monicConstB_iff _).mp (hmon hdpos)
    set M := monoRTResultant (pm φ tp) (pm φ I.1) (pm φ I.2.2.1) with hMdef
    have hM : pm φ I.2.2.2 = M := by
      rw [pm, (Risch.Exp.xI_res tp f).1, monoRTResultant_map φ φ.injective hD]
      rfl
    have hMc : MonicConstCoeffs M := by
      rw [← hM]; exact (monicConstCoeffs_map_iff φ φ.injective hD _).mpr hmc
    have hM0 : M ≠ 0 := by
      rw [← hM, Ne, pm_eq_zero_iff]; exact hR0
    obtain ⟨QC, -, hQC⟩ := exists_monic_lift hMc hM0
    obtain ⟨c, hc, hcq⟩ := exists_root_dvd (η := pm φ tp)
      (a := pm φ I.1) (d := pm φ I.2.2.1) hC hdn hM0 hQC hq hqd
    refine ⟨(c : k), Finset.mem_image.mpr ⟨c, ?_, rfl⟩, hcq⟩
    have hQ : QC = (CompPoly.CPolynomial.toPoly Rm).map κc := by
      apply Polynomial.map_injective (Constants k).subtype Subtype.val_injective
      rw [← hQC, Polynomial.map_map, constMapK_val, ← Polynomial.map_map, hRP,
        Polynomial.map_mul, Polynomial.map_C, ← hM, pm,
        Polynomial.leadingCoeff_map_of_injective φ.injective,
        ← CompPoly.CPolynomial.leadingCoeff_toPoly, map_inv₀ φ]
    have hcR : ((CompPoly.CPolynomial.toPoly Rm).map κc).IsRoot c :=
      (Polynomial.mem_roots'.mp (hQ ▸ hc)).2
    have hRqc : ((CompPoly.CPolynomial.toPoly (fp.sqfree Rm)).map κc).IsRoot c := by
      obtain ⟨w, hw⟩ := hRmdvd
      have h1 : (((CompPoly.CPolynomial.toPoly (fp.sqfree Rm)).map κc) ^ Rm.natDegree).IsRoot c := by
        rw [← Polynomial.map_pow, hw, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul,
          hcR.eq_zero, zero_mul]
      by_contra hne
      exact pow_ne_zero _ hne (by rw [Polynomial.IsRoot, Polynomial.eval_pow] at h1; exact h1)
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (Polynomial.map_ne_zero hRqP0)).mpr hRqc)
  -- assemble
  have hRT := rothsteinTrager_sum_normalize (pm φ tp) hdn S hcov
  have e0 : psiF φ (f - (Frac.mk (RatFn.hermiteReduceM tp f.1).1)′ -
        (logs.map fun cu => Frac.C (ι cu.1) * (cu.2′ / cu.2)).sum -
        (roots.map (contribK ((Frac.C : K →+* Frac K).comp ι))).sum) = psiF φ f -
      monomialDerivation (algebraMap k[X] (RatFunc k) (pm φ tp)) (rm φ (RatFn.hermiteReduceM tp f.1).1) -
      (logs.map fun cu => psiF φ (Frac.C (ι cu.1) * (cu.2′ / cu.2))).sum -
      (roots.map fun r => psiF φ (contribK ((Frac.C : K →+* Frac K).comp ι) r)).sum := by
    simp only [map_sub, map_list_sum, List.map_map]
    rw [show (Frac.mk (RatFn.hermiteReduceM tp f.1).1)′ =
      Frac.derivation tp (Frac.mk (RatFn.hermiteReduceM tp f.1).1) from rfl,
      Risch.Exp.psiF_derivT φ hD tp, psiF_mk]
    rfl
  rw [e0, elogs, eroots.1, psiF_apply, hf, hh]
  have key : monomialDerivation (algebraMap k[X] (RatFunc k) (pm φ tp))
        (rm φ (RatFn.hermiteReduceM tp f.1).1) +
      (algebraMap k[X] (RatFunc k) (pm φ (residueInputsX (RatFn.hermiteReduceM tp f.1).2.1).1) +
        algebraMap k[X] (RatFunc k) (pm φ I.1) / algebraMap k[X] (RatFunc k) (pm φ I.2.2.1)) +
      rm φ (RatFn.hermiteReduceM tp f.1).2.2 -
      monomialDerivation (algebraMap k[X] (RatFunc k) (pm φ tp))
        (rm φ (RatFn.hermiteReduceM tp f.1).1) -
      ((fp.roots (fp.sqfree Rm)).map fun c => F (φ (ι c))).sum -
      (roots.map fun r => ∑ γ ∈ rootsC (CompPoly.CPolynomial.toPoly r.R), F (γ : k)).sum -
      rm φ (RatFn.hermiteReduceM tp f.1).2.2 =
      algebraMap k[X] (RatFunc k) (pm φ (residueInputsX (RatFn.hermiteReduceM tp f.1).2.1).1) +
        (algebraMap k[X] (RatFunc k) (pm φ I.1) / algebraMap k[X] (RatFunc k) (pm φ I.2.2.1) -
          ∑ c ∈ S, F c) := by
    rw [hsplit]; ring
  rw [key]
  exact add_mem ⟨_, rfl⟩ hRT

/-- The instance at `tp = C η₀`, with Hermite's reduced part (ADR 0059's statement). -/
theorem remK_mem_range_genR (h : DynLikeR ι fp) (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′)
    (hC : ConstantsAlgClosed k) (hιc : ∀ c, (φ (ι c))′ = 0) (η₀ : K)
    (hnc : ModelNoNewConstants (Polynomial.C (φ η₀))) (f : Frac K)
    (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))
    (hmon : 0 < (logInputs η₀ f).2.2.1.natDegree → monicConstB (logInputs η₀ f).2.2.2 = true)
    (hp : logPartBK ι fp η₀ (logInputs η₀ f).1 (logInputs η₀ f).2.1 (logInputs η₀ f).2.2.1
      (logInputs η₀ f).2.2.2 = some (logs, roots)) :
    psiF φ (remK ι η₀ f (Frac.mk (RatFn.hermiteReduceM (CompPoly.CPolynomial.C η₀) f.1).1) logs
      roots) ∈ (algebraMap k[X] (RatFunc k)).range := by
  let _ : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  have hs := remTK_sub_mem_range_genR h φ hD hC hιc (CompPoly.CPolynomial.C η₀) f logs roots hmon
    (by rwa [Risch.S2b.logPartBK_eq_T] at hp)
  obtain ⟨-, -, hred⟩ := hermiteReduceM_map φ hD (CompPoly.CPolynomial.C η₀) f.1
  rw [pm_C] at hred
  have := add_mem hs (reduced_mem_range (φ η₀) hnc _ hred)
  rw [sub_add_cancel] at this
  exact this

end RemPolyR

section StageR

attribute [local instance] dumToRat genFastRes
open Risch.Run

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

omit [CharZero K₀] in
/-- The fast log part's logs are the explicit roots' ones, nonzero. -/
theorem logPartFTK_logs_neR {ι : K₀ →+* K} {fp : FactorProducer K₀ K} [Differential K]
    (h : DynLikeR ι fp) (tp : Poly K) (f : Frac K)
    (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))
    (hL : logPartFTK ι fp tp (Risch.Exp.xI tp f).1 (Risch.Exp.xI tp f).2.1 (Risch.Exp.xI tp f).2.2.1
      (Risch.Exp.xI tp f).2.2.2 = some (logs, roots)) : ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  have hd0 : (Risch.Exp.xI tp f).2.2.1 ≠ 0 := fun h0 => by
    have := Risch.Exp.xI_den_monic tp f
    rw [h0, CompPoly.CPolynomial.leadingCoeff_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.leadingCoeff_zero] at this
    exact zero_ne_one this
  unfold logPartFTK at hL
  cases hr : fp.read (Risch.Exp.xI tp f).2.2.2 with
  | none => rw [hr] at hL; cases hL
  | some Rm =>
    rw [hr, Option.bind_some] at hL
    unfold logPartBodyFTK at hL
    dsimp only at hL
    split_ifs at hL
    · cases hL; exact logs_ne_zero h _ _ _ hd0 _
    · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hL
      cases he; exact logs_ne_zero h _ _ _ hd0 _

omit [CharZero K₀] in
/-- The instance at `tp = C η₀` (ADR 0059's statement). -/
theorem logPartFK_logs_neR {ι : K₀ →+* K} {fp : FactorProducer K₀ K} [Differential K]
    (h : DynLikeR ι fp) (η₀ : K) (f : Frac K)
    (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))
    (hL : logPartFK ι fp η₀ (logInputs η₀ f).1 (logInputs η₀ f).2.1 (logInputs η₀ f).2.2.1
      (logInputs η₀ f).2.2.2 = some (logs, roots)) : ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  rw [Risch.S2b.logPartFK_eq_T] at hL
  exact logPartFTK_logs_neR h (CompPoly.CPolynomial.C η₀) f logs roots hL

/-- **R-S16 (totality with explicit roots).** As `logStageK_ok_gen` (ADR 0039), for a producer
with sound, duplicate-free, nonzero explicit roots (`DynLikeR`): `logStageK` answers `no`, or an
`ok` that passes the run's check, whose logs have nonzero coefficients and arguments. -/
theorem logStageK_ok_genR {ι : K₀ →+* K} {fp : FactorProducer K₀ K} [Differential K]
    (h : DynLikeR ι fp)
    (hrat : ∀ R : Poly K₀, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 →
      G ∣ CompPoly.CPolynomial.mapRingHom ι R → ∃ Gq : Poly K₀, G = CompPoly.CPolynomial.mapRingHom ι Gq)
    (hreadM : ∀ R : Poly K, R ≠ 0 → monicConstB R = true → (fp.read R).isSome)
    {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k]
    (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (hC : ConstantsAlgClosed k)
    (hιc : ∀ c, (φ (ι c))′ = 0) (η₀ : K) (hnc : ModelNoNewConstants (Polynomial.C (φ η₀)))
    (f : Frac K) :
    logStageK ι fp η₀ f = .no ∨
      ∃ v₀ logs roots p, logStageK ι fp η₀ f = .ok v₀ logs roots ∧
        checkOkK ι η₀ f v₀ logs roots = some p ∧ ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  unfold logStageK
  simp only
  rw [logInputsK_hermite]
  split_ifs with hres
  · exact Or.inl rfl
  right
  have hmon : 0 < (logInputs η₀ f).2.2.1.natDegree →
      monicConstB (logInputs η₀ f).2.2.2 = true := fun hd => by
    by_contra hm
    exact hres ⟨hd, by simpa using hm⟩
  split
  · rename_i r hF
    obtain ⟨logs, roots, p, hL, hp, rfl⟩ := logStageFastK_some η₀ f _ _ r hF
    exact ⟨_, logs, roots, p, rfl, hp, logPartFK_logs_neR h η₀ f logs roots hL⟩
  unfold logStageTailK
  obtain ⟨⟨logs, roots⟩, hp⟩ :=
    Option.isSome_iff_exists.mp (logPartBK_isSomeR h hrat hreadM η₀ f hmon)
  rw [hp]
  simp only
  obtain ⟨hlogs, hok⟩ := logPartBK_roots_okR h η₀ f logs roots hp
  have hrem := remK_mem_range_genR h φ hD hC hιc η₀ hnc f logs roots hmon hp
  obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.mp (ippEntryX_isSome φ _ hrem)
  have hchk : checkOkK ι η₀ f (Frac.mk (RatFn.hermiteReduceM (CompPoly.CPolynomial.C η₀) f.1).1)
      logs roots = some p := by
    unfold checkOkK
    rw [ite_eq_left (by simpa [List.all_eq_true] using hok)]
    exact hp'
  rw [hchk]
  exact ⟨_, logs, roots, p, rfl, hchk, hlogs⟩

end StageR

end Risch.Roots
