import Risch.AlgC.M2.RB.PlaceOverK
import Risch.GC.C5c.Defs
import Risch.GC.R2Accept

/-!
# ADR 0065 C6-7de-E5′: a constant-field extension preserves degree (`deg_divBCK`)

For `ι : K →+* K′` (`K′` finite over ℚ) and `C′ = curveMap ι C`, every place `Q` of `C` satisfies
`Σ_{Q′ | Q} e(Q′|Q)·[κ(Q′) : K′] = [κ(Q) : K]`, so `deg_{K′} (divBCK D) = deg_K D`.

* `finrank_polyBC`: `K′[X] ≅ K[X] ⊗_K K′`, so `[K′[X] : K[X]] = [K′ : K]`;
* `finrank_FF_bc`: `[FF D′ : FF D] = [K′ : K]` along any `ψ` extending `ratBCK ι` (equal `y`-degrees);
* `sum_ram_finrank`: Mathlib's fundamental identity (`Ideal.sum_ramification_inertia_eq_finrank`) for
  `OC D → OC D′`, with `f(q|P)·[κ(P):K] = [κ(q):K] = [K′:K]·[κ(q):K′]`;
* `val_ramIdx`, `mem_primesOver_of_val`: Mathlib's primes over `P` and ramification index are the places of
  `divBCK`'s `LiesOverK` and its index;
* `sum_over_inl`, `sum_over_inr`: the identity per place of `C` (finite: `bcMapK`; infinite: `bcMapInfK` on the
  charts at infinity);
* **`deg_divBCK`** (C6-7de-E5′, signed statement).
-/

open Polynomial CompPoly Risch.GC IsDedekindDomain Risch.AlgC.M2

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

section PolyBC

variable {K K' : Type} [Field K] [Field K'] (ι : K →+* K')

/-- `K'[X] ≅ K[X] ⊗_K K'` as `K[X]`-modules (through `ι`). -/
lemma polyBC_equiv :
    letI := ι.toAlgebra
    letI : Algebra K[X] K'[X] := (mapRingHom ι).toAlgebra
    Nonempty (K'[X] ≃ₗ[K[X]] TensorProduct K K[X] K') := by
  let _ := ι.toAlgebra
  let _ : Algebra K[X] K'[X] := (mapRingHom ι).toAlgebra
  let e : K'[X] ≃ₐ[K] TensorProduct K K[X] K' :=
    (polyEquivTensor K K').trans (Algebra.TensorProduct.comm K K' K[X])
  have hX : e X = (X : K[X]) ⊗ₜ[K] (1 : K') := by
    simp [e, polyEquivTensor_apply]
  have he : ∀ p : K[X], e (p.map ι) = p ⊗ₜ[K] (1 : K') := by
    intro p
    have h := Polynomial.algHom_ext (f := e.toAlgHom.comp (Polynomial.mapAlgHom (Algebra.ofId K K')))
      (g := Algebra.TensorProduct.includeLeft) (by simpa using hX)
    have := congrArg (fun f => f p) h
    simp only [AlgHom.comp_apply, Polynomial.coe_mapAlgHom,
      Algebra.TensorProduct.includeLeft_apply] at this
    exact this
  let L : K'[X] ≃ₗ[K[X]] TensorProduct K K[X] K' :=
    { e.toLinearEquiv with
      map_smul' := fun p q => by
        show e (algebraMap K[X] K'[X] p * q) = p • e q
        rw [map_mul, RingHom.algebraMap_toAlgebra, coe_mapRingHom, he]
        induction e q using TensorProduct.inductionOn with
        | tmul a b => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul]
        | add x y hx hy => rw [mul_add, smul_add, hx, hy] }
  exact ⟨L⟩

/-- `K'[X]` over `K[X]` (through `ι`) has rank `[K' : K]`. -/
lemma finrank_polyBC :
    letI := ι.toAlgebra
    letI : Algebra K[X] K'[X] := (mapRingHom ι).toAlgebra
    Module.finrank K[X] K'[X] = Module.finrank K K' := by
  let _ := ι.toAlgebra
  let _ : Algebra K[X] K'[X] := (mapRingHom ι).toAlgebra
  obtain ⟨L⟩ := polyBC_equiv ι
  rw [L.finrank_eq, Module.finrank_baseChange]

lemma finite_polyBC :
    letI := ι.toAlgebra
    letI : Algebra K[X] K'[X] := (mapRingHom ι).toAlgebra
    FiniteDimensional K K' → Module.Finite K[X] K'[X] := by
  let _ := ι.toAlgebra
  let _ : Algebra K[X] K'[X] := (mapRingHom ι).toAlgebra
  intro _
  obtain ⟨L⟩ := polyBC_equiv ι
  exact Module.Finite.equiv L.symm

end PolyBC

section Gen

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
  (ι : K →+* K') (D : Curve K) [Fact (Irreducible D.toPolyK)] (D' : Curve K') [Fact (Irreducible D'.toPolyK)]
  (ψ : FF D →+* FF D')
  (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF D) r) = algebraMap (RatFunc K') (FF D') (ratBCK ι r))

include hψ in
/-- `[FF D' : FF D] = [K' : K]` along `ψ`, when both curves have the same degree in `y`. -/
lemma finrank_FF_bc (hN : Module.finrank (RatFunc K') (FF D') = Module.finrank (RatFunc K) (FF D))
    (hpos : 0 < Module.finrank (RatFunc K) (FF D)) :
    letI := ψ.toAlgebra
    letI := ι.toAlgebra
    Module.finrank (FF D) (FF D') = Module.finrank K K' := by
  let _ := ψ.toAlgebra
  let _ := ι.toAlgebra
  let _ : Algebra (RatFunc K) (RatFunc K') := (ratBCK ι).toAlgebra
  have : IsScalarTower (RatFunc K) (FF D) (FF D') :=
    IsScalarTower.of_algebraMap_eq (fun r => (hψ r).symm)
  have h1 := Module.finrank_mul_finrank (RatFunc K) (FF D) (FF D')
  have h2 := Module.finrank_mul_finrank (RatFunc K) (RatFunc K') (FF D')
  have h3 : Module.finrank (RatFunc K) (RatFunc K') = Module.finrank K K' := by
    let _ : Algebra K[X] K'[X] := (mapRingHom ι).toAlgebra
    have : IsScalarTower K[X] K'[X] (RatFunc K') := by infer_instance
    have : IsScalarTower K[X] (RatFunc K) (RatFunc K') := IsScalarTower.of_algebraMap_eq (fun p => by
      change _ = ratBCK ι _
      rw [ratBCK_algebraMap]
      rw [IsScalarTower.algebraMap_apply K[X] K'[X] (RatFunc K')]; rfl)
    have : IsScalarTower K[X] K'[X] (RatFunc K') := by infer_instance
    rw [IsFractionRing.finrank_eq K[X] (RatFunc K) K'[X] (RatFunc K')]
    exact finrank_polyBC ι
  rw [← h1, h3, hN, mul_comm] at h2
  exact (Nat.eq_of_mul_eq_mul_left hpos h2).symm

include hψ in
lemma psi_const (c : K) : ψ (algebraMap K (FF D) c) = algebraMap K' (FF D') (ι c) := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) (FF D), hψ,
    IsScalarTower.algebraMap_apply K' (RatFunc K') (FF D')]
  congr 1
  rw [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_eq_C, ratBCK_C]

set_option maxHeartbeats 400000 in
include hψ in
/-- **The fundamental identity along `ψ`.** For a finite place `P` of `D`:
`Σ_{q | P} e(q|P)·[κ(q) : K'] = [κ(P) : K]`. -/
theorem sum_ram_finrank [FiniteDimensional ℚ K']
    (hN : Module.finrank (RatFunc K') (FF D') = Module.finrank (RatFunc K) (FF D))
    (hpos : 0 < Module.finrank (RatFunc K) (FF D)) (P : HeightOneSpectrum (Risch.GC.K.OC D)) :
    letI := (un_psiOK ι D D' ψ (un_comp_eqK ι D D' ψ hψ)).toAlgebra
    ∑ q ∈ IsDedekindDomain.primesOverFinset P.asIdeal (Risch.GC.K.OC D'),
        q.ramificationIdx (Risch.GC.K.OC D) * Module.finrank K' (Risch.GC.K.OC D' ⧸ q) =
      Module.finrank K (Risch.GC.K.OC D ⧸ P.asIdeal) := by
  have hcomp := un_comp_eqK ι D D' ψ hψ
  let ψO := un_psiOK ι D D' ψ hcomp
  let _ := ψO.toAlgebra
  let _ := ψ.toAlgebra
  have : IsScalarTower (Risch.GC.K.OC D) (Risch.GC.K.OC D') (FF D') :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hfr : Module.finrank (FF D) (FF D') = Module.finrank (Risch.GC.K.OC D) (Risch.GC.K.OC D') :=
    IsFractionRing.finrank_eq (Risch.GC.K.OC D) (FF D) (Risch.GC.K.OC D') (FF D')
  let _ := ι.toAlgebra
  have : IsScalarTower ℚ K K' := IsScalarTower.of_algebraMap_eq (fun q => (map_ratCast ι q).symm)
  have : FiniteDimensional K K' := Module.Finite.of_restrictScalars_finite ℚ K K'
  let _ : Algebra K[X] K'[X] := (mapRingHom ι).toAlgebra
  have : Module.Finite K[X] K'[X] := finite_polyBC ι this
  have : Module.Finite K[X] (Risch.GC.K.OC D') := Module.Finite.trans K'[X] (Risch.GC.K.OC D')
  have : IsScalarTower K[X] (Risch.GC.K.OC D) (Risch.GC.K.OC D') :=
    IsScalarTower.of_algebraMap_eq (fun p => Subtype.ext (by
      have := congrArg (fun f => f p) hcomp
      simp only [RingHom.comp_apply, coe_mapRingHom] at this
      exact this))
  have : Module.Finite (Risch.GC.K.OC D) (Risch.GC.K.OC D') :=
    Module.Finite.of_restrictScalars_finite K[X] _ _
  have hinj : Function.Injective ψO := by
    intro a b h
    have := congrArg (fun x : Risch.GC.K.OC D' => (x : FF D')) h
    exact Subtype.ext (ψ.injective this)
  have : Module.IsTorsionFree (Risch.GC.K.OC D) (Risch.GC.K.OC D') :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : FaithfulSMul (Risch.GC.K.OC D) (Risch.GC.K.OC D') :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hP0 : P.asIdeal ≠ ⊥ := P.ne_bot
  have : P.asIdeal.IsMaximal := P.isMaximal
  have hset : (IsDedekindDomain.primesOverFinset P.asIdeal (Risch.GC.K.OC D') : Set _) =
      P.asIdeal.primesOver (Risch.GC.K.OC D') := IsDedekindDomain.coe_primesOverFinset hP0 _
  let _ : Fintype (P.asIdeal.primesOver (Risch.GC.K.OC D')) :=
    Set.Finite.fintype (hset ▸ Finset.finite_toSet _)
  have key := Ideal.sum_ramification_inertia_eq_finrank P.asIdeal (Risch.GC.K.OC D')
  rw [← hfr, finrank_FF_bc ι D D' ψ hψ hN hpos,
    ← Finset.sum_subtype (IsDedekindDomain.primesOverFinset P.asIdeal (Risch.GC.K.OC D'))
      (fun q => IsDedekindDomain.mem_primesOverFinset_iff hP0 _)
      (fun q => q.ramificationIdx (Risch.GC.K.OC D) * q.inertiaDeg (Risch.GC.K.OC D))] at key
  have hd : 0 < Module.finrank K K' := Module.finrank_pos
  have hc : ∀ c : K, algebraMap K (Risch.GC.K.OC D') c = ψO (algebraMap K (Risch.GC.K.OC D) c) :=
    fun c => Subtype.ext (by
      change _ = ψ (algebraMap K (FF D) c)
      rw [psi_const ι D D' ψ hψ]
      change _ = algebraMap K' (FF D') (algebraMap K K' c)
      rw [← IsScalarTower.algebraMap_apply K K' (FF D')]
      rfl)
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [Finset.mul_sum]
  have per : ∀ q ∈ IsDedekindDomain.primesOverFinset P.asIdeal (Risch.GC.K.OC D'),
      Module.finrank K K' * (q.ramificationIdx (Risch.GC.K.OC D) *
        Module.finrank K' (Risch.GC.K.OC D' ⧸ q)) =
      q.ramificationIdx (Risch.GC.K.OC D) * q.inertiaDeg (Risch.GC.K.OC D) *
        Module.finrank K (Risch.GC.K.OC D ⧸ P.asIdeal) := by
    intro q hq
    have hq' := (IsDedekindDomain.mem_primesOverFinset_iff hP0 _).1 hq
    have : q.IsPrime := hq'.1
    have : q.LiesOver P.asIdeal := hq'.2
    have hq0 : q ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hP0 hq'
    have : q.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hq0
    have : IsScalarTower K (Risch.GC.K.OC D ⧸ P.asIdeal) (Risch.GC.K.OC D' ⧸ q) :=
      IsScalarTower.of_algebraMap_eq (fun c => by
        rw [IsScalarTower.algebraMap_apply K (Risch.GC.K.OC D) (Risch.GC.K.OC D ⧸ P.asIdeal),
          IsScalarTower.algebraMap_apply K (Risch.GC.K.OC D') (Risch.GC.K.OC D' ⧸ q), hc]
        rfl)
    have t1 := Module.finrank_mul_finrank K K' (Risch.GC.K.OC D' ⧸ q)
    let _ := Ideal.Quotient.field P.asIdeal
    let _ := Ideal.Quotient.field q
    rw [Ideal.inertiaDeg_eq_of_isMaximal P.asIdeal q]
    have t2 := Module.finrank_mul_finrank K (Risch.GC.K.OC D ⧸ P.asIdeal) (Risch.GC.K.OC D' ⧸ q)
    rw [← t2] at t1
    rw [Nat.mul_left_comm, t1, Nat.mul_assoc, Nat.mul_comm (Module.finrank K _)]
  rw [Finset.sum_congr rfl per, ← Finset.sum_mul, key]

include hψ in
/-- A prime `q` of `OC D'` over `P`, as a place: its valuation along `ψ` is `P`'s to the power
`e(q|P)` (Mathlib's ramification index), and `e(q|P) ≥ 1`. -/
theorem val_ramIdx (hK' : Algebra.IsAlgebraic ℚ K') (P : HeightOneSpectrum (Risch.GC.K.OC D))
    (q : Ideal (Risch.GC.K.OC D'))
    (hq : letI := (un_psiOK ι D D' ψ (un_comp_eqK ι D D' ψ hψ)).toAlgebra
      q ∈ IsDedekindDomain.primesOverFinset P.asIdeal (Risch.GC.K.OC D')) :
    letI := (un_psiOK ι D D' ψ (un_comp_eqK ι D D' ψ hψ)).toAlgebra
    ∃ P' : HeightOneSpectrum (Risch.GC.K.OC D'), P'.asIdeal = q ∧ 1 ≤ q.ramificationIdx (Risch.GC.K.OC D) ∧
      ∀ z : FF D, P'.valuation (FF D') (ψ z) = P.valuation (FF D) z ^ q.ramificationIdx (Risch.GC.K.OC D) := by
  have hcomp := un_comp_eqK ι D D' ψ hψ
  let ψO := un_psiOK ι D D' ψ hcomp
  let _ := ψO.toAlgebra
  have hinj : Function.Injective ψO := by
    intro a b h
    have := congrArg (fun x : Risch.GC.K.OC D' => (x : FF D')) h
    exact Subtype.ext (ψ.injective this)
  have : Module.IsTorsionFree (Risch.GC.K.OC D) (Risch.GC.K.OC D') :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : FaithfulSMul (Risch.GC.K.OC D) (Risch.GC.K.OC D') :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hP0 : P.asIdeal ≠ ⊥ := P.ne_bot
  have : P.asIdeal.IsMaximal := P.isMaximal
  have hq' := (IsDedekindDomain.mem_primesOverFinset_iff hP0 _).1 hq
  have : q.IsPrime := hq'.1
  have : q.LiesOver P.asIdeal := hq'.2
  have hq0 : q ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hP0 hq'
  let P' : HeightOneSpectrum (Risch.GC.K.OC D') := ⟨q, ‹_›, hq0⟩
  obtain ⟨P₀, e, he, hmem, hval⟩ := exists_underK ι hK' D D' ψ hψ P'
  have hP₀ : P₀ = P := by
    refine HeightOneSpectrum.ext (Ideal.ext fun a => ?_)
    rw [hmem a, Ideal.over_def q P.asIdeal, Ideal.mem_comap]
    exact P'.valuation_lt_one_iff_mem (ψO a)
  rw [hP₀] at hval
  have hint : ∀ a : Risch.GC.K.OC D, P'.intValuation (ψO a) = P.intValuation a ^ e := fun a => by
    rw [← HeightOneSpectrum.valuation_of_algebraMap (K := FF D'),
      ← HeightOneSpectrum.valuation_of_algebraMap (K := FF D)]
    exact hval _
  have hmem1 : ∀ a ∈ P.asIdeal, P.intValuation a ≤ WithZero.exp (-1) := fun a ha => by
    have := (P.intValuation_le_pow_iff_mem a 1).2 (by rwa [pow_one])
    simpa using this
  have heq : q.ramificationIdx (Risch.GC.K.OC D) = e := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx P.asIdeal q hP0]
    apply Ideal.ramificationIdx'_spec
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap]
      apply (P'.intValuation_le_pow_iff_mem _ e).1
      change P'.intValuation (ψO a) ≤ _
      rw [hint]
      calc P.intValuation a ^ e ≤ WithZero.exp (-1) ^ e := pow_le_pow_left₀ zero_le (hmem1 a ha) e
        _ = WithZero.exp (-(e : ℤ)) := by rw [← WithZero.exp_nsmul]; simp
    · intro h
      obtain ⟨π, hπ⟩ := P.intValuation_exists_uniformizer
      have hπm : π ∈ P.asIdeal := by
        have := (P.intValuation_le_pow_iff_mem π 1).1 (by rw [hπ]; simp)
        simpa using this
      have := (P'.intValuation_le_pow_iff_mem _ (e + 1)).2 (h (Ideal.mem_map_of_mem _ hπm))
      change P'.intValuation (ψO π) ≤ _ at this
      rw [hint, hπ, ← WithZero.exp_nsmul, WithZero.exp_le_exp] at this
      simp at this
  rw [heq]
  exact ⟨P', rfl, he, hval⟩

include hψ in
/-- Conversely, a height-one prime of `OC D'` whose valuation along `ψ` is a power `e ≥ 1` of `P`'s
lies over `P`. -/
theorem mem_primesOver_of_val (hK' : Algebra.IsAlgebraic ℚ K') (P : HeightOneSpectrum (Risch.GC.K.OC D))
    (P' : HeightOneSpectrum (Risch.GC.K.OC D')) {e : ℕ} (he : 1 ≤ e)
    (h : ∀ z : FF D, P'.valuation (FF D') (ψ z) = P.valuation (FF D) z ^ e) :
    letI := (un_psiOK ι D D' ψ (un_comp_eqK ι D D' ψ hψ)).toAlgebra
    P'.asIdeal ∈ IsDedekindDomain.primesOverFinset P.asIdeal (Risch.GC.K.OC D') := by
  have hcomp := un_comp_eqK ι D D' ψ hψ
  let ψO := un_psiOK ι D D' ψ hcomp
  let _ := ψO.toAlgebra
  have hinj : Function.Injective ψO := by
    intro a b h
    have := congrArg (fun x : Risch.GC.K.OC D' => (x : FF D')) h
    exact Subtype.ext (ψ.injective this)
  have : Module.IsTorsionFree (Risch.GC.K.OC D) (Risch.GC.K.OC D') :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : P.asIdeal.IsMaximal := P.isMaximal
  obtain ⟨P₀, e₀, he₀, hmem, hval⟩ := exists_underK ι hK' D D' ψ hψ P'
  obtain ⟨h1, -⟩ := place_pow_injK D (.inl P) (.inl P₀) he he₀ (fun z => by
    simp only [Risch.GC.K.Place.val]
    rw [← h, hval])
  obtain rfl := Sum.inl.inj h1
  rw [IsDedekindDomain.mem_primesOverFinset_iff P.ne_bot]
  refine ⟨P'.isPrime, ⟨Ideal.ext fun a => ?_⟩⟩
  rw [hmem a, Ideal.under, Ideal.mem_comap]
  exact P'.valuation_lt_one_iff_mem (ψO a)

end Gen

section Assembly

lemma finrank_FF_natDegree {F : Type} [Field F] (E : Curve F) [Fact (Irreducible E.toPolyK)] :
    Module.finrank (RatFunc F) (FF E) = E.toPolyK.natDegree := by
  rw [(AdjoinRoot.powerBasis (Fact.out : Irreducible E.toPolyK).ne_zero).finrank, AdjoinRoot.powerBasis_dim]

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
  (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (curveMap ι C).toPolyK)]

lemma finrank_curveMap :
    Module.finrank (RatFunc K') (FF (curveMap ι C)) = Module.finrank (RatFunc K) (FF C) := by
  rw [finrank_FF_natDegree, finrank_FF_natDegree, ← toPolyK_curveMap,
    natDegree_map_eq_of_injective (ratBCK ι).injective]

lemma finrank_curveMap_atInf :
    Module.finrank (RatFunc K') (FF (curveMap ι C).atInf) = Module.finrank (RatFunc K) (FF C.atInf) := by
  rw [finrank_FF_natDegree, finrank_FF_natDegree]
  have h : (curveMap ι C).atInf.toPolyK = C.atInf.toPolyK.map (ratBCK ι) := by
    rw [atInf_curveMap, ← toPolyK_curveMap]
  rw [h, natDegree_map_eq_of_injective (ratBCK ι).injective]

lemma finrank_FF_pos {F : Type} [Field F] (E : Curve F) [Fact (Irreducible E.toPolyK)] :
    0 < Module.finrank (RatFunc F) (FF E) := by
  rw [finrank_FF_natDegree]
  exact (Fact.out : Irreducible E.toPolyK).natDegree_pos

lemma relMapK_bcMapK : RelMapK ι C (curveMap ι C) (bcMapK ι C) :=
  ⟨bcMapK_x ι C, bcMapK_y ι C, bcMapK_const ι C⟩

/-- The places of `curveMap ι C` over a finite place `P` of `C`: `Σ e·deg = deg P`. -/
theorem sum_over_inl (hK' : Algebra.IsAlgebraic ℚ K') [FiniteDimensional ℚ K']
    (P : HeightOneSpectrum (Risch.GC.K.OC C)) :
    ∑ Q' ∈ (finite_liesOverK ι C (curveMap ι C) (.inl P)).toFinset,
        divBCK ι C (curveMap ι C) (Finsupp.single (.inl P) 1) Q' * (placeDeg (curveMap ι C) Q' : ℤ) =
      placeDeg C (.inl P) := by
  let _ := (un_psiOK ι C (curveMap ι C) (bcMapK ι C)
    (un_comp_eqK ι C (curveMap ι C) (bcMapK ι C) (bcMapK_algebraMap ι C))).toAlgebra
  have hrel := relMapK_bcMapK ι C
  have hS : ∀ Q' ∈ (finite_liesOverK ι C (curveMap ι C) (.inl P)).toFinset,
      ∃ v : HeightOneSpectrum (Risch.GC.K.OC (curveMap ι C)), Q' = .inl v ∧ ∃ e, 1 ≤ e ∧
        ∀ z, v.valuation (FF (curveMap ι C)) (bcMapK ι C z) = P.valuation (FF C) z ^ e := by
    intro Q' hQ'
    rw [Set.Finite.mem_toFinset] at hQ'
    obtain ⟨e, he, ιF, hF, hv⟩ := hQ'
    obtain rfl := relMapK_unique hF hrel
    rcases Q' with v | w
    · exact ⟨v, rfl, e, he, hv⟩
    · exfalso
      have h1 := hv (xF C)
      rw [bcMapK_x] at h1
      have hl : Risch.GC.K.Place.val C (.inl P) (xF C) ^ e ≤ 1 := pow_le_one' (val_xF_le_oneK C P) e
      have hr := one_lt_val_xFK (curveMap ι C) w
      rw [h1] at hr
      exact absurd hl (not_le.2 hr)
  let idl : Risch.GC.K.Place (curveMap ι C) → Ideal (Risch.GC.K.OC (curveMap ι C)) :=
    Sum.elim (fun v => v.asIdeal) (fun _ => ⊥)
  have hsum := sum_ram_finrank ι C (curveMap ι C) (bcMapK ι C) (bcMapK_algebraMap ι C)
    (finrank_curveMap ι C) (finrank_FF_pos C) P
  have hsumZ : ∑ q ∈ IsDedekindDomain.primesOverFinset P.asIdeal (Risch.GC.K.OC (curveMap ι C)),
      ((q.ramificationIdx (Risch.GC.K.OC C) : ℤ) *
        (Module.finrank K' (Risch.GC.K.OC (curveMap ι C) ⧸ q) : ℤ)) = placeDeg C (.inl P) := by
    exact_mod_cast hsum
  rw [← hsumZ]
  refine Finset.sum_nbij idl ?_ ?_ ?_ ?_
  · intro Q' hQ'
    obtain ⟨v, rfl, e, he, hv⟩ := hS Q' hQ'
    exact mem_primesOver_of_val ι C (curveMap ι C) (bcMapK ι C) (bcMapK_algebraMap ι C) hK' P v he hv
  · intro Q₁ h₁ Q₂ h₂ h
    obtain ⟨v₁, rfl, -⟩ := hS Q₁ h₁
    obtain ⟨v₂, rfl, -⟩ := hS Q₂ h₂
    exact congrArg Sum.inl (HeightOneSpectrum.ext h)
  · intro q hq
    obtain ⟨P', hP', he, hval⟩ := val_ramIdx ι C (curveMap ι C) (bcMapK ι C) (bcMapK_algebraMap ι C) hK' P q hq
    refine ⟨.inl P', ?_, hP'⟩
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact ⟨_, he, bcMapK ι C, hrel, hval⟩
  · intro Q' hQ'
    obtain ⟨v, rfl, e, he, hv⟩ := hS Q' hQ'
    have hq := mem_primesOver_of_val ι C (curveMap ι C) (bcMapK ι C) (bcMapK_algebraMap ι C) hK' P v he hv
    obtain ⟨P', hP', he', hval⟩ :=
      val_ramIdx ι C (curveMap ι C) (bcMapK ι C) (bcMapK_algebraMap ι C) hK' P v.asIdeal hq
    obtain rfl := HeightOneSpectrum.ext hP'
    obtain ⟨-, hee⟩ := place_pow_injK C (.inl P) (.inl P) he he' (fun z => by
      simp only [Risch.GC.K.Place.val]
      rw [← hv, ← hval])
    rw [divBCK_spec ι C (curveMap ι C) ⟨rfl, rfl⟩ (bcMapK ι C) (bcMapK_x ι C) (bcMapK_y ι C)
      (bcMapK_const ι C) _ (.inl P') (.inl P) e he hv, Finsupp.single_eq_same, mul_one, hee]
    rfl

/-- The places of `curveMap ι C` over an infinite place `w` of `C`: `Σ e·deg = deg w`. -/
theorem sum_over_inr (hK' : Algebra.IsAlgebraic ℚ K') [FiniteDimensional ℚ K']
    (w : Risch.GC.K.InfPlace C) :
    ∑ Q' ∈ (finite_liesOverK ι C (curveMap ι C) (.inr w)).toFinset,
        divBCK ι C (curveMap ι C) (Finsupp.single (.inr w) 1) Q' * (placeDeg (curveMap ι C) Q' : ℤ) =
      placeDeg C (.inr w) := by
  let _ := (un_psiOK ι C.atInf (curveMap ι C).atInf (bcMapInfK ι C)
    (un_comp_eqK ι C.atInf (curveMap ι C).atInf (bcMapInfK ι C) (bcMapInfK_algebraMap ι C))).toAlgebra
  have hrel := relMapK_bcMapK ι C
  have hphi : ∀ (w' : Risch.GC.K.InfPlace (curveMap ι C)) (z : FF C),
      Risch.GC.K.Place.val (curveMap ι C) (.inr w') (bcMapK ι C z) =
        w'.1.valuation (FF (curveMap ι C).atInf) (bcMapInfK ι C (Risch.GC.K.phiInf C z)) := by
    intro w' z
    have hc' := RingHom.congr_fun (phiInf_bcMapK ι C) z
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at hc'
    simp only [Risch.GC.K.Place.val, hc']
  have hS : ∀ Q' ∈ (finite_liesOverK ι C (curveMap ι C) (.inr w)).toFinset,
      ∃ w' : Risch.GC.K.InfPlace (curveMap ι C), Q' = .inr w' ∧ ∃ e, 1 ≤ e ∧
        (∀ u, w'.1.valuation (FF (curveMap ι C).atInf) (bcMapInfK ι C u) =
          w.1.valuation (FF C.atInf) u ^ e) ∧
        ∀ z, Risch.GC.K.Place.val (curveMap ι C) Q' (bcMapK ι C z) =
          Risch.GC.K.Place.val C (.inr w) z ^ e := by
    intro Q' hQ'
    rw [Set.Finite.mem_toFinset] at hQ'
    obtain ⟨e, he, ιF, hF, hv⟩ := hQ'
    obtain rfl := relMapK_unique hF hrel
    rcases Q' with v | w'
    · exfalso
      have h1 := hv (xF C)
      rw [bcMapK_x] at h1
      have hl := val_xF_le_oneK (curveMap ι C) v
      have hr : 1 < Risch.GC.K.Place.val C (.inr w) (xF C) ^ e :=
        one_lt_pow₀ (one_lt_val_xFK C w) (by omega)
      rw [h1] at hl
      exact absurd hl (not_le.2 hr)
    · refine ⟨w', rfl, e, he, fun u => ?_, hv⟩
      have := hv ((Risch.GC.K.phiInf C).symm u)
      rw [hphi] at this
      simpa only [Risch.GC.K.Place.val, RingEquiv.apply_symm_apply] using this
  let idl : Risch.GC.K.Place (curveMap ι C) → Ideal (Risch.GC.K.OC (curveMap ι C).atInf) :=
    Sum.elim (fun _ => ⊥) (fun w' => w'.1.asIdeal)
  have hsum := sum_ram_finrank ι C.atInf (curveMap ι C).atInf (bcMapInfK ι C) (bcMapInfK_algebraMap ι C)
    (finrank_curveMap_atInf ι C) (finrank_FF_pos C.atInf) w.1
  have hsumZ : ∑ q ∈ IsDedekindDomain.primesOverFinset w.1.asIdeal (Risch.GC.K.OC (curveMap ι C).atInf),
      ((q.ramificationIdx (Risch.GC.K.OC C.atInf) : ℤ) *
        (Module.finrank K' (Risch.GC.K.OC (curveMap ι C).atInf ⧸ q) : ℤ)) = placeDeg C (.inr w) := by
    exact_mod_cast hsum
  rw [← hsumZ]
  refine Finset.sum_nbij idl ?_ ?_ ?_ ?_
  · intro Q' hQ'
    obtain ⟨w', rfl, e, he, hu, -⟩ := hS Q' hQ'
    exact mem_primesOver_of_val ι C.atInf (curveMap ι C).atInf (bcMapInfK ι C) (bcMapInfK_algebraMap ι C)
      hK' w.1 w'.1 he hu
  · intro Q₁ h₁ Q₂ h₂ h
    obtain ⟨w₁, rfl, -⟩ := hS Q₁ h₁
    obtain ⟨w₂, rfl, -⟩ := hS Q₂ h₂
    exact congrArg Sum.inr (Subtype.ext (HeightOneSpectrum.ext h))
  · intro q hq
    obtain ⟨P', hP', he, hval⟩ := val_ramIdx ι C.atInf (curveMap ι C).atInf (bcMapInfK ι C)
      (bcMapInfK_algebraMap ι C) hK' w.1 q hq
    have hw : w.1.valuation (FF C.atInf) (xF C.atInf) < 1 := by
      rw [xF_eq_algebraMapK]
      exact (w.1.valuation_lt_one_iff_mem _).2 w.2
    have hx : P'.valuation (FF (curveMap ι C).atInf) (xF (curveMap ι C).atInf) < 1 := by
      rw [← bcMapInfK_x, hval]
      exact pow_lt_one₀ zero_le hw (by omega)
    rw [xF_eq_algebraMapK] at hx
    let w' : Risch.GC.K.InfPlace (curveMap ι C) := ⟨P', (P'.valuation_lt_one_iff_mem _).1 hx⟩
    refine ⟨.inr w', ?_, hP'⟩
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    refine ⟨_, he, bcMapK ι C, hrel, fun z => ?_⟩
    rw [hphi]
    exact hval _
  · intro Q' hQ'
    obtain ⟨w', rfl, e, he, hu, hv⟩ := hS Q' hQ'
    have hq := mem_primesOver_of_val ι C.atInf (curveMap ι C).atInf (bcMapInfK ι C)
      (bcMapInfK_algebraMap ι C) hK' w.1 w'.1 he hu
    obtain ⟨P', hP', he', hval⟩ := val_ramIdx ι C.atInf (curveMap ι C).atInf (bcMapInfK ι C)
      (bcMapInfK_algebraMap ι C) hK' w.1 w'.1.asIdeal hq
    obtain rfl := HeightOneSpectrum.ext hP'
    obtain ⟨-, hee⟩ := place_pow_injK C.atInf (.inl w.1) (.inl w.1) he he' (fun z => by
      simp only [Risch.GC.K.Place.val]
      rw [← hu, ← hval])
    rw [divBCK_spec ι C (curveMap ι C) ⟨rfl, rfl⟩ (bcMapK ι C) (bcMapK_x ι C) (bcMapK_y ι C)
      (bcMapK_const ι C) _ (.inr w') (.inr w) e he hv, Finsupp.single_eq_same, mul_one, hee]
    rfl

end Assembly

-- `hK` and `hA` are part of the signed statement; the proof does not need them.
set_option linter.unusedVariables false in
/-- **C6-7de-E5′ (`deg_divBCK`).** A constant-field extension preserves degree: `deg_{K′} (D ⊗ K′) = deg_K D`. -/
theorem deg_divBCK {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
    (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K'] (ι : K →+* K')
    (C : Curve K) [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (C' : Curve K') [Fact (Irreducible C'.toPolyK)] (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι))
    (D : Risch.GC.K.Divisor C) :
    Divisor.deg C' (Risch.AlgC.M2.divBCK ι C C' D) = Divisor.deg C D := by
  classical
  have hK' : Algebra.IsAlgebraic ℚ K' := Algebra.IsAlgebraic.of_finite ℚ K'
  obtain rfl := curve_eq_curveMap ι C C' hC
  have hrel := relMapK_bcMapK ι C
  have hcov := fun Q' => exists_place_overK hK' ι C (curveMap ι C) hC (bcMapK ι C) (bcMapK_x ι C)
    (bcMapK_y ι C) (bcMapK_const ι C) Q'
  have hspec := fun E Q' Q e he hv => divBCK_spec ι C (curveMap ι C) hC (bcMapK ι C) (bcMapK_x ι C)
    (bcMapK_y ι C) (bcMapK_const ι C) E Q' Q e he hv
  have hadd : ∀ E F : Risch.GC.K.Divisor C,
      divBCK ι C (curveMap ι C) (E + F) = divBCK ι C (curveMap ι C) E + divBCK ι C (curveMap ι C) F := by
    intro E F
    ext Q'
    obtain ⟨Q, e, he, hv⟩ := hcov Q'
    rw [Finsupp.add_apply, hspec _ Q' Q e he hv, hspec _ Q' Q e he hv, hspec _ Q' Q e he hv,
      Finsupp.add_apply, mul_add]
  have hzero : divBCK ι C (curveMap ι C) 0 = 0 := by
    ext Q'
    obtain ⟨Q, e, he, hv⟩ := hcov Q'
    rw [hspec _ Q' Q e he hv, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
  have hdeg_add : ∀ {T : Type} [Field T] [DecidableEq T] (E : Curve T) [Fact (Irreducible E.toPolyK)]
      (F G : Risch.GC.K.Divisor E), Divisor.deg E (F + G) = Divisor.deg E F + Divisor.deg E G := by
    intro T _ _ E _ F G
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_mul _ _ _)
  have hone : ∀ Q : Risch.GC.K.Place C,
      ∑ Q' ∈ (finite_liesOverK ι C (curveMap ι C) Q).toFinset,
        divBCK ι C (curveMap ι C) (Finsupp.single Q 1) Q' * (placeDeg (curveMap ι C) Q' : ℤ) = placeDeg C Q := by
    rintro (P | w)
    · exact sum_over_inl ι C hK' P
    · exact sum_over_inr ι C hK' w
  have hsingle : ∀ (Q : Risch.GC.K.Place C) (m : ℤ),
      Divisor.deg (curveMap ι C) (divBCK ι C (curveMap ι C) (Finsupp.single Q m)) = m * placeDeg C Q := by
    intro Q m
    have hpt : ∀ Q', divBCK ι C (curveMap ι C) (Finsupp.single Q m) Q' =
        m * divBCK ι C (curveMap ι C) (Finsupp.single Q 1) Q' := by
      intro Q'
      obtain ⟨Q₁, e, he, hv⟩ := hcov Q'
      rw [hspec _ Q' Q₁ e he hv, hspec _ Q' Q₁ e he hv, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> ring
    have hsupp : (divBCK ι C (curveMap ι C) (Finsupp.single Q m)).support ⊆
        (finite_liesOverK ι C (curveMap ι C) Q).toFinset := by
      intro Q' hQ'
      rw [Finsupp.mem_support_iff] at hQ'
      obtain ⟨Q₁, e, he, hv⟩ := hcov Q'
      rw [hspec _ Q' Q₁ e he hv, Finsupp.single_apply] at hQ'
      split_ifs at hQ' with hQ
      · subst hQ
        rw [Set.Finite.mem_toFinset]
        exact ⟨e, he, bcMapK ι C, hrel, hv⟩
      · simp at hQ'
    rw [Divisor.deg, Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => by simp), ← hone Q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q' _ => ?_
    rw [hpt, mul_assoc]
  induction D using Finsupp.induction_linear with
  | zero => rw [hzero]; rfl
  | add F G hF hG => rw [hadd, hdeg_add, hdeg_add, hF, hG]
  | single Q m =>
    rw [hsingle, Divisor.deg, Finsupp.sum_single_index (by simp)]

end Risch.GC.C5c.OverK
