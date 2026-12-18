import Risch.GC.C6c.SoundIrr
import Risch.AlgC.M4.P8.RemBlocksValP

/-!
# ADR 0065 C6c-2 toward S10: the value of `remBlocksP`'s remainder on class C (audit flag 4)

P8's `gVal_remBlocksP` and the lemmas under it (`RemValP`, `RemBlocksValP`, P7's `eVal_bReduce_P`, `gVal_remIn_P`,
`eVal_bsub_P`, P4's `eVal_gP`) are stated under `ClassP` but read it only through the shape (`2 ≤ n`,
`low.length = n`) and GI's realization `toGP` (`[L : Ck(x)] = n`). Here they are restated under `CHyp` with C6-3's
`toGC`; the proofs are P's, with `hC.1.1`, `hC.1.2.1`, `toGP R hC` read as `hC.hn`, `hC.hl`, `toGC R hC` (names
suffixed `C`). `remBlocksP`, `ldTermsP`, `ldTrP`, `bsub`, `bReduce`, `remIn` are curve-generic computations on the
power basis, which class C's run (`ratBranchC0`, `rbBranchC0`) calls unchanged.

* `gVal_remBlocksPC`: the remainder's integrand is `g − Σ_b blockVal b` in every realization of a `CHyp` curve.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4
  Risch.AlgC.M4.P6 Risch.AlgC.M4.P7 Risch.AlgC.M4.P8 Matrix
open scoped Differential
open Risch.AlgC.M4.P4 (gP)

local notation "tp" => CompPoly.CPolynomial.toPoly

local instance instFactMonicSR (C : Curve) : Fact C.toPolyK.Monic := ⟨monic_toPolyK C⟩

/-- `gin inp` has the same curve. -/
local instance factGinSR {inp : AlgInput} [h : Fact (Irreducible inp.C.toPolyK)] :
    Fact (Irreducible (gin inp).C.toPolyK) := h

section Run

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

/-- `gP`'s value is the integrand. -/
theorem eVal_gPC (hC : CHyp inp.C) [Fact (Irreducible inp.C.toPolyK)] :
    (toGC R hC).eVal (powB inp.C.n) (gP inp) = R.gVal := by
  have : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  set G := toGC R hC
  have hv : inp.C.low.length = inp.C.n := hC.hl
  have hlen : (yreduce inp.C.n inp.C.low inp.num).length = inp.C.n := by simp [yreduce]
  have h1 : (∑ j ∈ Finset.range (gin inp).C.n, G.vx (lget (yreduce inp.C.n inp.C.low inp.num) j) *
      G.bL (powB (gin inp).C.n) j) = G.vy (yreduce inp.C.n inp.C.low inp.num) := by
    rw [GReal.vy, hlen]
    exact Finset.sum_congr rfl fun j hj => by rw [G.bL_powB j (Finset.mem_range.1 hj)]
  show (∑ j ∈ Finset.range (gin inp).C.n, G.vx (lget (yreduce inp.C.n inp.C.low inp.num) j) *
      G.bL (powB (gin inp).C.n) j) / G.vx inp.den = _
  rw [h1, ← G.toFF_yval, show yval (gin inp).C (yreduce inp.C.n inp.C.low inp.num) =
      yval (gin inp).C inp.num from yval_yreduce (C := (gin inp).C) hv _, G.toFF_yval]
  rfl

/-- `bReduce` keeps the denominator nonzero and the value (through `toGC`). -/
theorem eVal_bReduce_PC (hC : CHyp inp.C) [Fact (Irreducible inp.C.toPolyK)] (e : BElt) (hd : e.d ≠ 0) :
    (bReduce e).d ≠ 0 ∧ (toGC R hC).eVal (powB inp.C.n) (bReduce e) = (toGC R hC).eVal (powB inp.C.n) e := by
  have : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  unfold bReduce
  dsimp only
  split_ifs with hc
  swap
  · exact ⟨hd, rfl⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨-, hgm⟩, hdg⟩, hcg⟩ := hc
  have hdd := M2.eq_mul_divByMonic hgm hdg
  have hg0 : e.c.foldl (fun g c => (CPolynomial.normXgcd g c).1) e.d ≠ 0 := fun h0 => hd (by rw [hdd, h0, zero_mul])
  have hd' : e.d.divByMonic (e.c.foldl (fun g c => (CPolynomial.normXgcd g c).1) e.d) ≠ 0 :=
    fun h0 => hd (by rw [hdd, h0, mul_zero])
  refine ⟨hd', ?_⟩
  have hvg := GReal.vx_ne (toGC R hC) hg0
  rw [GReal.eVal, GReal.eVal]
  conv_rhs => rw [hdd]
  rw [GReal.vx_mul, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hck : lget e.c k = e.c.foldl (fun g c => (CPolynomial.normXgcd g c).1) e.d *
      lget (e.c.map (·.divByMonic (e.c.foldl (fun g c => (CPolynomial.normXgcd g c).1) e.d))) k := by
    by_cases hk : k < e.c.length
    · rw [lget, lget, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by simpa using hk),
        List.getElem_map]
      exact M2.eq_mul_divByMonic hgm (hcg _ (List.getElem_mem _))
    · rw [lget, lget, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simpa using hk),
        mul_zero]
  rw [hck, GReal.vx_mul]
  field_simp

/-- `remIn`'s integrand is the element's value (through `toGC`). -/
lemma gVal_remIn_PC (hC : CHyp inp.C) [Fact (Irreducible inp.C.toPolyK)] (e : BElt) :
    (R.toRem e).gVal = (toGC R hC).eVal (powB inp.C.n) e := by
  have : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  rw [GReal.eVal, AlgReal.gVal]
  simp only [M1.remIn, List.length_map, List.length_range]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Risch.GC.K.getD_map_range (fun k => lget e.c k) 0 (show k < inp.C.n from Finset.mem_range.1 hk)]
  erw [(toGC R hC).bL_powB k (Finset.mem_range.1 hk)]
  rfl

lemma eVal_bsub_PC (hC : CHyp inp.C) [Fact (Irreducible inp.C.toPolyK)] (g e : BElt) (a : ℚ) (hg : g.d ≠ 0)
    (he : e.d ≠ 0) : (toGC R hC).eVal (powB inp.C.n) (bsub inp.C.n g e a) =
      (toGC R hC).eVal (powB inp.C.n) g - algebraMap ℚ L a * (toGC R hC).eVal (powB inp.C.n) e :=
  GReal.eVal_bsub (toGC R hC) (powB inp.C.n) g e a hg he

end Run

section Val

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

/-- `yⁱ·yʲ = Σₛ m3(i, j, s)·yˢ` in a realization (P6's structure constants). -/
lemma y_mul_yC (hC : CHyp inp.C) (R : AlgReal inp Ck L) (i j : Fin inp.C.n) :
    R.y ^ (i : ℕ) * R.y ^ (j : ℕ) = ∑ s : Fin inp.C.n, R.vx (m3 (mcPowP inp.C) i j s) * R.y ^ (s : ℕ) := by
  have hmax := basisFacts_powP inp.C hC.hl (by have := hC.hn; omega)
  have hF : yF inp.C ^ (i : ℕ) * yF inp.C ^ (j : ℕ) = ∑ s : Fin inp.C.n,
      algebraMap ℚ[X] (FF inp.C) (tp (m3 (mcPowP inp.C) i j s)) * yF inp.C ^ (s : ℕ) := by
    rw [← vecL_monoUK i i.2, ← vecL_monoUK j j.2, ← Risch.GC.K.vecL_cmul hmax, Risch.GC.K.vecL_powB,
      ← Fin.sum_univ_eq_sum_range (fun s => algebraMap ℚ[X] (FF inp.C)
        (tp (lget (cmul (mcPowP inp.C) inp.C.n (M2.monoUK inp.C.n i 0) (M2.monoUK inp.C.n j 0)) s)) *
          yF inp.C ^ s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [lget_cmul_mono]
  have h := congrArg (embR R) hF
  rw [map_mul, map_pow, map_pow, embR_y, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, map_pow, embR_y, embR_ιA, aeval_def]
  rfl

/-- **Products through `mulMatZ`** in `yVal`. -/
lemma yVal_mulMatZC (hC : CHyp inp.C) (R : AlgReal inp Ck L) (ρ : Ck) (X w : Fin inp.C.n → ZQ) :
    yVal R ρ ((mulMatZ inp.C X).mulVec w) = yVal R ρ X * yVal R ρ w := by
  have hR : yVal R ρ X * yVal R ρ w = ∑ i : Fin inp.C.n, ∑ j : Fin inp.C.n, ∑ s : Fin inp.C.n,
      evZ R ρ (X i) * R.vx (m3 (mcPowP inp.C) i j s) * evZ R ρ (w j) * R.y ^ (s : ℕ) := by
    rw [yVal, yVal, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show evZ R ρ (X i) * R.y ^ (i : ℕ) * (evZ R ρ (w j) * R.y ^ (j : ℕ)) =
      evZ R ρ (X i) * evZ R ρ (w j) * (R.y ^ (i : ℕ) * R.y ^ (j : ℕ)) by ring, y_mul_yC hC R i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hR, yVal]
  simp only [Matrix.mulVec, dotProduct, mulMatZ, map_sum, map_mul, evZ_C, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- **`X·X̃ = N`** in `yVal`: `X̃ = adj(M_X)e₀`, `N = det M_X`. -/
lemma yNorm_mulPC (hC : CHyp inp.C) (R : AlgReal inp Ck L) (ρ : Ck) (hn : 0 < inp.C.n) (X : Fin inp.C.n → ZQ) :
    yVal R ρ X * yVal R ρ (fun i => (mulMatZ inp.C X).adjugate i ⟨0, hn⟩) = evZ R ρ (mulMatZ inp.C X).det := by
  rw [← yVal_mulMatZC hC R ρ]
  have hcol : (mulMatZ inp.C X).mulVec (fun i => (mulMatZ inp.C X).adjugate i ⟨0, hn⟩) =
      fun s => if s = ⟨0, hn⟩ then (mulMatZ inp.C X).det else 0 := by
    funext s
    have h := congrFun (congrFun (Matrix.mul_adjugate (mulMatZ inp.C X)) s) ⟨0, hn⟩
    rw [Matrix.mul_apply] at h
    rw [Matrix.mulVec, dotProduct, h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hcol, yVal, Finset.sum_eq_single ⟨0, hn⟩ (fun s _ hs => by rw [if_neg hs, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, Fin.val_mk, pow_zero, mul_one]

/-- `(vx v)′ = vx v′` (class P). -/
lemma vx_derivative_PC (hC : CHyp inp.C) (R : AlgReal inp Ck L) (v : PQ) :
    (R.vx v)′ = R.vx (CPolynomial.derivative v) := by
  set G := toGC R hC
  have hΦ : ∀ q : PQ, G.Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) (tp q)) = R.vx q := fun q => by
    rw [G.Φ₀_algebraMap]; rfl
  rw [← hΦ, ← hΦ, ← G.Φ₀_deriv]
  congr 1
  refine (Risch.ratDeriv_algebraMap _).trans ?_
  rw [CPolynomial.derivative_toPoly]

lemma evZ_dxZ_PC (hC : CHyp inp.C) (R : AlgReal inp Ck L) (ρ : Ck) (a : ZQ) :
    evZ R ρ (dxZ a) = (evZ R ρ a)′ := by
  conv_rhs => rw [evZ_eq_sum, map_sum]
  rw [dxZ, map_list_sum, List.map_map, Risch.GC.list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hρ : (algebraMap Ck L ρ ^ i)′ = 0 := by rw [← map_pow]; exact R.const _
  simp only [Function.comp_apply, map_mul, map_pow, evZ_C, evZ_X, Derivation.leibniz, hρ,
    smul_zero, zero_add, smul_eq_mul, vx_derivative_PC hC R]
  ring

/-- `Σⱼ yDerNumPⱼ·yʲ = D_y·y′` in a realization. -/
lemma yDN_valC (hC : CHyp inp.C) (R : AlgReal inp Ck L) :
    ∑ j : Fin inp.C.n, R.vx (lget (yDerNumP inp.C) j) * R.y ^ (j : ℕ) =
      R.vx (invDenP inp.C (fyP inp.C)) * R.y′ := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  have hv' : (gin inp).C.low.length = (gin inp).C.n := hC.hl
  have hn' : 2 ≤ (gin inp).C.n := by have := hC.hn; change 2 ≤ inp.C.n; omega
  have hmax := basisFacts_powP (gin inp).C hv' hn'
  set G := toGC R hC
  have h := congrArg G.toFF (dy_yprime (gin inp).C hmax hv' hn')
  rw [map_mul, G.toFF_ιA, show yF (gin inp).C = AdjoinRoot.root (gin inp).C.toPolyK from rfl, G.toFF_root_deriv,
    Risch.GC.K.vecL_powB, map_sum] at h
  calc ∑ j : Fin inp.C.n, R.vx (lget (yDerNumP inp.C) j) * R.y ^ (j : ℕ)
      = ∑ x ∈ Finset.range (gin inp).C.n, G.toFF (algebraMap ℚ[X] (FF (gin inp).C)
          (tp (lget (yDerNumP (gin inp).C) x)) * yF (gin inp).C ^ x) := by
        rw [← Fin.sum_univ_eq_sum_range (fun x => G.toFF (algebraMap ℚ[X] (FF (gin inp).C)
          (tp (lget (yDerNumP (gin inp).C) x)) * yF (gin inp).C ^ x))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_pow, G.toFF_ιA, show yF (gin inp).C = AdjoinRoot.root (gin inp).C.toPolyK from rfl,
          G.toFF_root]
        rfl
    _ = R.vx (invDenP inp.C (fyP inp.C)) * R.y′ := h.symm

/-- **The derivative:** `D_y·X(ρ)′ = Σₖ (derZ X)ₖ(ρ)·yᵏ`. -/
lemma derZ_valC (hC : CHyp inp.C) (R : AlgReal inp Ck L) (ρ : Ck) (X : Fin inp.C.n → ZQ) :
    yVal R ρ (derZ inp.C X) = R.vx (invDenP inp.C (fyP inp.C)) * (yVal R ρ X)′ := by
  have hw : yVal R ρ (fun j : Fin inp.C.n => CPolynomial.C (lget (yDerNumP inp.C) j)) =
      R.vx (invDenP inp.C (fyP inp.C)) * R.y′ := by
    rw [← yDN_valC hC R, yVal]
    exact Finset.sum_congr rfl fun j _ => by rw [evZ_C]
  have hsplit : yVal R ρ (derZ inp.C X) = R.vx (invDenP inp.C (fyP inp.C)) *
      ∑ k : Fin inp.C.n, (evZ R ρ (X k))′ * R.y ^ (k : ℕ) +
      yVal R ρ ((mulMatZ inp.C (ldyZ inp.C.n X)).mulVec fun j => CPolynomial.C (lget (yDerNumP inp.C) j)) := by
    rw [yVal, yVal, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [derZ, map_add, map_mul, evZ_C, evZ_dxZ_PC hC]
    ring
  rw [hsplit, yVal_mulMatZC hC, hw, yVal_ldyZ, yVal, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
  ring

/-- The row identity for any coefficient vectors in `L`. -/
lemma row_mulZC (hC : CHyp inp.C) (R : AlgReal inp Ck L) (b w : Fin inp.C.n → L) :
    ∑ s : Fin inp.C.n, (∑ j : Fin inp.C.n, (∑ i : Fin inp.C.n, b i * R.vx (m3 (mcPowP inp.C) i j s)) * w j) *
      R.y ^ (s : ℕ) = (∑ i : Fin inp.C.n, b i * R.y ^ (i : ℕ)) * ∑ j : Fin inp.C.n, w j * R.y ^ (j : ℕ) := by
  have hR : (∑ i : Fin inp.C.n, b i * R.y ^ (i : ℕ)) * (∑ j : Fin inp.C.n, w j * R.y ^ (j : ℕ)) =
      ∑ i : Fin inp.C.n, ∑ j : Fin inp.C.n, ∑ s : Fin inp.C.n,
        b i * R.vx (m3 (mcPowP inp.C) i j s) * w j * R.y ^ (s : ℕ) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show b i * R.y ^ (i : ℕ) * (w j * R.y ^ (j : ℕ)) = b i * w j * (R.y ^ (i : ℕ) * R.y ^ (j : ℕ)) by ring,
      y_mul_yC hC R i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hR]
  simp only [Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

lemma evZ_mem_PC (hC : CHyp inp.C) (R : AlgReal inp Ck L) (ρ : Ck) (a : ZQ) : evZ R ρ a ∈ (toGC R hC).Kx := by
  rw [evZ_eq_sum]
  refine IntermediateField.sum_mem _ fun i _ => IntermediateField.mul_mem _ ?_ ?_
  · exact (toGC R hC).vx_mem (a.coeff i)
  · exact pow_mem (IntermediateField.algebraMap_mem (toGC R hC).Kx ρ) i

/-- **The `y`-norm is nonzero** where `X(ρ)` is (M2's `yNorm_ne_B` on P). -/
lemma yNorm_nePC (hC : CHyp inp.C) (R : AlgReal inp Ck L) (ρ : Ck) (X : Fin inp.C.n → ZQ) (hX : yVal R ρ X ≠ 0) :
    evZ R ρ (mulMatZ inp.C X).det ≠ 0 := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  set G := toGC R hC
  set M := mulMatZ inp.C X with hM
  let M' : Matrix (Fin inp.C.n) (Fin inp.C.n) G.Kx := fun i j => ⟨evZ R ρ (M i j), evZ_mem_PC hC R ρ _⟩
  have hmap : (algebraMap G.Kx L).mapMatrix M' = (evZ R ρ).mapMatrix M := rfl
  intro h0
  have hdet : M'.det = 0 := by
    apply (algebraMap G.Kx L).injective
    rw [RingHom.map_det, hmap, ← RingHom.map_det, h0, map_zero]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hrow := row_mulZC hC R (fun k => evZ R ρ (X k)) (fun j => algebraMap G.Kx L (v j))
  have hz : ∀ s : Fin inp.C.n, (∑ j : Fin inp.C.n, (∑ i : Fin inp.C.n, evZ R ρ (X i) *
      R.vx (m3 (mcPowP inp.C) i j s)) * algebraMap G.Kx L (v j)) = 0 := by
    intro s
    have h1 := congrArg (algebraMap G.Kx L) (congrFun hv s)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_zero, Pi.zero_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    show _ = evZ R ρ (M s j)
    rw [hM, mulMatZ, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, evZ_C]
  simp only [hz, zero_mul, Finset.sum_const_zero] at hrow
  have hsum : ∑ j : Fin inp.C.n, algebraMap G.Kx L (v j) * R.y ^ (j : ℕ) = 0 :=
    (mul_eq_zero.1 hrow.symm).resolve_left hX
  have hind := G.bL_indep (Risch.K0.Wrap.basisFacts_ofK (basisFacts_powP (gin inp).C hC.hl
    (by have := hC.hn; change 2 ≤ inp.C.n; omega)))
  have hz' := (Fintype.linearIndependent_iff.1 hind) v (by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]
    congr 1
    exact G.bL_powB (j : ℕ) j.2)
  exact hv0 (funext hz')

/-- `D_y = det M_{F_y}` is nonzero in a realization. -/
lemma vx_Dy_neC (hC : CHyp inp.C) (R : AlgReal inp Ck L) : R.vx (invDenP inp.C (fyP inp.C)) ≠ 0 := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  have hv' : (gin inp).C.low.length = (gin inp).C.n := hC.hl
  have hn' : 2 ≤ (gin inp).C.n := by have := hC.hn; change 2 ≤ inp.C.n; omega
  have hmax := basisFacts_powP (gin inp).C hv' hn'
  have hFy : yval (gin inp).C (fyP (gin inp).C) = Risch.GC.K.vecL (powBK (gin inp).C.n) (gin inp).C (fyP (gin inp).C) :=
    yval_eq_vecL (by omega) _ fun i hi => lget_ldy_ge _ _ (by rw [length_fL hv']; omega)
  have hFy0 : Risch.GC.K.vecL (powBK (gin inp).C.n) (gin inp).C (fyP (gin inp).C) ≠ 0 := hFy ▸ yval_fy_ne hv' hn'
  have h0 := invDen_ne hmax _ hFy0
  intro hz
  apply (toGC R hC).aeval_x_ne_zero (p := tp (invDenP (gin inp).C (fyP (gin inp).C)))
    (fun h => h0 (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero])))
  rw [← hz, aeval_def]; rfl

/-- **One term's value** (`μ` monic irreducible, `X(ρ) ≠ 0` at its roots; M2's `ldTr_val_B` on P). -/
theorem ldTrP_valC (hC : CHyp inp.C) (R : AlgReal inp Ck L) {μ : PQ} (hμ : (tp μ).Monic)
    (hirr : Irreducible (tp μ)) (c : PQ) (X : Fin inp.C.n → ZQ) (hX : ∀ ρ ∈ rootsZ Ck μ, yVal R ρ X ≠ 0) :
    (ldTrP inp.C μ c X).d ≠ 0 ∧
      (toGC R hC).eVal (powB inp.C.n) (ldTrP inp.C μ c X) =
        ∑ ρ ∈ rootsZ Ck μ, algebraMap Ck L (cval ρ c) * (yVal R ρ X)′ / yVal R ρ X := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  have hn : 0 < inp.C.n := by have := hC.hn; omega
  have hd : 0 < μ.natDegree := by
    rw [CPolynomial.natDegree_toPoly]; exact natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hirr)
  have hsep : (tp μ).Separable := hirr.separable
  have hμ0 : μ ≠ 0 := fun h0 => hμ.ne_zero (by rw [h0, CPolynomial.toPoly_zero])
  set G := toGC R hC
  set M := mulMatZ inp.C X with hM
  set N := M.det with hN
  set w : Fin inp.C.n → ZQ := fun i => M.adjugate i ⟨0, hn⟩ with hw
  set P := (mulMatZ inp.C (derZ inp.C X)).mulVec w with hP
  set S := zInv μ N hd with hSdef
  have hldTr : ldTrP inp.C μ c X = ⟨(List.range inp.C.n).map (fun k => if h : k < inp.C.n then
      trQ μ (zLift c * S * P ⟨k, h⟩) else 0), invDenP inp.C (fyP inp.C) * (zMat μ N).det⟩ := by
    unfold ldTrP; rw [dif_pos hn, dif_pos hd]
  have hNρ : ∀ ρ ∈ rootsZ Ck μ, evZ R ρ N ≠ 0 := fun ρ hρ => yNorm_nePC hC R ρ X (hX ρ hρ)
  have hQ : R.vx (zMat μ N).det ≠ 0 := zMat_det_ne R hμ hsep hd N hNρ
  have hDy := vx_Dy_neC hC R
  have hvx : R.vx (invDenP inp.C (fyP inp.C) * (zMat μ N).det) =
      R.vx (invDenP inp.C (fyP inp.C)) * R.vx (zMat μ N).det := by
    rw [← vxHom_apply, map_mul, vxHom_apply, vxHom_apply]
  have hdne : invDenP inp.C (fyP inp.C) * (zMat μ N).det ≠ 0 := by
    intro h0
    have := congrArg R.vx h0
    rw [hvx] at this
    exact mul_ne_zero hDy hQ (by rw [this]; simp [AlgReal.vx, CPolynomial.toPoly_zero])
  refine ⟨by rw [hldTr]; exact hdne, ?_⟩
  rw [hldTr, GReal.eVal]
  have hnum : ∑ j ∈ Finset.range (gin inp).C.n, G.vx (lget ((List.range inp.C.n).map (fun k =>
      if h : k < inp.C.n then trQ μ (zLift c * S * P ⟨k, h⟩) else 0)) j) * G.bL (powB inp.C.n) j =
      ∑ ρ ∈ rootsZ Ck μ, algebraMap Ck L (cval ρ c) * evZ R ρ S * yVal R ρ P := by
    change ∑ j ∈ Finset.range inp.C.n, _ = _
    rw [← Fin.sum_univ_eq_sum_range (fun j => G.vx (lget _ j) * G.bL (powB inp.C.n) j)]
    have h1 : ∀ j : Fin inp.C.n, G.vx (lget ((List.range inp.C.n).map (fun k =>
        if h : k < inp.C.n then trQ μ (zLift c * S * P ⟨k, h⟩) else 0)) j) * G.bL (powB inp.C.n) j =
        ∑ ρ ∈ rootsZ Ck μ, algebraMap Ck L (cval ρ c) * evZ R ρ S * evZ R ρ (P j) * R.y ^ (j : ℕ) := by
      intro j
      rw [Risch.GC.lget_map_range _ j.2, dif_pos j.2, show G.bL (powB inp.C.n) j = R.y ^ (j : ℕ) from
        G.bL_powB (j : ℕ) j.2, show G.vx (trQ μ (zLift c * S * P ⟨j, j.2⟩)) =
          R.vx (trQ μ (zLift c * S * P j)) from rfl, ← sum_evZ R hμ hsep, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [map_mul, map_mul, evZ_zLift]
    rw [Fintype.sum_congr _ _ h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [yVal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hnum, Finset.sum_div]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hXρ := hX ρ hρ
  have hNe := hNρ ρ hρ
  have hρμ : cval ρ μ = 0 := cval_of_mem_rootsZ hμ0 hρ
  have hSN : evZ R ρ S * evZ R ρ N = R.vx (zMat μ N).det := zInv_mul R hμ hd hρμ N
  have hXW : yVal R ρ X * yVal R ρ w = evZ R ρ N := yNorm_mulPC hC R ρ hn X
  have hPv : yVal R ρ P = yVal R ρ (derZ inp.C X) * yVal R ρ w := yVal_mulMatZC hC R ρ _ _
  have hD := derZ_valC hC R ρ X
  have hW : yVal R ρ w ≠ 0 := fun h0 => hNe (by rw [← hXW, h0, mul_zero])
  have hS0 : evZ R ρ S ≠ 0 := fun h0 => hQ (by rw [← hSN, h0, zero_mul])
  show _ / G.vx _ = _
  rw [show G.vx (invDenP inp.C (fyP inp.C) * (zMat μ N).det) =
    R.vx (invDenP inp.C (fyP inp.C) * (zMat μ N).det) from rfl, hvx, hPv, hD, ← hSN, ← hXW]
  field_simp

/-- **One block's terms** sum to its value (`hb` at its roots, at most `n` numerator rows). -/
lemma block_termsPC (hC : CHyp inp.C) (R : AlgReal inp Ck L) (b : PQ × List (PQ × AElt))
    (hb : ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0)
    (hlen : ∀ cu ∈ b.2, cu.2.num.length ≤ inp.C.n) :
    (∀ t ∈ (factorQ b.1).flatMap (fun fe => b.2.flatMap fun cu => ldTermsP inp.C fe.1 cu), t.1.d ≠ 0) ∧
    (((factorQ b.1).flatMap (fun fe => b.2.flatMap fun cu => ldTermsP inp.C fe.1 cu)).map
      fun t => algebraMap ℚ L t.2 * (toGC R hC).eVal (powB inp.C.n) t.1).sum = blockVal R b := by
  have hn : 0 < inp.C.n := by have := hC.hn; omega
  by_cases hμ : b.1 = 0
  · have h0 : factorQ b.1 = [] := by rw [hμ]; unfold factorQ; simp
    refine ⟨by simp [h0], ?_⟩
    rw [h0, blockVal, hμ]
    simp [rootsZ, CPolynomial.toPoly_zero]
  obtain ⟨-, -, hfac⟩ := factorQ_spec b.1 hμ
  have hterm : ∀ fe ∈ factorQ b.1, ∀ cu ∈ b.2,
      (∀ t ∈ ldTermsP inp.C fe.1 cu, t.1.d ≠ 0) ∧
      ((ldTermsP inp.C fe.1 cu).map fun t => algebraMap ℚ L t.2 * (toGC R hC).eVal (powB inp.C.n) t.1).sum =
        ∑ ρ ∈ rootsZ Ck fe.1, algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2 := by
    intro fe hfe cu hcu
    obtain ⟨hlc, hirr, -⟩ := hfac fe hfe
    have hmon : (tp fe.1).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
    have hroot : ∀ ρ ∈ rootsZ Ck fe.1, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0 := fun ρ hρ =>
      hb ρ ((mem_rootsZ_iff_factorQ hμ ρ).2 ⟨fe, hfe, hρ⟩) cu hcu
    have hA : ∀ ρ ∈ rootsZ Ck fe.1, yVal R ρ (pCoordsZ inp.C.n cu.2.num) ≠ 0 := fun ρ hρ => by
      obtain ⟨hD, hu⟩ := hroot ρ hρ
      rw [yVal_pCoordsZ R ρ _ (hlen cu hcu)]
      intro h0; apply hu; rw [AlgReal.eval, h0, zero_div]
    have hD : ∀ ρ ∈ rootsZ Ck fe.1, yVal R ρ (yConst inp.C.n (zqOf cu.2.den)) ≠ 0 := fun ρ hρ => by
      rw [yVal_yConstP R ρ hn, evZ_zqOf]; exact (hroot ρ hρ).1
    obtain ⟨hdA, hvA⟩ := ldTrP_valC hC R hmon hirr cu.1 _ hA
    obtain ⟨hdD, hvD⟩ := ldTrP_valC hC R hmon hirr cu.1 _ hD
    refine ⟨fun t ht => ?_, ?_⟩
    · simp only [ldTermsP, List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl
      · exact hdA
      · exact hdD
    rw [ldTermsP, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
      List.sum_nil, add_zero, hvA, hvD, map_one, one_mul, map_neg, map_one, neg_one_mul,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hAρ := hA ρ hρ
    have hDρ := hD ρ hρ
    rw [yVal_yConstP R ρ hn, evZ_zqOf] at hDρ ⊢
    rw [AlgReal.eval, ← yVal_pCoordsZ R ρ _ (hlen cu hcu)]
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨fe, hfe, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨cu, hcu, ht⟩ := List.mem_flatMap.1 ht
    exact (hterm fe hfe cu hcu).1 t ht
  simp only [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
  rw [List.map_congr_left (fun fe hfe => show ((fun fe => (List.map (fun t => algebraMap ℚ L t.2 *
      (toGC R hC).eVal (powB inp.C.n) t.1) (List.map (fun cu => ldTermsP inp.C fe.1 cu) b.2).flatten).sum) fe) =
      (fun fe => ∑ ρ ∈ rootsZ Ck fe.1, (b.2.map fun cu =>
        algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum) fe from by
    simp only [List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun cu hcu => (hterm fe hfe cu hcu).2), list_finset_sum_comm])]
  rw [blockVal, sum_rootsZ_factorQ hμ]

lemma eVal_foldl_bsubPC (hC : CHyp inp.C) (R : AlgReal inp Ck L) (ts : List (BElt × ℚ))
    (hts : ∀ t ∈ ts, t.1.d ≠ 0) (g : BElt) (hg : g.d ≠ 0) :
    (ts.foldl (fun g ta => bsub inp.C.n g ta.1 ta.2) g).d ≠ 0 ∧
    (toGC R hC).eVal (powB inp.C.n) (ts.foldl (fun g ta => bsub inp.C.n g ta.1 ta.2) g) =
      (toGC R hC).eVal (powB inp.C.n) g -
        (ts.map fun t => algebraMap ℚ L t.2 * (toGC R hC).eVal (powB inp.C.n) t.1).sum := by
  induction ts generalizing g with
  | nil => simp [hg]
  | cons t ts ih =>
    have ht := hts t List.mem_cons_self
    have hg' : (bsub inp.C.n g t.1 t.2).d ≠ 0 := P7.pq_mul_ne hg ht
    obtain ⟨h1, h2⟩ := ih (fun t' h => hts t' (List.mem_cons_of_mem _ h)) _ hg'
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, eVal_bsub_PC R hC g t.1 t.2 hg ht, List.map_cons, List.sum_cons]
    ring

/-- **P8-S4's remainder value** (`gVal_remBlocksPC`): the remainder's integrand is `g − Σ_b blockVal b`. -/
theorem gVal_remBlocksPC (hC : CHyp inp.C) (hd : inp.den ≠ 0) (bs : List (PQ × List (PQ × AElt)))
    (R : AlgReal inp Ck L)
    (hb : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0)
    (hlen : ∀ b ∈ bs, ∀ cu ∈ b.2, cu.2.num.length ≤ inp.C.n) :
    (remBlocksP inp bs).d ≠ 0 ∧ (R.toRem (remBlocksP inp bs)).gVal = R.gVal - (bs.map (blockVal R)).sum := by
  rw [remBlocksP, ← List.foldl_flatMap]
  set terms : PQ × List (PQ × AElt) → List (BElt × ℚ) := fun b =>
    (factorQ b.1).flatMap fun fe => b.2.flatMap fun cu => ldTermsP inp.C fe.1 cu with hterms
  have hts : ∀ t ∈ bs.flatMap terms, t.1.d ≠ 0 := fun t ht => by
    obtain ⟨b, hb', ht⟩ := List.mem_flatMap.1 ht
    exact (block_termsPC hC R b (hb b hb') (hlen b hb')).1 t ht
  obtain ⟨hd', hv⟩ := eVal_foldl_bsubPC hC R (bs.flatMap terms) hts (P4.gP inp) hd
  refine ⟨hd', ?_⟩
  rw [gVal_remIn_PC R hC, hv, eVal_gPC R hC]
  have hsum : ((bs.flatMap terms).map fun t => algebraMap ℚ L t.2 *
      (toGC R hC).eVal (powB inp.C.n) t.1).sum = (bs.map (blockVal R)).sum := by
    simp only [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun b hb' => ?_)
    exact (block_termsPC hC R b (hb b hb') (hlen b hb')).2
  rw [hsum]

end Val

end Risch.GC.C6c
