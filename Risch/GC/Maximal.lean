import Risch.GC.OrderGlue
import Risch.GC.K.Maximal
import Risch.K0.CompatPl

/-!
# General curves: maximality (ADR 0025 S3, S4; stage G1b)

`checkMaxAt` (G1-E4) read in the function field `FF C`:
* the basis elements `bⱼ = yval(numⱼ) / denⱼ`, their products (`m`), and `1` (`one`);
* `b` is a `ℚ(x)`-basis of `FF C` (`det N ≠ 0`), and its `ℚ[x]`-span is a subalgebra `O`;
* traces and the discriminant (`T` from `m`), the trace radical in coordinates;
* the Smith witnesses, (c4) and (c5) give the hypotheses of `Maximal.mem_of_local`.
Then S3 (`mem_span_of_checkMaxAt`) and S4 (`span_eq_integralClosure`).
-/

open Polynomial CompPoly

namespace Risch.GC

section Field

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma toPolyK_ne_zero : C.toPolyK ≠ 0 := by
  k0wrapH Risch.GC.K.toPolyK_ne_zero

noncomputable instance instFiniteDimensionalFF : FiniteDimensional (RatFunc ℚ) (FF C) :=
  (AdjoinRoot.powerBasis (toPolyK_ne_zero C)).finite

end Field

/-! ## Products as lists -/

lemma toPoly_denExcept (B : OrderBasis) (n j : ℕ) :
    CPolynomial.toPoly (denExcept B n j) =
      (((List.range n).filter (· ≠ j)).map fun k => CPolynomial.toPoly (lget B.den k)).prod := by
  k0wrapH Risch.GC.K.toPoly_denExcept

lemma toPoly_denAll (B : OrderBasis) (n : ℕ) :
    CPolynomial.toPoly (denExcept B n n) =
      ((List.range n).map fun k => CPolynomial.toPoly (lget B.den k)).prod := by
  k0wrapH Risch.GC.K.toPoly_denAll

lemma toPoly_denExcept_mul (B : OrderBasis) (n k : ℕ) (hk : k < n) :
    CPolynomial.toPoly (denExcept B n k) * CPolynomial.toPoly (lget B.den k) =
      CPolynomial.toPoly (denExcept B n n) := by
  k0wrapH Risch.GC.K.toPoly_denExcept_mul

section Elements

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis)

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma algebraMap_injective : Function.Injective ιA := by
  k0wrapH Risch.GC.K.algebraMap_injective

/-- `bⱼ = yval(numⱼ) / denⱼ`. -/
noncomputable def bE (j : ℕ) : FF C :=
  yval C (B.num.getD j []) * (ιA (CPolynomial.toPoly (lget B.den j)))⁻¹

lemma yval_eq_sum (u : List PQ) (N : ℕ) (hu : u.length ≤ N) :
    yval C u = ∑ i ∈ Finset.range N, ιA (CPolynomial.toPoly (lget u i)) * yF C ^ i := by
  k0wrapH Risch.GC.K.yval_eq_sum

lemma yval_foldl_ladd (g : ℕ → List PQ) (n : ℕ) :
    yval C ((List.range n).foldl (fun acc k => ladd acc (g k)) []) =
      ∑ k ∈ Finset.range n, yval C (g k) := by
  k0wrapH Risch.GC.K.yval_foldl_ladd

variable {C B}

/-- The facts the order checks give in the function field. -/
structure OrderFacts (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (c : MaxCert) :
    Prop where
  valid : C.low.length = C.n ∧ 2 ≤ C.n
  len : ∀ j < C.n, (B.num.getD j []).length ≤ C.n
  den_ne : ∀ j < C.n, lget B.den j ≠ 0
  mul : ∀ i < C.n, ∀ j < C.n,
    bE C B i * bE C B j = ∑ k ∈ Finset.range C.n,
      algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly (m3 c i j k)) * bE C B k
  one : 1 = ∑ j ∈ Finset.range C.n,
      algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly (lget c.one j)) * bE C B j

/-- The facts Round-2's (c0) and (c1) give: the order facts and `det N ≠ 0`. The lemmas below that
need no more than these take this hypothesis, so a basis checked by (c0)–(c1) alone (ADR 0054's
closed-form bases) reaches them; `checkMaxAt_basis` gives it from `checkMaxAt`. -/
structure BasisFacts (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (c : MaxCert) :
    Prop where
  order : OrderFacts C B c
  det : mdet ((List.range C.n).map fun i => (List.range C.n).map fun j =>
      lget (B.num.getD j []) i) C.n ≠ 0

end Elements

/-! ### Debt 21 S3: the order and basis facts at `K = ℚ` (moved verbatim from `Risch.K0.DivToK`) -/

section ToK

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

theorem _root_.Risch.K0.Wrap.orderFacts_toK {B : OrderBasis} {mc : MaxCert} (h : OrderFacts C B mc) :
    Risch.GC.K.OrderFacts C B mc := ⟨h.1, h.2, h.3, h.4, h.5⟩

theorem _root_.Risch.K0.Wrap.basisFacts_toK {B : OrderBasis} {mc : MaxCert} (h : BasisFacts C B mc) :
    Risch.GC.K.BasisFacts C B mc := ⟨Risch.K0.Wrap.orderFacts_toK h.1, h.2⟩

theorem _root_.Risch.K0.Wrap.orderFacts_ofK {B : OrderBasis} {mc : MaxCert} (h : Risch.GC.K.OrderFacts C B mc) :
    OrderFacts C B mc := ⟨h.1, h.2, h.3, h.4, h.5⟩

theorem _root_.Risch.K0.Wrap.basisFacts_ofK {B : OrderBasis} {mc : MaxCert} (h : Risch.GC.K.BasisFacts C B mc) :
    BasisFacts C B mc := ⟨Risch.K0.Wrap.orderFacts_ofK h.1, h.2⟩

end ToK



section Facts

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {c : MaxCert}

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma checkMaxAt_order (h : checkMaxAt C B c = true) : OrderFacts C B c := by
  k0wrapH Risch.GC.K.checkMaxAt_order

lemma checkMaxAt_basis (h : checkMaxAt C B c = true) : BasisFacts C B c := by
  k0wrapH Risch.GC.K.checkMaxAt_basis

end Facts

/-! ## Linear independence: a `ℚ(x)`-basis of the function field -/

section Indep

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma natDegree_toPolyK (hv : C.low.length = C.n) : C.toPolyK.natDegree = C.n := by
  k0wrapH Risch.GC.K.natDegree_toPolyK

lemma finrank_FF (hv : C.low.length = C.n) : Module.finrank (RatFunc ℚ) (FF C) = C.n := by
  k0wrapH Risch.GC.K.finrank_FF

/-- `1, y, …, y^(n−1)` are linearly independent over `ℚ(x)`. -/
lemma powers_indep (hv : C.low.length = C.n) (g : ℕ → RatFunc ℚ)
    (hg : ∑ i ∈ Finset.range C.n, g i • yF C ^ i = 0) : ∀ i < C.n, g i = 0 := by
  k0wrapH Risch.GC.K.powers_indep

lemma mget_numMat (B : OrderBasis) (n i j : ℕ) (hi : i < n) (hj : j < n) :
    mget ((List.range n).map fun i => (List.range n).map fun j => lget (B.num.getD j []) i) i j =
      lget (B.num.getD j []) i := by
  k0wrapH Risch.GC.K.mget_numMat

/-- The basis elements are linearly independent over `ℚ(x)` (`det N ≠ 0`). -/
lemma bE_indep_of {B : OrderBasis} {c : MaxCert} (h : BasisFacts C B c) :
    LinearIndependent (RatFunc ℚ) (fun j : Fin C.n => bE C B j) := by
  k0wrapH Risch.GC.K.bE_indep_of

end Indep

/-! ## The order `O` and its bases -/

section Order

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {c : MaxCert}
  (h : BasisFacts C B c)
include h

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- The basis vectors. -/
noncomputable def bv (B : OrderBasis) (C : Curve) [Fact (Irreducible C.toPolyK)] :
    Fin C.n → FF C := fun j => bE C B j

lemma bv_eq_elem : bv B C = B.elem C := by
  k0wrapH Risch.GC.K.bv_eq_elem

lemma bv_mul_mem (i j : Fin C.n) :
    bv B C i * bv B C j ∈ Submodule.span (Polynomial ℚ) (Set.range (bv B C)) := by
  exact Risch.GC.K.bv_mul_mem (h := Risch.K0.Wrap.basisFacts_toK h) i j

lemma one_mem_span : (1 : FF C) ∈ Submodule.span (Polynomial ℚ) (Set.range (bv B C)) := by
  exact Risch.GC.K.one_mem_span (h := Risch.K0.Wrap.basisFacts_toK h)

/-- The order `O`: the `ℚ[x]`-span of the basis, a subalgebra. -/
noncomputable def ord : Subalgebra (Polynomial ℚ) (FF C) where
  carrier := Submodule.span (Polynomial ℚ) (Set.range (bv B C))
  mul_mem' {x y} hx hy := by
    have := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨u, ⟨i, rfl⟩, v, ⟨j, rfl⟩, rfl⟩
    exact bv_mul_mem h i j
  add_mem' := Submodule.add_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (one_mem_span h)

lemma bv_indepA : LinearIndependent (Polynomial ℚ) (bv B C) := by
  k0wrapH Risch.GC.K.bv_indepA

/-- The `ℚ(x)`-basis of `FF C`. -/
noncomputable def bK : Module.Basis (Fin C.n) (RatFunc ℚ) (FF C) :=
  haveI : Nonempty (Fin C.n) := ⟨⟨0, by have := h.order.valid.2; omega⟩⟩
  basisOfLinearIndependentOfCardEqFinrank (bE_indep_of C h)
    (by rw [Fintype.card_fin, finrank_FF C h.order.valid.1])

lemma bK_apply (i : Fin C.n) : bK h i = bv B C i := by
  k0wrapH Risch.GC.K.bK_apply

/-- The `ℚ[x]`-basis of `O`. -/
noncomputable def bO : Module.Basis (Fin C.n) (Polynomial ℚ) (ord h) :=
  Module.Basis.span (bv_indepA h)

end Order

/-! ## Traces and the discriminant -/

section TraceDefs

variable {c : MaxCert}

/-- The structure constants as polynomials. -/
noncomputable def mm (c : MaxCert) (i j k : ℕ) : Polynomial ℚ := CPolynomial.toPoly (m3 c i j k)

/-- `Tr(b_k)` as the checker computes it. -/
noncomputable def trb (c : MaxCert) (n k : ℕ) : Polynomial ℚ := ∑ j ∈ Finset.range n, mm c k j j

/-- The checker's trace matrix (the list in (c2)). -/
def Tlist (c : MaxCert) (n : ℕ) : Mat :=
  (List.range n).map fun i => (List.range n).map fun j =>
    ((List.range n).map fun k => m3 c i j k *
      lget ((List.range n).map fun k => ((List.range n).map fun j => m3 c k j j).sum) k).sum

end TraceDefs

section Trace

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {c : MaxCert}
  (h : BasisFacts C B c)
include h

local notation "κ" => algebraMap (Polynomial ℚ) (RatFunc ℚ)

end Trace

/-! ## Elements from coordinate lists -/

section Coords

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {c : MaxCert}

/-- The element with coordinate list `u` (in the basis `b`). -/
noncomputable def vecL (B : OrderBasis) (C : Curve) [Fact (Irreducible C.toPolyK)] (u : List PQ) :
    FF C :=
  ∑ i : Fin C.n, CPolynomial.toPoly (lget u i) • bv B C i

lemma list_sum_flatMap_range {M : Type*} [AddCommMonoid M] (g : ℕ → List M) (n : ℕ) :
    ((List.range n).flatMap g).sum = ∑ i ∈ Finset.range n, (g i).sum := by
  k0wrapH Risch.GC.K.list_sum_flatMap_range

variable (h : BasisFacts C B c)
include h

lemma bv_mul (i j : Fin C.n) : bv B C i * bv B C j = ∑ k : Fin C.n, mm c i j k • bv B C k := by
  k0wrapH Risch.GC.K.bv_mul

lemma vecL_cmul (u v : List PQ) : vecL B C (cmul c C.n u v) = vecL B C u * vecL B C v := by
  k0wrapH Risch.GC.K.vecL_cmul

lemma vecL_one : vecL B C c.one = 1 := by
  k0wrapH Risch.GC.K.vecL_one

lemma vecL_mem (u : List PQ) : vecL B C u ∈ ord h := by
  exact Risch.GC.K.vecL_mem (h := Risch.K0.Wrap.basisFacts_toK h) u

end Coords

section CoordsCert

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {c : MaxCert}
  (h : checkMaxAt C B c = true)
include h

end CoordsCert

/-! ## The certificate's (c2)–(c5) over `ℚ[x]` -/

section CertDefs

/-- The generator lists `G_j` of (c4) and (c5): column `j` of `V`, times `h_j`. -/
def Glist (c : MaxCert) (n j : ℕ) : List PQ := (List.range n).map fun r => mget c.V r j * lget c.h j

/-- `Φ` of (c5). -/
def PhiL (c : MaxCert) (n : ℕ) : Mat := (List.range (n * n)).map fun jl =>
  (List.range n).map fun mm => lget ((c.Cw.getD (jl / n) []).getD mm []) (jl % n)

/-- `diag d` of (c3). -/
def diagL (d : List PQ) (n : ℕ) : Mat :=
  (List.range n).map fun i => (List.range n).map fun j => if i = j then lget d i else 0

/-- `1 + p R` of (c5). -/
def idpR (c : MaxCert) (n : ℕ) : Mat :=
  (List.range n).map fun i => (List.range n).map fun j =>
    (if i = j then (1 : PQ) else 0) + c.p * mget c.R i j

/-- The facts (c2)–(c5), as the checker states them. -/
structure CertFacts (n : ℕ) (c : MaxCert) : Prop where
  disc : mdet (Tlist c n) n = c.a * c.w
  aa : c.a * c.a₂ = c.p ^ c.e
  cop : c.al' * c.w + c.be' * c.p = 1
  st : c.s * c.p + c.t * CPolynomial.derivative c.p = 1
  smith : meq (mmul (mmul c.U (Tlist c n) n n n) c.V n n n) (diagL c.d n) n n = true
  vi : meq (mmul c.Vi c.V n n n) (mid n) n n = true
  gh : ∀ i < n, c.p = lget c.g i * lget c.h i ∧
    lget c.al i * c.p + lget c.be i * lget c.d i = lget c.g i
  c4 : ∀ code < n ^ c.k, ∀ x ∈ ((List.range c.k).map fun t => code / n ^ t % n).foldl
      (fun acc j => cmul c n acc (Glist c n j)) c.one, x % c.p = 0
  cw : ∀ j < n, ∀ mm < n, leqN n (cmul c n ((List.range n).map fun t => if t = mm then (1 : PQ) else 0)
      (Glist c n j)) ((List.range n).map fun r => ((List.range n).map fun l =>
        mget c.V r l * lget c.h l * lget ((c.Cw.getD j []).getD mm []) l).sum) = true
  psi : meq (mmul c.Psi (PhiL c n) n (n * n) n) (idpR c n) n n = true

end CertDefs

section CertFacts

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {c : MaxCert}
  (h : BasisFacts C B c)
include h

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial ℚ
local notation "P" => algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly c.p)

/-- The element with coordinate vector `x`. -/
noncomputable def elt (B : OrderBasis) (C : Curve) [Fact (Irreducible C.toPolyK)] (x : Fin C.n → A) :
    FF C :=
  ∑ i, x i • bv B C i

/-- The checker's matrices over `ℚ[x]`. -/
noncomputable abbrev Tm (c : MaxCert) (n : ℕ) := toMat (Tlist c n) n

end CertFacts

/-! ## Digit codes for (c4) -/

section Codes

/-- `Σ σ t · nᵗ`, built from the lowest digit up. -/
def codeOf (n : ℕ) : {k : ℕ} → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, σ => σ 0 + n * codeOf n (Fin.tail σ)

end Codes

section Local

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {c : MaxCert}
  (h : checkMaxAt C B c = true)
include h

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial ℚ
local notation "P" => algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly c.p)

/-- The generators `G_l = Σ_r V_rl h_l b_r`. -/
noncomputable def Gel (B : OrderBasis) (C : Curve) [Fact (Irreducible C.toPolyK)] (c : MaxCert)
    (l : ℕ) : FF C :=
  vecL B C (Glist c C.n l)

/-- `p O` as an `A`-submodule. -/
noncomputable def pO : Submodule A (FF C) where
  carrier := {x | ∃ o ∈ ord (checkMaxAt_basis h), x = P * o}
  add_mem' := by
    rintro _ _ ⟨o, ho, rfl⟩ ⟨o', ho', rfl⟩; exact ⟨o + o', add_mem ho ho', by ring⟩
  zero_mem' := ⟨0, zero_mem _, by ring⟩
  smul_mem' := by
    rintro r _ ⟨o, ho, rfl⟩
    exact ⟨r • o, Subalgebra.smul_mem _ ho r, by rw [Algebra.smul_def, Algebra.smul_def]; ring⟩

/-- The hypothesis `hk` of `Maximal.mem_of_local`. -/
lemma hk (f : Fin c.k → FF C) (hf : ∀ j, f j ∈ Maximal.traceRad (ord (checkMaxAt_basis h)) (tp c.p)) :
    ∃ o ∈ ord (checkMaxAt_basis h), ∏ j, f j = P * o := by
  k0wrapH Risch.GC.K.hk

end Local

/-! ## Injectivity from (c5) -/

section Inj

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {c : MaxCert}
  (h : checkMaxAt C B c = true)
include h

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial ℚ
local notation "P" => algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly c.p)

/-- The multiplication witnesses `Cw` as polynomials. -/
noncomputable def Cw' (c : MaxCert) (j m l : ℕ) : A := tp (lget ((c.Cw.getD j []).getD m []) l)

/-- The hypothesis `hinj` of `Maximal.mem_of_local`. -/
lemma hinj (o : FF C) (ho : o ∈ ord (checkMaxAt_basis h))
    (hyp : ∀ i ∈ Maximal.traceRad (ord (checkMaxAt_basis h)) (tp c.p),
      ∃ i' ∈ Maximal.traceRad (ord (checkMaxAt_basis h)) (tp c.p), o * i = P * i') :
    ∃ o' ∈ ord (checkMaxAt_basis h), o = P * o' := by
  k0wrapH Risch.GC.K.hinj

end Inj

/-! ## S3 and S4 -/

section Statements

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial ℚ

/-- **S3 (G1).** Local maximality: an integral element that a power of `p` brings into the span is
in the span. -/
theorem mem_span_of_checkMaxAt (B : OrderBasis) (c : MaxCert) (h : checkMaxAt C B c = true)
    (z : FF C) (hz : IsIntegral (Polynomial ℚ) z)
    (hk : ∃ k : ℕ, (CPolynomial.toPoly c.p) ^ k • z ∈ B.span C) : z ∈ B.span C := by
  k0wrapH Risch.GC.K.mem_span_of_checkMaxAt

/-- **S4 (G1).** Global maximality: the span is the integral closure of `ℚ[x]`. -/
theorem span_eq_integralClosure (B : OrderBasis) (c : MaxCert) (h : checkMax C B c = true) :
    B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule := by
  k0wrapH Risch.GC.K.span_eq_integralClosure

end Statements

end Risch.GC
