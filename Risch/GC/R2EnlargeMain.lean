import Risch.GC.R2Enlarge
import Risch.GC.R2Bridge
import Risch.GC.R2Spec

/-!
# C1, P5: the enlarge lemma (ADR 0065 §11.4, T1–T3), assembly

`enlarge_spec`: one `.enlarge` round keeps the invariant and lowers the discriminant's degree by at least 2.
The round's intermediate values are named here (`TOf`, `dgOf`, …, `newBOf`) and `round_enlarge` identifies the
`.enlarge` branch with them.
-/

namespace Risch.GC.R2

open CompPoly Risch.Diag
open Risch.GC.K (toMatR toMat toMatR_mmul toMat_mmul toMatR_eq_of_meq)

variable {K : Type} [Field K] [DecidableEq K]

/-- The round's partial certificate (`c0` in `round`). -/
def c1Of (C : Curve K) (B : OrderBasis K) (p : Poly K) : MaxCert K :=
  { (default : MaxCert K) with one := (tables C B).1, m := (tables C B).2, p := p }

/-- The trace matrix of the current tables. -/
def TOf (C : Curve K) (B : OrderBasis K) : Mat K := traceT (tables C B).2 C.n
def dgOf (C : Curve K) (B : OrderBasis K) : Mat K × Mat K × Mat K × List (Poly K) := diagT (TOf C B) C.n
def gOf (C : Curve K) (B : OrderBasis K) (p : Poly K) : List (Poly K) :=
  (dgOf C B).2.2.2.map fun di => (gcdB p di).1
def hOf (C : Curve K) (B : OrderBasis K) (p : Poly K) : List (Poly K) := (gOf C B p).map fun gi => p / gi
def GOf (C : Curve K) (B : OrderBasis K) (p : Poly K) (j : ℕ) : List (Poly K) :=
  (List.range C.n).map fun r => mget (dgOf C B).2.1 r j * lget (hOf C B p) j
def CwOf (C : Curve K) (B : OrderBasis K) (p : Poly K) : List (List (List (Poly K))) :=
  (List.range C.n).map fun j => (List.range C.n).map fun mm =>
    let v := mvec (dgOf C B).2.2.1 C.n C.n (cmul (c1Of C B p) C.n
      ((List.range C.n).map fun t => if t = mm then 1 else 0) (GOf C B p j))
    (List.range C.n).map fun l => lget v l / lget (hOf C B p) l
def PhiOf (C : Curve K) (B : OrderBasis K) (p : Poly K) : Mat K :=
  (List.range (C.n * C.n)).map fun jl =>
    (List.range C.n).map fun mm => lget (((CwOf C B p).getD (jl / C.n) []).getD mm []) (jl % C.n)

/-- The enlarge branch's generator matrix `[Lc·I | (V2_{·i} mod g2ᵢ)·Lc/g2ᵢ]`. -/
def gensOf (n : ℕ) (V2 : Mat K) (g2 : List (Poly K)) : List (List (Poly K)) :=
  let Lc := g2.foldl (· * ·) 1
  ((List.range n).map fun i => (List.range n).map fun r => if r = i then Lc else 0) ++
  (List.range n).map fun i =>
    let gi := lget g2 i
    (List.range n).map fun r => (mget V2 r i - (mget V2 r i / gi) * gi) * (Lc / gi)

/-- `M·V3` for the generator matrix. -/
def MVOf (n : ℕ) (V2 : Mat K) (g2 : List (Poly K)) : Mat K :=
  let Mg := ofCols (gensOf n V2 g2) n
  mmul Mg (toL (diag eucPoly (ofL Mg n (n + n))).V) n (n + n) (n + n)

/-- The enlarge branch's new basis. -/
def newBOf (C : Curve K) (B : OrderBasis K) (p : Poly K) : OrderBasis K :=
  let n := C.n
  let V2 := (stackDiag (PhiOf C B p) p n).1
  let g2 := (stackDiag (PhiOf C B p) p n).2
  let Lc := g2.foldl (· * ·) 1
  let MV := MVOf n V2 g2
  let dall := B.den.foldl (· * ·) 1
  let num (r : ℕ) := B.num.getD r []
  let newNum := (List.range n).map fun j =>
    (List.range n).foldl (fun acc r => ladd acc (lscale (mget MV r j * (dall / lget B.den r)) (num r))) []
  let newDen := (List.range n).map fun _ => Lc * dall
  let norm := (List.range n).map fun j =>
    let nj := (newNum.getD j []).map id
    let gj := nj.foldl (fun acc x => (gcdB acc x).1) (lget newDen j)
    let gj := if gj = 0 then 1 else gj
    (nj.map (· / gj), lget newDen j / gj)
  ⟨norm.map (·.1), norm.map (·.2)⟩

theorem round_enlarge {C : Curve K} {B B' : OrderBasis K} {p : Poly K} (he : round C B p = .enlarge B') :
    stopPR (PhiOf C B p) p C.n = none ∧ B' = newBOf C B p := by
  unfold round at he
  simp only at he
  split at he
  · cases he
  · rename_i hnone
    cases he
    exact ⟨hnone, rfl⟩

/-! ## D1's identities over `K[x]` -/

section D1map

local notation "tp" => CPolynomial.toPoly

/-- `toPoly` as a ring hom. -/
noncomputable def tpH : Poly K →+* Polynomial K := (CPolynomial.ringEquiv (R := K)).toRingHom

lemma tpH_apply (a : Poly K) : tpH a = tp a := rfl

lemma toMatR_toL {r c : ℕ} (M : Matrix (Fin r) (Fin c) (Poly K)) : toMatR (toL M) r c = M.map tpH := by
  ext i j; simp [toMatR, mget_toL _ _ _ i.2 j.2, tpH_apply]

lemma ofL_map (M : Mat K) (r c : ℕ) : (ofL M r c).map tpH = toMatR M r c := by
  ext i j; simp [toMatR, ofL, tpH_apply]

/-- D1 over `K[x]`: `U·M·V = A` diagonal, `Vi·V = 1`, `U` has a left inverse (all mapped by `toPoly`). -/
theorem diag_map (M : Mat K) (r c : ℕ) :
    let s := diag eucPoly (ofL M r c)
    toMatR (toL s.U) r r * toMatR M r c * toMatR (toL s.V) c c = s.A.map tpH ∧
      toMatR (toL s.Vi) c c * toMatR (toL s.V) c c = 1 ∧
      (∃ Ui : Matrix (Fin r) (Fin r) (Polynomial K), Ui * toMatR (toL s.U) r r = 1) ∧
      ∀ (i : Fin r) (j : Fin c), i.1 ≠ j.1 → s.A.map tpH i j = 0 := by
  intro s
  obtain ⟨h1, h2, h3⟩ := diag_spec eucPoly (ofL M r c)
  obtain ⟨Ui, hUi⟩ := diag_U_inv eucPoly (ofL M r c)
  simp only [toMatR_toL]
  rw [← ofL_map M r c]
  refine ⟨?_, ?_, ⟨Ui.map tpH, ?_⟩, fun i j hij => ?_⟩
  · rw [← Matrix.map_mul, ← Matrix.map_mul, h1]
  · rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero tpH) (map_one tpH)]
  · rw [← Matrix.map_mul, hUi, Matrix.map_one _ (map_zero tpH) (map_one tpH)]
  · simp only [Matrix.map_apply]; rw [show s.A i j = 0 from h3 i j hij, map_zero]

end D1map

/-! ## The trace matrix and its diagonal form -/

section Trace

local notation "tp" => CPolynomial.toPoly

lemma toMat_eq_toMatR (M : Mat K) (n : ℕ) : toMat M n = toMatR M n n := rfl

/-- The producer's `traceT` is the checker's `Tlist`. -/
lemma traceT_eq_Tlist (c : MaxCert K) (n : ℕ) : traceT c.m n = KR.Tlist c n := by
  simp only [traceT, KR.Tlist, lsum_eq, m3]

lemma TOf_eq (C : Curve K) (B : OrderBasis K) (p : Poly K) : TOf C B = KR.Tlist (c1Of C B p) C.n :=
  traceT_eq_Tlist (c1Of C B p) C.n

/-- The round's diagonal data over `K[x]`. -/
noncomputable def Um (C : Curve K) (B : OrderBasis K) : Matrix (Fin C.n) (Fin C.n) (Polynomial K) :=
  toMatR (dgOf C B).1 C.n C.n
noncomputable def Vm (C : Curve K) (B : OrderBasis K) : Matrix (Fin C.n) (Fin C.n) (Polynomial K) :=
  toMatR (dgOf C B).2.1 C.n C.n
noncomputable def Vim (C : Curve K) (B : OrderBasis K) : Matrix (Fin C.n) (Fin C.n) (Polynomial K) :=
  toMatR (dgOf C B).2.2.1 C.n C.n
noncomputable def dm (C : Curve K) (B : OrderBasis K) (i : Fin C.n) : Polynomial K := tp (lget (dgOf C B).2.2.2 i)

theorem dg_spec (C : Curve K) (B : OrderBasis K) (p : Poly K) :
    Um C B * KR.Tm (c1Of C B p) C.n * Vm C B = Matrix.diagonal (dm C B) ∧ Vim C B * Vm C B = 1 ∧
      ∃ Ui, Ui * Um C B = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := diag_map (TOf C B) C.n C.n
  refine ⟨?_, h2, h3⟩
  rw [KR.Tm, ← TOf_eq C B p, toMat_eq_toMatR]
  refine (h1.trans ?_)
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.diagonal_apply, dm, dgOf, diagT, lget, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]
  by_cases hij : i = j
  · subst hij; simp [tpH_apply]
  · rw [if_neg hij]
    have := h4 i j (fun h => hij (Fin.ext h))
    simpa [Matrix.map_apply] using this

end Trace

/-! ## The trace radical in the function field -/

section Rad

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial K

open Risch.GC.Bridge

variable {C : Curve K} {B : OrderBasis K} {p : Poly K} [Nontrivial (FF C)]
  (hF : KR.BasisFacts C B (c1Of C B p))
include hF

/-- The trace radical of `Λ` at `p`. -/
local notation "Irad" => Maximal.traceRad (KR.ord hF) (tp p)

lemma traceRad_ideal {x z : FF C} (hx : x ∈ KR.ord hF) (hz : z ∈ Irad) : x * z ∈ Irad := by
  obtain ⟨hzO, htr⟩ := hz
  refine ⟨(KR.ord hF).mul_mem hx hzO, fun w => ?_⟩
  have := htr (⟨x, hx⟩ * w)
  rwa [show (⟨x * z, (KR.ord hF).mul_mem hx hzO⟩ : KR.ord hF) * w = ⟨z, hzO⟩ * (⟨x, hx⟩ * w) by
    apply Subtype.ext; simp only [Subalgebra.coe_mul]; ring]

lemma memI_iff (x : Fin C.n → A) : KR.elt B C x ∈ Irad ↔ InP (tp p) (Matrix.mulVec (KR.Tm (c1Of C B p) C.n) x) := by
  constructor
  · intro hz
    obtain ⟨x', he, hx'⟩ := KR.traceRad_coords hF hz
    rwa [KR.elt_injective hF he]
  · intro hx
    refine ⟨KR.elt_mem hF x, fun w => ?_⟩
    obtain ⟨y, hy⟩ := (KR.mem_ord_iff hF w.1).1 w.2
    have hw : w = ⟨KR.elt B C y, KR.elt_mem hF y⟩ := Subtype.ext hy.symm
    rw [hw, KR.elt_coe hF y, Finset.mul_sum, map_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    refine Ideal.mul_mem_left _ _ ?_
    have : Algebra.trace A (KR.ord hF) (⟨KR.elt B C x, KR.elt_mem hF x⟩ * KR.bO hF j) =
        Matrix.mulVec (KR.Tm (c1Of C B p) C.n) x j := by
      rw [KR.elt_coe hF x, Finset.sum_mul, map_sum, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, map_smul, KR.traceA_mul hF, smul_eq_mul, ← KR.Tm, KR.Tm_symm hF, mul_comm]
    rw [this, Ideal.mem_span_singleton]
    exact hx j

omit hF in
lemma elt_add (x y : Fin C.n → A) : KR.elt B C (x + y) = KR.elt B C x + KR.elt B C y := by
  simp only [KR.elt, Pi.add_apply, add_smul, Finset.sum_add_distrib]

omit hF in
lemma elt_mulVec (M : Matrix (Fin C.n) (Fin C.n) A) (w : Fin C.n → A) :
    KR.elt B C (Matrix.mulVec M w) = ∑ l, w l • KR.elt B C (fun r => M r l) := by
  simp only [KR.elt, Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]

end Rad

/-! ## The round's gcd data -/

section GcdData

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial K

variable {C : Curve K} {B : OrderBasis K} {p : Poly K}

noncomputable def gv (C : Curve K) (B : OrderBasis K) (p : Poly K) (i : Fin C.n) : A := tp (lget (gOf C B p) i)
noncomputable def hv (C : Curve K) (B : OrderBasis K) (p : Poly K) (i : Fin C.n) : A := tp (lget (hOf C B p) i)
noncomputable def alv (C : Curve K) (B : OrderBasis K) (p : Poly K) (i : Fin C.n) : A :=
  tp (gcdB p (lget (dgOf C B).2.2.2 i)).2.1
noncomputable def bev (C : Curve K) (B : OrderBasis K) (p : Poly K) (i : Fin C.n) : A :=
  tp (gcdB p (lget (dgOf C B).2.2.2 i)).2.2

lemma lget_gOf (i : Fin C.n) : lget (gOf C B p) i = (gcdB p (lget (dgOf C B).2.2.2 i)).1 := by
  have hl : (dgOf C B).2.2.2.length = C.n := by simp [dgOf, diagT]
  simp only [gOf, lget, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by rw [hl]; exact i.2)]
  simp

lemma lget_hOf (i : Fin C.n) : lget (hOf C B p) i = p / lget (gOf C B p) i := by
  have hl : (gOf C B p).length = C.n := by simp [gOf, dgOf, diagT]
  simp only [hOf, lget, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by rw [hl]; exact i.2)]
  simp

variable (hp : tp p ≠ 0)
include hp

lemma gv_dvd_p (i : Fin C.n) : gv C B p i ∣ tp p := by
  rw [gv, lget_gOf]; exact gcdB_dvd_left _ _

lemma gv_dvd_d (i : Fin C.n) : gv C B p i ∣ dm C B i := by
  rw [gv, lget_gOf, dm]; exact gcdB_dvd_right _ _

lemma gv_ne (i : Fin C.n) : gv C B p i ≠ 0 := fun h0 => hp (by
  have := gv_dvd_p (B := B) hp i; rw [h0] at this; exact zero_dvd_iff.1 this)

lemma p_eq_gh (i : Fin C.n) : tp p = gv C B p i * hv C B p i := by
  rw [hv, lget_hOf, div_poly_eq, ← gv, EuclideanDomain.mul_div_cancel' (gv_ne hp i) (gv_dvd_p hp i)]

lemma bez_g (i : Fin C.n) : alv C B p i * tp p + bev C B p i * dm C B i = gv C B p i := by
  have := congrArg CPolynomial.toPoly (gcdB_spec p (lget (dgOf C B).2.2.2 i)).1
  simpa [alv, bev, gv, dm, lget_gOf, CPolynomial.toPoly_add, CPolynomial.toPoly_mul] using this

lemma gv_great (i : Fin C.n) (z : A) (hzd : z ∣ dm C B i) (hzp : z ∣ tp p) : z ∣ gv C B p i := by
  rw [gv, lget_gOf]; exact dvd_gcdB hzp hzd

end GcdData


end Risch.GC.R2
