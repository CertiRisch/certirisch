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

lemma TOf_eq' {C : Curve K} {B : OrderBasis K} {p : Poly K} :
    traceT (tables C B).2 C.n = KR.Tlist (c1Of C B p) C.n :=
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


/-! ## The generators of the trace radical -/

section Gens

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial K

open Risch.GC.Bridge

variable {C : Curve K} {B : OrderBasis K} {p : Poly K} [Nontrivial (FF C)]
  (hF : KR.BasisFacts C B (c1Of C B p)) (hp : tp p ≠ 0)
include hF hp

local notation "Irad" => Maximal.traceRad (KR.ord hF) (tp p)

/-- `G_l = Σ_r V_{rl} h_l b_r`. -/
noncomputable def Gel (C : Curve K) (B : OrderBasis K) (p : Poly K) [Nontrivial (FF C)] (l : Fin C.n) : FF C :=
  KR.elt B C (fun r => Vm C B r l * hv C B p l)

omit hF hp in
lemma elt_V_h (c' : Fin C.n → A) :
    KR.elt B C (Matrix.mulVec (Vm C B) (fun i => hv C B p i * c' i)) = ∑ l, c' l • Gel C B p l := by
  rw [elt_mulVec]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Gel, mul_comm, ← smul_eq_mul, smul_assoc]
  congr 1
  rw [Algebra.smul_def, ← KR.elt_smul]; congr 1; funext r; ring

/-- **The trace radical is the `K[x]`-span of the `G_l`.** -/
theorem memI_span (z : FF C) : z ∈ Irad ↔ ∃ c' : Fin C.n → A, z = ∑ l, c' l • Gel C B p l := by
  obtain ⟨hUT, hV, Ui, hUi⟩ := dg_spec C B p
  have key := fun x => traceRad_coords_iff hp (KR.Tm (c1Of C B p) C.n) (Um C B) Ui (Vm C B) (Vim C B)
    (dm C B) (gv C B p) (hv C B p) (alv C B p) (bev C B p) hUT hUi hV (p_eq_gh hp) (bez_g hp) (gv_dvd_d hp) x
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ := (KR.mem_ord_iff hF z).1 hz.1
    obtain ⟨c', hc'⟩ := (key x).1 ((memI_iff hF x).1 hz)
    exact ⟨c', by rw [hc', elt_V_h]⟩
  · rintro ⟨c', rfl⟩
    rw [← elt_V_h]
    exact (memI_iff hF _).2 ((key _).2 ⟨c', rfl⟩)

lemma Gel_mem_I (l : Fin C.n) : Gel C B p l ∈ Irad :=
  (memI_span hF hp _).2 ⟨fun l' => if l' = l then 1 else 0, by simp [ite_smul]⟩

/-- The `G_l` are linearly independent over `K[x]`. -/
lemma Gel_indep (c c' : Fin C.n → A) (he : ∑ l, c l • Gel C B p l = ∑ l, c' l • Gel C B p l) : c = c' := by
  obtain ⟨_, hV, _⟩ := dg_spec C B p
  rw [← elt_V_h, ← elt_V_h] at he
  have h1 := KR.elt_injective hF he
  have h2 := congrArg (Matrix.mulVec (Vim C B)) h1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, Matrix.one_mulVec] at h2
  funext l
  have := congrFun h2 l
  exact mul_left_cancel₀ (fun h0 => hp (by rw [p_eq_gh hp l, h0, mul_zero])) this

omit hp in
/-- `p ∈ I`. -/
lemma p_mem_I : algebraMap A (FF C) (tp p) ∈ Irad := by
  refine ⟨(KR.ord hF).algebraMap_mem _, fun w => ?_⟩
  rw [show (⟨algebraMap A (FF C) (tp p), (KR.ord hF).algebraMap_mem _⟩ : KR.ord hF) = algebraMap A (KR.ord hF) (tp p)
    from rfl, ← Algebra.smul_def, map_smul, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

omit hF hp in
lemma vecL_unit (mm : Fin C.n) :
    KR.vecL B C ((List.range C.n).map fun t => if t = mm.1 then (1 : Poly K) else 0) = KR.bv B C mm := by
  rw [KR.vecL]
  rw [Finset.sum_eq_single mm]
  · simp [lget]
  · intro b _ hb
    simp [lget, b.2, Fin.val_ne_of_ne hb]
  · simp

omit hF hp in
lemma vecL_GOf (j : Fin C.n) : KR.vecL B C (GOf C B p j) = Gel C B p j := by
  rw [KR.vecL_eq_elt, Gel]
  congr 1; funext r
  simp [GOf, lget, r.2, CPolynomial.toPoly_mul, Vm, toMatR, hv]

omit hF hp in
lemma ofL_toL {r c : ℕ} (M : Matrix (Fin r) (Fin c) (Poly K)) : ofL (toL M) r c = M :=
  Matrix.ext fun i j => by simp [ofL, mget_toL _ _ _ i.2 j.2]

omit hF hp in
lemma dg_ViV : ofL (dgOf C B).2.2.1 C.n C.n * ofL (dgOf C B).2.1 C.n C.n = 1 := by
  simp only [dgOf, diagT, ofL_toL]
  exact (diag_spec eucPoly (ofL (TOf C B) C.n C.n)).2.1

omit hF in
lemma hOf_ne (l : Fin C.n) : lget (hOf C B p) l ≠ 0 := fun h0 => hp (by
  rw [p_eq_gh (B := B) hp l, hv, h0, CPolynomial.toPoly_zero, mul_zero])

/-- **`Cw` is the multiplication table of the `b_mm` on the `G_j`** (the producer's (c5) coordinates). -/
theorem Cw_spec (j mm : Fin C.n) :
    KR.bv B C mm * Gel C B p j = ∑ l : Fin C.n, tp (lget (((CwOf C B p).getD j []).getD mm []) l) • Gel C B p l := by
  have hmem : KR.bv B C mm * Gel C B p j ∈ Irad :=
    traceRad_ideal hF (Submodule.subset_span ⟨mm, rfl⟩) (Gel_mem_I hF hp j)
  obtain ⟨c', hc'⟩ := (memI_span hF hp _).1 hmem
  set v := cmul (c1Of C B p) C.n ((List.range C.n).map fun t => if t = mm.1 then (1 : Poly K) else 0) (GOf C B p j)
    with hv_def
  have hvL : KR.vecL B C v = KR.elt B C (Matrix.mulVec (Vm C B) (fun i => hv C B p i * c' i)) := by
    rw [hv_def, KR.vecL_cmul hF, vecL_unit, vecL_GOf, hc', elt_V_h]
  rw [KR.vecL_eq_elt] at hvL
  have hcoord := KR.elt_injective hF hvL
  let c'' : List (Poly K) := List.ofFn fun l : Fin C.n => (CPolynomial.ringEquiv (R := K)).symm (c' l)
  have hc'' : ∀ l : Fin C.n, tp (lget c'' l) = c' l := by
    intro l
    simp only [c'', lget, List.getD_eq_getElem?_getD, List.getElem?_ofFn, l.2]
    simp only [List.ofFnNthVal, dif_pos l.2, Option.getD_some, Fin.eta]
    rw [← CPolynomial.ringEquiv_apply]; exact RingEquiv.apply_symm_apply _ _
  have hvr : ∀ r < C.n, lget v r =
      ∑ t ∈ Finset.range C.n, mget (dgOf C B).2.1 r t * (lget (hOf C B p) t * lget c'' t) := by
    intro r hr
    apply CPolynomial.toPoly_injective
    have := congrFun hcoord ⟨r, hr⟩
    simp only at this
    rw [this, Matrix.mulVec, dotProduct, show tp (∑ t ∈ Finset.range C.n,
      mget (dgOf C B).2.1 r t * (lget (hOf C B p) t * lget c'' t)) = ∑ t ∈ Finset.range C.n,
      tp (mget (dgOf C B).2.1 r t * (lget (hOf C B p) t * lget c'' t)) from map_sum tpH _ _,
      ← Fin.sum_univ_eq_sum_range (fun t => tp (mget (dgOf C B).2.1 r t * (lget (hOf C B p) t * lget c'' t)))]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [CPolynomial.toPoly_mul, hc'' t, Vm, toMatR, Matrix.of_apply, hv]
  have hcw := cw_coords (dgOf C B).2.1 (dgOf C B).2.2.1 C.n (hOf C B p) c'' v dg_ViV (fun l hl => hOf_ne hp ⟨l, hl⟩) hvr
  have key : ∀ l : Fin C.n, tp (lget (((CwOf C B p).getD j []).getD mm []) l) = c' l := by
    intro l
    rw [← hc'' l, ← hcw l l.2]
    simp [CwOf, lget, j.2, mm.2, l.2, hv_def]
  rw [hc']
  exact Finset.sum_congr rfl fun l _ => by rw [key l]

/-- `Φ` over `K[x]`. -/
noncomputable def Phim (C : Curve K) (B : OrderBasis K) (p : Poly K) : Matrix (Fin (C.n * C.n)) (Fin C.n) A :=
  toMatR (PhiOf C B p) (C.n * C.n) C.n

omit hF hp in
lemma jl_lt (j l : Fin C.n) : j.1 * C.n + l.1 < C.n * C.n := by
  have := j.2; have := l.2; nlinarith

omit hF hp in
lemma Phim_apply (j l mm : Fin C.n) :
    Phim C B p ⟨j.1 * C.n + l.1, jl_lt j l⟩ mm = tp (lget (((CwOf C B p).getD j []).getD mm []) l) := by
  have hn : 0 < C.n := Nat.pos_of_ne_zero (fun h => by have := j.2; omega)
  have hdiv : (j.1 * C.n + l.1) / C.n = j.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt l.2, zero_add]
  have hmod : (j.1 * C.n + l.1) % C.n = l.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l.2]
  simp only [Phim, toMatR, Matrix.of_apply, PhiOf, mget, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (jl_lt j l), List.getElem?_range mm.2, Option.map_some, Option.getD_some, hdiv, hmod]

/-- **`Φ` represents multiplication on the `G`**: `elt y · G_j = Σ_l (Φ y)_{(j,l)} G_l`. -/
theorem mul_Gel (y : Fin C.n → A) (j : Fin C.n) :
    KR.elt B C y * Gel C B p j =
      ∑ l : Fin C.n, Matrix.mulVec (Phim C B p) y ⟨j.1 * C.n + l.1, jl_lt j l⟩ • Gel C B p l := by
  set cw : Fin C.n → Fin C.n → A := fun mm l => tp (lget (((CwOf C B p).getD j []).getD mm []) l) with hcw
  have h1 : KR.elt B C y * Gel C B p j = ∑ mm : Fin C.n, y mm • ∑ l : Fin C.n, cw mm l • Gel C B p l := by
    rw [KR.elt, Finset.sum_mul]
    refine Finset.sum_congr rfl fun mm _ => ?_
    rw [smul_mul_assoc, Cw_spec hF hp j mm]
  have h2 : ∀ l : Fin C.n, Matrix.mulVec (Phim C B p) y ⟨j.1 * C.n + l.1, jl_lt j l⟩ = ∑ mm, y mm * cw mm l := by
    intro l
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun mm _ => ?_
    rw [Phim_apply, mul_comm]
  rw [h1]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h2 l, Finset.sum_smul]

end Gens

/-! ## The stacked diagonal form -/

section Stack

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial K

open Risch.GC.Bridge

/-- `[Φ mod p ; p·I]`. -/
def SstOf (Phi : Mat K) (p : Poly K) (n : ℕ) : Mat K :=
  (Phi.map fun row => row.map fun x => x - (x / p) * p) ++
    (List.range n).map fun i => (List.range n).map fun j => if i = j then p else 0

def s2Of (C : Curve K) (B : OrderBasis K) (p : Poly K) : St (Poly K) (C.n * C.n + C.n) C.n :=
  diag eucPoly (ofL (SstOf (PhiOf C B p) p C.n) (C.n * C.n + C.n) C.n)

variable {C : Curve K} {B : OrderBasis K} {p : Poly K}

lemma stackDiag_fst : (stackDiag (PhiOf C B p) p C.n).1 = toL (s2Of C B p).V := rfl

lemma ilt (i : Fin C.n) : i.1 < C.n * C.n + C.n := by have := i.2; omega

lemma stackDiag_snd (i : Fin C.n) :
    lget (stackDiag (PhiOf C B p) p C.n).2 i = (gcdB ((s2Of C B p).A ⟨i.1, ilt i⟩ i) p).1 := by
  simp [stackDiag, s2Of, SstOf, lget, i.2]

/-- `g2ᵢ = gcd(D2ᵢᵢ, p)` and the stacked matrices over `K[x]`. -/
noncomputable def g2v (C : Curve K) (B : OrderBasis K) (p : Poly K) (i : Fin C.n) : A :=
  tp (lget (stackDiag (PhiOf C B p) p C.n).2 i)
noncomputable def V2m (C : Curve K) (B : OrderBasis K) (p : Poly K) : Matrix (Fin C.n) (Fin C.n) A :=
  toMatR (stackDiag (PhiOf C B p) p C.n).1 C.n C.n
noncomputable def Sm (C : Curve K) (B : OrderBasis K) (p : Poly K) : Matrix (Fin (C.n * C.n + C.n)) (Fin C.n) A :=
  toMatR (SstOf (PhiOf C B p) p C.n) (C.n * C.n + C.n) C.n

lemma PhiOf_length : (PhiOf C B p).length = C.n * C.n := by simp [PhiOf]

lemma getD2_map {α : Type*} (l : List (List α)) (f : α → α) (r j : ℕ) (d : α) (hr : r < l.length)
    (hj : j < (l.getD r []).length) : ((l.map (·.map f)).getD r []).getD j d = f ((l.getD r []).getD j d) := by
  rw [show ([] : List α) = ([] : List α).map f from rfl, List.getD_map]
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  show f (l.getD r [])[j] = f ((l.getD r []).getD j d)
  rw [List.getD_eq_getElem _ _ hj]

lemma Sm_top (r : Fin (C.n * C.n)) (mm : Fin C.n) :
    Sm C B p (Fin.castAdd C.n r) mm = Phim C B p r mm - tp p * tp (mget (PhiOf C B p) r mm / p) := by
  have hrow : ((PhiOf C B p).getD r.1 []).length = C.n := by
    simp [PhiOf, r.2]
  simp only [Sm, Phim, toMatR, Matrix.of_apply, SstOf, mget, Fin.val_castAdd]
  rw [List.getD_append _ _ _ _ (by rw [List.length_map, PhiOf_length]; exact r.2)]
  rw [getD2_map _ _ _ _ _ (by rw [PhiOf_length]; exact r.2) (by rw [hrow]; exact mm.2)]
  simp [CPolynomial.toPoly_sub, CPolynomial.toPoly_mul, mul_comm]

lemma Sm_bot (i mm : Fin C.n) :
    Sm C B p (Fin.natAdd (C.n * C.n) i) mm = if i = mm then tp p else 0 := by
  simp only [Sm, toMatR, Matrix.of_apply, SstOf, mget, Fin.val_natAdd]
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_map, PhiOf_length]; omega)]
  simp [List.length_map, PhiOf_length, i.2, mm.2, lget, Fin.ext_iff]
  split_ifs <;> simp

theorem s2_spec : ∃ (U2 Ui2 : Matrix (Fin (C.n * C.n + C.n)) (Fin (C.n * C.n + C.n)) A)
    (Vi2 : Matrix (Fin C.n) (Fin C.n) A),
    U2 * Sm C B p * V2m C B p = (s2Of C B p).A.map tpH ∧ Ui2 * U2 = 1 ∧ Vi2 * V2m C B p = 1 ∧
      ∀ (r : Fin (C.n * C.n + C.n)) (j : Fin C.n), r.1 ≠ j.1 → (s2Of C B p).A.map tpH r j = 0 := by
  obtain ⟨h1, h2, ⟨Ui, hUi⟩, h4⟩ := diag_map (SstOf (PhiOf C B p) p C.n) (C.n * C.n + C.n) C.n
  exact ⟨_, Ui, _, h1, hUi, h2, h4⟩

lemma g2v_eq (i : Fin C.n) : g2v C B p i = tp (gcdB ((s2Of C B p).A ⟨i.1, ilt i⟩ i) p).1 := by
  rw [g2v, stackDiag_snd]

lemma g2v_dvd_D (i : Fin C.n) : g2v C B p i ∣ (s2Of C B p).A.map tpH ⟨i.1, ilt i⟩ i := by
  rw [g2v_eq, Matrix.map_apply, tpH_apply]; exact gcdB_dvd_left _ _

lemma g2v_dvd_p (i : Fin C.n) : g2v C B p i ∣ tp p := by rw [g2v_eq]; exact gcdB_dvd_right _ _

lemma g2v_great (i : Fin C.n) (z : A) (hzD : z ∣ (s2Of C B p).A.map tpH ⟨i.1, ilt i⟩ i) (hzp : z ∣ tp p) :
    z ∣ g2v C B p i := by
  rw [g2v_eq]; exact dvd_gcdB (by simpa [Matrix.map_apply, tpH_apply] using hzD) hzp

lemma g2v_ne (hp : tp p ≠ 0) (i : Fin C.n) : g2v C B p i ≠ 0 := fun h0 => hp (by
  have := g2v_dvd_p (B := B) (p := p) i; rw [h0] at this; exact zero_dvd_iff.1 this)

/-- **`g2ᵢ` divides `Φ·V2_{·i}`.** -/
theorem g2_dvd_PhiV (i : Fin C.n) (jl : Fin (C.n * C.n)) :
    g2v C B p i ∣ Matrix.mulVec (Phim C B p) (fun r => V2m C B p r i) jl := by
  obtain ⟨U2, Ui2, Vi2, h1, h2, _, h4⟩ := s2_spec (C := C) (B := B) (p := p)
  have hd := dvd_mulVec_col U2 Ui2 (Sm C B p) (V2m C B p) _ h1 h2 h4 i (ilt i) (g2v_dvd_D i) (Fin.castAdd C.n jl)
  have hS : Matrix.mulVec (Sm C B p) (fun t => V2m C B p t i) (Fin.castAdd C.n jl) =
      Matrix.mulVec (Phim C B p) (fun r => V2m C B p r i) jl -
        tp p * ∑ mm : Fin C.n, tp (mget (PhiOf C B p) jl mm / p) * V2m C B p mm i := by
    simp only [Matrix.mulVec, dotProduct, Sm_top, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rw [hS] at hd
  have := dvd_add hd (Dvd.dvd.mul_right (g2v_dvd_p (B := B) (p := p) i) (∑ mm : Fin C.n, tp (mget (PhiOf C B p) jl mm / p) * V2m C B p mm i))
  simpa using this

end Stack

/-! ## The multiplier ring `(I : I)` -/

section Colon

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial K

open Risch.GC.Bridge

variable {C : Curve K} {B : OrderBasis K} {p : Poly K} [Nontrivial (FF C)]
  (hF : KR.BasisFacts C B (c1Of C B p)) (hp : tp p ≠ 0)

/-- The trace radical as a `K[x]`-submodule: the span of the `G_l`. -/
noncomputable def Isub (C : Curve K) (B : OrderBasis K) (p : Poly K) [Nontrivial (FF C)] : Submodule A (FF C) :=
  Submodule.span A (Set.range (Gel C B p))

include hF hp in
lemma memI_iff_sub (z : FF C) : z ∈ Maximal.traceRad (KR.ord hF) (tp p) ↔ z ∈ Isub C B p := by
  rw [memI_span hF hp, Isub, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩

include hF hp in
lemma ord_mul_sub {x z : FF C} (hx : x ∈ KR.ord hF) (hz : z ∈ Isub C B p) : x * z ∈ Isub C B p :=
  (memI_iff_sub hF hp _).1 (traceRad_ideal hF hx ((memI_iff_sub hF hp _).2 hz))

lemma mul_sub_of_Gel {x : FF C} (h : ∀ j, x * Gel C B p j ∈ Isub C B p) : ∀ z ∈ Isub C B p, x * z ∈ Isub C B p := by
  intro z hz
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hz
  rw [Finset.mul_sum]
  exact Submodule.sum_mem _ fun l _ => by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ (h l)

/-- `V2_{·i} mod g2ᵢ` and `V2_{·i} div g2ᵢ`. -/
noncomputable def zcol (C : Curve K) (B : OrderBasis K) (p : Poly K) (i : Fin C.n) : Fin C.n → A :=
  fun r => V2m C B p r i % g2v C B p i
noncomputable def qcol (C : Curve K) (B : OrderBasis K) (p : Poly K) (i : Fin C.n) : Fin C.n → A :=
  fun r => V2m C B p r i / g2v C B p i

/-- `νᵢ = (V2_{·i} mod g2ᵢ)/g2ᵢ`, as an element of `FF C`. -/
noncomputable def nu (C : Curve K) (B : OrderBasis K) (p : Poly K) [Nontrivial (FF C)] (i : Fin C.n) : FF C :=
  KR.invA C (g2v C B p i) * KR.elt B C (zcol C B p i)

lemma V2_split (i : Fin C.n) (r : Fin C.n) : V2m C B p r i = g2v C B p i * qcol C B p i r + zcol C B p i r :=
  (EuclideanDomain.div_add_mod _ _).symm

include hF hp in
/-- **`νᵢ` multiplies the trace radical into itself.** -/
theorem nu_mul (i : Fin C.n) : ∀ z ∈ Isub C B p, nu C B p i * z ∈ Isub C B p := by
  refine mul_sub_of_Gel fun j => ?_
  set g := g2v C B p i
  have hdiv : ∀ l : Fin C.n, g ∣ Matrix.mulVec (Phim C B p) (zcol C B p i) ⟨j.1 * C.n + l.1, jl_lt j l⟩ := by
    intro l
    have h1 := g2_dvd_PhiV (C := C) (B := B) (p := p) i ⟨j.1 * C.n + l.1, jl_lt j l⟩
    have hz : zcol C B p i = (fun r => V2m C B p r i) - g • qcol C B p i := by
      funext r; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, V2_split i r, g]; ring
    rw [hz, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact dvd_sub h1 (dvd_mul_right _ _)
  choose a ha using hdiv
  have hz : KR.elt B C (zcol C B p i) * Gel C B p j = algebraMap A (FF C) g * ∑ l, a l • Gel C B p l := by
    rw [mul_Gel hF hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ha l, mul_smul_comm, mul_comm g, ← smul_smul, Algebra.smul_def g]
  rw [nu, mul_assoc, hz, ← mul_assoc, mul_comm (KR.invA C g), KR.mul_invA C (g2v_ne hp i), one_mul]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

include hF in
lemma Isub_le_ord : Isub C B p ≤ Subalgebra.toSubmodule (KR.ord hF) :=
  Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact KR.elt_mem hF _)

lemma jl_decomp (jl : Fin (C.n * C.n)) :
    ∃ j l : Fin C.n, jl = ⟨j.1 * C.n + l.1, jl_lt j l⟩ := by
  have hn : 0 < C.n := Nat.pos_of_ne_zero fun h => absurd jl.2 (by simp [h])
  refine ⟨⟨jl.1 / C.n, Nat.div_lt_of_lt_mul jl.2⟩, ⟨jl.1 % C.n, Nat.mod_lt _ hn⟩, Fin.ext ?_⟩
  simp only; rw [Nat.div_add_mod']

lemma invA_div {g q : A} (hg : g ≠ 0) (hq : q ≠ 0) (hgq : g ∣ q) :
    KR.invA C q * algebraMap A (FF C) (q / g) = KR.invA C g := by
  obtain ⟨t, rfl⟩ := hgq
  have ht : t ≠ 0 := by rintro rfl; simp at hq
  rw [mul_div_cancel_left₀ t hg, KR.invA_mul, mul_assoc, mul_comm (KR.invA C t), KR.mul_invA C ht,
    mul_one]

include hF hp in
/-- **The multiplier ring lies in `Λ + Σ K[x]·νᵢ`.** -/
theorem colon_sub (hsq : Squarefree (tp p)) {x : FF C} (hx : ∀ z ∈ Isub C B p, x * z ∈ Isub C B p) :
    ∃ y w : Fin C.n → A, x = KR.elt B C y + ∑ i, w i • nu C B p i := by
  have hpI : algebraMap A (FF C) (tp p) ∈ Isub C B p := (memI_iff_sub hF hp _).1 (p_mem_I hF)
  have hxp := hx _ hpI
  obtain ⟨y0, hy0⟩ := (KR.mem_ord_iff hF _).1 (Isub_le_ord hF hxp)
  -- coordinates of x·G_j
  have hxG : ∀ j, ∃ c : Fin C.n → A, x * Gel C B p j = ∑ l, c l • Gel C B p l := by
    intro j
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 (hx _ (Submodule.subset_span ⟨j, rfl⟩))
    exact ⟨c, hc.symm⟩
  choose c hc using hxG
  have hPhi : ∀ j l : Fin C.n, Matrix.mulVec (Phim C B p) y0 ⟨j.1 * C.n + l.1, jl_lt j l⟩ = tp p * c j l := by
    intro j
    have e1 : KR.elt B C y0 * Gel C B p j = ∑ l, (tp p * c j l) • Gel C B p l := by
      rw [hy0, mul_comm x, mul_assoc, hc j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Algebra.smul_def, map_mul]; ring
    rw [mul_Gel hF hp] at e1
    exact congrFun (Gel_indep hF hp _ _ e1)
  -- p divides S·y0
  have hS : InP (tp p) (Matrix.mulVec (Sm C B p) y0) := by
    intro r
    refine Fin.addCases (fun jl => ?_) (fun i => ?_) r
    · obtain ⟨j, l, rfl⟩ := jl_decomp jl
      have : Matrix.mulVec (Sm C B p) y0 (Fin.castAdd C.n ⟨j.1 * C.n + l.1, jl_lt j l⟩) =
          tp p * c j l - tp p * ∑ mm : Fin C.n, tp (mget (PhiOf C B p) (j.1 * C.n + l.1) mm / p) * y0 mm := by
        rw [← hPhi j l]
        simp only [Matrix.mulVec, dotProduct, Sm_top, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      rw [this]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
    · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
      · rw [Sm_bot, if_pos rfl]; exact dvd_mul_right _ _
      · intro b _ hb; rw [Sm_bot, if_neg (Ne.symm hb), zero_mul]
      · simp
  obtain ⟨U2, Ui2, Vi2, h1, h2, h3, h4⟩ := s2_spec (C := C) (B := B) (p := p)
  have hw : ∀ i : Fin C.n, ∃ w : A, Matrix.mulVec Vi2 y0 i = (tp p / g2v C B p i) * w := by
    intro i
    have hk := kernel_coords U2 (Sm C B p) (V2m C B p) Vi2 _ h1 h3 h4 y0 hS i (ilt i)
    have hpg : tp p = g2v C B p i * (tp p / g2v C B p i) :=
      (EuclideanDomain.mul_div_cancel' (g2v_ne hp i) (g2v_dvd_p i)).symm
    exact cofactor_dvd hsq hpg (g2v_dvd_D i) (g2v_great i) hk
  choose w hw using hw
  refine ⟨fun r => ∑ i, w i * qcol C B p i r, w, ?_⟩
  -- x = invA p · (x p) and x p = elt y0 = Σ_i (Vi2 y0)_i elt(V2_{·i})
  have hV' : V2m C B p * Vi2 = 1 := mul_eq_one_comm.1 h3
  have hy0' : y0 = Matrix.mulVec (V2m C B p) (Matrix.mulVec Vi2 y0) := by
    rw [Matrix.mulVec_mulVec, hV', Matrix.one_mulVec]
  have hxinv : x = KR.invA C (tp p) * KR.elt B C y0 := by
    rw [hy0, mul_comm, mul_assoc, KR.mul_invA C hp, mul_one]
  rw [hxinv, hy0', elt_mulVec, Finset.mul_sum]
  have hcol : ∀ i : Fin C.n, KR.elt B C (fun r => V2m C B p r i) =
      algebraMap A (FF C) (g2v C B p i) * KR.elt B C (qcol C B p i) + KR.elt B C (zcol C B p i) := by
    intro i
    rw [← KR.elt_smul, ← elt_add]
    congr 1; funext r; simp [V2_split i r]
  have hrhs : KR.elt B C (fun r => ∑ i, w i * qcol C B p i r) = ∑ i, w i • KR.elt B C (qcol C B p i) := by
    simp only [KR.elt, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  rw [hrhs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 := invA_div (C := C) (g2v_ne hp i) hp (g2v_dvd_p (B := B) (p := p) i)
  have e2 : KR.invA C (g2v C B p i) * algebraMap A (FF C) (g2v C B p i) = 1 := by
    rw [mul_comm]; exact KR.mul_invA C (g2v_ne hp i)
  rw [hw i, hcol i, nu]
  simp only [Algebra.smul_def, map_mul]
  linear_combination (algebraMap A (FF C) (w i) * (algebraMap A (FF C) (g2v C B p i) * KR.elt B C (qcol C B p i) +
    KR.elt B C (zcol C B p i))) * e1 + (algebraMap A (FF C) (w i) * KR.elt B C (qcol C B p i)) * e2

/-- `Λ'' = Λ + Σ K[x]·νᵢ`. -/
def InLam2 (C : Curve K) (B : OrderBasis K) (p : Poly K) [Nontrivial (FF C)] (x : FF C) : Prop :=
  ∃ y w : Fin C.n → A, x = KR.elt B C y + ∑ i, w i • nu C B p i

include hF hp in
lemma lam2_colon {x : FF C} (hx : InLam2 C B p x) : ∀ z ∈ Isub C B p, x * z ∈ Isub C B p := by
  obtain ⟨y, w, rfl⟩ := hx
  intro z hz
  rw [add_mul, Finset.sum_mul]
  refine Submodule.add_mem _ (ord_mul_sub hF hp (KR.elt_mem hF y) hz) (Submodule.sum_mem _ fun i _ => ?_)
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (nu_mul hF hp i z hz)

include hF hp in
lemma lam2_mul (hsq : Squarefree (tp p)) {x x' : FF C} (hx : InLam2 C B p x) (hx' : InLam2 C B p x') :
    InLam2 C B p (x * x') :=
  colon_sub hF hp hsq (mult_mul _ (lam2_colon hF hp hx) (lam2_colon hF hp hx'))

include hF hp in
lemma lam2_int {x : FF C} (hx : InLam2 C B p x) : IsIntegral A x := by
  have hpI : algebraMap A (FF C) (tp p) ∈ Isub C B p := (memI_iff_sub hF hp _).1 (p_mem_I hF)
  have hu : IsUnit (algebraMap A (FF C) (tp p)) := IsUnit.of_mul_eq_one _ (KR.mul_invA C hp)
  exact isIntegral_of_mul_mem_fg (Isub C B p) (Submodule.fg_span (Set.finite_range _)) x (lam2_colon hF hp hx) hpI hu

lemma lam2_of_ord {x : FF C} (y : Fin C.n → A) (hx : x = KR.elt B C y) : InLam2 C B p x :=
  ⟨y, 0, by simp [hx]⟩

lemma lam2_nu (i : Fin C.n) : InLam2 C B p (nu C B p i) :=
  ⟨0, fun i' => if i' = i then 1 else 0, by simp [KR.elt, ite_smul]⟩

lemma lam2_add {x x' : FF C} (hx : InLam2 C B p x) (hx' : InLam2 C B p x') : InLam2 C B p (x + x') := by
  obtain ⟨y, w, rfl⟩ := hx; obtain ⟨y', w', rfl⟩ := hx'
  refine ⟨y + y', w + w', ?_⟩
  rw [elt_add]; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

lemma lam2_smul (a : A) {x : FF C} (hx : InLam2 C B p x) : InLam2 C B p (a • x) := by
  obtain ⟨y, w, rfl⟩ := hx
  refine ⟨fun r => a * y r, fun i => a * w i, ?_⟩
  rw [smul_add, Finset.smul_sum, Algebra.smul_def a (KR.elt B C y), ← KR.elt_smul]
  simp only [smul_smul]

end Colon

/-! ## The new basis -/

section NewBasis

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial K

lemma foldl_mul_prod (l : List (Poly K)) : l.foldl (· * ·) 1 = l.prod := by
  rw [List.prod_eq_foldl]

lemma dvd_foldl_mul {l : List (Poly K)} {x : Poly K} (hx : x ∈ l) : tp x ∣ tp (l.foldl (· * ·) 1) := by
  rw [foldl_mul_prod]
  exact (map_dvd tpH (List.dvd_prod hx))

lemma foldl_mul_ne {l : List (Poly K)} (hl : ∀ x ∈ l, x ≠ 0) : l.foldl (· * ·) 1 ≠ 0 := by
  rw [foldl_mul_prod]
  intro h
  have := congrArg tpH h
  rw [map_list_prod, map_zero, List.prod_eq_zero_iff] at this
  obtain ⟨y, hy, hy0⟩ := List.mem_map.1 this
  exact hl y hy (CPolynomial.toPoly_injective (by rw [← tpH_apply, hy0, CPolynomial.toPoly_zero]))

/-- The gcd fold divides its start and every element. -/
lemma gcd_fold_dvd : ∀ (l : List (Poly K)) (a : Poly K),
    tp (l.foldl (fun acc x => (gcdB acc x).1) a) ∣ tp a ∧
      ∀ x ∈ l, tp (l.foldl (fun acc x => (gcdB acc x).1) a) ∣ tp x
  | [], a => ⟨dvd_refl _, fun x hx => by simp at hx⟩
  | b :: l, a => by
    obtain ⟨h1, h2⟩ := gcd_fold_dvd l (gcdB a b).1
    refine ⟨h1.trans (gcdB_dvd_left a b), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1.trans (gcdB_dvd_right a x)
    · exact h2 x hx

lemma len_foldl_ladd {N' : ℕ} (g : ℕ → List (Poly K)) (N : ℕ) (hg : ∀ r < N, (g r).length ≤ N') :
    ((List.range N).foldl (fun acc r => ladd acc (g r)) []).length ≤ N' := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [ladd, List.length_map, List.length_range]
    exact max_le (ih fun r hr => hg r (by omega)) (hg N (by omega))

variable {C : Curve K} {B : OrderBasis K} {p : Poly K}

/-- Names for the enlarge branch's pieces. -/
noncomputable def LcOf (C : Curve K) (B : OrderBasis K) (p : Poly K) : Poly K :=
  (stackDiag (PhiOf C B p) p C.n).2.foldl (· * ·) 1
def MVL (C : Curve K) (B : OrderBasis K) (p : Poly K) : Mat K :=
  MVOf C.n (stackDiag (PhiOf C B p) p C.n).1 (stackDiag (PhiOf C B p) p C.n).2
def njOf (C : Curve K) (B : OrderBasis K) (p : Poly K) (j : ℕ) : List (Poly K) :=
  (List.range C.n).foldl (fun acc r => ladd acc (lscale (mget (MVL C B p) r j *
    (B.den.foldl (· * ·) 1 / lget B.den r)) (B.num.getD r []))) []
noncomputable def gjOf (C : Curve K) (B : OrderBasis K) (p : Poly K) (j : ℕ) : Poly K :=
  let g0 := (njOf C B p j).foldl (fun acc x => (gcdB acc x).1) (LcOf C B p * B.den.foldl (· * ·) 1)
  if g0 = 0 then 1 else g0

lemma lget_replicate (n : ℕ) (x : Poly K) {j : ℕ} (hj : j < n) : lget (List.replicate n x) j = x := by
  simp [lget, List.getD_eq_getElem?_getD, List.getElem?_replicate, hj]

lemma newB_num (j : Fin C.n) : (newBOf C B p).num.getD j [] = (njOf C B p j).map (· / gjOf C B p j) := by
  simp [newBOf, njOf, gjOf, LcOf, MVL, j.2, lget_replicate _ _ j.2]

lemma newB_den (j : Fin C.n) :
    lget (newBOf C B p).den j = (LcOf C B p * B.den.foldl (· * ·) 1) / gjOf C B p j := by
  simp [newBOf, gjOf, LcOf, njOf, MVL, lget, j.2]

variable [Nontrivial (FF C)]

/-- The shape facts of the old basis the identification needs. -/
structure Shape (C : Curve K) (B : OrderBasis K) : Prop where
  denLen : B.den.length = C.n
  den : ∀ j < C.n, lget B.den j ≠ 0 ∧ (B.num.getD j []).length ≤ C.n

lemma den_mem (hS : Shape C B) (r : Fin C.n) : lget B.den r ∈ B.den := by
  simp only [lget, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [hS.denLen]; exact r.2)]
  exact List.getElem_mem _

lemma dall_ne (hS : Shape C B) : B.den.foldl (· * ·) 1 ≠ 0 := by
  refine foldl_mul_ne fun x hx => ?_
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
  have := (hS.den r (hS.denLen ▸ hr)).1
  simpa [lget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr] using this

lemma Lc_ne (hp : tp p ≠ 0) : LcOf C B p ≠ 0 := by
  refine foldl_mul_ne fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hl : (stackDiag (PhiOf C B p) p C.n).2.length = C.n := by simp [stackDiag]
  have := g2v_ne (B := B) hp ⟨i, hl ▸ hi⟩
  intro h0; apply this
  simp only [g2v, lget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, h0,
    CPolynomial.toPoly_zero]

lemma gj_dvd (j : Fin C.n) :
    tp (gjOf C B p j) ∣ tp (LcOf C B p * B.den.foldl (· * ·) 1) ∧ ∀ x ∈ njOf C B p j, tp (gjOf C B p j) ∣ tp x := by
  unfold gjOf; dsimp only
  split_ifs with h0
  · exact ⟨by simp, fun x _ => by simp⟩
  · exact gcd_fold_dvd _ _

lemma gj_ne (j : Fin C.n) : gjOf C B p j ≠ 0 := by
  unfold gjOf; dsimp only; split_ifs with h0
  · exact one_ne_zero
  · exact h0

/-- **The new basis element:** `b'_j = (Σ_r MV_{rj}·b_r)/Lc`. -/
theorem elemR_new (hp : tp p ≠ 0) (hS : Shape C B) (j : Fin C.n) :
    (newBOf C B p).elemR C j =
      KR.invA C (tp (LcOf C B p)) * KR.elt B C (fun r => tp (mget (MVL C B p) r j)) := by
  set dall := B.den.foldl (· * ·) 1 with hdall
  set gj := gjOf C B p j
  have hgj := gj_dvd (C := C) (B := B) (p := p) j
  have hlen : ((newBOf C B p).num.getD j []).length ≤ C.n := by
    rw [newB_num, List.length_map]
    exact len_foldl_ladd (N' := C.n) _ _ fun r hr => by simp only [lscale, List.length_map]; exact (hS.den r hr).2
  rw [KR.elem_eq C _ j hlen, KR.bE, newB_num, newB_den]
  -- yval of the normalized numerator
  have hnum : Risch.GC.K.yval C (njOf C B p j) = algebraMap A (FF C) (tp gj) * Risch.GC.K.yval C ((njOf C B p j).map (· / gj)) := by
    rw [← Risch.GC.K.yval_lscale]
    congr 1
    simp only [lscale, List.map_map]
    conv_lhs => rw [← List.map_id (njOf C B p j)]
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply, id]
    exact (mul_div_of_dvd (gj_ne j) (hgj.2 x hx)).symm
  have hval : Risch.GC.K.yval C (njOf C B p j) =
      ∑ r ∈ Finset.range C.n, algebraMap A (FF C) (tp (mget (MVL C B p) r j * (dall / lget B.den r))) *
        Risch.GC.K.yval C (B.num.getD r []) := by
    unfold njOf; rw [KR.yval_foldl_ladd]
    simp only [Risch.GC.K.yval_lscale]
    rfl
  have hq0 : tp (LcOf C B p * dall) ≠ 0 := by
    rw [CPolynomial.toPoly_mul]
    exact mul_ne_zero (fun h => Lc_ne hp (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero])))
      (fun h => dall_ne hS (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero])))
  have hgj0 : tp gj ≠ 0 := fun h => gj_ne (C := C) (B := B) (p := p) j
    (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  have e_den : KR.invA C (tp ((LcOf C B p * dall) / gj)) =
      algebraMap A (FF C) (tp gj) * KR.invA C (tp (LcOf C B p * dall)) := by
    obtain ⟨t, ht⟩ := hgj.1
    have ht0 : t ≠ 0 := by rintro rfl; rw [mul_zero] at ht; exact hq0 ht
    rw [div_poly_eq, ht, mul_div_cancel_left₀ t hgj0, KR.invA_mul, ← mul_assoc, KR.mul_invA C hgj0, one_mul]
  have e_num : Risch.GC.K.yval C ((njOf C B p j).map (· / gj)) =
      KR.invA C (tp gj) * Risch.GC.K.yval C (njOf C B p j) := by
    rw [hnum, ← mul_assoc, mul_comm (KR.invA C _), KR.mul_invA C hgj0, one_mul]
  have e_r : ∀ r : Fin C.n, algebraMap A (FF C) (tp (dall / lget B.den r)) * KR.invA C (tp dall) =
      KR.invA C (tp (lget B.den r)) := by
    intro r
    have hr0 : tp (lget B.den r) ≠ 0 := fun h => (hS.den r r.2).1
      (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
    rw [div_poly_eq, mul_comm]
    exact invA_div hr0 (fun h => dall_ne hS (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero])))
      (dvd_foldl_mul (den_mem hS r))
  rw [e_num, e_den, hval, CPolynomial.toPoly_mul, KR.invA_mul]
  have hcancel : KR.invA C (tp gj) * algebraMap A (FF C) (tp gj) = 1 := by
    rw [mul_comm]; exact KR.mul_invA C hgj0
  rw [KR.elt, ← Fin.sum_univ_eq_sum_range (fun r => algebraMap A (FF C)
    (tp (mget (MVL C B p) r j * (dall / lget B.den r))) * Risch.GC.K.yval C (B.num.getD r []))]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [CPolynomial.toPoly_mul, map_mul, KR.bv, KR.bE, Algebra.smul_def, ← e_r r]
  linear_combination (algebraMap A (FF C) (tp (mget (MVL C B p) r j)) *
    algebraMap A (FF C) (tp (dall / lget B.den r)) * Risch.GC.K.yval C (B.num.getD r []) *
    KR.invA C (tp (LcOf C B p)) * KR.invA C (tp dall)) * hcancel

/-- The generator matrix over `K[x]`. -/
noncomputable def Mgm (C : Curve K) (B : OrderBasis K) (p : Poly K) : Matrix (Fin C.n) (Fin (C.n + C.n)) A :=
  toMatR (ofCols (gensOf C.n (stackDiag (PhiOf C B p) p C.n).1 (stackDiag (PhiOf C B p) p C.n).2) C.n) C.n (C.n + C.n)

omit [Nontrivial (FF C)] in
lemma gensOf_length (V2 : Mat K) (g2 : List (Poly K)) : (gensOf C.n V2 g2).length = C.n + C.n := by
  simp [gensOf]

omit [Nontrivial (FF C)] in
lemma mget_ofCols (cs : List (List (Poly K))) {r i : ℕ} (k : ℕ) (hi : i < r) :
    mget (ofCols cs r) i k = lget (cs.getD k []) i := by
  simp only [ofCols, mget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, lget]
  by_cases hk : k < cs.length
  · rw [List.getElem?_eq_getElem (by simpa using hk)]; simp [List.getElem?_eq_getElem hk]
  · rw [List.getElem?_eq_none (by simpa using hk)]; simp [List.getElem?_eq_none (show cs.length ≤ k by omega)]

omit [Nontrivial (FF C)] in
lemma gens_left (V2 : Mat K) (g2 : List (Poly K)) {k : ℕ} (hk : k < C.n) :
    (gensOf C.n V2 g2).getD k [] = (List.range C.n).map fun r => if r = k then g2.foldl (· * ·) 1 else 0 := by
  rw [gensOf, List.getD_append _ _ _ _ (by simpa using hk)]
  simp [List.getD_eq_getElem?_getD, hk]

omit [Nontrivial (FF C)] in
lemma gens_right (V2 : Mat K) (g2 : List (Poly K)) {i : ℕ} (hi : i < C.n) :
    (gensOf C.n V2 g2).getD (C.n + i) [] = (List.range C.n).map fun r =>
      (mget V2 r i - (mget V2 r i / lget g2 i) * lget g2 i) * (g2.foldl (· * ·) 1 / lget g2 i) := by
  rw [gensOf, List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, hi]

omit [Nontrivial (FF C)] in
lemma Mgm_left (r k : Fin C.n) : Mgm C B p r (Fin.castAdd C.n k) = if r = k then tp (LcOf C B p) else 0 := by
  simp only [Mgm, toMatR, Matrix.of_apply, Fin.val_castAdd]
  rw [mget_ofCols _ _ r.2, gens_left _ _ k.2, lget_map_range _ r.2]
  by_cases h : r = k
  · simp [h, LcOf]
  · simp [h, Fin.val_ne_of_ne h]

omit [Nontrivial (FF C)] in
lemma Mgm_right (r i : Fin C.n) :
    Mgm C B p r (Fin.natAdd C.n i) = zcol C B p i r * (tp (LcOf C B p) / g2v C B p i) := by
  simp only [Mgm, toMatR, Matrix.of_apply, Fin.val_natAdd]
  rw [mget_ofCols _ _ r.2, gens_right _ _ i.2, lget_map_range _ r.2]
  simp only [CPolynomial.toPoly_mul, CPolynomial.toPoly_sub, div_poly_eq, zcol, V2m, g2v, LcOf, toMatR,
    Matrix.of_apply, EuclideanDomain.mod_eq_sub_mul_div]
  ring

lemma elt_rect {m : ℕ} (M : Matrix (Fin C.n) (Fin m) A) (v : Fin m → A) :
    KR.elt B C (fun r => ∑ k, M r k * v k) = ∑ k, v k • KR.elt B C (fun r => M r k) := by
  simp only [KR.elt, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]

/-- The columns of the generator matrix, divided by `Lc`. -/
noncomputable def colElt (C : Curve K) (B : OrderBasis K) (p : Poly K) [Nontrivial (FF C)] (k : Fin (C.n + C.n)) :
    FF C :=
  KR.invA C (tp (LcOf C B p)) * KR.elt B C (fun r => Mgm C B p r k)

lemma colElt_left (hp : tp p ≠ 0) (k : Fin C.n) : colElt C B p (Fin.castAdd C.n k) = KR.bv B C k := by
  have hL : tp (LcOf C B p) ≠ 0 := fun h => Lc_ne hp (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  have : (fun r => Mgm C B p r (Fin.castAdd C.n k)) = fun r => tp (LcOf C B p) * (if r = k then 1 else 0) := by
    funext r; rw [Mgm_left]; split_ifs <;> simp
  rw [colElt, this, KR.elt_smul, ← mul_assoc, mul_comm (KR.invA C _), KR.mul_invA C hL, one_mul]
  simp [KR.elt, ite_smul]

lemma colElt_right (hp : tp p ≠ 0) (i : Fin C.n) : colElt C B p (Fin.natAdd C.n i) = nu C B p i := by
  have hL : tp (LcOf C B p) ≠ 0 := fun h => Lc_ne hp (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  have hg : g2v C B p i ∣ tp (LcOf C B p) := by
    have hl : (stackDiag (PhiOf C B p) p C.n).2.length = C.n := by simp [stackDiag]
    rw [g2v, LcOf]
    refine dvd_foldl_mul ?_
    have hi : i.1 < (stackDiag (PhiOf C B p) p C.n).2.length := by rw [hl]; exact i.2
    simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem _
  have : (fun r => Mgm C B p r (Fin.natAdd C.n i)) = fun r => (tp (LcOf C B p) / g2v C B p i) * zcol C B p i r := by
    funext r; rw [Mgm_right, mul_comm]
  rw [colElt, this, KR.elt_smul, ← mul_assoc, invA_div (g2v_ne hp i) hL hg, nu]

/-- `V3` of the generator matrix's diagonalization. -/
noncomputable def V3m (C : Curve K) (B : OrderBasis K) (p : Poly K) :
    Matrix (Fin (C.n + C.n)) (Fin (C.n + C.n)) A :=
  toMatR (toL (diag eucPoly (ofL (ofCols (gensOf C.n (stackDiag (PhiOf C B p) p C.n).1
    (stackDiag (PhiOf C B p) p C.n).2) C.n) C.n (C.n + C.n))).V) (C.n + C.n) (C.n + C.n)

omit [Nontrivial (FF C)] in
lemma MV_eq : toMatR (MVL C B p) C.n (C.n + C.n) = Mgm C B p * V3m C B p := by
  rw [MVL, MVOf, toMatR_mmul]; rfl

lemma lam2_zero : InLam2 C B p 0 := ⟨0, 0, by simp [KR.elt]⟩

lemma lam2_sum {ι : Type*} (s : Finset ι) (f : ι → FF C) (h : ∀ i ∈ s, InLam2 C B p (f i)) :
    InLam2 C B p (∑ i ∈ s, f i) :=
  Finset.sum_induction f (InLam2 C B p) (fun _ _ => lam2_add) lam2_zero h

lemma colElt_lam2 (hp : tp p ≠ 0) (k : Fin (C.n + C.n)) : InLam2 C B p (colElt C B p k) := by
  refine Fin.addCases (fun k' => ?_) (fun i => ?_) k
  · rw [colElt_left hp]; exact lam2_of_ord (fun r => if r = k' then 1 else 0) (by simp [KR.elt, ite_smul])
  · rw [colElt_right hp]; exact lam2_nu i

/-- **The new basis lies in `Λ''`.** -/
theorem elemR_new_lam2 (hp : tp p ≠ 0) (hS : Shape C B) (j : Fin C.n) :
    InLam2 C B p ((newBOf C B p).elemR C j) := by
  rw [elemR_new hp hS j]
  have : (fun r : Fin C.n => tp (mget (MVL C B p) r j)) =
      fun r => ∑ k, Mgm C B p r k * V3m C B p k (Fin.castAdd C.n j) := by
    funext r
    have := congrFun (congrFun (MV_eq (C := C) (B := B) (p := p)) r) (Fin.castAdd C.n j)
    simpa [toMatR, Matrix.mul_apply] using this
  rw [this, elt_rect, Finset.mul_sum]
  refine lam2_sum _ _ fun k _ => ?_
  rw [mul_smul_comm]
  exact lam2_smul _ (colElt_lam2 hp k)

lemma colElt_span (hp : tp p ≠ 0) (hS : Shape C B) (k : Fin (C.n + C.n)) :
    colElt C B p k ∈ (newBOf C B p).spanR C := by
  obtain ⟨h1, h2, ⟨Ui, hUi⟩, h4⟩ := diag_map (ofCols (gensOf C.n (stackDiag (PhiOf C B p) p C.n).1
    (stackDiag (PhiOf C B p) p C.n).2) C.n) C.n (C.n + C.n)
  obtain ⟨z, hz⟩ := colspan_first (Mgm C B p) _ Ui (V3m C B p) _ _ h1 hUi h2 h4 (fun k' => if k' = k then 1 else 0)
  have hcol : (fun r : Fin C.n => Mgm C B p r k) = fun r : Fin C.n => ∑ j : Fin C.n, tp (mget (MVL C B p) r j) * z j := by
    funext r
    have := congrFun hz r
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have := congrFun (congrFun (MV_eq (C := C) (B := B) (p := p)) r) (Fin.castAdd C.n j)
    simpa [toMatR] using this.symm
  rw [colElt, hcol]
  have : KR.elt B C (fun r : Fin C.n => ∑ j : Fin C.n, tp (mget (MVL C B p) r j) * z j) =
      ∑ j : Fin C.n, z j • KR.elt B C (fun r : Fin C.n => tp (mget (MVL C B p) r j)) :=
    elt_rect (Matrix.of fun r (j : Fin C.n) => tp (mget (MVL C B p) r j)) z
  rw [this, Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mul_smul_comm, ← elemR_new hp hS j]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **`Λ''` lies in the new span.** -/
theorem lam2_sub_new (hp : tp p ≠ 0) (hS : Shape C B) {x : FF C} (hx : InLam2 C B p x) :
    x ∈ (newBOf C B p).spanR C := by
  obtain ⟨y, w, rfl⟩ := hx
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun i _ => ?_)
  · rw [KR.elt]
    refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
    rw [← colElt_left hp r]; exact colElt_span hp hS _
  · refine Submodule.smul_mem _ _ ?_
    rw [← colElt_right hp i]; exact colElt_span hp hS _

/-- **The new span lies in `Λ''`.** -/
theorem new_sub_lam2 (hp : tp p ≠ 0) (hS : Shape C B) {x : FF C} (hx : x ∈ (newBOf C B p).spanR C) :
    InLam2 C B p x := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact elemR_new_lam2 hp hS j
  | zero => exact lam2_zero
  | add x y _ _ hx hy => exact lam2_add hx hy
  | smul a x _ hx => exact lam2_smul a hx

lemma newB_num_len (hS : Shape C B) (j : Fin C.n) : ((newBOf C B p).num.getD j []).length ≤ C.n := by
  rw [newB_num, List.length_map]
  exact len_foldl_ladd (N' := C.n) _ _ fun r hr => by simp only [lscale, List.length_map]; exact (hS.den r hr).2

lemma newB_den_ne (hp : tp p ≠ 0) (hS : Shape C B) (j : Fin C.n) : lget (newBOf C B p).den j ≠ 0 := by
  rw [newB_den]
  intro h0
  have hq : LcOf C B p * B.den.foldl (· * ·) 1 ≠ 0 := by
    intro h
    have := congrArg tpH h
    rw [map_mul, map_zero, mul_eq_zero] at this
    rcases this with h1 | h1
    · exact Lc_ne hp (CPolynomial.toPoly_injective (by rw [← tpH_apply, h1, CPolynomial.toPoly_zero]))
    · exact dall_ne hS (CPolynomial.toPoly_injective (by rw [← tpH_apply, h1, CPolynomial.toPoly_zero]))
  apply hq
  rw [← mul_div_of_dvd (gj_ne j) (gj_dvd j).1, h0, mul_zero]

lemma newB_numLen : (newBOf C B p).num.length = C.n := by simp [newBOf]
lemma newB_denLen : (newBOf C B p).den.length = C.n := by simp [newBOf]

end NewBasis

/-! ## The new basis is a basis: `det ≠ 0` -/

section Det

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial K

lemma det_κ {m : ℕ} (M : Matrix (Fin m) (Fin m) (Poly K)) : κ M.det = (M.map κ).det := by
  rw [Matrix.det_apply, Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
  rfl

variable {C : Curve K} {B : OrderBasis K} {p : Poly K} [Nontrivial (FF C)]
  (hF : KR.BasisFacts C B (c1Of C B p)) (hp : tp p ≠ 0) (hS : Shape C B)
include hF hp hS

lemma bv_mem_new (r : Fin C.n) : KR.bv B C r ∈ (newBOf C B p).spanR C :=
  lam2_sub_new hp hS (lam2_of_ord (fun r' => if r' = r then 1 else 0) (by simp [KR.elt, ite_smul]))

/-- The new basis is linearly independent over `RatFunc K`. -/
lemma new_indep : LinearIndependent (RatFunc K) ((newBOf C B p).elemR C) := by
  haveI : Nonempty (Fin C.n) := ⟨⟨0, by have := hF.order.valid.2; omega⟩⟩
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_
    (by rw [Fintype.card_fin, KR.finrank_FF C hF.order.valid.1])
  rw [← (KR.bK hF).span_eq, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  rw [KR.bK_apply]
  have h := bv_mem_new hF hp hS r
  rw [OrderBasis.spanR] at h
  exact Submodule.span_le_restrictScalars A (RatFunc K) _ h

/-- **`det ≠ 0` for the new numerator matrix.** -/
theorem det_new : (ofL (numMat (newBOf C B p) C.n) C.n C.n).det ≠ 0 := by
  intro h0
  set B' := newBOf C B p
  set N : Matrix (Fin C.n) (Fin C.n) (RatFunc K) := (ofL (numMat B' C.n) C.n C.n).map κ with hN
  have hdet : N.det = 0 := by rw [hN, ← det_κ, h0, map_zero]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hli := new_indep hF hp hS
  rw [Fintype.linearIndependent_iff] at hli
  have hcoef := hli (fun j => v j * κ (lget B'.den j)) (by
    -- κ(den'_j) • e_j = yval(num'_j) = Σ_i κ(num'_ji) • yⁱ
    have he : ∀ j : Fin C.n, κ (lget B'.den j) • B'.elemR C j =
        ∑ i : Fin C.n, κ (mget (numMat B' C.n) i j) • yF C ^ (i : ℕ) := by
      intro j
      rw [KR.elem_eq C B' j (newB_num_len hS j), KR.bE, KR.yval_eq_sum C _ C.n (newB_num_len hS j),
        Algebra.smul_def, KR.invA, ← Fin.sum_univ_eq_sum_range (fun i => algebraMap A (FF C)
          (tp (lget (B'.num.getD j []) i)) * yF C ^ i)]
      have hd0 : algebraMap A (RatFunc K) (tp (lget B'.den j)) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective A (RatFunc K))).2 (fun h =>
          newB_den_ne hp hS j (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero])))
      rw [mul_comm, mul_assoc, ← map_mul, κ_apply, inv_mul_cancel₀ hd0, map_one, mul_one]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show mget (numMat B' C.n) i j = lget (B'.num.getD j []) i from KR.mget_numMat B' C.n i j i.2 j.2,
        Algebra.smul_def, κ_apply, ← IsScalarTower.algebraMap_apply]
    have e2 : ∀ j : Fin C.n, (v j * κ (lget B'.den j)) • B'.elemR C j =
        ∑ i : Fin C.n, (v j * κ (mget (numMat B' C.n) i j)) • yF C ^ (i : ℕ) := by
      intro j
      rw [Algebra.smul_def, map_mul, mul_assoc, ← Algebra.smul_def (κ (lget B'.den j)), he j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul]
    rw [Finset.sum_congr rfl fun j _ => e2 j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_smul]
    have := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, hN, Matrix.map_apply, ofL, Matrix.of_apply, Pi.zero_apply] at this
    rw [show ∑ j, v j * κ (mget (numMat B' C.n) i j) = 0 by rw [← this]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _,
      zero_smul])
  apply hv0
  funext j
  have h1 := hcoef j
  have hd : κ (lget B'.den j) ≠ 0 := fun h => newB_den_ne hp hS j (κ_injective (by rw [h, map_zero]))
  exact (mul_eq_zero.1 h1).resolve_right hd

end Det

/-! ## The enlarge lemma -/

section Final

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial K

/-- The fields of `R2Inv` that the bridge to `KR.BasisFacts` consumes (the order facts without the
discriminant): the hypothesis `hbr` of `enlarge_spec` is stated over it. -/
structure R2Core (C : Curve K) (B : OrderBasis K) : Prop where
  n2 : 2 ≤ C.n
  low : C.low.length = C.n
  numLen : B.num.length = C.n
  denLen : B.den.length = C.n
  den : ∀ j < C.n, lget B.den j ≠ 0 ∧ (B.num.getD j []).length ≤ C.n
  det : (ofL (numMat B C.n) C.n C.n).det ≠ 0
  one : (1 : FF C) ∈ B.spanR C
  mul : ∀ x ∈ B.spanR C, ∀ y ∈ B.spanR C, x * y ∈ B.spanR C

variable {C : Curve K} {B : OrderBasis K} {p : Poly K}

lemma basisFacts_c1 [Nontrivial (FF C)] (h : KR.BasisFacts C B (c0Of C B)) : KR.BasisFacts C B (c1Of C B p) :=
  ⟨⟨h.1.1, h.1.2, h.1.3, h.1.4, h.1.5⟩, h.2⟩

lemma g2_nonconst (hnone : stopPR (PhiOf C B p) p C.n = none) : ∃ i : Fin C.n, 1 ≤ (g2v C B p i).natDegree := by
  unfold stopPR at hnone
  dsimp only at hnone
  split_ifs at hnone with hall
  rw [List.all_eq_true] at hall
  push_neg at hall
  obtain ⟨x, hx, hdeg⟩ := hall
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
  refine ⟨i, ?_⟩
  rw [g2v_eq, ← CPolynomial.natDegree_toPoly]
  by_contra hlt
  push_neg at hlt
  apply hdeg
  have h0 := Nat.lt_one_iff.1 hlt
  exact beq_iff_eq.2 h0

lemma nu_not_mem [Nontrivial (FF C)] (hF : KR.BasisFacts C B (c1Of C B p)) (hp : tp p ≠ 0) (i : Fin C.n)
    (hdeg : 1 ≤ (g2v C B p i).natDegree) (y : Fin C.n → A) : nu C B p i ≠ KR.elt B C y := by
  intro hy
  set g := g2v C B p i
  have hg0 := g2v_ne (B := B) hp i
  have h1 : KR.elt B C (zcol C B p i) = KR.elt B C (fun r => g * y r) := by
    rw [KR.elt_smul, ← hy, nu, ← mul_assoc, KR.mul_invA C hg0, one_mul]
  have hz := KR.elt_injective hF h1
  have hdvd : ∀ r, g ∣ V2m C B p r i := by
    intro r
    have hzr := congrFun hz r
    have : V2m C B p r i % g = 0 := by
      have h2 : g ∣ V2m C B p r i % g := ⟨y r, hzr⟩
      rw [EuclideanDomain.mod_eq_zero]
      have := V2_split (C := C) (B := B) (p := p) i r
      rw [this]; exact dvd_add (dvd_mul_right _ _) h2
    exact EuclideanDomain.mod_eq_zero.1 this
  obtain ⟨_, _, Vi2, _, _, h3, _⟩ := s2_spec (C := C) (B := B) (p := p)
  have hu := col_not_dvd (V2m C B p) Vi2 h3 i hdvd
  have := Polynomial.natDegree_eq_zero_of_isUnit hu
  omega

/-- **The enlarge lemma (T1–T3).** One `.enlarge` round keeps the invariant and lowers the discriminant's degree
by at least 2. `hF` and `hbr` are the bridge from the order facts to the producer's tables being the true
structure constants (fork X), for `B` and for any basis satisfying `R2Core`. -/
theorem enlarge_spec {B' : OrderBasis K} (h : R2Inv C B p)
    (hbr : ∀ (B'' : OrderBasis K), R2Core C B'' →
      @KR.BasisFacts K _ _ C (KR.nontrivial_FF C h.low (by have := h.n2; omega)) B'' (c0Of C B''))
    (he : round C B p = .enlarge B') : R2Inv C B' p ∧ discDeg C B' + 2 ≤ discDeg C B := by
  haveI := KR.nontrivial_FF C h.low (by have := h.n2; omega)
  obtain ⟨hnone, rfl⟩ := round_enlarge he
  have hp : tp p ≠ 0 := h.sqf.ne_zero
  have hS : Shape C B := ⟨h.denLen, h.den⟩
  have hcore : R2Core C B := ⟨h.n2, h.low, h.numLen, h.denLen, h.den, h.det, h.one, h.mul⟩
  have hF : KR.BasisFacts C B (c1Of C B p) := basisFacts_c1 (hbr B hcore)
  -- Λ ⊆ Λ''
  have ord_lam2 : ∀ x ∈ B.spanR C, InLam2 C B p x := by
    intro x hx
    rw [← KR.ord_toSubmodule hF] at hx
    obtain ⟨y, rfl⟩ := (KR.mem_ord_iff hF x).1 hx
    exact lam2_of_ord y rfl
  have hcore' : R2Core C (newBOf C B p) :=
    ⟨h.n2, h.low, newB_numLen, newB_denLen, fun j hj => ⟨newB_den_ne hp hS ⟨j, hj⟩, newB_num_len hS ⟨j, hj⟩⟩,
      det_new hF hp hS, lam2_sub_new hp hS (ord_lam2 _ h.one),
      fun x hx y hy => lam2_sub_new hp hS (lam2_mul hF hp h.sqf (new_sub_lam2 hp hS hx) (new_sub_lam2 hp hS hy))⟩
  have hF' : KR.BasisFacts C (newBOf C B p) (c1Of C (newBOf C B p) p) := basisFacts_c1 (hbr _ hcore')
  -- the change of basis: bv_r = Σ_j P_rj · e_j
  have hP : ∀ r : Fin C.n, ∃ P : Fin C.n → A, ∑ j, P j • (newBOf C B p).elemR C j = KR.bv B C r := fun r =>
    (Submodule.mem_span_range_iff_exists_fun A).1 (bv_mem_new hF hp hS r)
  choose P hPr using hP
  set Pm : Matrix (Fin C.n) (Fin C.n) A := Matrix.of P
  have hdisc : tp (discOf C B) = Pm.det ^ 2 * tp (discOf C (newBOf C B p)) := by
    have hold : (KR.bK hF : Fin C.n → FF C) =
        ((Pm.map (algebraMap A (RatFunc K))).map (algebraMap (RatFunc K) (FF C))).mulVec (KR.bK hF') := by
      funext r
      rw [KR.bK_apply, ← hPr r, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [KR.bK_apply, KR.bv_eq_elem hF', Matrix.map_apply, Matrix.map_apply, ← IsScalarTower.algebraMap_apply,
        Algebra.smul_def]
      rfl
    have := discr_old_eq (KR.bK hF') (Pm.map (algebraMap A (RatFunc K))) (KR.bK hF) hold
    rw [KR.discr_bK hF, KR.discr_bK hF',
      show (Pm.map (algebraMap A (RatFunc K))).det = algebraMap A (RatFunc K) Pm.det from
        (RingHom.map_det (algebraMap A (RatFunc K)) Pm).symm, ← map_pow, ← map_mul] at this
    have hinj := IsFractionRing.injective A (RatFunc K)
    rw [discOf, discOf, TOf_eq' , TOf_eq']
    exact hinj this
  have hD0 : tp (discOf C B) ≠ 0 := fun h0 => h.disc0 (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  have hdet0 : Pm.det ≠ 0 := fun h0 => hD0 (by rw [hdisc, h0]; simp)
  -- det P is not a unit: otherwise the new order is inside Λ, against νᵢ ∉ Λ
  have hnu : ¬ IsUnit Pm.det := by
    intro hu
    obtain ⟨i0, hi0⟩ := g2_nonconst hnone
    have hinvP : Pm⁻¹ * Pm = 1 := Matrix.nonsing_inv_mul Pm hu
    have he_mem : ∀ j : Fin C.n, (newBOf C B p).elemR C j ∈ Submodule.span A (Set.range (KR.bv B C)) := by
      intro j
      have : (newBOf C B p).elemR C j = ∑ r, Pm⁻¹ j r • KR.bv B C r := by
        simp only [← hPr, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have hδ : ∀ k, ∑ r, Pm⁻¹ j r * P r k = if j = k then 1 else 0 := by
          intro k
          have := congrFun (congrFun hinvP j) k
          rw [Matrix.mul_apply, Matrix.one_apply] at this
          simpa [Pm] using this
        simp only [← Finset.sum_smul, hδ, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [this]
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hν : nu C B p i0 ∈ Submodule.span A (Set.range (KR.bv B C)) := by
      have h1 := lam2_sub_new hp hS (lam2_nu (C := C) (B := B) (p := p) i0)
      rw [OrderBasis.spanR] at h1
      exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact he_mem j) h1
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hν
    exact nu_not_mem hF hp i0 hi0 y hy.symm
  have hdeg : 1 ≤ Pm.det.natDegree := by
    by_contra hlt
    push_neg at hlt
    exact hnu (Polynomial.isUnit_iff_degree_eq_zero.2 (by
      rw [Polynomial.degree_eq_natDegree hdet0, Nat.lt_one_iff.1 hlt]; rfl))
  refine ⟨⟨h.n2, h.low, newB_numLen, newB_denLen, hcore'.den, hcore'.det, h.sqf, hcore'.one, hcore'.mul,
    lam2_sub_new hp hS (ord_lam2 _ h.y), fun j => lam2_int hF hp (elemR_new_lam2 hp hS j), ?_, ?_⟩, ?_⟩
  · intro h0; apply hD0; rw [hdisc, h0, CPolynomial.toPoly_zero, mul_zero]
  · obtain ⟨m, hm⟩ := h.discDvd
    exact ⟨m, (Dvd.intro_left _ hdisc.symm).trans hm⟩
  · rw [discDeg, discDeg, CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly]
    exact natDegree_drop hdisc hD0 hdeg

end Final

end Risch.GC.R2
