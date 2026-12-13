import Risch.GC.R2Bridge
import Risch.GC.R2Spec
import Risch.GC.R2Enlarge
import Risch.GC.ChainSpec
import Risch.GC.TraceNil

/-!
# C1 (ADR 0065 §11.4, T4): the stop case of a Round-2 round passes `checkMaxAt`

The producer's certificate at a stop is checked clause by clause: (c0) and (c1) from the bridge, (c2) and (c3)
from the polynomial specifications (`R2Spec`), (c4′) from the chain producer (`ChainSpec`) with T5, (c5) from the
trace radical's basis and `stopPR_meq`.
-/

namespace Risch.GC.R2

open CompPoly Risch.GC.K Risch.GC.KR

variable {K : Type} [Field K] [DecidableEq K]

section Clauses

variable {C : Curve K} [Nontrivial (FF C)] {B : OrderBasis K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- Equal values at `y`, both lists of length `≤ n`, are `leqN n`-equal. -/
lemma leqN_of_yval_eq (hv : C.low.length = C.n) {u v : List (Poly K)} (hu : u.length ≤ C.n) (hvl : v.length ≤ C.n)
    (h : yval C u = yval C v) : leqN C.n u v = true := by
  rw [yval_smul u hu, yval_smul v hvl, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  simp only [← sub_smul] at h
  have hc := KR.powers_indep C hv _ h
  simp only [leqN, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨fun i hi => κ_injective (sub_eq_zero.1 (hc i hi)), hu⟩, hvl⟩

lemma length_foldl_ladd (g : ℕ → List (Poly K)) (N n : ℕ) (hg : ∀ k < N, (g k).length ≤ n) :
    ((List.range N).foldl (fun acc k => ladd acc (g k)) []).length ≤ n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [ladd, List.length_map, List.length_range]
    exact max_le (ih fun k hk => hg k (by omega)) (hg N (by omega))

lemma dall_invA {k : ℕ} (hk : k < C.n) (hd : lget B.den k ≠ 0) :
    ιA (CPolynomial.toPoly (denExcept B C.n C.n)) * invA C (CPolynomial.toPoly (lget B.den k)) =
      ιA (CPolynomial.toPoly (denExcept B C.n k)) := by
  rw [← toPoly_denExcept_mul B C.n k hk, map_mul, mul_assoc,
    KR.mul_invA C (fun h0 => hd (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))), mul_one]

/-- **(c0)'s `1` clause** from the order facts. -/
lemma c0_one_of {c : MaxCert K} (hf : KR.OrderFacts C B c) :
    leqN C.n ((List.range C.n).foldl (fun acc j =>
      ladd acc (lscale (lget c.one j * denExcept B C.n j) (B.num.getD j []))) []) [denExcept B C.n C.n] = true := by
  have hv := hf.valid.1
  refine leqN_of_yval_eq hv (length_foldl_ladd _ _ _ fun k hk => by
    simp only [lscale, List.length_map]; exact hf.len k hk) (by simp; have := hf.valid.2; omega) ?_
  rw [KR.yval_foldl_ladd]
  have h1 : yval C [denExcept B C.n C.n] = ιA (CPolynomial.toPoly (denExcept B C.n C.n)) := by
    simp [yval, toPolyY, lget]
  rw [h1]
  conv_rhs => rw [← mul_one (ιA _), hf.one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [yval_lscale, CPolynomial.toPoly_mul, map_mul, KR.bE, ← dall_invA hk' (hf.den_ne k hk')]
  ring

/-- **(c1)'s closure clause** from the order facts. -/
lemma c1_of {c : MaxCert K} (hf : KR.OrderFacts C B c) {i j : ℕ} (hi : i < C.n) (hj : j < C.n) :
    leqN C.n (lscale (denExcept B C.n C.n) (yreduce C.n C.low (lmul (B.num.getD i []) (B.num.getD j []))))
      (lscale (lget B.den i * lget B.den j) ((List.range C.n).foldl (fun acc k =>
        ladd acc (lscale (m3 c i j k * denExcept B C.n k) (B.num.getD k []))) [])) = true := by
  have hv := hf.valid.1
  refine leqN_of_yval_eq hv (by simp [lscale, yreduce_length]) (by
    simp only [lscale, List.length_map]
    exact length_foldl_ladd _ _ _ fun k hk => by simp only [lscale, List.length_map]; exact hf.len k hk) ?_
  rw [yval_lscale, yval_yreduce C hv, yval_lmul, yval_lscale, KR.yval_foldl_ladd]
  have hm := hf.mul i hi j hj
  have hdi := hf.den_ne i hi
  have hdj := hf.den_ne j hj
  have ui := KR.mul_invA C (q := CPolynomial.toPoly (lget B.den i))
    (fun h0 => hdi (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero])))
  have uj := KR.mul_invA C (q := CPolynomial.toPoly (lget B.den j))
    (fun h0 => hdj (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero])))
  simp only [KR.bE] at hm
  set yi := yval C (B.num.getD i [])
  set yj := yval C (B.num.getD j [])
  set Di := ιA (CPolynomial.toPoly (lget B.den i))
  set Dj := ιA (CPolynomial.toPoly (lget B.den j))
  set ii := invA C (CPolynomial.toPoly (lget B.den i))
  set ij := invA C (CPolynomial.toPoly (lget B.den j))
  set Da := ιA (CPolynomial.toPoly (denExcept B C.n C.n))
  rw [CPolynomial.toPoly_mul, map_mul]
  calc Da * (yi * yj) = Da * (yi * yj) * ((Di * ii) * (Dj * ij)) := by rw [ui, uj]; ring
    _ = Di * Dj * (Da * (yi * ii * (yj * ij))) := by ring
    _ = Di * Dj * (Da * ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (m3 c i j k)) *
          (yval C (B.num.getD k []) * invA C (CPolynomial.toPoly (lget B.den k)))) := by rw [hm]
    _ = Di * Dj * ∑ k ∈ Finset.range C.n,
          yval C (lscale (m3 c i j k * denExcept B C.n k) (B.num.getD k [])) := by
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [yval_lscale, CPolynomial.toPoly_mul, map_mul, ← dall_invA hk' (hf.den_ne k hk')]
      ring

end Clauses

section Names

/-! ## `round`'s stop branch, with names -/

variable (C : Curve K) (B : OrderBasis K) (p : Poly K)

def TOf : Mat K := traceT (tables C B).2 C.n
def dgOf : Mat K × Mat K × Mat K × List (Poly K) := diagT (TOf C B) C.n
def gOf : List (Poly K) := (dgOf C B).2.2.2.map fun di => (gcdB p di).1
def hOf : List (Poly K) := (gOf C B p).map fun gi => p / gi
def GOf (j : ℕ) : List (Poly K) := (List.range C.n).map fun r => mget (dgOf C B).2.1 r j * lget (hOf C B p) j
def cpOf : MaxCert K := { (default : MaxCert K) with one := (tables C B).1, m := (tables C B).2, p := p }
def CwOf : List (List (List (Poly K))) := (List.range C.n).map fun j => (List.range C.n).map fun mm =>
  let v := mvec (dgOf C B).2.2.1 C.n C.n (cmul (cpOf C B p) C.n ((List.range C.n).map fun t => if t = mm then 1 else 0)
    (GOf C B p j))
  (List.range C.n).map fun l => lget v l / lget (hOf C B p) l
def PhiOf : Mat K := (List.range (C.n * C.n)).map fun jl =>
  (List.range C.n).map fun mm => lget (((CwOf C B p).getD (jl / C.n) []).getD mm []) (jl % C.n)
def awOf : Poly K × Poly K := splitAW p ((mdet (TOf C B) C.n).natDegree + 1) 1 (mdet (TOf C B) C.n)
def preCert (Psi R : Mat K) : MaxCert K :=
  { one := (tables C B).1, m := (tables C B).2, p := p, e := expOf p (awOf C B p).1, a := (awOf C B p).1,
    a₂ := (p ^ expOf p (awOf C B p).1) / (awOf C B p).1, w := (awOf C B p).2,
    al' := (gcdB (awOf C B p).2 p).2.1, be' := (gcdB (awOf C B p).2 p).2.2,
    s := (gcdB p (CPolynomial.derivative p)).2.1, t := (gcdB p (CPolynomial.derivative p)).2.2,
    U := (dgOf C B).1, V := (dgOf C B).2.1, Vi := (dgOf C B).2.2.1, d := (dgOf C B).2.2.2, g := gOf C B p,
    h := hOf C B p, al := ((List.range C.n).map fun i => let x := gcdB p (lget (dgOf C B).2.2.2 i); (x.2.1, x.2.2)).map (·.1),
    be := ((List.range C.n).map fun i => let x := gcdB p (lget (dgOf C B).2.2.2 i); (x.2.1, x.2.2)).map (·.2),
    k := C.n, Cw := CwOf C B p, Psi := Psi, R := R }

/-- A stop of `round`, read through the names. -/
lemma round_stop {c : MaxCert K} (hr : round C B p = .stop c) :
    ∃ Psi R, stopPR (PhiOf C B p) p C.n = some (Psi, R) ∧ c = (preCert C B p Psi R).withChain C.n := by
  simp only [round] at hr
  split at hr
  · rename_i _ Psi R hs
    refine ⟨Psi, R, hs, ?_⟩
    simp only [Out.stop.injEq] at hr
    exact hr.symm
  all_goals simp_all

end Names

section Stop

/-! ## The stop case passes `checkMaxAt` -/

lemma m3_eq_of {c c' : MaxCert K} (h : c.m = c'.m) : m3 c = m3 c' := by
  funext i j k; simp [m3, h]

lemma cmul_eq_of {c c' : MaxCert K} (h : c.m = c'.m) : cmul c = cmul c' := by
  funext n u v; simp [cmul, m3_eq_of h]

/-- `traceT` is the checker's trace matrix (sums by `List.sum`). -/
lemma traceT_eq (c : MaxCert K) (n : ℕ) :
    traceT c.m n = (List.range n).map fun i => (List.range n).map fun j =>
      ((List.range n).map fun k => m3 c i j k *
        lget ((List.range n).map fun k => ((List.range n).map fun j => m3 c k j j).sum) k).sum := by
  simp only [traceT, lsum_eq_sum]
  rw [m3_eq_of (c := { (default : MaxCert K) with m := c.m }) (c' := c) rfl]

lemma length_diagT_d (T : Mat K) (n : ℕ) : (diagT T n).2.2.2.length = n := by simp [diagT]

lemma ofL_toL {r c : ℕ} (M : Matrix (Fin r) (Fin c) (Poly K)) : ofL (toL M) r c = M := by
  refine Matrix.ext fun i j => ?_
  simp only [ofL, Matrix.of_apply]
  exact mget_toL _ _ _ i.2 j.2

lemma diagT_Vi_V (T : Mat K) (n : ℕ) : ofL (diagT T n).2.2.1 n n * ofL (diagT T n).2.1 n n = 1 := by
  simp only [diagT, ofL_toL]; exact (Risch.Diag.diag_spec eucPoly (ofL T n n)).2.1

lemma toPoly_ne {a : Poly K} (h : a ≠ 0) : a.toPoly ≠ 0 := fun h0 =>
  h (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))

lemma ne_of_toPoly {a : Poly K} (h : a.toPoly ≠ 0) : a ≠ 0 := fun h0 => h (by rw [h0, CPolynomial.toPoly_zero])

/-- In characteristic 0 a squarefree `p` is coprime to `p′`: `gcdB p p′` is constant. -/
lemma gcdB_deriv_const [CharZero K] {p : Poly K} (hp : Squarefree p.toPoly) :
    (gcdB p (CPolynomial.derivative p)).1.natDegree = 0 := by
  have hsep : p.toPoly.Separable := PerfectField.separable_iff_squarefree.2 hp
  obtain ⟨u, v, huv⟩ := hsep
  have h1 := gcdB_dvd_left p (CPolynomial.derivative p)
  have h2 := gcdB_dvd_right p (CPolynomial.derivative p)
  rw [CPolynomial.derivative_toPoly] at h2
  have hu : IsUnit (gcdB p (CPolynomial.derivative p)).1.toPoly :=
    isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2 v))
  rw [CPolynomial.natDegree_toPoly]
  exact Polynomial.natDegree_eq_zero_of_isUnit hu

variable {C : Curve K} {B : OrderBasis K} {p : Poly K}

/-- **T4, the stop case (P6a).** Under the round invariant, a certificate returned at a stop passes `checkMaxAt`.
Two hypotheses are still explicit (see the ADR): `hI`, that each `b_mm · G_j` lies in the `K[x]`-span of the
trace-radical generators `G` (the trace radical is an ideal with basis `G`), and `hH`, T5's product bound for the
chain producer (`withChain_checkChain`'s (H) at `N = n(n−1)`). -/
theorem stop_sound [CharZero K] (h : R2Inv C B p) {c : MaxCert K} (hr : round C B p = .stop c)
    (hI : ∀ j < C.n, ∀ mm < C.n, ∃ c' : List (Poly K), ∀ r < C.n,
      lget (cmul (cpOf C B p) C.n ((List.range C.n).map fun t => if t = mm then 1 else 0) (GOf C B p j)) r =
        ∑ t ∈ Finset.range C.n, mget (dgOf C B).2.1 r t * (lget (hOf C B p) t * lget c' t))
    (hH : ∀ Psi R : Mat K, ∀ f : Fin (C.n * (C.n - 1) + 1) → Fin C.n, ∀ s : Fin C.n,
      (preCert C B p Psi R).p ∣
        lget (prodF (preCert C B p Psi R) C.n (chainGens (preCert C B p Psi R) C.n) (C.n * (C.n - 1)) f) s) :
    checkMaxAt C B c = true := by
  haveI := KR.nontrivial_FF C h.low (by have := h.n2; omega)
  obtain ⟨Psi, R, hs, rfl⟩ := round_stop C B p hr
  have hch := withChain_checkChain (preCert C B p Psi R) C.n (C.n * (C.n - 1))
    (by have := Nat.sub_le C.n 1; nlinarith) (hH Psi R)
  set c' := (preCert C B p Psi R).withChain C.n with hc'
  obtain ⟨k, ch, chW, hc⟩ := withChain_fields (preCert C B p Psi R) C.n
  have fone : c'.one = (c0Of C B).one := by rw [hc', hc]; rfl
  have fm : c'.m = (c0Of C B).m := by rw [hc', hc]; rfl
  have fp : c'.p = p := by rw [hc', hc]; rfl
  have fe : c'.e = expOf p (awOf C B p).1 := by rw [hc', hc]; rfl
  have fa : c'.a = (awOf C B p).1 := by rw [hc', hc]; rfl
  have fa2 : c'.a₂ = (p ^ expOf p (awOf C B p).1) / (awOf C B p).1 := by rw [hc', hc]; rfl
  have fw : c'.w = (awOf C B p).2 := by rw [hc', hc]; rfl
  have fal' : c'.al' = (gcdB (awOf C B p).2 p).2.1 := by rw [hc', hc]; rfl
  have fbe' : c'.be' = (gcdB (awOf C B p).2 p).2.2 := by rw [hc', hc]; rfl
  have fs : c'.s = (gcdB p (CPolynomial.derivative p)).2.1 := by rw [hc', hc]; rfl
  have ft : c'.t = (gcdB p (CPolynomial.derivative p)).2.2 := by rw [hc', hc]; rfl
  have fU : c'.U = (dgOf C B).1 := by rw [hc', hc]; rfl
  have fV : c'.V = (dgOf C B).2.1 := by rw [hc', hc]; rfl
  have fVi : c'.Vi = (dgOf C B).2.2.1 := by rw [hc', hc]; rfl
  have fd : c'.d = (dgOf C B).2.2.2 := by rw [hc', hc]; rfl
  have fg : c'.g = gOf C B p := by rw [hc', hc]; rfl
  have fh : c'.h = hOf C B p := by rw [hc', hc]; rfl
  have fal : c'.al = ((List.range C.n).map fun i =>
      let x := gcdB p (lget (dgOf C B).2.2.2 i); (x.2.1, x.2.2)).map (·.1) := by rw [hc', hc]; rfl
  have fbe : c'.be = ((List.range C.n).map fun i =>
      let x := gcdB p (lget (dgOf C B).2.2.2 i); (x.2.1, x.2.2)).map (·.2) := by rw [hc', hc]; rfl
  have fCw : c'.Cw = CwOf C B p := by rw [hc', hc]; rfl
  have fPsi : c'.Psi = Psi := by rw [hc', hc]; rfl
  have fR : c'.R = R := by rw [hc', hc]; rfl
  have hm3 : m3 c' = m3 (c0Of C B) := m3_eq_of fm
  have hcm : cmul c' = cmul (cpOf C B p) := cmul_eq_of (by rw [fm]; rfl)
  have hbf := bridge' h
  have hp0 : p ≠ 0 := fun h0 => by
    have := h.sqf; rw [h0, CPolynomial.toPoly_zero] at this; exact not_squarefree_zero this
  have hdT : mdet (TOf C B) C.n ≠ 0 := h.disc0
  have hspec := splitAW_spec hp0 hdT
  rw [show splitAW p ((mdet (TOf C B) C.n).natDegree + 1) 1 (mdet (TOf C B) C.n) = awOf C B p from rfl] at hspec
  obtain ⟨haw, hcop, ha0, hadvd⟩ := hspec
  have hn := h.n2
  have hTc : (List.range C.n).map (fun i => (List.range C.n).map fun j =>
      ((List.range C.n).map fun k => m3 c' i j k *
        lget ((List.range C.n).map fun k => ((List.range C.n).map fun j => m3 c' k j j).sum) k).sum) = TOf C B := by
    rw [← traceT_eq, fm]; rfl
  simp only [checkMaxAt, Bool.and_eq_true, and_assoc]
  rw [hTc]
  refine ⟨?c1, ?c2, ?c3, ?c4, ?c5, ?c6, ?c7, ?c8, ?c9, ?c10, ?c11, ?c12, ?c13, ?c14, ?c15, ?c16, ?c17⟩
  case c1 => simp [Curve.Valid, h.low]; omega
  case c2 => simp [h.numLen]
  case c3 => simp [h.denLen]
  case c4 =>
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact fun j hj => ⟨(h.den j hj).1, (h.den j hj).2⟩
  case c5 => simpa using hbf.det
  case c6 => rw [fone]; exact c0_one_of hbf.order
  case c7 =>
    simp only [List.all_eq_true, List.mem_range]
    intro i hi j hj
    rw [hm3]
    exact c1_of hbf.order hi hj
  case c8 =>
    simp only [beq_iff_eq]
    rw [fa, fw]
    exact haw.symm
  case c9 => simp only [beq_iff_eq]; rw [fa, fa2, fp, fe]; exact expOf_spec ha0 hadvd
  case c10 =>
    simp only [beq_iff_eq]
    rw [fal', fbe', fw, fp]
    exact gcdB_bezout_one hcop (Or.inr hp0)
  case c11 =>
    simp only [beq_iff_eq]
    rw [fs, ft, fp]
    exact gcdB_bezout_one (gcdB_deriv_const h.sqf) (Or.inl hp0)
  case c12 => rw [fU, fV, fd]; exact (diagT_spec (TOf C B) C.n).1
  case c13 => rw [fVi, fV]; exact (diagT_spec (TOf C B) C.n).2
  case c14 =>
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    intro i hi
    rw [fp, fg, fh, fal, fbe, fd]
    have hil : i < (dgOf C B).2.2.2.length := by rw [dgOf, length_diagT_d]; exact hi
    have hg : lget (gOf C B p) i = (gcdB p (lget (dgOf C B).2.2.2 i)).1 := by
      simp [gOf, lget, hil]
    have hh : lget (hOf C B p) i = p / (gcdB p (lget (dgOf C B).2.2.2 i)).1 := by
      simp [hOf, gOf, lget, hil]
    have hg0 : (gcdB p (lget (dgOf C B).2.2.2 i)).1 ≠ 0 := by
      intro h0
      have := gcdB_dvd_left p (lget (dgOf C B).2.2.2 i)
      rw [h0, CPolynomial.toPoly_zero, zero_dvd_iff] at this
      exact toPoly_ne hp0 this
    refine ⟨?_, ?_⟩
    · rw [hg, hh, mul_div_of_dvd hg0 (gcdB_dvd_left _ _)]
    · rw [hg]
      simp only [lget, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some, Function.comp]
      exact (gcdB_spec p _).1
  case c15 => exact hch.1
  case c16 =>
    simp only [List.all_eq_true, List.mem_range]
    intro j hj mm hmm
    obtain ⟨c'', hc''⟩ := hI j hj mm hmm
    have hh0 : ∀ l < C.n, lget (hOf C B p) l ≠ 0 := by
      intro l hl
      have hil : l < (dgOf C B).2.2.2.length := by rw [dgOf, length_diagT_d]; exact hl
      have e : lget (hOf C B p) l = p / (gcdB p (lget (dgOf C B).2.2.2 l)).1 := by simp [hOf, gOf, lget, hil]
      rw [e]
      intro h0
      have hg0 : (gcdB p (lget (dgOf C B).2.2.2 l)).1 ≠ 0 := by
        intro h0'
        have := gcdB_dvd_left p (lget (dgOf C B).2.2.2 l)
        rw [h0', CPolynomial.toPoly_zero, zero_dvd_iff] at this
        exact toPoly_ne hp0 this
      have := mul_div_of_dvd hg0 (gcdB_dvd_left p (lget (dgOf C B).2.2.2 l))
      rw [h0, mul_zero] at this; exact hp0 this.symm
    have hcw := cw_coords (dgOf C B).2.1 (dgOf C B).2.2.1 C.n (hOf C B p) c'' _ (diagT_Vi_V _ _) hh0 hc''
    have hCwE : ∀ t < C.n, lget (((CwOf C B p).getD j []).getD mm []) t =
        lget (mvec (dgOf C B).2.2.1 C.n C.n (cmul (cpOf C B p) C.n
          ((List.range C.n).map fun t => if t = mm then 1 else 0) (GOf C B p j))) t / lget (hOf C B p) t := by
      intro t ht
      simp [CwOf, lget, hj, hmm, ht]
    rw [hcm, fV, fh, fCw]
    simp only [leqN, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
    refine ⟨⟨fun r hr => ?_, by simp [length_cmul]⟩, by simp⟩
    rw [show (List.map (fun r => mget (dgOf C B).2.1 r j * lget (hOf C B p) j) (List.range C.n)) = GOf C B p j
      from rfl, hc'' r hr]
    simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some,
      Option.getD_some]
    rw [sum_list_range]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := Finset.mem_range.1 ht
    have key : lget (((CwOf C B p).getD j []).getD mm []) t = lget c'' t := by rw [hCwE t ht', hcw t ht']
    simp only [lget, List.getD_eq_getElem?_getD] at key
    rw [key]; ring
  case c17 => rw [fPsi, fR, fp, fCw]; exact stopPR_meq hp0 (by simp [PhiOf]) hs

end Stop

end Risch.GC.R2
