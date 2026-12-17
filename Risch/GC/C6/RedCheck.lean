import Risch.GC.C6.RedChain

/-!
# ADR 0065 C5a-S2: `checkMaxAt` and `checkMax` transfer to `𝔽_q` (G1's reduction case, against the code)
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC

namespace Risch.GC.C6

local notation "tp" => CPolynomial.toPoly

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

lemma bne_zero_rc {a : Poly K} (h : rc q a ≠ 0) : (rc q a != 0) = true := by simpa using h

lemma beq_rc {a b : Poly K} (h : (a == b) = true) : (rc q a == rc q b) = true := by
  simp only [beq_iff_eq] at h ⊢; rw [h]


lemma derivative_mem {a : Poly K} (ha : a ∈ PI q) : CPolynomial.derivative a ∈ PI q := by
  obtain ⟨a', ha'⟩ := (mem_PI q).1 ha
  exact (mem_PI q).2 ⟨_, by rw [CPolynomial.derivative_toPoly]; exact lift_derivative q ha'⟩

lemma rc_pow {a : Poly K} (ha : a ∈ PI q) : ∀ k : ℕ, rc q (a ^ k) = rc q a ^ k
  | 0 => by simp [rc_one]
  | k + 1 => by rw [pow_succ, rc_mul q ((PI q).pow_mem ha k) ha, rc_pow ha k, pow_succ]

/-- The trace matrix `T` of `checkMaxAt` (c2). -/
def trM (c : MaxCert K) (n : ℕ) : Mat K :=
  List.map (fun i => List.map (fun j => (List.map (fun k => m3 c i j k *
    lget (List.map (fun k => (List.map (fun j => m3 c k j j) (List.range n)).sum) (List.range n)) k)
      (List.range n)).sum) (List.range n)) (List.range n)

lemma trM_mem {c : MaxCert K} (hm : I3 q c.m) (n : ℕ) : IM q (trM c n) := by
  intro r hr; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine IL_map q _ _ fun j _ => sum_mem' q _ (IL_map q _ _ fun k _ => (PI q).mul_mem (m3_mem q hm i j k)
    (lget_mem q (IL_map q _ _ fun k _ => sum_mem' q _ (IL_map q _ _ fun j _ => m3_mem q hm k j j)) k))

lemma trM_rc {c : MaxCert K} (hm : I3 q c.m) (n : ℕ) :
    List.map (fun i => List.map (fun j => (List.map (fun k => m3 (rcMC q c) i j k *
      lget (List.map (fun k => (List.map (fun j => m3 (rcMC q c) k j j) (List.range n)).sum) (List.range n)) k)
        (List.range n)).sum) (List.range n)) (List.range n) = rcM q (trM c n) := by
  have htr : List.map (fun k => (List.map (fun j => m3 (rcMC q c) k j j) (List.range n)).sum) (List.range n) =
      rcL q (List.map (fun k => (List.map (fun j => m3 c k j j) (List.range n)).sum) (List.range n)) := by
    simp only [rcL, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, m3_rc]
    rw [rc_sum q _ (IL_map q _ _ fun j _ => m3_mem q hm k j j), rcL, List.map_map]; rfl
  have htrm : IL q (List.map (fun k => (List.map (fun j => m3 c k j j) (List.range n)).sum) (List.range n)) :=
    IL_map q _ _ fun k _ => sum_mem' q _ (IL_map q _ _ fun j _ => m3_mem q hm k j j)
  simp only [trM, rcM, rcL, List.map_map, htr]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  rw [rc_sum q _ (IL_map q _ _ fun k _ => (PI q).mul_mem (m3_mem q hm i j k) (lget_mem q htrm k)), rcL, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  simp only [Function.comp_apply, m3_rc]
  rw [rc_mul q (m3_mem q hm i j k) (lget_mem q htrm k), ← List.map_map, lget_rcL]

/-- **G1, the reduction case, for `checkMaxAt`.** -/
theorem checkMaxAt_red {C : Curve K} {B : OrderBasis K} {c : MaxCert K} (hC : IC q C) (hB : IB q B) (hc : IMC q c)
    (hden : ∀ j < C.n, rc q (lget B.den j) ≠ 0)
    (hdet : rc q (mdet ((List.range C.n).map fun i => (List.range C.n).map fun j => lget (B.num.getD j []) i) C.n) ≠ 0)
    (hp0 : c.p ≠ 0) (hlcp : q.ρ (tp c.p).leadingCoeff ≠ 0)
    (h : checkMaxAt C B c = true) : checkMaxAt (rcC q C) (rcB q B) (rcMC q c) = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := hc
  simp only [checkMaxAt, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hV, hl1⟩, hl2⟩, hdj⟩, hdet'⟩, hc0⟩, hc1⟩, ⟨⟨⟨⟨⟨⟨hT, hae⟩, hbez⟩, hst⟩, hsm⟩, hvi⟩, hgh⟩⟩,
    ⟨hch, hc5⟩, hpsi⟩ := h
  have hn : (rcC q C).n = C.n := rfl
  have hlow : (rcC q C).low = rcL q C.low := rfl
  have hnum : (rcB q B).num = rcM q B.num := rfl
  have hdn : (rcB q B).den = rcL q B.den := rfl
  have hnj : ∀ j, (rcB q B).num.getD j [] = rcL q (B.num.getD j []) := fun j => getD_rcM q B.num j
  have hIn : ∀ j, IL q (B.num.getD j []) := IL_getD q hB.1
  have hdE : ∀ j, denExcept (rcB q B) C.n j = rc q (denExcept B C.n j) := denExcept_rc q hB C.n
  have hdEm : ∀ j, denExcept B C.n j ∈ PI q := denExcept_mem q hB C.n
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩, ⟨?_, ?_⟩, ?_⟩
  · simpa [Curve.Valid, hn, hlow, rcL] using hV
  · simpa [hnum, rcM, hn] using hl1
  · simpa [hdn, rcL, hn] using hl2
  · simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hdj ⊢
    intro j hj
    rw [hdn, lget_rcL, hnj, rcL, List.length_map]
    exact ⟨bne_zero_rc q (hden j hj), (hdj j hj).2⟩
  · have hM : (List.map (fun i => List.map (fun j => lget ((rcB q B).num.getD j []) i) (List.range C.n))
        (List.range C.n)) = rcM q (List.map (fun i => List.map (fun j => lget (B.num.getD j []) i)
          (List.range C.n)) (List.range C.n)) := by
      simp only [rcM, rcL, List.map_map]; congr 1; funext i
      simp only [Function.comp_apply, List.map_map]; congr 1; funext j
      simp only [Function.comp_apply, hnj, lget_rcL]
    have hMm : IM q (List.map (fun i => List.map (fun j => lget (B.num.getD j []) i) (List.range C.n))
        (List.range C.n)) := by
      intro r hr; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr; exact IL_map q _ _ fun j _ => lget_mem q (hIn j) i
    rw [hn, hM, mdet_rcM q hMm]; exact bne_zero_rc q hdet
  · -- (c0) `1` in the span
    have hone : (rcMC q c).one = rcL q c.one := rfl
    have hterm : ∀ j ∈ List.range C.n, IL q (lscale (lget c.one j * denExcept B C.n j) (B.num.getD j [])) :=
      fun j _ => lscale_mem q ((PI q).mul_mem (lget_mem q h1 j) (hdEm j)) (hIn j)
    have hf : List.foldl (fun acc j => ladd acc (lscale (lget (rcMC q c).one j * denExcept (rcB q B) (rcC q C).n j)
        ((rcB q B).num.getD j []))) [] (List.range (rcC q C).n) =
        rcL q (List.foldl (fun acc j => ladd acc (lscale (lget c.one j * denExcept B C.n j) (B.num.getD j []))) []
          (List.range C.n)) := by
      rw [hn, ← foldl_ladd_rc q _ _ hterm [] (fun x hx => by simp at hx)]
      congr 1; funext acc j
      rw [hone, lget_rcL, hdE, hnj, ← rc_mul q (lget_mem q h1 j) (hdEm j),
        lscale_rcL q ((PI q).mul_mem (lget_mem q h1 j) (hdEm j)) (hIn j)]
    rw [hf, hn, hdE, show [rc q (denExcept B C.n C.n)] = rcL q [denExcept B C.n C.n] from rfl]
    exact leqN_rcL q hc0
  · -- (c1) closure
    simp only [List.all_eq_true, List.mem_range] at hc1 ⊢
    intro i hi j hj
    have hfold : ∀ k ∈ List.range C.n, IL q (lscale (m3 c i j k * denExcept B C.n k) (B.num.getD k [])) :=
      fun k _ => lscale_mem q ((PI q).mul_mem (m3_mem q h2 i j k) (hdEm k)) (hIn k)
    have hR : List.foldl (fun acc k => ladd acc (lscale (m3 (rcMC q c) i j k * denExcept (rcB q B) (rcC q C).n k)
        ((rcB q B).num.getD k []))) [] (List.range (rcC q C).n) =
        rcL q (List.foldl (fun acc k => ladd acc (lscale (m3 c i j k * denExcept B C.n k) (B.num.getD k []))) []
          (List.range C.n)) := by
      rw [hn, ← foldl_ladd_rc q _ _ hfold [] (fun x hx => by simp at hx)]
      congr 1; funext acc k
      rw [m3_rc, hdE, hnj, ← rc_mul q (m3_mem q h2 i j k) (hdEm k),
        lscale_rcL q ((PI q).mul_mem (m3_mem q h2 i j k) (hdEm k)) (hIn k)]
    rw [hR, hn, hlow, hnj, hnj, hdE, hdn, lget_rcL, lget_rcL, lmul_rcL q (hIn i) (hIn j),
      yreduce_rcL q hC (lmul_mem q (hIn i) (hIn j)),
      lscale_rcL q (hdEm C.n) (yreduce_mem q hC (lmul_mem q (hIn i) (hIn j))),
      ← rc_mul q (lget_mem q hB.2 i) (lget_mem q hB.2 j),
      lscale_rcL q ((PI q).mul_mem (lget_mem q hB.2 i) (lget_mem q hB.2 j))
        (foldl_ladd_mem q _ _ hfold [] (fun x hx => by simp at hx))]
    exact leqN_rcL q (hc1 i hi j hj)
  · -- (c2) the trace matrix's determinant
    rw [hn, show List.map (fun i => List.map (fun j => (List.map (fun k => m3 (rcMC q c) i j k *
      lget (List.map (fun k => (List.map (fun j => m3 (rcMC q c) k j j) (List.range C.n)).sum) (List.range C.n)) k)
        (List.range C.n)).sum) (List.range C.n)) (List.range C.n) = rcM q (trM c C.n) from trM_rc q h2 C.n,
      mdet_rcM q (trM_mem q h2 C.n)]
    change (rc q (mdet (trM c C.n) C.n) == rc q c.a * rc q c.w) = true
    rw [← rc_mul q h4 h6]; exact beq_rc q hT
  · change (rc q c.a * rc q c.a₂ == rc q c.p ^ c.e) = true
    rw [← rc_mul q h4 h5, ← rc_pow q h3]; exact beq_rc q hae
  · change (rc q c.al' * rc q c.w + rc q c.be' * rc q c.p == 1) = true
    rw [← rc_mul q h7 h6, ← rc_mul q h8 h3, ← rc_add q ((PI q).mul_mem h7 h6) ((PI q).mul_mem h8 h3), ← rc_one q]
    exact beq_rc q hbez
  · change (rc q c.s * rc q c.p + rc q c.t * CPolynomial.derivative (rc q c.p) == 1) = true
    have hd := derivative_mem q h3
    rw [← rc_derivative q h3, ← rc_mul q h9 h3, ← rc_mul q h10 hd,
      ← rc_add q ((PI q).mul_mem h9 h3) ((PI q).mul_mem h10 hd), ← rc_one q]
    exact beq_rc q hst
  · -- (c3) Smith: U·T·V = diag(d)
    have hdiag : (List.map (fun i => List.map (fun j => if i = j then lget (rcMC q c).d i else 0) (List.range C.n))
        (List.range C.n)) = rcM q (List.map (fun i => List.map (fun j => if i = j then lget c.d i else 0)
          (List.range C.n)) (List.range C.n)) := by
      simp only [rcM, rcL, List.map_map]; congr 1; funext i
      simp only [Function.comp_apply, List.map_map]; congr 1; funext j
      simp only [Function.comp_apply]; split_ifs
      · exact lget_rcL q c.d i
      · exact (rc_zero q).symm
    rw [hn, trM_rc q h2 C.n, hdiag, show (rcMC q c).U = rcM q c.U from rfl, show (rcMC q c).V = rcM q c.V from rfl,
      mmul_rcM q h11 (trM_mem q h2 C.n), mmul_rcM q (mmul_mem q h11 (trM_mem q h2 C.n) _ _ _) h12]
    exact meq_rcM q hsm
  · change meq (mmul (rcM q c.Vi) (rcM q c.V) C.n C.n C.n) (mid C.n) C.n C.n = true
    rw [mmul_rcM q h13 h12, mid_rcM q]; exact meq_rcM q hvi
  · simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at hgh ⊢
    intro i hi
    obtain ⟨hg1, hg2⟩ := hgh i hi
    change (rc q c.p == lget (rcL q c.g) i * lget (rcL q c.h) i) = true ∧
      (lget (rcL q c.al) i * rc q c.p + lget (rcL q c.be) i * lget (rcL q c.d) i == lget (rcL q c.g) i) = true
    rw [lget_rcL, lget_rcL, lget_rcL, lget_rcL, lget_rcL, ← rc_mul q (lget_mem q h15 i) (lget_mem q h16 i),
      ← rc_mul q (lget_mem q h17 i) h3, ← rc_mul q (lget_mem q h18 i) (lget_mem q h14 i),
      ← rc_add q ((PI q).mul_mem (lget_mem q h17 i) h3) ((PI q).mul_mem (lget_mem q h18 i) (lget_mem q h14 i))]
    exact ⟨beq_rc q hg1, beq_rc q hg2⟩
  -- the generators `G_j = (column j of V)·h_j`
  · have hGm : IM q (List.map (fun j => List.map (fun r => mget c.V r j * lget c.h j) (List.range C.n))
        (List.range C.n)) := by
      intro r hr; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hr
      exact IL_map q _ _ fun r _ => (PI q).mul_mem (mget_mem q h12 r j) (lget_mem q h16 j)
    have hG : List.map (fun j => List.map (fun r => mget (rcMC q c).V r j * lget (rcMC q c).h j) (List.range C.n))
        (List.range C.n) = rcM q (List.map (fun j => List.map (fun r => mget c.V r j * lget c.h j) (List.range C.n))
          (List.range C.n)) := by
      simp only [rcM, rcL, List.map_map]; congr 1; funext j
      simp only [Function.comp_apply, List.map_map]; congr 1; funext r
      simp only [Function.comp_apply]
      change mget (rcM q c.V) r j * lget (rcL q c.h) j = _
      rw [mget_rcM, lget_rcL, rc_mul q (mget_mem q h12 r j) (lget_mem q h16 j)]
    rw [hn, hG]
    exact checkChain_rc q h2 h19 h20 hGm h3 hp0 hlcp hch
  · -- (c5) Φ through `Cw`
    simp only [List.all_eq_true, List.mem_range] at hc5 ⊢
    intro j hj mm hmm
    have hunit : List.map (fun t => if t = mm then (1 : Poly Fk) else 0) (List.range (rcC q C).n) =
        rcL q (List.map (fun t => if t = mm then (1 : Poly K) else 0) (List.range C.n)) := by
      simp only [rcL, List.map_map, hn]; congr 1; funext t; simp only [Function.comp_apply]
      split_ifs <;> simp [rc_one, rc_zero]
    have hunitm : IL q (List.map (fun t => if t = mm then (1 : Poly K) else 0) (List.range C.n)) :=
      IL_map q _ _ fun t _ => by split_ifs; exacts [(PI q).one_mem, (PI q).zero_mem]
    have hGj : List.map (fun r => mget (rcMC q c).V r j * lget (rcMC q c).h j) (List.range (rcC q C).n) =
        rcL q (List.map (fun r => mget c.V r j * lget c.h j) (List.range C.n)) := by
      simp only [rcL, List.map_map, hn]; congr 1; funext r; simp only [Function.comp_apply]
      change mget (rcM q c.V) r j * lget (rcL q c.h) j = _
      rw [mget_rcM, lget_rcL, rc_mul q (mget_mem q h12 r j) (lget_mem q h16 j)]
    have hGjm : IL q (List.map (fun r => mget c.V r j * lget c.h j) (List.range C.n)) :=
      IL_map q _ _ fun r _ => (PI q).mul_mem (mget_mem q h12 r j) (lget_mem q h16 j)
    have hCw : IL q ((c.Cw.getD j []).getD mm []) := IL_getD q (IM_getD q h21 j) mm
    have hRHS : List.map (fun r => (List.map (fun l => mget (rcMC q c).V r l * lget (rcMC q c).h l *
        lget (((rcMC q c).Cw.getD j []).getD mm []) l) (List.range (rcC q C).n)).sum) (List.range (rcC q C).n) =
        rcL q (List.map (fun r => (List.map (fun l => mget c.V r l * lget c.h l * lget ((c.Cw.getD j []).getD mm []) l)
          (List.range C.n)).sum) (List.range C.n)) := by
      simp only [rcL, List.map_map, hn]; congr 1; funext r; simp only [Function.comp_apply]
      rw [rc_sum q _ (IL_map q _ _ fun l _ => (PI q).mul_mem ((PI q).mul_mem (mget_mem q h12 r l)
        (lget_mem q h16 l)) (lget_mem q hCw l)), rcL, List.map_map]
      congr 1; refine List.map_congr_left fun l _ => ?_
      change mget (rcM q c.V) r l * lget (rcL q c.h) l * lget (((rc3 q c.Cw).getD j []).getD mm []) l = _
      rw [getD_rc3, getD_rcM, mget_rcM, lget_rcL, lget_rcL, Function.comp_apply,
        rc_mul q ((PI q).mul_mem (mget_mem q h12 r l) (lget_mem q h16 l)) (lget_mem q hCw l),
        rc_mul q (mget_mem q h12 r l) (lget_mem q h16 l)]
    rw [hn, ← hn, hunit, hGj, hRHS, hn, cmul_rc q h2 C.n hunitm hGjm]
    exact leqN_rcL q (hc5 j hj mm hmm)
  · -- Ψ·Φ = 1 + p·R
    set Phi : Mat K := List.map (fun jl => List.map (fun mm => lget ((c.Cw.getD (jl / C.n) []).getD mm []) (jl % C.n))
      (List.range C.n)) (List.range (C.n * C.n))
    have hPhim : IM q Phi := by
      intro r hr; obtain ⟨jl, -, rfl⟩ := List.mem_map.1 hr
      exact IL_map q _ _ fun mm _ => lget_mem q (IL_getD q (IM_getD q h21 _) mm) _
    have hPhi : List.map (fun jl => List.map (fun mm => lget (((rcMC q c).Cw.getD (jl / (rcC q C).n) []).getD mm [])
        (jl % (rcC q C).n)) (List.range (rcC q C).n)) (List.range ((rcC q C).n * (rcC q C).n)) = rcM q Phi := by
      simp only [Phi, rcM, rcL, List.map_map, hn]; congr 1; funext jl
      simp only [Function.comp_apply, List.map_map]; congr 1; funext mm
      simp only [Function.comp_apply]
      change lget (((rc3 q c.Cw).getD (jl / C.n) []).getD mm []) (jl % C.n) = _
      rw [getD_rc3, getD_rcM, lget_rcL]
    have hrhsm : IM q (List.map (fun i => List.map (fun j => (if i = j then (1 : Poly K) else 0) + c.p * mget c.R i j)
        (List.range C.n)) (List.range C.n)) := by
      intro r hr; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
      exact IL_map q _ _ fun j _ => (PI q).add_mem (by split_ifs; exacts [(PI q).one_mem, (PI q).zero_mem])
        ((PI q).mul_mem h3 (mget_mem q h23 i j))
    have hrhs : List.map (fun i => List.map (fun j => (if i = j then (1 : Poly Fk) else 0) +
        (rcMC q c).p * mget (rcMC q c).R i j) (List.range (rcC q C).n)) (List.range (rcC q C).n) =
        rcM q (List.map (fun i => List.map (fun j => (if i = j then (1 : Poly K) else 0) + c.p * mget c.R i j)
          (List.range C.n)) (List.range C.n)) := by
      simp only [rcM, rcL, List.map_map, hn]; congr 1; funext i
      simp only [Function.comp_apply, List.map_map]; congr 1; funext j
      simp only [Function.comp_apply]
      change (if i = j then (1 : Poly Fk) else 0) + rc q c.p * mget (rcM q c.R) i j = _
      have hij : (if i = j then (1 : Poly K) else 0) ∈ PI q := by split_ifs; exacts [(PI q).one_mem, (PI q).zero_mem]
      rw [mget_rcM, ← rc_mul q h3 (mget_mem q h23 i j), rc_add q hij ((PI q).mul_mem h3 (mget_mem q h23 i j))]
      congr 1; split_ifs <;> simp [rc_one, rc_zero]
    rw [hPhi, hrhs, hn, show (rcMC q c).Psi = rcM q c.Psi from rfl, mmul_rcM q h22 hPhim]
    exact meq_rcM q hpsi

end Risch.GC.C6
