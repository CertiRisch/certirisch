import Risch.Fac.BerlekampSplit
import Risch.GC.C6c3.Defs

/-!
# ADR 0065 C6c-3b A1: Berlekamp's splitting keeps the product, squarefree or not

`berlekamp_spec` (F-S1) needs `Squarefree` for irreducibility of the factors, but the product
invariant does not: each step replaces a factor `g` by `h = gcd(g, v − s)` and `g / h`. So
`facZp p g` multiplies back to `g` for every monic `g` of degree `≥ 1` (`facZp_prod`), its factors
are monic of positive degree (`facZp_good`), and each divides `g` (`facZp_dvd`).
-/

set_option autoImplicit false

open Polynomial CompPoly Risch.GC Risch.NumField Risch.AlgC

namespace Risch.GC.C6c3b

section Split

variable (p : ℕ) [Fact p.Prime]

/-- `splitOne`'s pieces multiply to `g` and are monic of positive degree (no squarefreeness). -/
theorem splitOne_good (g : Poly (ZMod p)) (hgm : (CPolynomial.toPoly g).Monic)
    (hgd : 0 < (CPolynomial.toPoly g).natDegree) (v : Poly (ZMod p)) (s : ZMod p) :
    Good p (CPolynomial.toPoly g) (splitOne p v s g) := by
  classical
  set G := CPolynomial.toPoly g with hG
  have hsingle : ((([g] : List (Poly (ZMod p))).map CPolynomial.toPoly).prod = G) := by simp [hG]
  have hone : Good p G [g] := ⟨hsingle, fun g' hg' => by rw [List.mem_singleton.1 hg']; exact ⟨hgm, hgd⟩⟩
  unfold splitOne
  by_cases h1 : g.natDegree ≤ 1
  · rw [iteP h1]; exact hone
  · rw [iteN h1]
    simp only
    set h := fgcd p g (v - CPolynomial.C s) with hh
    by_cases h2 : (0 < h.natDegree && h.natDegree < g.natDegree) = true
    · rw [iteP h2]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      set Xv := CPolynomial.toPoly v - C s with hXv
      have hXv' : CPolynomial.toPoly (v - CPolynomial.C s) = Xv := by
        rw [CPolynomial.toPoly_sub, CPolynomial.C_toPoly]
      set EG := EuclideanDomain.gcd G Xv with hEG
      have hH : CPolynomial.toPoly h = normalize EG := by
        rw [hh, fgcd, CPolynomial.normXgcd_fst_toPoly, hXv']
      have hEG0 : EG ≠ 0 := fun h0 => hgm.ne_zero ((EuclideanDomain.gcd_eq_zero_iff).1 h0).1
      have hHm : (CPolynomial.toPoly h).Monic := by rw [hH]; exact monic_normalize hEG0
      have hHG : CPolynomial.toPoly h ∣ G := by
        rw [hH, normalize_dvd_iff]; exact EuclideanDomain.gcd_dvd_left _ _
      have hhd : h.natDegree = (CPolynomial.toPoly h).natDegree := CPolynomial.natDegree_toPoly h
      have hnd : g.natDegree = G.natDegree := CPolynomial.natDegree_toPoly g
      set H := CPolynomial.toPoly h
      set Q := G / H with hQ
      have hGHQ : H * Q = G := EuclideanDomain.mul_div_cancel' hHm.ne_zero hHG
      have hQm : Q.Monic := hHm.of_mul_monic_left (by rw [hGHQ]; exact hgm)
      have hdiv : CPolynomial.toPoly (g / h) = Q := by
        rw [show g / h = g.div h from rfl, CPolynomial.div_toPoly_eq_div]
      have hfm : CPolynomial.toPoly (fmonic p (g / h)) = Q := by
        rw [fmonic, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, CPolynomial.leadingCoeff_toPoly,
          hdiv, hQm.leadingCoeff, inv_one, C_1, one_mul]
      have hdegs : G.natDegree = H.natDegree + Q.natDegree := by
        rw [← hGHQ, hHm.natDegree_mul hQm]
      refine ⟨?_, fun g' hg' => ?_⟩
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hfm]
        exact hGHQ
      · rcases List.mem_cons.1 hg' with heq | hg'
        · rw [heq]; exact ⟨hHm, by rw [← hhd]; exact h2.1⟩
        · rw [List.mem_singleton.1 hg', hfm]
          exact ⟨hQm, by omega⟩
    · rw [iteN h2]; exact hone

/-- One refinement pass keeps a good factorization (no squarefreeness). -/
theorem good_flatMap' (F : (ZMod p)[X]) (facs : List (Poly (ZMod p))) (h : Good p F facs)
    (v : Poly (ZMod p)) (s : ZMod p) : Good p F (facs.flatMap (splitOne p v s)) := by
  have hsp := fun g (hg : g ∈ facs) => splitOne_good p g (h.mon g hg).1 (h.mon g hg).2 v s
  refine ⟨?_, fun g' hg' => ?_⟩
  · rw [prod_map_flatMap, ← h.prod]
    congr 1
    exact List.map_congr_left fun g hg => (hsp g hg).prod
  · obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.1 hg'
    exact (hsp g hg).mon g' hg'

/-- `innerStep` keeps a good factorization. -/
theorem good_innerStep (F : (ZMod p)[X]) (r : ℕ) (v : Poly (ZMod p)) (facs : List (Poly (ZMod p)))
    (h : Good p F facs) (s : ZMod p) : Good p F (innerStep p r v facs s) := by
  unfold innerStep
  split
  · exact h
  · exact good_flatMap' p F facs h v s

/-- Berlekamp's two nested loops keep a good factorization. -/
theorem good_loops (F : (ZMod p)[X]) (r : ℕ) (bs : List (Poly (ZMod p))) :
    ∀ facs : List (Poly (ZMod p)), Good p F facs →
      Good p F (bs.foldl (fun facs v => (resList p).foldl (innerStep p r v) facs) facs) := by
  induction bs with
  | nil => intro facs h; exact h
  | cons b bs ih =>
    intro facs h
    rw [List.foldl_cons]
    apply ih
    have key : ∀ (L : List (ZMod p)) (facs : List (Poly (ZMod p))), Good p F facs →
        Good p F (L.foldl (innerStep p r b) facs) := by
      intro L
      induction L with
      | nil => intro facs h; exact h
      | cons c L ihL => intro facs h; rw [List.foldl_cons]; exact ihL _ (good_innerStep p F r b facs h c)
    exact key _ _ h

/-- **Berlekamp keeps the product** for any monic `f` of degree `≥ 1`: its output is a good
factorization of `f` (monic factors of positive degree, product `f`), squarefree or not. -/
theorem berlekamp_good (f : Poly (ZMod p)) (hf : f.leadingCoeff = 1) (hdeg : 1 ≤ f.natDegree) :
    Good p (CPolynomial.toPoly f) (berlekamp p f) := by
  set F := CPolynomial.toPoly f with hFdef
  have hm : F.Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hf]
  have hnF : F.natDegree = f.natDegree := (CPolynomial.natDegree_toPoly f).symm
  have hfm : CPolynomial.toPoly (fmonic p f) = F := by
    rw [fmonic, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, hf, inv_one, C_1, one_mul]
  have h0 : Good p F [fmonic p f] :=
    ⟨by simp [hfm], fun g hg => by rw [List.mem_singleton.1 hg, hfm]; exact ⟨hm, by omega⟩⟩
  by_cases hn : f.natDegree ≤ 1
  · have hb : berlekamp p f = [fmonic p f] := by unfold berlekamp; rw [iteP hn]
    rw [hb]; exact h0
  · rw [berlekamp_eq p f (by omega)]
    exact good_loops p F _ (bpolys p f) _ h0

end Split

/-- `facZp` of a monic `g` of degree `≥ 1` is a good factorization of `g`: monic factors of positive
degree whose product is `g` (squarefree or not). -/
theorem facZp_good (p : ℕ) [Fact p.Prime] (g : Poly (ZMod p)) (hg : g.leadingCoeff = 1) (hd : 1 ≤ g.natDegree) :
    Good p (CPolynomial.toPoly g) (Risch.GC.C6c.Ord.facZp p g) := by
  have hd0 : g.natDegree ≠ 0 := by omega
  have hC : CPolynomial.C g.leadingCoeff⁻¹ * g = g := by
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, hg, inv_one, C_1, one_mul]
  unfold Risch.GC.C6c.Ord.facZp
  rw [iteN hd0, hC]
  exact berlekamp_good p g hg hd

/-- **A1 `facZp_prod`.** Berlekamp's splitting keeps the product, squarefree or not. -/
theorem facZp_prod (p : ℕ) [Fact p.Prime] (g : Poly (ZMod p)) (hg : g.leadingCoeff = 1) (hd : 1 ≤ g.natDegree) :
    (Risch.GC.C6c.Ord.facZp p g).prod = g :=
  CPolynomial.toPoly_injective (by rw [W1.toPoly_list_prod, (facZp_good p g hg hd).prod])

/-- **A1 corollary `facZp_dvd`.** Every factor `facZp` returns divides its input. -/
theorem facZp_dvd (p : ℕ) [Fact p.Prime] (g : Poly (ZMod p)) (hg : g.leadingCoeff = 1) (hd : 1 ≤ g.natDegree)
    {μk : Poly (ZMod p)} (h : μk ∈ Risch.GC.C6c.Ord.facZp p g) : μk ∣ g := by
  rw [← facZp_prod p g hg hd]; exact List.dvd_prod h

/-- The same divisibility after `toPoly` (the form the reduced witness checks read). -/
theorem facZp_dvd_toPoly (p : ℕ) [Fact p.Prime] (g : Poly (ZMod p)) (hg : g.leadingCoeff = 1)
    (hd : 1 ≤ g.natDegree) {μk : Poly (ZMod p)} (h : μk ∈ Risch.GC.C6c.Ord.facZp p g) :
    CPolynomial.toPoly μk ∣ CPolynomial.toPoly g :=
  (facZp_good p g hg hd).dvd p μk h

end Risch.GC.C6c3b
