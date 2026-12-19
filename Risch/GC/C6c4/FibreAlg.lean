import Risch.GC.C6c4.FibreAlgCore

/-!
# ADR 0065 C6c-4b L3: the fibre algebra over `𝔽_p`

Signed statement draft v1 (2026-12-18, sha256 `2e7882e2664a5e94…`; ADR 0065 §28.25), texts verbatim.
-/


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Gate

open CompPoly Risch Risch.GC Risch.AlgC Polynomial
open Risch.GC.C6 (RedData PI rc rcL rPoly IL rcC rcB rcMC IC IB IMC)
open Risch.GC.K (DegOnePrime DegOnePrimeSystem PlaceWK FibreWK WSuppK checkPlaceK)
open Risch.GC.C6c.Ord
open Risch.GC.C6c.Gate.FibC (tp_list_prod tp_symm monic_of_lc nred_eq_zero_iff')

local notation "tp" => CPolynomial.toPoly

/-! ## L3 the fibre algebra (SIZING items 5, 6, 8, 9) -/

section FibreF

variable {F : Type} [Field F] [DecidableEq F]

/-- **L3-D1 `IsFac`.** `L` is the factorization of `m` into distinct monic irreducibles. -/
def IsFac (m : Poly F) (L : List (Poly F)) : Prop :=
  L.prod = m ∧ L.Nodup ∧ ∀ g ∈ L, g.leadingCoeff = 1 ∧ Irreducible (tp g)

/-- **L3-1.** `facZp` factors a monic squarefree polynomial of positive degree (`berlekamp_spec`). -/
theorem facZp_spec (p : ℕ) [Fact p.Prime] (g : Poly (ZMod p)) (hg : g.leadingCoeff = 1) (hd : 1 ≤ g.natDegree)
    (hsq : Squarefree (tp g)) : IsFac g (facZp p g) := by
  have hd0 : g.natDegree ≠ 0 := by omega
  have hC : CPolynomial.C g.leadingCoeff⁻¹ * g = g := by
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, hg, inv_one, C_1, one_mul]
  unfold facZp
  rw [if_neg hd0, hC]
  exact Risch.AlgC.berlekamp_spec p g hg hd hsq

/-- **L3-2.** The root filter of `redFibre` is divisibility: `πj(ᾱ) ≡ 0 mod μk`. -/
theorem sevalQ_one_head (μk g a : Poly F) (hk : (tp μk).Monic) :
    nred μk (sevalQ μk 1 g [a]).head! = 0 ↔ tp μk ∣ (tp g).comp (tp a) := by
  obtain ⟨x, hx, hq⟩ := Risch.GC.C6c.Gate.FibC.sevalQ_one_spec hk g a
  rw [hx, List.head!_cons, nred_eq_zero_iff' hk, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, hq,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- **L3-3** (item 6). A prime `μk` over `P = Π πj` (squarefree) lies over exactly one `πj`. -/
theorem over_unique (P α μk : Poly F) (Lp : List (Poly F)) (hLp : IsFac P Lp) (hk : Irreducible (tp μk))
    (hroot : tp μk ∣ (tp P).comp (tp α)) : ∃! πj, πj ∈ Lp ∧ tp μk ∣ (tp πj).comp (tp α) := by
  obtain ⟨hprod, -, hmi⟩ := hLp
  have hLi : ∀ g ∈ Lp.map CPolynomial.toPoly, g.Monic ∧ Irreducible g := fun g hg => by
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact ⟨monic_of_lc (hmi g' hg').1, (hmi g' hg').2⟩
  rw [← hprod, tp_list_prod] at hroot
  obtain ⟨π', ⟨hπ', hd⟩, hu⟩ := Risch.GC.C6c.Gate.FibC.over_uniqueP _ hLi _ _ hk hroot
  obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hπ'
  refine ⟨π, ⟨hπ, hd⟩, fun y ⟨hy, hdy⟩ => CPolynomial.toPoly_injective ?_⟩
  exact hu _ ⟨List.mem_map_of_mem hy, hdy⟩

/-- **L3-4** (item 8). `deg πj ∣ deg μk` when `μk` lies over `πj` (`πj` is the minimal polynomial of `ᾱ` in
`F[z]/μk`; `minpoly.degree_dvd`). -/
theorem deg_dvd_of_over (μk πj α : Poly F) (hk : Irreducible (tp μk)) (hj : Irreducible (tp πj))
    (hj1 : πj.leadingCoeff = 1) (h : tp μk ∣ (tp πj).comp (tp α)) : πj.natDegree ∣ μk.natDegree := by
  rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly]
  exact Risch.GC.C6c.Gate.FibC.deg_dvdP _ _ _ hk hj h

/-- **L3-5 `fibreSum`** (item 9, the core). Let `m = Π μk` and `P = Π πj` be squarefree factorizations over `F`,
`P(ᾱ) ≡ 0 mod m`, `deg m = f·deg P`, and suppose every `z^l` (`l < deg m`) is an `F[ᾱ]`-combination of
`1, z, …, z^{f-1}` mod `m`. Then over each `πj` the `μk` have total degree `f·deg πj`. Proof: the `πj`-part
`F[z]/Π_{μk over πj} μk` is spanned over `F` by `ᾱ^a z^i` (`a < deg πj`, `i < f`), so its dimension
`Σ deg μk ≤ f·deg πj`; summing over `j` (each `μk` over exactly one `πj`, L3-3) gives `deg m = f·deg P` on both
sides, so every inequality is an equality. -/
theorem fibreSum (m P α : Poly F) (L Lp : List (Poly F)) (f : ℕ) (hL : IsFac m L) (hLp : IsFac P Lp)
    (hroot : tp m ∣ (tp P).comp (tp α)) (hdeg : m.natDegree = f * P.natDegree)
    (hspan : ∀ l < m.natDegree, ∃ a : Fin f → F[X], tp m ∣ X ^ l - ∑ i, (a i).comp (tp α) * X ^ (i : ℕ))
    (πj : Poly F) (hπj : πj ∈ Lp) :
    ((L.filter fun μk => nred μk (sevalQ μk 1 πj [α]).head! == 0).map (·.natDegree)).sum = f * πj.natDegree := by
  classical
  obtain ⟨hprod, hnd, hmi⟩ := hL
  obtain ⟨hprodp, hndp, hmip⟩ := hLp
  have hm' : (L.map CPolynomial.toPoly).prod = tp m := by rw [← tp_list_prod, hprod]
  have hP' : (Lp.map CPolynomial.toPoly).prod = tp P := by rw [← tp_list_prod, hprodp]
  have hmi' : ∀ g ∈ L.map CPolynomial.toPoly, g.Monic ∧ Irreducible g := fun g hg => by
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact ⟨monic_of_lc (hmi g' hg').1, (hmi g' hg').2⟩
  have hmip' : ∀ g ∈ Lp.map CPolynomial.toPoly, g.Monic ∧ Irreducible g := fun g hg => by
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact ⟨monic_of_lc (hmip g' hg').1, (hmip g' hg').2⟩
  set pd : F[X] → F[X] → Bool := fun y μ => decide (μ ∣ y.comp (tp α)) with hpd
  have key := Risch.GC.C6c.Gate.FibC.fibreSumP (L.map CPolynomial.toPoly) (Lp.map CPolynomial.toPoly)
    (hnd.map CPolynomial.toPoly_injective) hmi' (hndp.map CPolynomial.toPoly_injective) hmip' (tp α) f
    (by rw [hm', hP']; exact hroot)
    (by rw [hm', hP', ← CPolynomial.natDegree_toPoly, ← CPolynomial.natDegree_toPoly]; exact hdeg)
    (by rw [hm', ← CPolynomial.natDegree_toPoly]; exact hspan) pd (fun y _ μ _ => by simp [hpd])
    (tp πj) (List.mem_map_of_mem hπj)
  rw [List.filter_map, List.map_map] at key
  rw [← CPolynomial.natDegree_toPoly] at key
  rw [← key]
  have hfil : (L.filter fun μk => nred μk (sevalQ μk 1 πj [α]).head! == 0) = L.filter (pd (tp πj) ∘ tp) := by
    refine List.filter_congr fun μk hμk => ?_
    rw [Bool.eq_iff_iff, beq_iff_eq, sevalQ_one_head μk πj α (monic_of_lc (hmi μk hμk).1)]
    simp [hpd]
  rw [hfil]
  congr 1
  refine List.map_congr_left fun μk _ => ?_
  exact CPolynomial.natDegree_toPoly μk

end FibreF

section FibreK

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

/-- **L3-6** (item 9, over `K`). `K[z]/μ ⊇ K[x]/π` (by `x ↦ α`) has degree `f = deg μ / deg π`, and `1, θ, …,
θ^{f-1}` is a basis over `K(α(θ))`: every `z^l` is a `K[α]`-combination of them mod `μ`. -/
theorem exists_span (μ π α : Poly K) (hμ : Irreducible (tp μ)) (hπ : Irreducible (tp π))
    (hroot : tp μ ∣ (tp π).comp (tp α)) :
    π.natDegree ∣ μ.natDegree ∧ ∀ l, ∃ a : Fin (μ.natDegree / π.natDegree) → Poly K,
      tp μ ∣ X ^ l - ∑ i, (tp (a i)).comp (tp α) * X ^ (i : ℕ) := by
  refine ⟨by
    rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly]
    exact Risch.GC.C6c.Gate.FibC.deg_dvdK _ _ _ hμ hπ hroot, fun l => ?_⟩
  obtain ⟨a, ha⟩ := Risch.GC.C6c.Gate.FibC.exists_spanP _ _ _ hμ hπ hroot l
  rw [CPolynomial.natDegree_toPoly μ, CPolynomial.natDegree_toPoly π]
  exact ⟨fun i => (CPolynomial.ringEquiv (R := K)).symm (a i), by simpa only [tp_symm] using ha⟩

/-- **L3-7.** The spanning relation reduces, given integral coefficients. -/
theorem span_red (μ α : Poly K) (hμ : μ ∈ PI q) (hμm : (tp μ).Monic) (hα : α ∈ PI q) {f : ℕ} (l : ℕ)
    (a : Fin f → Poly K) (ha : ∀ i, a i ∈ PI q) (h : tp μ ∣ X ^ l - ∑ i, (tp (a i)).comp (tp α) * X ^ (i : ℕ)) :
    tp (rc q μ) ∣ X ^ l - ∑ i, (tp (rc q (a i))).comp (tp (rc q α)) * X ^ (i : ℕ) := by
  obtain ⟨μ', hμ'⟩ := (Risch.GC.C6.mem_PI q).1 hμ
  obtain ⟨α', hα'⟩ := (Risch.GC.C6.mem_PI q).1 hα
  choose a' ha' using fun i => (Risch.GC.C6.mem_PI q).1 (ha i)
  obtain ⟨h', hh'⟩ : ∃ h' : (q.S)[X], h' = X ^ l - ∑ i, (a' i).comp α' * X ^ (i : ℕ) := ⟨_, rfl⟩
  have hmap : h'.map q.S.subtype = X ^ l - ∑ i, (tp (a i)).comp (tp α) * X ^ (i : ℕ) := by
    simp only [hh', Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      map_comp]
    rw [show tp α = α'.map q.S.subtype from hα']
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show tp (a i) = (a' i).map q.S.subtype from ha' i]
  have hmon : μ'.Monic := monic_of_injective q.S.subtype_injective (by rw [← show tp μ = μ'.map q.S.subtype from hμ']; exact hμm)
  have hdvd : μ' ∣ h' := by
    refine Risch.GC.C6c.Gate.FibC.dvd_of_map_subtype q.S hmon ?_
    rw [hmap, ← show tp μ = μ'.map q.S.subtype from hμ']
    exact h
  have hmap' : h'.map q.φ = X ^ l - ∑ i, (tp (rc q (a i))).comp (tp (rc q α)) * X ^ (i : ℕ) := by
    simp only [hh', Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      map_comp]
    rw [Risch.GC.C6.rc_eq_map q hα']
    refine congrArg (fun z => X ^ l - z) ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Risch.GC.C6.rc_eq_map q (ha' i)]
  rw [Risch.GC.C6.rc_eq_map q hμ', ← hmap']
  exact Polynomial.map_dvd q.φ hdvd

/-- **L3-8** (item 5). Squarefreeness mod `p` from an integral Bézout identity `a·μ + b·μ′ = 1`. -/
theorem squarefree_red (μ a b : Poly K) (hμ : μ ∈ PI q) (ha : a ∈ PI q) (hb : b ∈ PI q)
    (hbez : a * μ + b * CPolynomial.derivative μ = 1) : Squarefree (tp (rc q μ)) := by
  have hd := Risch.GC.C6.derivative_mem q hμ
  have h1 := congrArg (rc q) hbez
  rw [Risch.GC.C6.rc_add q ((PI q).mul_mem ha hμ) ((PI q).mul_mem hb hd), Risch.GC.C6.rc_mul q ha hμ,
    Risch.GC.C6.rc_mul q hb hd, Risch.GC.C6.rc_derivative q hμ, Risch.GC.C6.rc_one] at h1
  have h2 := congrArg CPolynomial.toPoly h1
  rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, CPolynomial.derivative_toPoly,
    CPolynomial.toPoly_one] at h2
  exact ((separable_def _).2 ⟨_, _, h2⟩).squarefree

/-- **L3-9** (items 5, 14). Coprimality mod `p` from an integral Bézout identity. -/
theorem coprime_red (μ ν a b : Poly K) (hμ : μ ∈ PI q) (hν : ν ∈ PI q) (ha : a ∈ PI q) (hb : b ∈ PI q)
    (hbez : a * μ + b * ν = 1) : IsCoprime (tp (rc q μ)) (tp (rc q ν)) := by
  have h1 := congrArg (rc q) hbez
  rw [Risch.GC.C6.rc_add q ((PI q).mul_mem ha hμ) ((PI q).mul_mem hb hν), Risch.GC.C6.rc_mul q ha hμ,
    Risch.GC.C6.rc_mul q hb hν, Risch.GC.C6.rc_one] at h1
  have h2 := congrArg CPolynomial.toPoly h1
  rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, CPolynomial.toPoly_one] at h2
  exact ⟨_, _, h2⟩

/-- **L3-10.** Over `K` (characteristic 0) the Bézout identities exist. -/
theorem exists_bez_sep [CharZero K] (μ : Poly K) (hμ : Irreducible (tp μ)) :
    ∃ a b : Poly K, a * μ + b * CPolynomial.derivative μ = 1 := by
  obtain ⟨u, v, huv⟩ := (separable_def _).1 (PerfectField.separable_of_irreducible hμ)
  refine ⟨(CPolynomial.ringEquiv (R := K)).symm u, (CPolynomial.ringEquiv (R := K)).symm v,
    CPolynomial.toPoly_injective ?_⟩
  rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, CPolynomial.derivative_toPoly,
    tp_symm, tp_symm, CPolynomial.toPoly_one, huv]

theorem exists_bez_coprime (μ ν : Poly K) (hμ : Irreducible (tp μ)) (hν : Irreducible (tp ν))
    (hμm : μ.leadingCoeff = 1) (hνm : ν.leadingCoeff = 1) (hne : μ ≠ ν) :
    ∃ a b : Poly K, a * μ + b * ν = 1 := by
  obtain ⟨u, v, huv⟩ := Risch.GC.C6c.Gate.FibC.coprime_of_ne hμ hν (monic_of_lc hμm) (monic_of_lc hνm)
    fun h => hne (CPolynomial.toPoly_injective h)
  refine ⟨(CPolynomial.ringEquiv (R := K)).symm u, (CPolynomial.ringEquiv (R := K)).symm v,
    CPolynomial.toPoly_injective ?_⟩
  rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, tp_symm, tp_symm,
    CPolynomial.toPoly_one, huv]

end FibreK

end Risch.GC.C6c.Gate
