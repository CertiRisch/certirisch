import Risch.AlgC.M3.RiemDA3
import Risch.AlgC.M3.DS1Inf3
import Risch.G5.Base.RiemCore
import Risch.G5.Base.RiemWeight
import Risch.G5.Base.RiemCond

/-!
# ADR 0060 stage S4: the pieces of Riemann's inequality on K1 (`riemann_core3`)

**General** (no `gcd` condition, not cyclic-specific in their statements):
- `card_idxW_ge3` (**the weight-class count**): with `g = gcd(n, d)`, at least `g·M + 1 − kumGenus n d`
  monomials `xⁱyʲ` (`j < n`) have weight `n·i + d·j ≤ g·M`. Reduced to M2's `card_idxW_ge` for `(e, β)` by
  `cnt(j + e·t) ≥ cnt(j) − β·t`.
- `class_cost` (**the Galois-class costing**): M2's count, extracted. Summing `c·[k(P) : k]` over one
  representative per conjugacy class of a conjugation-closed set costs at most `Σ c`.
- `affDiv`, `degK3_split`: the affine part of a divisor on `PtK3`.
- `sum_costK`: `Σ_{r<e} ⌈(c − ρ_r)/e⌉ = c` when `gcd(e, β) = 1` (Hermite).

**Cyclic-specific** (K1's branch at infinity and its auxiliary curve `wᵍ = rev F(t)`, `t = 1/x`, `w = yᵉ/x^β`):
- `pieceK`, `evalBr_split` (**the `yʳ·h_r` split**): on the branch at `.inr u`, a `b` of weights `≤ M` is
  `Σ_{r<e} yʳ·x^{A_r}·G_r(sᵉ)`, `G_r` the auxiliary series of the `r`-th piece at `(0, u)`;
- `ordK3_inr_ge_of_pieces` (**the auxiliary-curve reading**): `ord_{.inr u} b ≥ c − M` once each piece has
  auxiliary order `≥ ⌈(c − ρ_r)/e⌉` at `(0, u)`;
- `exists_cond_inf`: those conditions as `k`-linear maps (`exists_cond` on the auxiliary curve).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Risch.G5

/-- Sum over `range (e·g)` by blocks of `e`. -/
lemma sum_range_mul_blocks (e g : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range (e * g), f j = ∑ t ∈ Finset.range g, ∑ j ∈ Finset.range e, f (j + e * t) := by
  induction g with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by rw [add_comm]

/-- **The weight-class count** (general: no `gcd` condition). With `g = gcd(n, d)`, at least `g·M + 1 − genus`
monomials `xⁱyʲ` (`j < n`) have weight `n·i + d·j ≤ g·M`. For `g = 1` this is `card_idxW_ge`. -/
theorem card_idxW_ge3 (n d M : ℕ) (hn : 2 ≤ n) :
    Nat.gcd n d * M + 1 ≤ (idxW n d (Nat.gcd n d * M)).card + kumGenus n d := by
  classical
  have hn0 : 0 < n := by omega
  set g := Nat.gcd n d with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hn0
  set e := n / g with he
  set β := d / g with hβ
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n d)
  have hβg : β * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right n d)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at heg; omega
  have hcop : Nat.gcd e β = 1 := Nat.coprime_div_gcd_div_gcd hg0
  -- the count by `j`
  have hcnt : ∀ j, (if d * j ≤ g * M then (g * M - d * j) / n + 1 else 0) =
      (if β * j ≤ M then (M - β * j) / e + 1 else 0) := by
    intro j
    have h1 : d * j ≤ g * M ↔ β * j ≤ M := by
      rw [← hβg, show β * g * j = g * (β * j) by ring]
      exact Nat.mul_le_mul_left_iff hg0
    by_cases h : β * j ≤ M
    · rw [if_pos (h1.2 h), if_pos h]
      congr 1
      rw [← hβg, ← heg, show β * g * j = g * (β * j) by ring, ← Nat.mul_sub, mul_comm e g,
        Nat.mul_div_mul_left _ _ hg0]
    · rw [if_neg (fun h' => h (h1.1 h')), if_neg h]
  rw [card_idxW n d _ hn0]
  simp only [hcnt]
  set cnt : ℕ → ℕ := fun j => if β * j ≤ M then (M - β * j) / e + 1 else 0 with hcntdef
  -- `cnt (j + e·t) ≥ cnt j − β·t`
  have hstep : ∀ j t, (cnt j : ℤ) - β * t ≤ cnt (j + e * t) := by
    intro j t
    simp only [hcntdef]
    by_cases h : β * (j + e * t) ≤ M
    · have h' : β * j ≤ M := le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) h
      rw [if_pos h, if_pos h']
      have : (M - β * (j + e * t)) / e = (M - β * j) / e - β * t := by
        have e1 : M - β * j = (M - β * (j + e * t)) + (β * t) * e := by
          have hm : β * (j + e * t) = β * j + β * t * e := by ring
          omega
        rw [e1, Nat.add_mul_div_right _ _ he0, Nat.add_sub_cancel]
      rw [this]
      have h2 : β * t ≤ (M - β * j) / e := by
        rw [Nat.le_div_iff_mul_le he0]
        have : β * (e * t) = β * t * e := by ring
        rw [Nat.mul_add] at h; omega
      push_cast [h2]; omega
    · rw [if_neg h]
      split_ifs with h'
      · have : (M - β * j) / e < β * t := by
          rw [Nat.div_lt_iff_lt_mul he0]
          have : β * (e * t) = β * t * e := by ring
          rw [Nat.mul_add] at h; omega
        push_cast; omega
      · push_cast; nlinarith [Nat.zero_le (β * t)]
  -- `Σ_{j<e} cnt j ≥ M + 1 − supGenus e β`
  have hS0 := card_idxW_ge e β M he0 hcop
  rw [card_idxW e β M he0] at hS0
  -- sum over blocks
  have hsum : ((∑ j ∈ Finset.range n, cnt j : ℕ) : ℤ) ≥
      g * (∑ j ∈ Finset.range e, cnt j : ℕ) - e * β * ((∑ t ∈ Finset.range g, t : ℕ) : ℤ) := by
    rw [← heg, Nat.cast_sum, sum_range_mul_blocks]
    have : ∀ t ∈ Finset.range g, ((∑ j ∈ Finset.range e, cnt j : ℕ) : ℤ) - e * β * t ≤
        ∑ j ∈ Finset.range e, (cnt (j + e * t) : ℤ) := by
      intro t _
      rw [Nat.cast_sum]
      have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.range e) => hstep j t
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
      linarith
    have h2 := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h2
    push_cast at h2 ⊢
    linarith
  have htri := Finset.sum_range_id_mul_two g
  -- the arithmetic
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · -- `d = 0`: `g = n`, `e = 1`, `β = 0`
    have hgn : g = n := by rw [hg, hd0, Nat.gcd_zero_right]
    have hβ0 : β = 0 := by rw [hβ, hd0, Nat.zero_div]
    have he1 : e = 1 := by rw [he, hgn, Nat.div_self hn0]
    have : ∀ j, cnt j = M + 1 := fun j => by simp [hcntdef, hβ0, he1]
    simp only [this, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hgn]; nlinarith
  have hβ1 : 1 ≤ β := by
    rcases Nat.eq_zero_or_pos β with h | h
    · rw [h, zero_mul] at hβg; omega
    · exact h
  have hsup : 2 * supGenus e β ≤ (e - 1) * (β - 1) := by
    unfold supGenus; omega
  have hkum : (n - 1) * (d - 1) + 1 - g ≤ 2 * kumGenus n d + 1 := by
    unfold kumGenus; omega
  have hgd : g ≤ (n - 1) * (d - 1) + 1 := by
    have h1 : g ≤ d := Nat.le_of_dvd hd0 (Nat.gcd_dvd_right n d)
    have h2 : d - 1 ≤ (n - 1) * (d - 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- cast everything to `ℤ`
  have e1 : ((n - 1 : ℕ) : ℤ) = (e : ℤ) * g - 1 := by rw [← heg]; push_cast [Nat.one_le_iff_ne_zero.2 (by omega : e * g ≠ 0)]; ring
  have e2 : ((d - 1 : ℕ) : ℤ) = (β : ℤ) * g - 1 := by rw [← hβg]; push_cast [Nat.one_le_iff_ne_zero.2 (by omega : β * g ≠ 0)]; ring
  have e3 : ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 := by push_cast [he0]; ring
  have e4 : ((β - 1 : ℕ) : ℤ) = (β : ℤ) - 1 := by push_cast [hβ1]; ring
  have hsupZ : 2 * (supGenus e β : ℤ) ≤ ((e : ℤ) - 1) * ((β : ℤ) - 1) := by
    rw [← e3, ← e4]; exact_mod_cast hsup
  have hkumZ : ((e : ℤ) * g - 1) * ((β : ℤ) * g - 1) + 1 - g ≤ 2 * (kumGenus n d : ℤ) + 1 := by
    rw [← e1, ← e2]
    have := hkum
    have h3 : (((n - 1) * (d - 1) + 1 - g : ℕ) : ℤ) = (((n - 1 : ℕ) : ℤ) * ((d - 1 : ℕ) : ℤ)) + 1 - g := by
      push_cast [hgd]; ring
    rw [← h3]; exact_mod_cast hkum
  have htriZ : ((∑ t ∈ Finset.range g, t : ℕ) : ℤ) * 2 = (g : ℤ) * ((g : ℤ) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) htri
    push_cast [Nat.one_le_iff_ne_zero.2 hg0.ne'] at this ⊢
    linarith
  have hS0Z : (M : ℤ) + 1 ≤ ((∑ j ∈ Finset.range e, cnt j : ℕ) : ℤ) + supGenus e β := by
    exact_mod_cast hS0
  have hgoal : ((g * M + 1 : ℕ) : ℤ) ≤ ((∑ j ∈ Finset.range n, cnt j : ℕ) : ℤ) + kumGenus n d := by
    rw [show ((g * M + 1 : ℕ) : ℤ) = (g : ℤ) * M + 1 by push_cast; ring]
    set C : ℤ := ((∑ j ∈ Finset.range n, cnt j : ℕ) : ℤ)
    set S : ℤ := ((∑ j ∈ Finset.range e, cnt j : ℕ) : ℤ)
    set T : ℤ := ((∑ t ∈ Finset.range g, t : ℕ) : ℤ)
    set s : ℤ := (supGenus e β : ℤ)
    set K : ℤ := (kumGenus n d : ℤ)
    have hgZ : (0 : ℤ) ≤ g := by positivity
    have h1 : (e : ℤ) * β * T * 2 = (e : ℤ) * β * ((g : ℤ) * ((g : ℤ) - 1)) := by
      rw [mul_assoc, htriZ]
    have h2 : (g : ℤ) * (M + 1) ≤ (g : ℤ) * (S + s) := mul_le_mul_of_nonneg_left hS0Z hgZ
    have h3 : (g : ℤ) * (2 * s) ≤ (g : ℤ) * (((e : ℤ) - 1) * ((β : ℤ) - 1)) :=
      mul_le_mul_of_nonneg_left hsupZ hgZ
    have hid : 2 * (g : ℤ) - (g : ℤ) * (((e : ℤ) - 1) * ((β : ℤ) - 1)) - (e : ℤ) * β * ((g : ℤ) * ((g : ℤ) - 1)) =
        2 - (((e : ℤ) * g - 1) * ((β : ℤ) * g - 1) + 1 - g) := by ring
    have hsum' : C ≥ (g : ℤ) * S - (e : ℤ) * β * T := hsum
    linarith [hsum', h1, h2, h3, hid, hkumZ]
  exact_mod_cast hgoal

end Risch.AlgC.M3

namespace Risch.AlgC.M3

open Polynomial Risch.G5 IntermediateField

section ClassCost

variable {K : Type*} [Field K] [IsAlgClosed K] {k : Type*} [Field k] [PerfectField k] [Algebra k K]

open Classical in
/-- **The Galois-class costing** (general; M2's count in `riemann_core`, extracted). For a finite set `S` of
algebraic affine points closed under conjugation, and `c > 0` on `S` constant on conjugates: summing
`c·[k(P) : k]` over one representative per class costs at most `Σ_S c`. -/
theorem class_cost (S : Finset (PtK K))
    (hSaff : ∀ P ∈ S, ∃ ξ η, P = some (ξ, η))
    (hSint : ∀ ξ η, some (ξ, η) ∈ S → IsIntegral k ξ ∧ IsIntegral k η)
    (hSconj : ∀ ξ η ξ' η', some (ξ, η) ∈ S → ConjK k ξ η ξ' η' → some (ξ', η') ∈ S)
    (c : PtK K → ℤ) (hpos : ∀ P ∈ S, 0 < c P)
    (hcconj : ∀ ξ η ξ' η', ConjK k ξ η ξ' η' → c (some (ξ', η')) = c (some (ξ, η))) :
    ((∑ q : ↥(S.image fun P => (⟦P⟧ : Quotient (conjSetoid (K := K) k))),
      (c q.1.out).toNat * Module.finrank k (adjoin k ({(ptx q.1.out).1, (ptx q.1.out).2} : Set K)) : ℕ) : ℤ) ≤
      ∑ P ∈ S, c P := by
  classical
  let _ : Setoid (PtK K) := conjSetoid k
  set T := S.image fun P => (⟦P⟧ : Quotient (conjSetoid (K := K) k)) with hT
  have hout : ∀ q ∈ T, q.out ∈ S := by
    intro q hq
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hq
    have hr : ConjPt k (⟦P⟧ : Quotient (conjSetoid (K := K) k)).out P := Quotient.mk_out P
    obtain ⟨ξ, η, rfl⟩ := hSaff P hP
    rcases hq' : (⟦some (ξ, η)⟧ : Quotient (conjSetoid (K := K) k)).out with _ | ⟨ξ', η'⟩
    · rw [hq'] at hr; exact hr.elim
    · rw [hq'] at hr; exact hSconj ξ η ξ' η' hP (conjK_symm hr)
  have hTaff : ∀ q ∈ T, q.out = some (ptx q.out) := by
    intro q hq
    obtain ⟨ξ, η, he⟩ := hSaff _ (hout q hq)
    rw [he]; rfl
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun P => (⟦P⟧ : Quotient (conjSetoid (K := K) k)))
    (t := T) (fun P hP => Finset.mem_image_of_mem _ hP), Nat.cast_sum, ← Finset.sum_coe_sort T]
  refine Finset.sum_le_sum fun q _ => ?_
  have hS := hout q.1 q.2
  have hp := hpos _ hS
  have hcq : ((c q.1.out).toNat : ℤ) = c q.1.out := Int.toNat_of_nonneg hp.le
  have hfib : ∀ P ∈ S.filter fun P => (⟦P⟧ : Quotient (conjSetoid (K := K) k)) = q.1,
      c P = c q.1.out := by
    intro P hP
    obtain ⟨hPS, hPq⟩ := Finset.mem_filter.1 hP
    have hr : ConjPt k q.1.out P := by
      have := Quotient.exact (hPq.trans (Quotient.out_eq q.1).symm)
      exact (conjSetoid k).iseqv.symm this
    obtain ⟨ξ, η, rfl⟩ := hSaff _ hPS
    rw [hTaff q.1 q.2] at hr ⊢
    exact hcconj _ _ _ _ hr
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
  push_cast
  rw [hcq, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  have hsub : (S.filter fun Q => ConjPt k (some (ptx q.1.out)) Q) ⊆
      S.filter fun P => (⟦P⟧ : Quotient (conjSetoid (K := K) k)) = q.1 := by
    intro Q hQ
    obtain ⟨hQS, hQ⟩ := Finset.mem_filter.1 hQ
    refine Finset.mem_filter.2 ⟨hQS, ?_⟩
    rw [← hTaff q.1 q.2] at hQ
    exact (Quotient.sound ((conjSetoid k).iseqv.symm hQ)).trans (Quotient.out_eq q.1)
  have hS' := hS
  rw [hTaff q.1 q.2] at hS'
  obtain ⟨h1, h2⟩ := hSint _ _ hS'
  have := card_conj_ge (ptx q.1.out).1 (ptx q.1.out).2 h1 h2 S
    (fun ξ' η' h => hSconj _ _ ξ' η' hS' h)
  exact_mod_cast this.trans (Finset.card_le_card hsub)

end ClassCost

section Affine

variable {K : Type*}

/-- The affine part of a divisor on `PtK3`, as a divisor on `PtK` (`∞ ↦ 0`). -/
noncomputable def affDiv (D : PtK3 K →₀ ℤ) : PtK K →₀ ℤ :=
  Finsupp.mapDomain Option.some (Finsupp.comapDomain Sum.inl D Sum.inl_injective.injOn)

lemma affDiv_some (D : PtK3 K →₀ ℤ) (p : K × K) : affDiv D (some p) = D (.inl p) := by
  rw [affDiv, Finsupp.mapDomain_apply_of_injective (Option.some_injective _), Finsupp.comapDomain_apply]

lemma affDiv_none (D : PtK3 K →₀ ℤ) : affDiv D none = 0 := by
  rw [affDiv, Finsupp.mapDomain_of_notMem_range]
  rintro ⟨p, hp⟩; exact Option.some_ne_none _ hp

lemma ratK_affDiv [Field K] {k : Type*} [Field k] [Algebra k K] {D : PtK3 K →₀ ℤ} (hD : RatK3 k D) :
    RatK k (affDiv D) := by
  intro ξ η σ
  rw [affDiv_some, affDiv_some]
  exact hD.1 ξ η σ

/-- `deg D` splits into the affine part and the points at infinity in a finite set containing them. -/
lemma degK3_split (D : PtK3 K →₀ ℤ) (U : Finset K) (hU : ∀ u, D (.inr u) ≠ 0 → u ∈ U) :
    degK3 D = degK (affDiv D) + ∑ u ∈ U, D (.inr u) := by
  classical
  set A : Finset (K × K) := D.support.preimage Sum.inl Sum.inl_injective.injOn with hA
  have h1 : degK3 D = ∑ P ∈ A.disjSum U, D P := by
    refine Finsupp.sum_of_support_subset D (fun P hP => ?_) _ (fun _ _ => rfl)
    rcases P with p | u
    · exact Finset.inl_mem_disjSum.2 (by simpa [hA] using hP)
    · exact Finset.inr_mem_disjSum.2 (hU u (Finsupp.mem_support_iff.1 hP))
  have h2 : degK (affDiv D) = ∑ P ∈ A.image some, affDiv D P := by
    refine Finsupp.sum_of_support_subset _ (fun P hP => ?_) _ (fun _ _ => rfl)
    rcases P with _ | p
    · exact absurd (affDiv_none D) (Finsupp.mem_support_iff.1 hP)
    · refine Finset.mem_image.2 ⟨p, ?_, rfl⟩
      simp only [hA, Finset.mem_preimage, Finsupp.mem_support_iff]
      rw [← affDiv_some]; exact Finsupp.mem_support_iff.1 hP
  rw [h1, h2, Finset.sum_disjSum, Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
  simp only [affDiv_some]

end Affine

end Risch.AlgC.M3

namespace Risch.AlgC.M3

open Polynomial Risch.G5

/-- The residue `(M − β·r) mod e` (`Int.emod`, so a permutation of `[0, e)` when `gcd(e, β) = 1`). -/
def rhoK (e β M r : ℕ) : ℕ := (((M : ℤ) - β * r) % e).toNat

/-- The number of conditions on the `r`-th piece for `c` conditions at a point at infinity:
`⌈(c − ρ_r)/e⌉`. -/
def costK (e β M c r : ℕ) : ℕ := (c + e - 1 - rhoK e β M r) / e

lemma rhoK_lt {e : ℕ} (he : 0 < e) (β M r : ℕ) : rhoK e β M r < e := by
  unfold rhoK
  have h1 := Int.emod_nonneg ((M : ℤ) - β * r) (by exact_mod_cast he.ne' : (e : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos ((M : ℤ) - β * r) (by exact_mod_cast he : (0 : ℤ) < e)
  omega

/-- `M − β·r = e·⌊(M − β·r)/e⌋ + ρ_r` when `β·r ≤ M`. -/
lemma rhoK_eq {e : ℕ} (_he : 0 < e) (β M r : ℕ) (h : β * r ≤ M) :
    M - β * r = e * ((M - β * r) / e) + rhoK e β M r := by
  unfold rhoK
  have : ((M : ℤ) - β * r) = ((M - β * r : ℕ) : ℤ) := by push_cast [h]; ring
  rw [this, ← Int.natCast_mod, Int.toNat_natCast]
  exact (Nat.div_add_mod _ _).symm

/-- **`Σ_r cost_r = c`** (`gcd(e, β) = 1`): `r ↦ ρ_r` permutes `[0, e)`, then Hermite. -/
lemma sum_costK {e β : ℕ} (he : 0 < e) (hcop : Nat.gcd e β = 1) (M c : ℕ) :
    ∑ r ∈ Finset.range e, costK e β M c r = c := by
  classical
  have hinj : Set.InjOn (rhoK e β M) ↑(Finset.range e) := by
    intro r₁ h₁ r₂ h₂ hr
    simp only [Finset.coe_range, Set.mem_Iio] at h₁ h₂
    unfold rhoK at hr
    have he' : (0 : ℤ) < e := by exact_mod_cast he
    have hm : ((M : ℤ) - β * r₁) % e = ((M : ℤ) - β * r₂) % e := by
      have a1 := Int.emod_nonneg ((M : ℤ) - β * r₁) he'.ne'
      have a2 := Int.emod_nonneg ((M : ℤ) - β * r₂) he'.ne'
      omega
    have hdvd : (e : ℤ) ∣ β * ((r₂ : ℤ) - r₁) := by
      have := Int.ModEq.dvd hm.symm
      have e1 : (M : ℤ) - β * r₁ - ((M : ℤ) - β * r₂) = β * ((r₂ : ℤ) - r₁) := by ring
      rwa [e1] at this
    have hcop' : IsCoprime (e : ℤ) β := Int.isCoprime_iff_gcd_eq_one.2 (by exact_mod_cast hcop)
    have := hcop'.dvd_of_dvd_mul_left hdvd
    have hlt : |(r₂ : ℤ) - r₁| < e := by rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd this hlt
    omega
  have himg : (Finset.range e).image (rhoK e β M) = Finset.range e := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (rhoK_lt he β M r)
    · rw [Finset.card_image_of_injOn hinj]
  have h1 : ∑ r ∈ Finset.range e, costK e β M c r =
      ∑ ρ ∈ Finset.range e, (c + e - 1 - ρ) / e := by
    conv_rhs => rw [← himg]
    rw [Finset.sum_image hinj]
    rfl
  rw [h1, ← Finset.sum_range_reflect]
  conv_rhs => rw [← sum_range_add_div e he c]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 1; omega

/-- **The `r`-th piece** (cyclic-specific): `c_{r,m} = reflect (A_r − β·m) b_{r+em}`, `A_r = ⌊(M − β·r)/e⌋`, the
coordinates on the auxiliary curve of `x^{−A_r}·Σ_m b_{r+em}(x)·x^{βm}·wᵐ`. -/
noncomputable def pieceK {L : Type*} [Semiring L] (n e g β M : ℕ) (b : Fin n → L[X]) (r : ℕ) : Fin g → L[X] :=
  fun m => if h : r + e * (m : ℕ) < n then reflect ((M - β * r) / e - β * m) (b ⟨r + e * m, h⟩) else 0

section Split

variable {L : Type*} [Field L]

/-- **The split at a point at infinity** (cyclic-specific). On the normalized branch `x = s^{−e}` with
`yᵉ = w·x^β` and `w = W(sᵉ)`, a `b` of weights `≤ M` is `Σ_{r<e} yʳ·x^{A_r}·G_r(sᵉ)`, `G_r` the auxiliary
series of the `r`-th piece. -/
lemma evalBr_split (n e g β M : ℕ) (heg : e * g = n) (he : 0 < e) (b : Fin n → L[X])
    (hw : ∀ k : Fin n, b k ≠ 0 → e * (b k).natDegree + β * (k : ℕ) ≤ M)
    (Y w : LaurentSeries L) (hYe : Y ^ e = w * (HahnSeries.single (-(e : ℤ)) (1 : L)) ^ β)
    (W : PowerSeries L) (hW : w = ee e he (HahnSeries.ofPowerSeries ℤ L W)) :
    evalBr b (HahnSeries.single (-(e : ℤ)) 1, Y) =
      ∑ r : Fin e, Y ^ (r : ℕ) * (HahnSeries.single (-(e : ℤ)) (1 : L)) ^ ((M - β * r) / e) *
        ee e he (HahnSeries.ofPowerSeries ℤ L
          (∑ m : Fin g, ((pieceK n e g β M b r m : L[X]) : PowerSeries L) * W ^ (m : ℕ))) := by
  classical
  set X : LaurentSeries L := HahnSeries.single (-(e : ℤ)) 1 with hXdef
  have hX0 : X ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  let _ : Invertible X := invertibleOfNonzero hX0
  have hXi : (⅟X : LaurentSeries L) = HahnSeries.single (e : ℤ) 1 := by
    rw [invOf_eq_inv, hXdef, single_inv_one, neg_neg]
  have hgn : g * e = n := by rw [mul_comm]; exact heg
  set φ : Fin g × Fin e ≃ Fin n := finProdFinEquiv.trans (finCongr hgn) with hφ
  have hφv : ∀ p : Fin g × Fin e, ((φ p : Fin n) : ℕ) = (p.2 : ℕ) + e * p.1 := fun p => rfl
  rw [evalBr, ← φ.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only
  set k := φ (m, r) with hk
  have hkv : (k : ℕ) = r + e * m := hφv (m, r)
  have hlt : (r : ℕ) + e * (m : ℕ) < n := by rw [← hkv]; exact k.2
  have hpk : pieceK n e g β M b r m = reflect ((M - β * r) / e - β * m) (b k) := by
    simp only [pieceK, dif_pos hlt]
    congr 2
  rw [hpk, map_mul, map_mul, map_pow, map_pow, ee_ofPS_poly, ← hW, ← hXi]
  by_cases hb : b k = 0
  · rw [hb, reflect_zero, eval₂_zero, eval₂_zero]; ring
  have hw' := hw k hb
  rw [hkv] at hw'
  set A := (M - β * r) / e with hA
  have hdeg : (b k).natDegree + β * m ≤ A := by
    rw [hA, Nat.le_div_iff_mul_le he]
    have : ((b k).natDegree + β * m) * e = e * (b k).natDegree + β * (e * m) := by ring
    rw [Nat.mul_add] at hw'
    omega
  set N := A - β * m with hN
  have hAN : A = β * m + N := by omega
  have key := eval₂_reflect_mul_pow (HahnSeries.C : L →+* LaurentSeries L) X N (b k) (by omega)
  rw [hkv, ← key, pow_add, pow_mul, hYe, hAN, pow_add]
  ring

end Split

section Bound

variable {L : Type*} [Field L]

/-- `orderTop_ofPS_ofENat` in any universe. -/
lemma orderTop_ofPS_ofENat' {L : Type*} [Field L] (G : PowerSeries L) :
    (HahnSeries.ofPowerSeries ℤ L G).orderTop = Risch.G5.ofENat G.order := by
  by_cases hG : G = 0
  · subst hG; simp [Risch.G5.ofENat]; rfl
  obtain ⟨o, ho⟩ := ENat.ne_top_iff_exists.1 (fun h => hG (PowerSeries.order_eq_top.1 h))
  rw [← ho]
  show _ = ((o : ℤ) : WithTop ℤ)
  obtain ⟨hc, hlt⟩ := PowerSeries.order_eq_nat.1 ho.symm
  apply le_antisymm
  · apply HahnSeries.orderTop_le_of_coeff_ne_zero
    rw [HahnSeries.ofPowerSeries_apply_coeff]; exact hc
  · refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
    have hj' : j < o := by exact_mod_cast hj
    rcases lt_or_ge j 0 with hneg | hnn
    · rw [HahnSeries.ofPowerSeries_apply]
      apply HahnSeries.embDomain_of_notMem_range
      rintro ⟨m, hm⟩
      have : (m : ℤ) = j := by simpa using hm
      omega
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hnn
      rw [HahnSeries.ofPowerSeries_apply_coeff]
      exact hlt m (by exact_mod_cast hj')

/-- **The order at `.inr u` from the pieces** (cyclic-specific). If `b` has weights `≤ M` and each piece has
auxiliary order `≥ cost_r` at `(0, u)`, then `ord_{.inr u} b ≥ c − M`. -/
theorem ordK3_inr_ge_of_pieces [IsAlgClosed L] (n : ℕ) (hn : (n : L) ≠ 0) (F : L[X]) (hF0 : F ≠ 0)
    (b : Fin n → L[X]) (M c : ℕ)
    (hw : ∀ k : Fin n, b k ≠ 0 → (n / Nat.gcd n F.natDegree) * (b k).natDegree +
      (F.natDegree / Nat.gcd n F.natDegree) * (k : ℕ) ≤ M)
    (u : L) (hu : (infDatumK1 n F).R.IsRoot u)
    (hc : ∀ r : Fin (n / Nat.gcd n F.natDegree),
      ((costK (n / Nat.gcd n F.natDegree) (F.natDegree / Nat.gcd n F.natDegree) M c r : ℤ) : WithTop ℤ) ≤
        Risch.G5.ordK (Nat.gcd n F.natDegree) F.reverse
          (pieceK n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) (F.natDegree / Nat.gcd n F.natDegree) M b r)
          (some (0, u))) :
    ((((c : ℤ) - M) : ℤ) : WithTop ℤ) ≤ ordK3 n F b (.inr u) := by
  classical
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  set g := Nat.gcd n F.natDegree with hgdef
  set e := n / g with hedef
  set β := F.natDegree / g with hβdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn0)
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at heg; exact hn0 heg.symm
  obtain ⟨-, -, -, hpt⟩ := infDatumK1_spec n F hn hF0
  obtain ⟨hcur, -, hz, hzv, -⟩ := hpt u hu
  obtain ⟨hUn, hU0, hu0⟩ := brInfK_spec n F hn hF0 u hu
  set U := brInfK n F u with hUdef
  have hUc : PowerSeries.constantCoeff U ≠ 0 := by
    intro h0; rw [h0, zero_pow he0.ne'] at hU0; exact hu0 hU0.symm
  set X : LaurentSeries L := HahnSeries.single (-(e : ℤ)) 1 with hXdef
  set Y : LaurentSeries L := HahnSeries.single (-(β : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ L U with hYdef
  have hbr : (infDatumK1 n F).br u = (X, Y) := rfl
  rw [hbr] at hcur hz hzv
  simp only [infDatumK1, zExpK1] at hz hzv
  obtain ⟨-, hwe⟩ := w_eq_ee n F hF0 hn hg he0 Y hcur u hz hzv
  set W := Risch.G5.brK g F.reverse 0 u with hWdef
  have hX0 : X ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hYe : Y ^ e = (Y ^ e * (X ^ β)⁻¹) * X ^ β := by
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hX0), mul_one]
  rw [hwe] at hYe
  show ((((c : ℤ) - M) : ℤ) : WithTop ℤ) ≤ (evalBr b (X, Y)).orderTop
  rw [evalBr_split n e g β M heg he0 b hw Y _ hYe W rfl]
  refine Risch.GC.K.Key.le_orderTop_sum _ _ _ fun r _ => ?_
  set G := ∑ m : Fin g, ((pieceK n e g β M b r m : L[X]) : PowerSeries L) * W ^ (m : ℕ) with hG
  -- the auxiliary order
  have hK : Risch.G5.ordK g F.reverse (pieceK n e g β M b r) (some (0, u)) =
      (HahnSeries.ofPowerSeries ℤ L G).orderTop := by
    rw [orderTop_ofPS_ofENat']
    rw [Risch.G5.ordK, if_pos hu0]
    congr 2
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Risch.G5.shiftK, hWdef]
  have hcr := hc r
  rw [hK] at hcr
  -- `Yʳ·X^A = s^{−βr − eA}·U^r`
  have hYr : Y ^ (r : ℕ) * X ^ ((M - β * r) / e) =
      HahnSeries.single (-((β * r + e * ((M - β * r) / e) : ℕ) : ℤ)) 1 *
        HahnSeries.ofPowerSeries ℤ L (U ^ (r : ℕ)) := by
    rw [hYdef, hXdef, mul_pow, single_pow_one, single_pow_one, map_pow]
    have : (HahnSeries.single ((r : ℕ) * -(β : ℤ)) (1 : L) : LaurentSeries L) *
        HahnSeries.single (((M - β * r) / e : ℕ) * -(e : ℤ)) 1 =
        HahnSeries.single (-((β * r + e * ((M - β * r) / e) : ℕ) : ℤ)) 1 := by
      rw [HahnSeries.single_mul_single, one_mul]; congr 1; push_cast; ring_nf
    rw [← this]; ring
  rw [hYr, HahnSeries.orderTop_mul, orderTop_single_mul_ofPS _ (by rw [map_pow]; exact pow_ne_zero _ hUc),
    orderTop_ee]
  generalize hA : (HahnSeries.ofPowerSeries ℤ L G).orderTop = A at hcr ⊢
  induction A using WithTop.recTopCoe with
  | top => rw [WithTop.map_top, WithTop.add_top]; exact le_top
  | coe a =>
    rw [WithTop.map_coe, ← WithTop.coe_add, WithTop.coe_le_coe]
    have ha := WithTop.coe_le_coe.1 hcr
    by_cases hβr : β * (r : ℕ) ≤ M
    · have hrho := rhoK_eq he0 β M r hβr
      have hlt := rhoK_lt he0 β M r
      have hcost : (c : ℤ) ≤ rhoK e β M r + e * (costK e β M c r : ℤ) := by
        have hN : c ≤ rhoK e β M r + e * costK e β M c r := by
          unfold costK
          have h1 := Nat.div_add_mod (c + e - 1 - rhoK e β M r) e
          have h2 := Nat.mod_lt (c + e - 1 - rhoK e β M r) he0
          omega
        exact_mod_cast hN
      have he' : (0 : ℤ) ≤ e := by positivity
      have : (e : ℤ) * (costK e β M c r : ℤ) ≤ e * a := mul_le_mul_of_nonneg_left ha he'
      have hrho' : ((M : ℤ) - β * r) = e * ((M - β * r) / e : ℕ) + rhoK e β M r := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hrho
        simp only [Nat.cast_sub hβr, Nat.cast_add, Nat.cast_mul] at this
        linarith
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      linarith
    · -- all `b_{r+em}` vanish: `G = 0`
      exfalso
      have hG0 : G = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        simp only [pieceK]
        split_ifs with h
        · have hb : b ⟨r + e * m, h⟩ = 0 := by
            by_contra hb
            have := hw _ hb
            simp only at this
            have : β * (r : ℕ) ≤ β * ((r : ℕ) + e * m) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
            omega
          rw [hb, reflect_zero, Polynomial.coe_zero, zero_mul]
        · rw [Polynomial.coe_zero, zero_mul]
      rw [hG0, map_zero, HahnSeries.orderTop_zero] at hA
      exact WithTop.top_ne_coe hA

end Bound


section CondInf

/-- The pieces commute with a ring hom. -/
lemma pieceK_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n e g β M : ℕ) (b : Fin n → R[X])
    (r : ℕ) : pieceK n e g β M (fun i => (b i).map f) r = fun m => (pieceK n e g β M b r m).map f := by
  funext m
  simp only [pieceK]
  split_ifs
  · rw [reflect_map]
  · rw [Polynomial.map_zero]

/-- The `r`-th piece, as a `k`-linear map. -/
noncomputable def pieceLin (k : Type*) [Field k] (n e g β M r : ℕ) : (Fin n → k[X]) →ₗ[k] (Fin g → k[X]) where
  toFun b := pieceK n e g β M b r
  map_add' b₁ b₂ := by
    funext m; simp only [pieceK, Pi.add_apply]
    split_ifs
    · rw [reflect_add]
    · rw [add_zero]
  map_smul' a b := by
    funext m; simp only [pieceK, Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rw [smul_eq_C_mul, reflect_C_mul, smul_eq_C_mul]
    · rw [smul_zero]

/-- **The conditions at a point at infinity** (cyclic-specific): `exists_cond` on the auxiliary curve
`wᵍ = rev F` at its non-branch point `(0, u)`, once per piece. -/
theorem exists_cond_inf {k Lf : Type*} [Field k] [Field Lf] [Algebra k Lf] (n : ℕ) (hn : 0 < n) (F : k[X])
    (u : Lf) (hu : u ≠ 0) (M c : ℕ) :
    ∃ Ψ : (Fin n → k[X]) →ₗ[k] ((r : Fin (n / Nat.gcd n F.natDegree)) →
        Fin (costK (n / Nat.gcd n F.natDegree) (F.natDegree / Nat.gcd n F.natDegree) M c r) → Lf),
      ∀ b, Ψ b = 0 → ∀ r : Fin (n / Nat.gcd n F.natDegree),
        ((costK (n / Nat.gcd n F.natDegree) (F.natDegree / Nat.gcd n F.natDegree) M c r : ℤ) : WithTop ℤ) ≤
          Risch.G5.ordK (Nat.gcd n F.natDegree) (F.reverse.map (algebraMap k Lf))
            (fun m => (pieceK n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree)
              (F.natDegree / Nat.gcd n F.natDegree) M b r m).map (algebraMap k Lf)) (some (0, u)) := by
  have hg : 0 < Nat.gcd n F.natDegree := Nat.gcd_pos_of_pos_left _ hn
  choose Φ hΦ using fun r : Fin (n / Nat.gcd n F.natDegree) =>
    Risch.G5.exists_cond (Nat.gcd n F.natDegree) hg F.reverse (0 : Lf) u (fun h => absurd h hu)
      (costK (n / Nat.gcd n F.natDegree) (F.natDegree / Nat.gcd n F.natDegree) M c r)
  refine ⟨LinearMap.pi fun r => (Φ r).comp (pieceLin k n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree)
    (F.natDegree / Nat.gcd n F.natDegree) M r), fun b hb r => hΦ r _ ?_⟩
  exact congrFun hb r

end CondInf

end Risch.AlgC.M3
