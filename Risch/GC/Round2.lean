import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Risch.GC.K.TraceIntegral
import Risch.Lint.DroppedHyp

/-!
# General curves: the abstract Round-2 maximality theory (ADR 0025, stage G1b)

Ported from the prototype (`spike/general-curves`: `MaxOrder.lean`, `Bridge.lean`), proofs unchanged
except `smith_traceRad`, re-proved in the v2 form (ADR 0025 D3: no `U⁻¹`, no `gᵢ ∣ dᵢ`; the
forward inclusion only).
* `Round2.le_of_hyp`: the Round-2 lemma (Pohst–Zassenhaus direction; *unverified* attribution).
* `DiscBound.discr_smul_mem_span`: `disc · z ∈ span b` for any basis of integral elements.
* `TraceRad.trace_mem_of_pow_mem`: the radical of `pO` lies in the trace radical (`(p)` radical).
* `Bridge`: `smith_traceRad` (v2), `inj_of_psi`, `prod_mem_of_gen`.
-/


/-!
# Spike (general curves, foundation 1): the Round-2 maximality lemma

Scratch prototype (2026-11-13), not part of the library. The abstract core of a maximality
certificate for an integral basis (Pohst–Zassenhaus' Round-2 criterion, in the direction a
checker needs):

`O ⊆ S` subrings of a commutative ring `L` without zero divisors, `p ∈ O` with `p^c S ⊆ O`, and an
ideal `I` of `O` with
* `I^k ⊆ pO` (`I` is inside the radical of `pO`, with an explicit exponent),
* every `z ∈ O` with some `z^m ∈ pO` lies in `I` (`I` contains the radical),
* every `y ∈ S` with `y·I ⊆ I` lies in `O` (the multiplier ring of `I` inside `S` is `O`).

Then `S ⊆ O`. In use: `S` is the integral closure, `c` comes from the discriminant
(`integral closure ⊆ disc⁻¹·O`, Mathlib's `IsIntegralClosure.range_le_span_dualBasis`).
-/

namespace Risch.GC.Round2

variable {L : Type*} [CommRing L]

/-- The ideal hypotheses, stated on subsets of `L` (`I ⊆ O` an `O`-ideal). -/
structure Hyp (O S : Subring L) (p : L) (I : Set L) (k : ℕ) : Prop where
  le : O ≤ S
  p_mem : p ∈ O
  I_sub : I ⊆ O
  zero_mem : (0 : L) ∈ I
  add_mem : ∀ a ∈ I, ∀ b ∈ I, a + b ∈ I
  mul_mem : ∀ o ∈ O, ∀ i ∈ I, o * i ∈ I
  /-- `I^k ⊆ pO`, elementwise on products of `k` elements -/
  pow_sub : ∀ f : Fin k → L, (∀ j, f j ∈ I) → ∃ o ∈ O, ∏ j, f j = p * o
  /-- `I` contains the radical of `pO` -/
  rad : ∀ z ∈ O, ∀ m : ℕ, ∀ o ∈ O, z ^ m = p * o → z ∈ I
  /-- the multiplier ring of `I` within `S` is `O` -/
  mult : ∀ y ∈ S, (∀ i ∈ I, y * i ∈ I) → y ∈ O

variable {O S : Subring L} {p : L} {I : Set L} {k : ℕ}

/-- `y·(products of j elements of I) ⊆ O`, the predicate whose least `j` drives the proof. -/
def Good (O : Subring L) (I : Set L) (y : L) (j : ℕ) : Prop :=
  ∀ f : Fin j → L, (∀ t, f t ∈ I) → y * ∏ t, f t ∈ O

lemma good_of_pow (h : Hyp O S p I k) {y : L} (hy : p * y ∈ O) : Good O I y k := by
  intro f hf
  obtain ⟨o, ho, he⟩ := h.pow_sub f hf
  rw [he, ← mul_assoc, mul_comm y p]
  exact O.mul_mem hy ho

/-- If `y ∈ S`, `p·y ∈ O`, `y ∉ O`, there is `y' ∈ S \ O` with `y'·I ⊆ O`. -/
lemma exists_step (h : Hyp O S p I k) {y : L} (hyS : y ∈ S) (hy : p * y ∈ O) (hyO : y ∉ O) :
    ∃ y' ∈ S, y' ∉ O ∧ ∀ i ∈ I, y' * i ∈ O := by
  classical
  have hk : ∃ j, Good O I y j := ⟨k, good_of_pow h hy⟩
  let j := Nat.find hk
  have hj : Good O I y j := Nat.find_spec hk
  have hj0 : j ≠ 0 := by
    intro h0
    have h00 : Good O I y 0 := h0 ▸ hj
    have := h00 Fin.elim0 (fun t => t.elim0)
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at this
    exact hyO this
  obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hj2 : Good O I y (j' + 1) := by rw [← Nat.succ_eq_add_one, ← hj']; exact hj
  have hnot : ¬ Good O I y j' := Nat.find_min hk (by omega)
  simp only [Good, not_forall] at hnot
  obtain ⟨f, hf, hfO⟩ := hnot
  refine ⟨y * ∏ t, f t, ?_, hfO, ?_⟩
  · exact S.mul_mem hyS (S.prod_mem fun t _ => h.le (h.I_sub (hf t)))
  · intro i hi
    have := hj2 (Fin.snoc f i) (fun t => by
      refine Fin.lastCases ?_ (fun t => ?_) t
      · simpa using hi
      · simpa using hf t)
    rw [Fin.prod_univ_castSucc] at this
    simpa [mul_assoc] using this

/-- Elements of `y'·I`, for `y' ∈ S` with `y'·I ⊆ O`, are in the radical, hence in `I`. -/
lemma mem_of_rad (h : Hyp O S p I k) {c : ℕ} (hc : ∀ y ∈ S, p ^ c * y ∈ O) {y' : L} (hy'S : y' ∈ S)
    (hy'I : ∀ i ∈ I, y' * i ∈ O) {i : L} (hi : i ∈ I) : y' * i ∈ I := by
  -- (y' i)^(k (c + 1)) = (y'^(c+1))^k · (i^(c+1))^k, and i^k-type products lie in pO
  obtain ⟨o, ho, he⟩ := h.pow_sub (fun _ => i) (fun _ => hi)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
  -- z^k = y'^k i^k = p · (y'^k o), and y'^k o ∈ S
  set z := y' * i
  have hzk : z ^ k = p * (y' ^ k * o) := by rw [mul_pow, he]; ring
  have hwS : y' ^ k * o ∈ S := S.mul_mem (S.pow_mem hy'S _) (h.le ho)
  -- z^(k (c+1)) = p^(c+1) w^(c+1) = p · (p^c · w^(c+1)) with p^c w^(c+1) ∈ O
  have hz : z ^ (k * (c + 1)) = p * (p ^ c * (y' ^ k * o) ^ (c + 1)) := by
    rw [pow_mul, hzk, mul_pow]; ring
  exact h.rad z (hy'I i hi) _ _ (hc _ (S.pow_mem hwS _)) hz

/-- **The Round-2 step**: `y ∈ S` with `p·y ∈ O` lies in `O`. -/
lemma mem_of_p_mul (h : Hyp O S p I k) {c : ℕ} (hc : ∀ y ∈ S, p ^ c * y ∈ O) {y : L} (hyS : y ∈ S)
    (hy : p * y ∈ O) : y ∈ O := by
  by_contra hyO
  obtain ⟨y', hy'S, hy'O, hy'I⟩ := exists_step h hyS hy hyO
  exact hy'O (h.mult y' hy'S fun i hi => mem_of_rad h hc hy'S hy'I hi)

/-- **The Round-2 lemma**: under `Hyp`, `p^c S ⊆ O` forces `S ⊆ O`. -/
theorem le_of_hyp (h : Hyp O S p I k) {c : ℕ} (hc : ∀ y ∈ S, p ^ c * y ∈ O) : S ≤ O := by
  intro y hyS
  -- induction: p^n y ∈ O ⇒ y ∈ O
  suffices ∀ n, ∀ y ∈ S, p ^ n * y ∈ O → y ∈ O from this c y hyS (hc y hyS)
  intro n
  induction n with
  | zero => intro y _ hy; simpa using hy
  | succ n ih =>
    intro y hyS hy
    apply ih y hyS
    exact mem_of_p_mul h hc (S.mul_mem (S.pow_mem (h.le h.p_mem) _) hyS)
      (by rw [← mul_assoc, ← pow_succ']; exact hy)

end Risch.GC.Round2


/-!
# Spike (general curves, foundation 1): `disc · (integral element) ∈ span b` for any basis

Scratch prototype (2026-11-13). Mathlib's `Algebra.discr_mul_isIntegral_mem_adjoin` is stated for a
power basis; the same Cramer argument gives it for any `K`-basis `b` of `L` made of integral
elements, with the conclusion in the `R`-span of `b`. This is the bound `O_max ⊆ disc⁻¹·O` that the
Round-2 lemma's `p^c S ⊆ O` comes from.
-/

open Algebra Matrix Module

namespace Risch.GC.DiscBound

-- ADR 0065 C1 (D-C1-3): `L` is any commutative `K`-algebra with a basis (not necessarily a field); the
-- discriminant's nonvanishing is a hypothesis (the certificate gives it), not separability of a field.
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R] [Algebra R K] [Algebra R L] [IsScalarTower R K L]

theorem discr_smul_mem_span [IsIntegrallyClosed R] [IsFractionRing R K]
    (B : Basis ι K L) (hd : discr K B ≠ 0) (hint : ∀ i, IsIntegral R (B i)) {z : L} (hz : IsIntegral R z) :
    discr K B • z ∈ Submodule.span R (Set.range B) := by
  haveI : Module.Free K L := Module.Free.of_basis B
  haveI : Module.Finite K L := Module.Finite.of_basis B
  have hinv : IsUnit (traceMatrix K B).det := by
    rw [← discr_def]; exact isUnit_iff_ne_zero.2 hd
  have H :
    (traceMatrix K B).det • (traceMatrix K B) *ᵥ (B.equivFun z) =
      (traceMatrix K B).det • fun i => trace K L (z * B i) := by
    congr; exact traceMatrix_of_basis_mulVec _ _
  have cramer := mulVec_cramer (traceMatrix K B) fun i => trace K L (z * B i)
  suffices ∀ i, ((traceMatrix K B).det • B.equivFun z) i ∈ (⊥ : Subalgebra R K) by
    rw [← B.sum_repr z, Finset.smul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    replace this := this i
    rw [← discr_def, Pi.smul_apply, mem_bot] at this
    obtain ⟨r, hr⟩ := this
    rw [Basis.equivFun_apply] at hr
    rw [← smul_assoc, ← hr, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  intro i
  rw [← H, ← mulVec_smul] at cramer
  replace cramer := congr((mulVec (traceMatrix K B)⁻¹) $cramer)
  rw [mulVec_mulVec, nonsing_inv_mul _ hinv, mulVec_mulVec, nonsing_inv_mul _ hinv, one_mulVec,
    one_mulVec] at cramer
  rw [← congr($cramer i), cramer_apply, det_apply]
  refine
    Subalgebra.sum_mem _ fun σ _ => Subalgebra.zsmul_mem _ (Subalgebra.prod_mem _ fun j _ => ?_) _
  by_cases hji : j = i
  · simp only [updateCol_apply, hji]
    exact mem_bot.2 (IsIntegrallyClosed.isIntegral_iff.1 <| isIntegral_trace_of_free (hz.mul (hint _)))
  · simp only [updateCol_apply, hji]
    exact mem_bot.2
      (IsIntegrallyClosed.isIntegral_iff.1 <| isIntegral_trace_of_free <| (hint _).mul (hint _))

end Risch.GC.DiscBound


/-!
# Spike (general curves, foundation 1): the radical of `pO` lies in the trace radical

Scratch prototype (2026-11-13). `O` free and finite over `A`, `p ∈ A` with `(p)` a radical ideal
(for `A = ℚ[x]`: `p` squarefree). If `z ∈ O` has `z^m ∈ pO`, then `Tr_{O/A}(z·w) ∈ (p)` for every
`w ∈ O`. So the **trace radical** `{z : Tr(zO) ⊆ (p)}`, which a checker computes by linear algebra,
contains the radical of `pO`: the hypothesis `rad` of the Round-2 lemma, with no certificate.

Proof: the multiplication matrix of `x = z·w` has `M^m ≡ 0` mod `p`; a nilpotent matrix has
nilpotent trace (`Matrix.isNilpotent_trace_of_isNilpotent`), and `A/(p)` is reduced.
-/

open Algebra Matrix Module

namespace Risch.GC.TraceRad

variable {A S ι : Type*} [CommRing A] [CommRing S] [Algebra A S] [Fintype ι] [DecidableEq ι]

theorem trace_mem_of_pow_mem (b : Basis ι A S) {p : A}
    (hrad : (Ideal.span {p}).IsRadical) {z : S} {m : ℕ} {o : S}
    (hz : z ^ m = algebraMap A S p * o) (w : S) :
    trace A S (z * w) ∈ Ideal.span {p} := by
  set I := Ideal.span {p}
  set M := leftMulMatrix b (z * w)
  -- M^m = p • (matrix of o·w^m)
  have hMm : M ^ m = p • leftMulMatrix b (o * w ^ m) := by
    simp only [M, ← map_pow, mul_pow, hz]
    rw [show algebraMap A S p * o * w ^ m = p • (o * w ^ m) by
      rw [Algebra.smul_def, mul_assoc]]
    rw [map_smul]
  -- reduce mod p: the reduced matrix is nilpotent
  let f := Ideal.Quotient.mk I
  have hnil : IsNilpotent (M.map f) := by
    refine ⟨m, ?_⟩
    rw [← Matrix.map_pow, hMm]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self p))
  have htr := Matrix.isNilpotent_trace_of_isNilpotent hnil
  have htr' : (M.map f).trace = f M.trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]
  rw [htr'] at htr
  obtain ⟨n, hn⟩ := htr
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
  rw [trace_eq_matrix_trace b]
  exact hrad ⟨n, hn⟩

end Risch.GC.TraceRad



/-!
# Spike (general curves, foundation 1): from witness checks to the Round-2 hypotheses

Scratch prototype (2026-11-13). The checker's (c3) and (c5) in coordinates, over a domain `A`:

* `smith_traceRad`: with Smith witnesses `U T V = diag d` (`U`, `V` invertible, inverses given),
  `gᵢ = alᵢ p + beᵢ dᵢ`, `p = gᵢ hᵢ`, `dᵢ = gᵢ δᵢ`, the trace radical in coordinates
  `{c : T c ∈ (p)ⁿ}` is exactly `{V (h ⊙ c') : c'}`: the generators `G = V diag(h)` are complete.
  This is the step the adversarial `g = 1` forgery attacks (maxcert.py, N8).
* `inj_of_psi`: `Ψ Φ = 1 + p R` makes `Φ c ∈ (p)ᴺ ⇒ c ∈ (p)ⁿ` (the injectivity hypothesis).
-/

open Matrix

namespace Risch.GC.Bridge

variable {A : Type*} [CommRing A] [IsDomain A] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- "every coordinate lies in `(p)`" -/
def InP (p : A) (v : ι → A) : Prop := ∀ i, p ∣ v i

omit [IsDomain A] [DecidableEq ι] [Fintype κ] in
lemma inP_mulVec {p : A} (M : Matrix κ ι A) {v : ι → A} (h : InP p v) : InP p (M *ᵥ v) := by
  intro i
  simp only [mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_left (h j) _

/-- **The Smith witnesses (ADR 0025 D3, v2 form).** With `U T V = diag d`, `Vi V = 1`, `p = gᵢ hᵢ`
and `gᵢ = alᵢ p + beᵢ dᵢ` (no `U⁻¹`, no `gᵢ ∣ dᵢ`), every `c` with `T c ∈ (p)ⁿ` is `V (h ⊙ c')`. -/
theorem smith_traceRad {p : A} (hp : p ≠ 0) (T U V Vi : Matrix ι ι A) (d g h al be : ι → A)
    (hUT : U * T * V = diagonal d) (hV : Vi * V = 1)
    (hph : ∀ i, p = g i * h i) (hb : ∀ i, al i * p + be i * d i = g i)
    (c : ι → A) (hc : InP p (T *ᵥ c)) : ∃ c' : ι → A, c = V *ᵥ (fun i => h i * c' i) := by
  have hV' : V * Vi = 1 := mul_eq_one_comm.1 hV
  have hg0 : ∀ i, g i ≠ 0 := fun i hg => hp (by rw [hph i, hg, zero_mul])
  set c' := Vi *ᵥ c with hc'
  have key : U *ᵥ (T *ᵥ c) = diagonal d *ᵥ c' := by
    rw [hc', ← hUT, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (U * T) V Vi, hV', Matrix.mul_one]
  have hDc : InP p (diagonal d *ᵥ c') := by rw [← key]; exact inP_mulVec U hc
  choose t ht using fun i => (by simpa [mulVec_diagonal] using hDc i : p ∣ d i * c' i)
  -- g c' = al p c' + be d c' = p (al c' + be t), and p = g h, so c' = h (al c' + be t)
  have h3 : (fun i => h i * (al i * c' i + be i * t i)) = c' := by
    funext i
    apply mul_left_cancel₀ (hg0 i)
    have e1 := hb i
    have e2 := ht i
    have e3 := hph i
    linear_combination (c' i) * e1 - (be i) * e2 - (al i * c' i + be i * t i) * e3
  refine ⟨fun i => al i * c' i + be i * t i, ?_⟩
  rw [h3, hc', mulVec_mulVec, hV', one_mulVec]

omit [IsDomain A] in
theorem inj_of_psi {p : A} (Phi : Matrix κ ι A) (Psi : Matrix ι κ A) (R : Matrix ι ι A)
    (hPsi : Psi * Phi = 1 + p • R) (c : ι → A) (hc : InP p (Phi *ᵥ c)) : InP p c := by
  have h1 : Psi *ᵥ (Phi *ᵥ c) = c + p • (R *ᵥ c) := by
    rw [mulVec_mulVec, hPsi, add_mulVec, one_mulVec, smul_mulVec]
  intro i
  have h2 := inP_mulVec Psi hc i
  rw [h1] at h2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
  exact (dvd_add_left (dvd_mul_right p _)).1 h2

end Risch.GC.Bridge


/-! ## (c4): generator-level products give `Iᵏ ⊆ pO` for every element of the span -/

namespace Risch.GC.Bridge

/-- If every `k`-fold product of generators, times `c`, lies in the `A`-submodule `M`, then so does
`c` times every `k`-fold product of elements of `span A (range G)`. -/
theorem prod_mem_of_gen {A L ι : Type*} [CommRing A] [CommRing L] [Algebra A L] (G : ι → L)
    (M : Submodule A L) :
    ∀ (k : ℕ) (c : L), (∀ σ : Fin k → ι, c * ∏ j, G (σ j) ∈ M) →
      ∀ f : Fin k → L, (∀ j, f j ∈ Submodule.span A (Set.range G)) → c * ∏ j, f j ∈ M := by
  intro k
  induction k with
  | zero => intro c hc f _; simpa using hc Fin.elim0
  | succ k ih =>
    intro c hc f hf
    rw [Fin.prod_univ_succ, ← mul_assoc]
    refine ih (c * f 0) ?_ (fun j => f j.succ) (fun j => hf j.succ)
    intro σ
    -- x ↦ c * x * ∏ G σ is A-linear; check on generators
    have hlin : ∀ x ∈ Submodule.span A (Set.range G), c * x * ∏ j, G (σ j) ∈ M := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        have := hc (Fin.cons i σ)
        rw [Fin.prod_univ_succ] at this
        simpa [mul_assoc] using this
      | zero => simp
      | add y z _ _ hy hz => simpa [mul_add, add_mul] using M.add_mem hy hz
      | smul a y _ hy =>
        have : c * (a • y) * ∏ j, G (σ j) = a • (c * y * ∏ j, G (σ j)) := by
          simp [Algebra.smul_def, mul_left_comm, mul_assoc]
        rw [this]; exact M.smul_mem a hy
    exact hlin _ (hf 0)

end Risch.GC.Bridge


/-!
## The local assembly (ADR 0025 S3's abstract core)

`A` an integrally closed domain with fraction field `K`, `L/K` finite separable, `O` an
`A`-subalgebra of `L` with an `A`-basis `b` that is also a `K`-basis `B` of `L`. The local
certificate hypotheses at `p`:
* `disc(B) = a·w`, `a·a₂ = pᵉ`, `al′·w + be′·p = 1` (the uniform bound `pᵉ S_p ⊆ O`);
* `(p)` radical;
* `Iᵏ ⊆ pO` for the trace radical `I`, and `o·I ⊆ p·I ⇒ o ∈ pO`.

Then every integral `z` with some `pᵐ z ∈ O` lies in `O`.
-/

namespace Risch.GC.Maximal

open Algebra Module

-- ADR 0065 C1 (D-C1-3): `L` any nontrivial commutative `K`-algebra (was: a separable field extension).
variable {A K L ι : Type*} [CommRing A] [Field K] [CommRing L] [Nontrivial L] [Algebra A K]
  [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [IsIntegrallyClosed A] [Fintype ι] [DecidableEq ι]

/-- The trace radical of `pO`, as a subset of `L` (traces taken in `O` over `A`). -/
def traceRad (O : Subalgebra A L) (p : A) : Set L :=
  {z | ∃ hz : z ∈ O, ∀ w : O, Algebra.trace A O (⟨z, hz⟩ * w) ∈ Ideal.span {p}}

/-- `S_p`: the integral elements that a power of `p` brings into `O`. -/
def Sp (O : Subalgebra A L) (p : A) : Subring L where
  carrier := {y | IsIntegral A y ∧ ∃ m : ℕ, algebraMap A L p ^ m * y ∈ O}
  mul_mem' := by
    rintro x y ⟨hx, m, hm⟩ ⟨hy, m', hm'⟩
    refine ⟨hx.mul hy, m + m', ?_⟩
    rw [pow_add, show algebraMap A L p ^ m * algebraMap A L p ^ m' * (x * y) =
      (algebraMap A L p ^ m * x) * (algebraMap A L p ^ m' * y) by ring]
    exact O.mul_mem hm hm'
  one_mem' := ⟨isIntegral_one, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, m, hm⟩ ⟨hy, m', hm'⟩
    refine ⟨hx.add hy, m + m', ?_⟩
    rw [pow_add, show algebraMap A L p ^ m * algebraMap A L p ^ m' * (x + y) =
      algebraMap A L p ^ m' * (algebraMap A L p ^ m * x) +
        algebraMap A L p ^ m * (algebraMap A L p ^ m' * y) by ring]
    exact O.add_mem (O.mul_mem (O.pow_mem (O.algebraMap_mem p) _) hm)
      (O.mul_mem (O.pow_mem (O.algebraMap_mem p) _) hm')
  zero_mem' := ⟨isIntegral_zero, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨hx, m, hm⟩
    exact ⟨hx.neg, m, by rw [mul_neg]; exact O.neg_mem hm⟩

theorem mem_of_local (O : Subalgebra A L) (bO : Basis ι A O) (B : Basis ι K L)
    (hB : ∀ i, B i = (bO i : L)) (p a a₂ w al' be' : A) (e k : ℕ) (hp0 : p ≠ 0)
    (hdisc : algebraMap A K (a * w) = discr K B) (ha : a * a₂ = p ^ e)
    (hcop : al' * w + be' * p = 1)
    (hrad : (Ideal.span {p}).IsRadical)
    (hk : ∀ f : Fin k → L, (∀ j, f j ∈ traceRad O p) →
      ∃ o ∈ O, ∏ j, f j = algebraMap A L p * o)
    (hinj : ∀ o ∈ O, (∀ i ∈ traceRad O p, ∃ i' ∈ traceRad O p, o * i = algebraMap A L p * i') →
      ∃ o' ∈ O, o = algebraMap A L p * o')
    (z : L) (hz : IsIntegral A z) (hm : ∃ m : ℕ, algebraMap A L p ^ m * z ∈ O) : z ∈ O := by
  classical
  have : Module.Finite A O := Module.Finite.of_basis bO
  have hOint : ∀ x ∈ O, IsIntegral A x := fun x hx =>
    (Algebra.IsIntegral.isIntegral (R := A) (⟨x, hx⟩ : O)).map O.val
  set p' := algebraMap A L p with hp'
  have hpK : algebraMap A K p ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hp0
  have hpu : IsUnit p' := by
    rw [hp', IsScalarTower.algebraMap_apply A K L]
    exact (isUnit_iff_ne_zero.2 hpK).map _
  have hpO : p' ∈ O := O.algebraMap_mem p
  have hOS : O.toSubring ≤ Sp O p := fun x hx => ⟨hOint x hx, 0, by simpa using hx⟩
  have hI : Risch.GC.Round2.Hyp O.toSubring (Sp O p) p' (traceRad O p) k :=
    { le := hOS
      p_mem := hpO
      I_sub := fun z hz => hz.1
      zero_mem := ⟨O.zero_mem, fun w => by
        rw [show (⟨0, O.zero_mem⟩ : O) = 0 from rfl, zero_mul, map_zero]; exact Ideal.zero_mem _⟩
      add_mem := fun a ha b hb => ⟨O.add_mem ha.1 hb.1, fun w => by
        rw [show (⟨a + b, O.add_mem ha.1 hb.1⟩ : O) = ⟨a, ha.1⟩ + ⟨b, hb.1⟩ from rfl, add_mul,
          map_add]
        exact Ideal.add_mem _ (ha.2 w) (hb.2 w)⟩
      mul_mem := fun o ho i hi => ⟨O.mul_mem ho hi.1, fun w => by
        rw [show (⟨o * i, O.mul_mem ho hi.1⟩ : O) = ⟨i, hi.1⟩ * ⟨o, ho⟩ from by ext; simp [mul_comm],
          mul_assoc]
        exact hi.2 _⟩
      pow_sub := hk
      rad := fun z hz m o ho he => ⟨hz, fun w =>
        Risch.GC.TraceRad.trace_mem_of_pow_mem bO hrad (z := ⟨z, hz⟩) (o := ⟨o, ho⟩) (m := m)
          (by ext; simpa using he) w⟩
      mult := by
        intro y hyS hyI
        have hpI : p' ∈ traceRad O p := ⟨hpO, fun w => by
          rw [show (⟨p', hpO⟩ : O) = algebraMap A O p from rfl, ← Algebra.smul_def, map_smul,
            smul_eq_mul]
          exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self p)⟩
        have hyp : y * p' ∈ traceRad O p := hyI _ hpI
        obtain ⟨o', ho', he⟩ := hinj (p' * y) (by rw [mul_comm]; exact hyp.1) (fun i hi =>
          ⟨y * i, hyI i hi, by ring⟩)
        have : y = o' := hpu.mul_left_cancel he
        exact this ▸ ho' }
  -- the uniform bound: p^e S_p ⊆ O
  -- if `w = 0` then `p` is a unit (`be'·p = 1`) and the claim is immediate
  by_cases hw : algebraMap A K w = 0
  · have hw0 : w = 0 := (map_eq_zero_iff _ (IsFractionRing.injective A K)).1 hw
    rw [hw0, mul_zero, zero_add] at hcop
    obtain ⟨m, hm⟩ := hm
    have : z = algebraMap A L (be' ^ m) * (p' ^ m * z) := by
      rw [← mul_assoc, hp', ← map_pow, ← map_mul, ← mul_pow, hcop, one_pow, map_one, one_mul]
    rw [this]; exact O.mul_mem (O.algebraMap_mem _) hm
  have hd : discr K B ≠ 0 := by
    rw [← hdisc, map_mul]
    refine mul_ne_zero (fun ha0 => ?_) hw
    have := congrArg (algebraMap A K) ha
    rw [map_mul, ha0, zero_mul, map_pow] at this
    exact pow_ne_zero e hpK this.symm
  have hc : ∀ y ∈ Sp O p, p' ^ e * y ∈ O.toSubring := by
    rintro y ⟨hy, m, hmy⟩
    have hBint : ∀ i, IsIntegral A (B i) := fun i => by rw [hB]; exact hOint _ (bO i).2
    have hmem := Risch.GC.DiscBound.discr_smul_mem_span B hd hBint (R := A) hy
    have hspan : Submodule.span A (Set.range B) ≤ Subalgebra.toSubmodule O := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; rw [hB]; exact (bO i).2
    have h1 : algebraMap A L (a * w) * y ∈ O := by
      have := hspan hmem
      rwa [← hdisc, Algebra.smul_def, ← IsScalarTower.algebraMap_apply] at this
    -- 1 = (al' w + be' p)^m = (be' p)^m + al' w Q
    obtain ⟨Q, hQ⟩ : al' * w ∣ (al' * w + be' * p) ^ m - (be' * p) ^ m := by
      simpa using sub_dvd_pow_sub_pow (al' * w + be' * p) (be' * p) m
    rw [hcop, one_pow] at hQ
    have hay : algebraMap A L a * y ∈ O := by
      have hdecomp : algebraMap A L a * y =
          algebraMap A L (be' ^ m) * (p' ^ m * y) * algebraMap A L a +
            algebraMap A L (al' * Q) * (algebraMap A L (a * w) * y) := by
        have := congrArg (fun r => algebraMap A L r * algebraMap A L a * y)
          (show (1 : A) = (be' * p) ^ m + al' * w * Q by linear_combination hQ)
        simp only [map_one, one_mul, map_add, map_mul, map_pow] at this
        rw [this, hp']; simp only [map_mul, map_pow]; ring
      rw [hdecomp]
      exact O.add_mem (O.mul_mem (O.mul_mem (O.algebraMap_mem _) hmy) (O.algebraMap_mem _))
        (O.mul_mem (O.algebraMap_mem _) h1)
    have : p' ^ e * y = algebraMap A L a₂ * (algebraMap A L a * y) := by
      rw [hp', ← map_pow, ← ha, map_mul]; ring
    rw [this]
    exact O.mul_mem (O.algebraMap_mem _) hay
  exact Risch.GC.Round2.le_of_hyp hI hc ⟨hz, hm⟩

end Risch.GC.Maximal
