import Risch.Run.Liou
import Risch.Run.ToRat
import Risch.Rde.ExistsW
import Risch.Linear.ArrQ

/-!
# Re-encoding an answer by the kernel of its constant matrix (ADR 0005 P10c, O4)

A checked answer `⟨r, f, s, A, W⟩` of the parametric problem `Dy + b·y = Σ cᵢ gᵢ` describes the
solutions as the constant kernel vectors `(c ; d)` of `A`, with `y = Σ dⱼ fⱼ`. When the kernel has
`r′ < r` basis vectors `Vᵢ`, the answer `reduceAns g ans r′ V` describes the same solutions with
`r′` basis elements `f′ᵢ = Σⱼ Vᵢ[m+j]·fⱼ` and `m` rows `cₗ − Σᵢ λᵢ·Vᵢ[l] = 0`.

* `reduceAns_check`: `Check` is preserved, for any constant kernel vectors `V`.
* `reduceAns_spans`: `Spans` is preserved, if `V` spans the kernel and a constant selector `P`
  with `P·V = I` exists (it makes the coordinates `λ` of a constant kernel vector constant).
* `reduceX` (executable, on any field with a rational reader): the kernel is computed over `ℚ`
  from a checked rational witness of `A` (O3's `ratWitnessOk`), the selector is the free-column
  candidate checked by `selOkQ`, and the reduced answer is kept only when `r′ < r`; otherwise
  `ans` is returned unchanged.
* `reduceX_spec`: for **any** ring hom `ψ` into a differential field, if the mapped answer passes
  `Check` and spans, so does the mapped `reduceX` answer. No hypothesis on `ψ` and the derivation
  is needed: the model-side kernel is the kernel of the mapped matrix (`kernel_map`), and its
  vectors are constant because the mapped matrix is (`kernel_mem_subfield`).
-/

namespace Risch.Run

open Risch.Rde Risch.Linear Matrix
open scoped Differential

section Defs

variable {k : Type*} [Field k]

/-- **The re-encoded answer** (O4). `V i` is a kernel vector of `ans.A` on `(c ; d)`. -/
def reduceAns {m : ℕ} (g : Fin m → k) (ans : ParamRdeAns k m) (r' : ℕ)
    (V : Fin r' → Fin (m + ans.r) → k) : ParamRdeAns k m :=
  ⟨r', fun i => ∑ j, V i (Fin.natAdd m j) * ans.f j, m,
    fun l => Fin.append (Pi.single l 1) (fun i => -(V i (Fin.castAdd ans.r l))),
    fun l => -g l⟩

/-- Mapping commutes with `reduceAns`. -/
theorem reduceAns_map {L : Type*} [Field L] (ψ : k →+* L) {m : ℕ} (g : Fin m → k)
    (ans : ParamRdeAns k m) (r' : ℕ) (V : Fin r' → Fin (m + ans.r) → k) :
    ParamRdeAns.map ψ (reduceAns g ans r' V) =
      reduceAns (fun l => ψ (g l)) (ParamRdeAns.map ψ ans) r' (fun i j => ψ (V i j)) := by
  simp only [reduceAns, ParamRdeAns.map, map_sum, map_mul, map_neg, ParamRdeAns.mk.injEq,
    heq_eq_eq, true_and]
  refine ⟨rfl, ?_, trivial⟩
  funext l j
  refine Fin.addCases (fun j => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]
    by_cases hj : j = l
    · subst hj; simp
    · simp [Pi.single_apply, hj]
  · simp [Fin.append_right]

end Defs

section Model

variable {k : Type*} [Field k] [CharZero k] [Differential k]

/-- **The selector check**: `P` is constant and `P·V = I`. -/
def SelOk {N r' : ℕ} (V : Fin r' → Fin N → k) (P : Fin r' → Fin N → k) : Prop :=
  (∀ i j, (P i j)′ = 0) ∧ ∀ i i', ∑ j, P i j * V i' j = if i = i' then 1 else 0

/-- **O4, Check.** A checked answer re-encodes to a checked answer, for any constant kernel
vectors `V` of its matrix. -/
theorem reduceAns_check (b : k) {m : ℕ} (g : Fin m → k) (ans : ParamRdeAns k m)
    (h : ans.Check b g) (r' : ℕ) (V : Fin r' → Fin (m + ans.r) → k)
    (hV : ∀ i, IsConstVec (V i) ∧ ∀ l, ∑ j, ans.A l j * V i j = 0) :
    (reduceAns g ans r' V).Check b g := by
  obtain ⟨hA, hW⟩ := h
  have hcol : ∀ (l : Fin m) (j : Fin m),
      Fin.append (Pi.single l (1 : k)) (fun i => -(V i (Fin.castAdd ans.r l))) (Fin.castAdd r' j) =
        if j = l then 1 else 0 := fun l j => by
    rw [Fin.append_left, Pi.single_apply]
  refine ⟨?_, ?_⟩
  · show ∀ (l : Fin m) (j : Fin (m + r')),
      (Fin.append (Pi.single l (1 : k)) (fun i => -(V i (Fin.castAdd ans.r l))) j)′ = 0
    intro l j
    refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · rw [hcol]; split_ifs <;> simp
    · rw [Fin.append_right, map_neg, (hV i).1 _, neg_zero]
  · show ∀ j : Fin (m + r'), ∑ l : Fin m, -g l *
        Fin.append (Pi.single l (1 : k)) (fun i => -(V i (Fin.castAdd ans.r l))) j =
      Fin.addCases (fun i => -g i) (fun i => (∑ j, V i (Fin.natAdd m j) * ans.f j)′ +
        b * ∑ j, V i (Fin.natAdd m j) * ans.f j) j
    intro j
    refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · simp only [hcol, Fin.addCases_left, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp
    · simp only [Fin.append_right, Fin.addCases_right]
      -- `0 = Σ_l W_l (A V_i)_l = Σ_j V_i[j] (Σ_l W_l A_lj)`, split at `m`
      have h0 : ∑ j, V i j * Fin.addCases (motive := fun _ => k) (fun i => -g i)
          (fun j' => (ans.f j')′ + b * ans.f j') j = 0 := by
        have e : ∀ j, V i j * Fin.addCases (motive := fun _ => k) (fun i => -g i)
            (fun j' => (ans.f j')′ + b * ans.f j') j = ∑ l, ans.W l * (ans.A l j * V i j) := by
          intro j
          rw [← hW j, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
        simp only [e]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, (hV i).2, mul_zero, Finset.sum_const_zero]
      rw [Fin.sum_univ_add] at h0
      simp only [Fin.addCases_left, Fin.addCases_right] at h0
      have hd : (∑ j, V i (Fin.natAdd m j) * ans.f j)′ =
          ∑ j, V i (Fin.natAdd m j) * (ans.f j)′ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Derivation.leibniz, (hV i).1 _]
        simp
      rw [hd, Finset.mul_sum, ← Finset.sum_add_distrib]
      have e2 : ∑ l, -g l * -V i (Fin.castAdd ans.r l) =
          -∑ l, V i (Fin.castAdd ans.r l) * -g l := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e2]
      have e3 : ∑ j, (V i (Fin.natAdd m j) * (ans.f j)′ + b * (V i (Fin.natAdd m j) * ans.f j)) =
          ∑ j, V i (Fin.natAdd m j) * ((ans.f j)′ + b * ans.f j) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [e3]
      linear_combination -h0

/-- **O4, Spans.** If `ans` spans, `V` spans the kernel of `ans.A`, and a constant selector `P`
with `P·V = I` exists, then the re-encoded answer spans. -/
theorem reduceAns_spans (b : k) {m : ℕ} (g : Fin m → k) (ans : ParamRdeAns k m)
    (hs : ans.Spans b g) (r' : ℕ) (V : Fin r' → Fin (m + ans.r) → k)
    (hspan : ∀ x : Fin (m + ans.r) → k, (∀ l, ∑ j, ans.A l j * x j = 0) →
      x ∈ Submodule.span k (Set.range V))
    (P : Fin r' → Fin (m + ans.r) → k) (hP : SelOk V P) :
    (reduceAns g ans r' V).Spans b g := by
  show ∀ (c : Fin m → k) (y : k), IsConstVec c → y′ + b * y = ∑ i, c i * g i →
    ∃ d : Fin r' → k, IsConstVec d ∧ (∀ l : Fin m, ∑ j, Fin.append (Pi.single l (1 : k))
      (fun i => -(V i (Fin.castAdd ans.r l))) j * Fin.append c d j = 0) ∧
      y = ∑ i, d i * ∑ j, V i (Fin.natAdd m j) * ans.f j
  intro c y hc hy
  obtain ⟨d0, hd0, hA, rfl⟩ := hs c y hc hy
  set x : Fin (m + ans.r) → k := Fin.append c d0 with hxdef
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (hspan x hA)
  -- the coordinates are `P·x`, hence constant
  have hμP : ∀ i, μ i = ∑ j, P i j * x j := by
    intro i
    rw [← hμ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ i', ∑ j, P i j * (μ i' * V i' j) = μ i' * (if i = i' then 1 else 0) := by
      intro i'
      rw [← hP.2 i i', Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [this, mul_ite, mul_one, mul_zero]
    simp
  have hx : IsConstVec x := by
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [hxdef, Fin.append_left]; exact hc j
    · simp only [hxdef, Fin.append_right]; exact hd0 j
  have hμc : IsConstVec μ := by
    intro i
    rw [hμP i, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Derivation.leibniz, hP.1 i j, hx j]
    simp
  have hxV : ∀ j, x j = ∑ i, μ i * V i j := by
    intro j
    rw [← hμ]
    simp [Finset.sum_apply, smul_eq_mul]
  refine ⟨μ, hμc, fun l => ?_, ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.single_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    have := hxV (Fin.castAdd ans.r l)
    simp only [hxdef, Fin.append_left] at this
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring
  · have e : ∀ j, d0 j = x (Fin.natAdd m j) := fun j => by simp [hxdef]
    simp only [e, hxV, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Model

/-- A rational is a constant (in any differential field of characteristic zero). -/
theorem deriv_ratCast {L : Type*} [Field L] [CharZero L] [Differential L] (q : ℚ) :
    ((q : L))′ = 0 := by
  have hden : (q.den : L) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have e : (q.den : L) * (q : L) = (q.num : L) := by
    rw [Rat.cast_def, mul_div_cancel₀ _ hden]
  have h := congrArg (fun a => a′) e
  simp only [Derivation.leibniz, smul_eq_mul] at h
  have hn : ((q.den : L))′ = 0 := Derivation.map_natCast (Differential.deriv : Derivation ℤ L L) _
  have hz : ((q.num : L))′ = 0 := Derivation.map_intCast (Differential.deriv : Derivation ℤ L L) _
  rw [hn, hz, mul_zero, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hden

/-! ## The executable reduction -/

section Exec

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]

/-- The free-column selector candidate (unverified): for kernel vector `i`, the first column where
it is `1` and every other kernel vector is `0`. -/
def selQ {N : ℕ} (VQ : List (Fin N → ℚ)) : Fin VQ.length → Fin N → ℚ := fun i =>
  match findFin (fun j : Fin N => ∀ i' : Fin VQ.length, VQ[i'] j = if i = i' then 1 else 0) with
  | some j => Pi.single j 1
  | none => 0

/-- The selector check over `ℚ`: `P·V = I`. -/
def selOkQ {N : ℕ} (VQ : List (Fin N → ℚ)) (P : Fin VQ.length → Fin N → ℚ) : Bool :=
  decide (∀ i i' : Fin VQ.length, ∑ j, P i j * VQ[i'] j = if i = i' then 1 else 0)

/-- **The executable O4 step.** The kernel of the answer's constant matrix is computed over `ℚ`
(from a rational witness checked by `ratWitnessOk`). The re-encoded answer is returned when it has
fewer basis elements and the selector passes `selOkQ`; otherwise `ans` is returned unchanged. -/
def reduceX {m : ℕ} (g : Fin m → K) (ans : ParamRdeAns K m) : ParamRdeAns K m :=
  let A : Array (Array K) := Arr.ofMatrix ans.A
  match A.mapM fun row => row.mapM ToRat.toRat? with
  | none => ans
  | some B =>
    if ratWitnessOk (Rat.castHom K) ans.s (m + ans.r) A B then
      let VQ := (kernelArr ans.s (m + ans.r) B).map (Arr.toVec (m + ans.r))
      if VQ.length < ans.r ∧ selOkQ VQ (selQ VQ) then
        reduceAns g ans VQ.length fun i j => ((VQ[i] j : ℚ) : K)
      else ans
    else ans

/-- **O4 in any model.** For any ring hom `ψ` into a differential field of characteristic zero:
if the mapped answer passes `Check` and spans, so does the mapped `reduceX` answer. -/
theorem reduceX_spec {L : Type*} [Field L] [CharZero L] [Differential L] (ψ : K →+* L) (b : L)
    {m : ℕ} (g : Fin m → K) (ans : ParamRdeAns K m)
    (hc : (ParamRdeAns.map ψ ans).Check b (fun l => ψ (g l)))
    (hs : (ParamRdeAns.map ψ ans).Spans b (fun l => ψ (g l))) :
    (ParamRdeAns.map ψ (reduceX g ans)).Check b (fun l => ψ (g l)) ∧
      (ParamRdeAns.map ψ (reduceX g ans)).Spans b (fun l => ψ (g l)) := by
  classical
  dsimp only [reduceX]
  split
  · exact ⟨hc, hs⟩
  rename_i B _
  split_ifs with hB hred
  · obtain ⟨-, hsel⟩ := hred
    set VQ := (kernelArr ans.s (m + ans.r) B).map (Arr.toVec (m + ans.r)) with hVQ
    -- the rational matrix, and the model matrix as its image
    have hAB := ratWitnessOk_toMatrix (Rat.castHom K) hB
    rw [Arr.toMatrix_ofMatrix] at hAB
    have hVk : VQ = kernel ans.s (m + ans.r) (Arr.toMatrix ans.s (m + ans.r) B) := by
      rw [hVQ, kernelArr_eq]
    let θ : ℚ →+* L := ψ.comp (Rat.castHom K)
    have hAL : (fun l j => ψ (ans.A l j)) = fun l j => θ (Arr.toMatrix ans.s (m + ans.r) B l j) := by
      rw [← hAB]; rfl
    -- the model kernel vectors
    have hker : VQ.map (fun v j => θ (v j)) =
        kernel ans.s (m + ans.r) (fun l j => ψ (ans.A l j)) := by
      rw [hVk, kernel_map, hAL]
    let VL : Fin VQ.length → Fin (m + ans.r) → L := fun i j => ψ (((VQ[i] j : ℚ) : K))
    have hVL : ∀ i, VL i ∈ kernel ans.s (m + ans.r) (fun l j => ψ (ans.A l j)) := by
      intro i
      rw [← hker]
      exact List.mem_map.mpr ⟨VQ[i], List.getElem_mem _, rfl⟩
    have hspec := kernel_spec ans.s (m + ans.r) (fun l j => ψ (ans.A l j))
    have hAc : ∀ l j, ψ (ans.A l j) ∈ Constants L := fun l j => hc.1 l j
    rw [reduceAns_map]
    refine ⟨reduceAns_check b _ _ hc _ _ fun i => ⟨fun j => ?_, fun l => ?_⟩,
      reduceAns_spans b _ _ hs _ _ (fun x hx => ?_) (fun i j => θ (selQ VQ i j)) ⟨?_, ?_⟩⟩
    · exact kernel_mem_subfield (Constants L) _ _ _ hAc _ (hVL i) j
    · exact congrFun (hspec.1 _ (hVL i)) l
    · -- `V` spans the model kernel
      have hx' := hspec.2 x (funext fun l => hx l)
      refine (Submodule.span_le.mpr ?_) hx'
      intro v hv
      rw [← hker] at hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · intro i j
      show (θ (selQ VQ i j))′ = 0
      have e : θ (selQ VQ i j) = ((selQ VQ i j : ℚ) : L) := map_ratCast ψ _
      rw [e]
      exact deriv_ratCast _
    · intro i i'
      have h1 := of_decide_eq_true hsel i i'
      calc ∑ j, θ (selQ VQ i j) * ψ (((VQ[i'] j : ℚ) : K))
          = θ (∑ j, selQ VQ i j * VQ[i'] j) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun j _ => (map_mul θ _ _).symm
        _ = θ (if i = i' then 1 else 0) := by rw [h1]
        _ = if i = i' then 1 else 0 := by split_ifs <;> simp
  · exact ⟨hc, hs⟩
  · exact ⟨hc, hs⟩

end Exec

end Risch.Run
