import Risch.TB.GoodPoint2
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Data.Nat.ChineseRemainder

/-!
# ADR 0051 S2b-P1, part P6: a good integer point for a factor base

For a finite set `S` of pairwise non-associated irreducibles of `ℤ[c₀, …, c_k]`, an integer point
`t` where every element of `S` has a prime of its own: for a nonconstant one, a prime dividing its
value exactly once and no other value (P6's fiber argument, the primes chosen increasing so that
they are distinct, then CRT modulo `q²` coordinatewise); for a constant `±p`, the prime `p`, which
divides no other constant (`hvc_of_primes`'s rank condition).
-/

namespace Risch.TB.FQOps

open MvPolynomial

variable {k : ℕ}

local notation "Rk" => MvPolynomial (Fin (k + 1)) ℤ

/-- Rank `0` for an element involving some variable, `1` for a constant. -/
noncomputable def rankP (P : Rk) : ℕ := by
  classical exact if ∃ v, 0 < degreeOf v P then 0 else 1

/-- An element involving no variable is a constant. -/
theorem eq_C_of_degreeOf (P : Rk) (h : ∀ v, degreeOf v P = 0) : P = C (P.coeff 0) := by
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · by_contra hne
    apply hm
    ext v
    have hlt := (degreeOf_lt_iff (n := v) (f := P) one_pos).1 (by rw [h v]; exact one_pos) m
      (mem_support_iff.2 hne)
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega

/-- An irreducible constant is `±p`. -/
theorem prime_of_irreducible_C {c : ℤ} (h : Irreducible (C c : Rk)) : c.natAbs.Prime := by
  have hunit : ∀ a : ℤ, IsUnit (C a : Rk) → IsUnit a := fun a ha => by
    obtain ⟨r, hr, hra⟩ := (isUnit_iff_eq_C_of_isReduced).1 ha
    rwa [C_injective _ _ hra]
  have hc : Irreducible c := by
    refine ⟨fun hu => h.not_isUnit (hu.map C), fun a b hab => ?_⟩
    rcases h.isUnit_or_isUnit (by rw [hab, map_mul]) with ha | hb
    · exact .inl (hunit a ha)
    · exact .inr (hunit b hb)
  exact Int.prime_iff_natAbs_prime.1 (irreducible_iff_prime.1 hc)

/-- Evaluation respects congruence of the points. -/
theorem eval_modEq (P : Rk) {t s : Fin (k + 1) → ℤ} {M : ℤ} (h : ∀ c, t c ≡ s c [ZMOD M]) :
    eval t P ≡ eval s P [ZMOD M] := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; rfl
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p n hp => simp only [map_mul, eval_X]; exact hp.mul (h n)

/-- `q` divides exactly once, modulo `q²`. -/
theorem padicValInt_one_of_modEq {q : ℕ} [Fact q.Prime] {z z' : ℤ} (h : z ≡ z' [ZMOD (q : ℤ) ^ 2])
    (hz : padicValInt q z' = 1) : padicValInt q z = 1 := by
  have h1 : (q : ℤ) ∣ z' := by
    have := (padicValInt_dvd_iff 1 z').2 (.inr hz.symm.le); simpa using this
  have h2 : ¬ (q : ℤ) ^ 2 ∣ z' := fun hd => by
    rcases (padicValInt_dvd_iff 2 z').1 hd with h0 | h0
    · rw [h0] at hz; simp at hz
    · omega
  refine padicValInt_eq_one ?_ ?_
  · exact (h.of_dvd (dvd_pow_self _ two_ne_zero)).dvd_iff.2 h1
  · rwa [h.dvd_iff]


/-- **Primes for the nonconstant elements, chosen in turn, distinct.** -/
theorem exists_primes_seq (S : Finset Rk) (hirr : ∀ P ∈ S, Irreducible P)
    (hpw : (S : Set Rk).Pairwise (fun a b => ¬ Associated a b)) :
    ∀ l : List Rk, l.Nodup → (∀ P ∈ l, P ∈ S ∧ ∃ v, 0 < degreeOf v P) →
    ∃ (q : Rk → ℕ) (s : Rk → Fin (k + 1) → ℤ),
      (∀ P ∈ l, (q P).Prime ∧ padicValInt (q P) (eval (s P) P) = 1 ∧
        ∀ P' ∈ S, P' ≠ P → ¬ (q P : ℤ) ∣ eval (s P) P') ∧ (l.map q).Nodup
  | [], _, _ => ⟨fun _ => 0, fun _ => 0, by simp, by simp⟩
  | P :: l, hnd, hl => by
    classical
    obtain ⟨q, s, hqs, hq⟩ := exists_primes_seq S hirr hpw l (List.nodup_cons.1 hnd).2
      (fun P' hP' => hl P' (List.mem_cons_of_mem _ hP'))
    obtain ⟨hPS, v, hv⟩ := hl P List.mem_cons_self
    have hPl : P ∉ l := (List.nodup_cons.1 hnd).1
    obtain ⟨q₀, hq₀B, hq₀, s₀, hs₀, hs₀'⟩ := exists_fiber_prime P (hirr P hPS) v hv (S.erase P)
      (fun P' hP' => by
        obtain ⟨hne, hP'S⟩ := Finset.mem_erase.1 hP'
        exact ⟨hirr P' hP'S, hpw hPS hP'S hne.symm⟩)
      (l.map q).sum
    refine ⟨Function.update q P q₀, Function.update s P s₀, fun P' hP' => ?_, ?_⟩
    · rcases List.mem_cons.1 hP' with rfl | hP'
      · simp only [Function.update_self]
        exact ⟨hq₀, hs₀, fun P'' hP'' hne => hs₀' P'' (Finset.mem_erase.2 ⟨hne, hP''⟩)⟩
      · have hne : P' ≠ P := fun h => hPl (h ▸ hP')
        simp only [Function.update_of_ne hne]
        exact hqs P' hP'
    · rw [List.map_cons, Function.update_self,
        List.map_congr_left (fun P' hP' => Function.update_of_ne (fun (h : P' = P) => hPl (h ▸ hP')) _ _)]
      refine List.nodup_cons.2 ⟨fun hm => ?_, hq⟩
      have hm' : q₀ ∈ l.map q := by simpa using hm
      have := List.le_sum_of_mem hm'
      omega

/-- **(P6) A good integer point for a factor base.** -/
theorem exists_goodPoint (S : Finset Rk) (hirr : ∀ P ∈ S, Irreducible P)
    (hpw : (S : Set Rk).Pairwise (fun a b => ¬ Associated a b)) :
    ∃ t : Fin (k + 1) → ℤ, (∀ P ∈ S, eval t P ≠ 0) ∧
      ∀ P ∈ S, ∃ q : ℕ, q.Prime ∧ padicValInt q (eval t P) = 1 ∧
        ∀ P' ∈ S, P' ≠ P → rankP P ≤ rankP P' → padicValInt q (eval t P') = 0 := by
  classical
  set NC := (S.filter fun P => ∃ v, 0 < degreeOf v P).toList
  obtain ⟨q, s, hqs, hnd⟩ := exists_primes_seq S hirr hpw NC (Finset.nodup_toList _)
    (fun P hP => Finset.mem_filter.1 (Finset.mem_toList.1 hP))
  have hqinj : ∀ P₁ ∈ NC, ∀ P₂ ∈ NC, q P₁ = q P₂ → P₁ = P₂ :=
    fun P₁ h₁ P₂ h₂ h => List.inj_on_of_nodup_map hnd h₁ h₂ h
  have hcop : NC.Pairwise (Function.onFun Nat.Coprime fun P => q P ^ 2) := by
    refine (Finset.nodup_toList _).pairwise_of_forall_ne fun P₁ h₁ P₂ h₂ hne => ?_
    exact Nat.Coprime.pow 2 2 ((Nat.coprime_primes (hqs P₁ h₁).1 (hqs P₂ h₂).1).2
      fun h => hne (hqinj P₁ h₁ P₂ h₂ h))
  -- CRT, coordinatewise
  let t : Fin (k + 1) → ℤ := fun c =>
    ((Nat.chineseRemainderOfList (fun P => ((s P c) % ((q P : ℤ) ^ 2)).toNat)
      (fun P => q P ^ 2) NC hcop : ℕ) : ℤ)
  have ht : ∀ P ∈ NC, ∀ c, t c ≡ s P c [ZMOD (q P : ℤ) ^ 2] := by
    intro P hP c
    have hq0 : (0 : ℤ) < (q P : ℤ) ^ 2 := by have := (hqs P hP).1.pos; positivity
    have h1 := (Nat.chineseRemainderOfList (fun P => ((s P c) % ((q P : ℤ) ^ 2)).toNat)
      (fun P => q P ^ 2) NC hcop).2 P hP
    have h2 : (t c : ℤ) ≡ ((((s P c) % ((q P : ℤ) ^ 2)).toNat : ℕ) : ℤ) [ZMOD ((q P ^ 2 : ℕ) : ℤ)] :=
      Int.natCast_modEq_iff.2 h1
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne')] at h2
    push_cast at h2
    exact h2.trans (Int.mod_modEq _ _)
  have hmain : ∀ P ∈ S, ∃ q : ℕ, q.Prime ∧ padicValInt q (eval t P) = 1 ∧
      ∀ P' ∈ S, P' ≠ P → rankP P ≤ rankP P' → padicValInt q (eval t P') = 0 := by
    intro P hPS
    by_cases hv : ∃ v, 0 < degreeOf v P
    · have hP : P ∈ NC := Finset.mem_toList.2 (Finset.mem_filter.2 ⟨hPS, hv⟩)
      obtain ⟨hq, h1, h0⟩ := hqs P hP
      have : Fact (q P).Prime := ⟨hq⟩
      refine ⟨q P, hq, padicValInt_one_of_modEq (eval_modEq P (ht P hP)) h1, fun P' hP' hne _ => ?_⟩
      apply padicValInt.eq_zero_of_not_dvd
      rw [((eval_modEq P' (ht P hP)).of_dvd (dvd_pow_self _ two_ne_zero)).dvd_iff]
      exact h0 P' hP' hne
    · have hc : P = C (P.coeff 0) := eq_C_of_degreeOf P fun v => by
        push Not at hv; exact Nat.le_zero.1 (hv v)
      have hpr := prime_of_irreducible_C (hc ▸ hirr P hPS)
      have : Fact (P.coeff 0).natAbs.Prime := ⟨hpr⟩
      have hrk : rankP P = 1 := by simp [rankP, hv]
      refine ⟨(P.coeff 0).natAbs, hpr, ?_, fun P' hP' hne hle => ?_⟩
      · have he : eval t P = P.coeff 0 := by
          conv_lhs => rw [hc]
          exact eval_C _
        rw [he]
        unfold padicValInt
        exact padicValNat_self (p := (P.coeff 0).natAbs)
      · have hv' : ¬ ∃ v, 0 < degreeOf v P' := by
          intro h'; rw [hrk] at hle; simp [rankP, h'] at hle
        have hc' : P' = C (P'.coeff 0) := eq_C_of_degreeOf P' fun v => by
          push Not at hv'; exact Nat.le_zero.1 (hv' v)
        have hpr' := prime_of_irreducible_C (hc' ▸ hirr P' hP')
        apply padicValInt.eq_zero_of_not_dvd
        rw [hc', eval_C]
        intro hd
        have hd' : (P.coeff 0).natAbs ∣ (P'.coeff 0).natAbs := by
          have := Int.natAbs_dvd_natAbs.2 hd; simpa using this
        have heq := (Nat.prime_dvd_prime_iff_eq hpr hpr').1 hd'
        rcases Int.natAbs_eq_natAbs_iff.1 heq with h | h
        · exact hne (by rw [hc', hc, ← h])
        · apply hpw hPS hP' hne.symm
          rw [hc, hc', h]
          exact ⟨-1, by simp⟩
  refine ⟨t, fun P hP => ?_, hmain⟩
  obtain ⟨q, hq, h1, -⟩ := hmain P hP
  intro h0
  rw [h0] at h1
  simp at h1

end Risch.TB.FQOps
