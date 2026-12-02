import Risch.Roots.FQ.Lift

/-!
# ADR 0059 stage 59-F2 (second part): `ofMQ` reconstructs an integer polynomial (R-S12)

If `Φ p` is the cast of `z ∈ ℤ[c]`, every coefficient of `p` is an integer, so `ofMQ p` succeeds,
and its value is `Σ zₘ·cᵐ = z` (`ofMQ_spec`). R-S12 (`ofMQ_toMQ`) is the case `z = denK x`.
-/

set_option autoImplicit false

namespace Risch.Roots

open CompPoly Risch.FF Risch.FF.FQ

section FQ
variable {k : ℕ}

theorem denK_pmul (a b : PolyK k) : denK k (FQpair.pmul a b).val = denK k a.val * denK k b.val :=
  denK_mul _ _
theorem denK_padd (a b : PolyK k) : denK k (FQpair.padd a b).val = denK k a.val + denK k b.val :=
  denK_add _ _
theorem denK_pone : denK k (FQpair.pone : PolyK k).val = 1 := by
  rw [FQpair.pone, denK_c, map_one]
theorem denK_pzero : denK k (FQpair.pzero : PolyK k).val = 0 := by
  rw [FQpair.pzero, denK_c, map_zero]
theorem denK_pconst (z : ℤ) : denK k (pconst z : PolyK k).val = MvPolynomial.C z := denK_c z
theorem denK_ppow (a : PolyK k) : ∀ e, denK k (ppow a e).val = denK k a.val ^ e
  | 0 => by rw [ppow, denK_pone, pow_zero]
  | e + 1 => by rw [ppow, denK_pmul, denK_ppow a e, pow_succ, mul_comm]
theorem denK_pvar (i : Fin (k + 1)) : denK k (pvar i).val = MvPolynomial.X i := by
  rw [denK_eq]
  simp [pvar, SP.den, SP.den.denT, σK, i.isLt]

/-- The monomial built by `ofMQ`. -/
def monoP (m : CPoly.CMvMonomial (k + 1)) : PolyK k :=
  (List.finRange (k + 1)).foldl (fun t i => FQpair.pmul t (ppow (pvar i) (m.get i))) FQpair.pone

theorem denK_monoP (m : CPoly.CMvMonomial (k + 1)) :
    denK k (monoP m).val = MvPolynomial.monomial (CPoly.CMvMonomial.toFinsupp m) 1 := by
  have h : ∀ (L : List (Fin (k + 1))) (t : PolyK k),
      denK k (L.foldl (fun t i => FQpair.pmul t (ppow (pvar i) (m.get i))) t).val =
        denK k t.val * (L.map fun i => MvPolynomial.X i ^ m.get i).prod := by
    intro L
    induction L with
    | nil => intro t; simp
    | cons i L ih =>
      intro t
      rw [List.foldl_cons, ih, denK_pmul, denK_ppow, denK_pvar, List.map_cons, List.prod_cons,
        mul_assoc]
  rw [monoP, h, denK_pone, one_mul, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_def]
  rfl

/-- `ofMQ`'s step. -/
def ofMQStep (p : MQ k) (acc : PolyK k) (m : CPoly.CMvMonomial (k + 1)) : Option (PolyK k) :=
  let q := p.coeff m
  if q.den = 1 then some (FQpair.padd acc (FQpair.pmul (pconst q.num) (monoP m))) else none

theorem ofMQ_eq (p : MQ k) : ofMQ p = p.monomials.foldlM (ofMQStep p) FQpair.pzero := rfl

theorem ofMQ_fold (p : MQ k) : ∀ (L : List (CPoly.CMvMonomial (k + 1))) (acc : PolyK k),
    (∀ m ∈ L, (p.coeff m).den = 1) →
    ∃ y, L.foldlM (ofMQStep p) acc = some y ∧
      denK k y.val = denK k acc.val + (L.map fun m =>
        MvPolynomial.monomial (CPoly.CMvMonomial.toFinsupp m) ((p.coeff m).num)).sum
  | [], acc, _ => ⟨acc, rfl, by simp⟩
  | m :: L, acc, h => by
    have hm := h m List.mem_cons_self
    obtain ⟨y, hy, hyv⟩ := ofMQ_fold p L (FQpair.padd acc (FQpair.pmul (pconst (p.coeff m).num)
      (monoP m))) fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    refine ⟨y, ?_, ?_⟩
    · rw [List.foldlM_cons]
      simp only [ofMQStep, hm, if_true]
      exact hy
    · rw [hyv, denK_padd, denK_pmul, denK_pconst, denK_monoP, List.map_cons, List.sum_cons,
        MvPolynomial.C_mul_monomial, mul_one]
      ring

/-- **`ofMQ` reconstructs an integer polynomial.** -/
theorem ofMQ_spec (p : MQ k) (z : MvPolynomial (Fin (k + 1)) ℤ) (h : Φ k p = ZQ k z) :
    ∃ y, ofMQ p = some y ∧ denK k y.val = z := by
  have hc : ∀ d, p.coeff (CPoly.CMvMonomial.ofFinsupp d) = (z.coeff d : ℚ) := fun d => by
    rw [← coeff_Φ, h, MvPolynomial.coeff_map]; rfl
  have hint : ∀ m ∈ p.monomials, (p.coeff m).den = 1 := fun m _ => by
    rw [← CPoly.CMvMonomial.ofFinsupp_toFinsupp (m := m), hc]; exact Rat.den_intCast _
  obtain ⟨y, hy, hyv⟩ := ofMQ_fold p p.monomials FQpair.pzero hint
  refine ⟨y, hy, ?_⟩
  rw [hyv, denK_pzero, zero_add]
  have hnum : ∀ m, (p.coeff m).num = z.coeff (CPoly.CMvMonomial.toFinsupp m) := fun m => by
    rw [← CPoly.CMvMonomial.ofFinsupp_toFinsupp (m := m), hc, CPoly.CMvMonomial.toFinsupp_ofFinsupp,
      Rat.num_intCast]
  simp only [hnum]
  have hnd : (p.monomials.map CPoly.CMvMonomial.toFinsupp).Nodup :=
    (Std.ExtTreeMap.nodup_keys).map CPoly.CMvMonomial.injective_toFinsupp
  rw [show (fun m : CPoly.CMvMonomial (k + 1) =>
      MvPolynomial.monomial m.toFinsupp (z.coeff m.toFinsupp)) =
      (fun d => MvPolynomial.monomial d (z.coeff d)) ∘ CPoly.CMvMonomial.toFinsupp from rfl,
    ← List.map_map, ← List.sum_toFinset _ hnd]
  conv_rhs => rw [z.as_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  rw [MvPolynomial.mem_support_iff, ← CPoly.CMvPolynomial.support, CPoly.CMvPolynomial.support_def,
    hc, Int.cast_ne_zero]

/-- **R-S12 (the representation round trip).** -/
theorem ofMQ_toMQ (x : PolyK k) :
    ∃ y, ofMQ (toMQ k x.val) = some y ∧ denK k y.val = denK k x.val :=
  ofMQ_spec _ _ (toMQ_spec x.val)

end FQ

end Risch.Roots
