import Risch.GC.Irreducible

/-!
# The least simple root mod `p`, fast (ADR 0058 part B, B4; the lead, 2026-12-01)

`simpleRootMod` (ADR 0057 Appendix D.1, signed) scans `0, 1, …, p − 1`: linear in `p`, and at the R-B
run's primes (`p` up to `4·10¹⁶`) it does not finish (B4's build note). `fastRoot` computes the same
answer from checked witnesses, and `fastRoot_eq` proves it equal to the scan, so `Service.lean`
replaces the scan by it with `@[csimp]` and no signed text changes.

* Untrusted: `czRoots`, Cantor–Zassenhaus splitting of `G = gcd(P, X^p − X)`.
* Checked: `P` monic; `a·P + b·W = ∏_{s ∈ S} (X − s)` with `W = (X^p mod P) − X`; `∏ (X − s)` divides
  `P`. Then the roots of `P` in `𝔽_p` are exactly `S`: a root `x` of `P` is a root of `W`
  (`x^p = x`), hence of the product; and every `s ∈ S` is a root of `P`. Otherwise `fastRoot` falls
  back to the scan, so `fastRoot_eq` holds for any output of `czRoots`.
-/

namespace Risch.NumField.RootFast

open Polynomial Risch.GC CompPoly

variable {p : ℕ}

/-- Horner's rule (`evalMod`'s body). -/
def horner (cs : List (ZMod p)) (r : ZMod p) : ZMod p := cs.foldr (fun c acc => c + r * acc) 0

/-- The scan (`simpleRootMod`'s body, generic in the two coefficient lists). -/
def scan (p : ℕ) (cs ds : List (ZMod p)) : Option ℕ :=
  (List.range p).find? fun r => horner cs (r : ZMod p) == 0 && horner ds (r : ZMod p) != 0

/-- The least `r < p` with `c r` is the least element of any list holding exactly those `r`. -/
theorem find_range_eq_min (c : ℕ → Bool) (T : List ℕ) (hT : ∀ r, r ∈ T ↔ r < p ∧ c r = true) :
    (List.range p).find? c = T.min? := by
  rcases h : T.min? with _ | m
  · rw [List.min?_eq_none_iff] at h
    subst h
    rw [List.find?_eq_none]
    intro x hx hc
    simpa using (hT x).2 ⟨List.mem_range.1 hx, hc⟩
  · obtain ⟨hm, hle⟩ := List.min?_eq_some_iff.1 h
    obtain ⟨hmp, hcm⟩ := (hT m).1 hm
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨hcm, m, by simpa using hmp, by simp, fun j hj => ?_⟩
    simp only [List.getElem_range, Bool.not_eq_true']
    by_contra hcj
    have := hle j ((hT j).2 ⟨by omega, by simpa using hcj⟩)
    omega

section Fast

variable [Fact p.Prime]

/-- A coefficient list (little-endian) as a computable polynomial. -/
def cpOf (cs : List (ZMod p)) : Poly (ZMod p) :=
  cs.foldr (fun c acc => CPolynomial.C c + CPolynomial.X * acc) 0

/-- `∏_{s ∈ S} (X − s)`. -/
def linProd (S : List (ZMod p)) : Poly (ZMod p) :=
  (S.map fun s => CPolynomial.X - CPolynomial.C s).prod

/-- **Untrusted.** Cantor–Zassenhaus: the roots of a monic `h` with distinct roots, all in `𝔽_p`
(splitting by `gcd(h, (X + a)^((p−1)/2) − 1)` for `a = 1, 2, …`). Its output is only a candidate:
`fastRoot` checks it. -/
def czRoots : ℕ → ℕ → Poly (ZMod p) → List (ZMod p)
  | 0, _, _ => []
  | fuel + 1, a, h =>
    if h.natDegree = 0 then []
    else if h.natDegree = 1 then [-(h.coeff 0) / h.coeff 1]
    else
      let w := powMod p h (CPolynomial.X + CPolynomial.C (a : ZMod p)) ((p - 1) / 2) - 1
      let g := (CPolynomial.normXgcd h w).1
      if 0 < g.natDegree ∧ g.natDegree < h.natDegree then
        czRoots fuel (a + 1) g ++ czRoots fuel (a + 1) (h.divByMonic g)
      else czRoots fuel (a + 1) h

/-- `W = (X^p mod P) − X`. -/
def frobW (P : Poly (ZMod p)) : Poly (ZMod p) := powMod p P CPolynomial.X p - CPolynomial.X

/-- **The checker.** `P = cpOf cs` monic, `a·P + b·W = ∏_{s ∈ S} (X − s)`, and the product divides `P`.
Then `S` holds exactly the roots of `P` in `𝔽_p` (`roots_iff`), whatever `S`, `a`, `b` are. -/
def rootCheck (cs S : List (ZMod p)) (a b : Poly (ZMod p)) : Bool :=
  (cpOf cs).monic && (a * cpOf cs + b * frobW (cpOf cs) == linProd S) &&
    (linProd S * (cpOf cs).divByMonic (linProd S) == cpOf cs)

/-- The witnesses (untrusted): the Bézout pair of `P`, `W` and `czRoots` on their gcd. -/
def rootWit (cs : List (ZMod p)) : List (ZMod p) × Poly (ZMod p) × Poly (ZMod p) :=
  let b := CPolynomial.normXgcd (cpOf cs) (frobW (cpOf cs))
  (czRoots (40 * (b.1.natDegree + 1)) 1 b.1, b.2.1, b.2.2)

/-- **The fast scan**: the least simple root from checked witnesses, the scan otherwise. -/
def fastRoot (cs ds : List (ZMod p)) : Option ℕ :=
  let w := rootWit cs
  if rootCheck cs w.1 w.2.1 w.2.2 then ((w.1.filter fun x => horner ds x != 0).map ZMod.val).min?
  else scan p cs ds

theorem eval_cpOf (cs : List (ZMod p)) (x : ZMod p) :
    (CPolynomial.toPoly (cpOf cs)).eval x = horner cs x := by
  induction cs with
  | nil => simp [cpOf, horner]
  | cons c cs ih =>
    simp only [cpOf, List.foldr_cons] at ih ⊢
    rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, CPolynomial.X_toPoly]
    simp [ih, horner]

theorem eval_linProd (S : List (ZMod p)) (x : ZMod p) :
    (CPolynomial.toPoly (linProd S)).eval x = 0 ↔ x ∈ S := by
  induction S with
  | nil => simp [linProd, CPolynomial.toPoly_one]
  | cons s S ih =>
    simp only [linProd, List.map_cons, List.prod_cons] at ih ⊢
    rw [CPolynomial.toPoly_mul, eval_mul, mul_eq_zero, ih, CPolynomial.toPoly_sub,
      CPolynomial.C_toPoly, CPolynomial.X_toPoly]
    simp [sub_eq_zero]

/-- Under the checks, `S` is exactly the set of roots of `P` in `𝔽_p`. -/
theorem roots_iff (cs : List (ZMod p)) (S : List (ZMod p)) (a b : Poly (ZMod p))
    (hc : rootCheck cs S a b = true) (x : ZMod p) : horner cs x = 0 ↔ x ∈ S := by
  simp only [rootCheck, frobW, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hm, hB⟩, hD⟩ := hc
  replace hm := (CPolynomial.monic_toPoly_iff _).1 hm
  rw [← eval_cpOf, ← eval_linProd]
  constructor
  · intro hx
    have hW : (CPolynomial.toPoly (powMod p (cpOf cs) CPolynomial.X p - CPolynomial.X)).eval x = 0 := by
      rw [CPolynomial.toPoly_sub, toPoly_powMod p _ _ hm, CPolynomial.X_toPoly, eval_sub, eval_X]
      have hdm := EuclideanDomain.div_add_mod (X ^ p : (ZMod p)[X]) (CPolynomial.toPoly (cpOf cs))
      have he := congrArg (eval x) hdm
      rw [eval_add, eval_mul, hx, zero_mul, zero_add, eval_pow, eval_X, ZMod.pow_card] at he
      rw [he, sub_self]
    have := congrArg (fun q => (CPolynomial.toPoly q).eval x) hB
    simp only [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, eval_add, eval_mul, hx, hW,
      mul_zero, add_zero] at this
    exact this.symm
  · intro hx
    have := congrArg (fun q => (CPolynomial.toPoly q).eval x) hD
    simp only [CPolynomial.toPoly_mul, eval_mul, hx, zero_mul] at this
    exact this.symm

/-- **`fastRoot` is the scan.** -/
theorem fastRoot_eq (cs ds : List (ZMod p)) : fastRoot cs ds = scan p cs ds := by
  unfold fastRoot
  simp only
  split_ifs with hc
  · have key := roots_iff cs _ _ _ hc
    unfold scan
    symm
    apply find_range_eq_min
    intro r
    simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨x, ⟨hxS, hxd⟩, rfl⟩
      refine ⟨ZMod.val_lt x, ?_, ?_⟩ <;> rw [ZMod.natCast_zmod_val]
      · exact (key x).2 hxS
      · exact hxd
    · rintro ⟨hr, hc, hd⟩
      exact ⟨(r : ZMod p), ⟨(key _).1 hc, hd⟩, ZMod.val_cast_of_lt hr⟩
  · rfl

/-- Whether the list's polynomial has a root in `𝔽_p`, by the scan. -/
def anyScan (p : ℕ) (cs : List (ZMod p)) : Bool :=
  (List.range p).any fun r => horner cs (r : ZMod p) == 0

/-- **The fast root test**: from the same checked witnesses as `fastRoot`, the scan otherwise. -/
def fastAnyRoot (cs : List (ZMod p)) : Bool :=
  let w := rootWit cs
  if rootCheck cs w.1 w.2.1 w.2.2 then !w.1.isEmpty else anyScan p cs

theorem fastAnyRoot_eq (cs : List (ZMod p)) : fastAnyRoot cs = anyScan p cs := by
  unfold fastAnyRoot
  simp only
  split_ifs with hc
  · have key := roots_iff cs _ _ _ hc
    unfold anyScan
    rw [Bool.eq_iff_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.any_eq_true]
    constructor
    · intro hne
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      exact ⟨x.val, List.mem_range.2 (ZMod.val_lt x), by
        rw [ZMod.natCast_zmod_val, beq_iff_eq]; exact (key x).2 hx⟩
    · rintro ⟨r, -, hr⟩ hnil
      rw [beq_iff_eq, key, hnil] at hr
      simp at hr
  · rfl

end Fast

theorem horner_monomial (c y : ZMod p) (k : ℕ) :
    horner (c :: (List.replicate k 0 ++ [1])) y = c + y ^ (k + 1) := by
  have h : ∀ k, horner (List.replicate k 0 ++ [1]) y = y ^ k := by
    intro k
    induction k with
    | zero => simp [horner]
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, horner, List.foldr_cons] at ih ⊢
      rw [ih, zero_add, pow_succ, mul_comm]
  simp only [horner, List.foldr_cons] at h ⊢
  rw [h, pow_succ, mul_comm]

/-- `fastRoot` at a prime, the scan otherwise. -/
def fastAny (p : ℕ) (cs ds : List (ZMod p)) : Option ℕ :=
  if hp : p.Prime then haveI : Fact p.Prime := ⟨hp⟩; fastRoot cs ds else scan p cs ds

theorem fastAny_eq (p : ℕ) (cs ds : List (ZMod p)) : fastAny p cs ds = scan p cs ds := by
  unfold fastAny
  split_ifs with hp
  · have : Fact p.Prime := ⟨hp⟩; exact fastRoot_eq cs ds
  · rfl

end Risch.NumField.RootFast
