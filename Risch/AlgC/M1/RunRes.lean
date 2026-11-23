import Risch.AlgC.M1.RunRat
import Risch.AlgC.M1.OrdRedComplete
import Risch.AlgC.M1.TorB
import Risch.AlgC.M1.PrinThm
import Risch.AlgC.M1.Transfer
import Risch.AlgC.M1.ResDivSpec

/-!
# ADR 0054 stage M1g-a, G2: the run's prime, order and precision

Everything here is computed from the input (rule 9c):

* `gwOf f`: the Bézout pair of `f, f′` (CompPoly's normalized xgcd); `gwOf_bezout` under `superM1`;
* `primeRun`: the prime search `primeOfB` (M1-D24ᵇ) past `B`, at the least fuel that answers
  (`Nat.find`; it exists by M1-S23ᵇ `primeOfB_spec`), and `primeRun_spec`;
* `precN`, `supportN`: a support at a finite precision large enough for `checkPrinP` on given
  multiplicities (`precP_supportN`), with the same divisor (`wdivFun_fibreOfN`, amendment D).
-/

namespace Risch.AlgC.M1

open Risch Risch.GC Risch.GCInt Risch.G5 Polynomial CompPoly

/-- **G2.** The Bézout pair of `f` and `f′` (CompPoly's normalized xgcd). -/
def gwOf (f : PQ) : GoodW :=
  let bz := CPolynomial.normXgcd f (CPolynomial.derivative f) 0
  ⟨bz.2.1, bz.2.2⟩

/-- On G5's curves (`T` squarefree over `ℚ`), `gwOf T` is a Bézout pair. -/
lemma gwOf_bezout {C : Curve} (h : superM1 C = true) {T : PQ} (hT : superF C = some T) :
    (gwOf T).s * T + (gwOf T).t * CPolynomial.derivative T = 1 := by
  have hsq : sqfreeQ T = true := by
    unfold superM1 at h; simp only [hT, Bool.and_eq_true] at h; exact h.2
  have hb := CPolynomial.normXgcd_bezout T (CPolynomial.derivative T) 0
  simp only [CPolynomial.Bezout] at hb
  unfold sqfreeQ at hsq; rw [beq_iff_eq] at hsq
  exact hb.symm.trans hsq

/-- The prime search answers at some fuel (M1-S23ᵇ). -/
lemma primeOfB_exists {C : Curve} (h : superM1 C = true) {T : PQ} (hT : superF C = some T)
    {x₀ y₀ : ℚ} (hA : basePt C = some (x₀, y₀)) (B : ℕ) :
    ∃ fuel, (primeOfB C T (gwOf T) x₀ y₀ B fuel).isSome = true := by
  obtain ⟨fuel, p, hp⟩ := (primeOfB_spec C h T hT (gwOf T) (gwOf_bezout h hT) x₀ y₀ hA B).1
  exact ⟨fuel, by rw [hp]; rfl⟩

/-- **G2. The run's prime:** `primeOfB` past `B` at the least fuel that answers. -/
def primeRun (C : Curve) (T : PQ) (x₀ y₀ : ℚ) (B : ℕ)
    (hex : ∃ fuel, (primeOfB C T (gwOf T) x₀ y₀ B fuel).isSome = true) : ℕ :=
  (primeOfB C T (gwOf T) x₀ y₀ B (Nat.find hex)).get (Nat.find_spec hex)

/-- **G2. The run's prime is a D5 prime past `B`** (M1-S23ᵇ's second half). -/
theorem primeRun_spec {C : Curve} (h : superM1 C = true) {T : PQ} (hT : superF C = some T)
    {x₀ y₀ : ℚ} (hA : basePt C = some (x₀, y₀)) (B : ℕ)
    (hex : ∃ fuel, (primeOfB C T (gwOf T) x₀ y₀ B fuel).isSome = true) :
    B < primeRun C T x₀ y₀ B hex ∧ goodRed5 (primeRun C T x₀ y₀ B hex) C.n T (gwOf T) = true ∧
      pInt (primeRun C T x₀ y₀ B hex) x₀ = true ∧ pUnit (primeRun C T x₀ y₀ B hex) y₀ = true ∧
      ∀ d, 1 ≤ d → d ≤ supGenus C.n T.natDegree →
        ∃ L, leftInvP (primeRun C T x₀ y₀ B hex) L (taylorM C.n T x₀ y₀ d) d = true :=
  (primeOfB_spec C h T hT (gwOf T) (gwOf_bezout h hT) x₀ y₀ hA B).2 _ _ (Option.some_get _).symm

/-- A good prime is prime. -/
lemma prime_of_goodRed5 {p n : ℕ} {f : PQ} {w : GoodW} (h : goodRed5 p n f w = true) : p.Prime := by
  unfold goodRed5 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1

/-! ### The precision for `checkPrinP` -/

/-- The largest `|d|` among the finite multiplicities. -/
def maxAbsFin (m : Mults) : ℕ := (m.fin.flatten.map Int.natAbs).foldl max 0

/-- **G2. The finite precision** for multiplicities `m` on a curve with `n` sheets. -/
def precN (n : ℕ) (m : Mults) : ℕ := (n + 1) * (maxAbsFin m + 2)

/-- **G2. The support at precision `N′`** (amendment D's `fibreOfN` over the same `π`s). -/
def supportN (F : FactorDeliverable) (C : Curve) (s : WSupp) (N' : ℕ) : WSupp :=
  ⟨s.fins.map fun fw => fibreOfN F C fw.π N', s.inf⟩

lemma le_foldl_max_of_mem : ∀ (l : List ℕ) (a x : ℕ), x ∈ l → x ≤ l.foldl max a
  | [], _, _, h => absurd h (List.not_mem_nil)
  | y :: l, a, x, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_trans (le_max_right a x) (oLeFoldlMax l _)
    · exact le_foldl_max_of_mem l _ x h

lemma natAbs_le_maxAbsFin (m : Mults) (ds : List ℤ) (hds : ds ∈ m.fin) (d : ℤ) (hd : d ∈ ds) :
    d.natAbs ≤ maxAbsFin m :=
  le_foldl_max_of_mem _ 0 _ (List.mem_map.2 ⟨d, List.mem_flatten.2 ⟨ds, hds, hd⟩, rfl⟩)

/-- `clearExp` is at most `max |d| + 1`. -/
lemma clearExp_le_abs (fw : FibreW) (ds : List ℤ) (M : ℕ) (hM : ∀ d ∈ ds, d.natAbs ≤ M) :
    clearExp fw ds ≤ M + 1 := by
  unfold clearExp
  suffices h : ∀ (l : List ℕ) (a : ℕ), a ≤ M + 1 → (∀ x ∈ l, x ≤ M + 1) → l.foldl max a ≤ M + 1 by
    refine h _ 0 (Nat.zero_le _) fun x hx => ?_
    obtain ⟨wd, hwd, rfl⟩ := List.mem_map.1 hx
    have hd := hM wd.2 (List.of_mem_zip hwd).2
    rcases Nat.eq_zero_or_pos wd.1.e with he | he
    · simp [he]
    · have he' : (1 : ℤ) ≤ wd.1.e := by exact_mod_cast he
      have h1 : ((wd.1.e : ℤ) - 1 - wd.2) / (wd.1.e : ℤ) ≤ (M : ℤ) + 1 := by
        rw [Int.ediv_le_iff_le_mul (by omega)]
        have : -wd.2 ≤ (M : ℤ) := by have := Int.natAbs_neg wd.2; omega
        nlinarith
      omega
  intro l
  induction l with
  | nil => intro a ha _; exact ha
  | cons y l ih =>
    intro a ha hl
    rw [List.foldl_cons]
    exact ih _ (max_le ha (hl y (List.mem_cons_self))) fun x hx => hl x (List.mem_cons_of_mem _ hx)

/-- **G2. The precision suffices:** at `precN`, `precP` holds on the support rebuilt by
`supportN` (with `fibreInfOf` at infinity). -/
theorem precP_supportN (F : FactorDeliverable) (C : Curve) (h : superM1 C = true) (s : WSupp)
    (hinf : s.inf = fibreInfOf C) (m : Mults) :
    precP C (supportN F C s (precN C.n m)) m = true := by
  obtain ⟨T, -, -, hT, -, hn2, -⟩ := superM1_data h
  set M := maxAbsFin m with hM
  set N' := precN C.n m with hN'
  have hN2 : 2 ≤ N' := by
    rw [hN', precN]; nlinarith
  unfold precP
  rw [Bool.and_eq_true]
  constructor
  · unfold precPFin
    rw [List.all_eq_true]
    rintro ⟨fw', ds⟩ hfd
    have hds : ds ∈ m.fin := (List.of_mem_zip hfd).2
    have hfw' : fw' ∈ (supportN F C s N').fins := (List.of_mem_zip hfd).1
    obtain ⟨fw, -, rfl⟩ := List.mem_map.1 hfw'
    have hdM : ∀ d ∈ ds, d.natAbs ≤ M := fun d hd => natAbs_le_maxAbsFin m ds hds d hd
    have hcl := clearExp_le_abs (fibreOfN F C fw.π N') ds M hdM
    rw [List.all_eq_true]
    rintro ⟨w, d⟩ hwd
    have hw := (List.of_mem_zip hwd).1
    have hd := hdM d (List.of_mem_zip hwd).2
    obtain ⟨hlen, he⟩ := fibreOfN_prec F C h fw.π N' hN2 w hw
    simp only [decide_eq_true_eq]
    rw [hlen]
    set c := clearExp (fibreOfN F C fw.π N') ds
    have h1 : c * w.e ≤ (M + 1) * C.n := Nat.mul_le_mul hcl he
    have h2 : (M + 1) * C.n + C.n ≤ N' := by rw [hN', precN]; nlinarith
    refine ⟨?_, by nlinarith⟩
    have h3 : (d : ℤ) ≤ M := by have := Int.le_natAbs (a := d); omega
    have h4 : ((c * w.e : ℕ) : ℤ) ≤ ((M + 1) * C.n : ℕ) := by exact_mod_cast h1
    have h5 : (((M + 1) * C.n + C.n : ℕ) : ℤ) ≤ (N' : ℤ) := by exact_mod_cast h2
    have h6 : ((M : ℤ) + 1) * C.n + M + 1 ≤ (N' : ℤ) := by
      rw [hN', precN]; push_cast; nlinarith
    push_cast at h4 h5 ⊢
    nlinarith
  · unfold precPInf
    rw [show (supportN F C s N').inf = fibreInfOf C from hinf]
    simp only [fibreInfOf, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
    simp only [infData, hT, infN, List.length_map, List.length_range]
    have : C.n * C.infExp * (C.n - 1) ≤ C.n * C.n * C.infExp := by
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    omega

/-- `resDivOf`'s finite fibres are `fibreOf` over their own `π`. -/
lemma resDivOf_fib (F : FactorDeliverable) (inp : AlgInput) :
    ∀ fw ∈ (resDivOf F inp).2.1.fins, fw = fibreOf F inp.C fw.π := by
  intro fw hfw
  simp only [resDivOf, List.mem_map] at hfw
  obtain ⟨pe, -, rfl⟩ := hfw
  rw [fibreOf_π]

/-- `resDivOf`'s support at infinity is `fibreInfOf`. -/
lemma resDivOf_inf (F : FactorDeliverable) (inp : AlgInput) :
    (resDivOf F inp).2.1.inf = fibreInfOf inp.C := rfl

end Risch.AlgC.M1
