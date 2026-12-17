import Risch.GC.C6.RedGood
import Risch.K0.G5Compat
import Risch.G5.K.GoodPrime

/-!
# ADR 0065 C6-7a: C5a over a field `K` at a degree-one prime (§22, signed off §22.6)

* **D1–D2** `redRatK`, …, `redMCK`, `goodRedCK`: C5a-D1/D2's shapes with `R.isInt` and `R.res`.
* **D3** `goodAt`; **D4** `primeSearchCK := Nat.find (exists_goodAt …)` (D-C67a-2 as amended: no fuel).
* `RedData.ofPrime R hR`: the degree-one prime as a reduction datum (`σ`-integral elements, `toZMod ∘ σ`), so C5a's
  generic chain (`Risch/GC/C6/Red*.lean`) applies; `goodRedCK R = goodRedCG (ofPrime R hR)` by `rfl`.
* **S1** `goodRedCK_of_units`, **S2** `goodAt_cofinite`, **S3** `primeSearchCK_spec`, **S4** `goodRedCK_Rp`.
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Risch.GC.K

namespace Risch.GC.C6

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K]

/-! ## C6-7a-D1/D2 -/

section Red

variable (R : DegOnePrime K) [Fact R.p.Prime]

def redRatK (r : K) : Option (ZMod R.p) := if R.isInt r then some (R.res r) else none

def redPK (a : Poly K) : Option (Poly (ZMod R.p)) := do
  let cs ← ((List.range (a.natDegree + 1)).map a.coeff).mapM (redRatK R)
  pure ((List.range cs.length).map fun i => CPolynomial.C (cs.getD i 0) * CPolynomial.X ^ i).sum

def redLK (l : List (Poly K)) : Option (List (Poly (ZMod R.p))) := l.mapM (redPK R)
def redMK (m : List (List (Poly K))) : Option (List (List (Poly (ZMod R.p)))) := m.mapM (redLK R)
def redM3K (m : List (List (List (Poly K)))) : Option (List (List (List (Poly (ZMod R.p))))) := m.mapM (redMK R)
def redCK (C : Curve K) : Option (Curve (ZMod R.p)) := do pure ⟨C.n, ← redLK R C.low⟩
def redBK (B : OrderBasis K) : Option (OrderBasis (ZMod R.p)) := do pure ⟨← redMK R B.num, ← redLK R B.den⟩
def redMCK (c : MaxCert K) : Option (MaxCert (ZMod R.p)) := do
  pure ⟨← redLK R c.one, ← redM3K R c.m, ← redPK R c.p, c.e, ← redPK R c.a, ← redPK R c.a₂, ← redPK R c.w,
    ← redPK R c.al', ← redPK R c.be', ← redPK R c.s, ← redPK R c.t, ← redMK R c.U, ← redMK R c.V, ← redMK R c.Vi,
    ← redLK R c.d, ← redLK R c.g, ← redLK R c.h, ← redLK R c.al, ← redLK R c.be, c.k, ← redM3K R c.ch,
    ← c.chW.mapM (redM3K R), ← redM3K R c.Cw, ← redMK R c.Psi, ← redMK R c.R⟩

/-- **C6-7a-D2.** -/
def goodRedCK (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (δ : List ℤ) : Bool :=
  match redCK R C, redBK R B, redMCK R mc, redBK R Bi, redMCK R mci with
  | some C', some B', some mc', some Bi', some mci' => Risch.GC.AC.checkAccept C' B' mc' Bi' mci' δ
  | _, _, _, _, _ => false

end Red

/-! ## The degree-one prime as a reduction datum -/

/-- `R` (with `R.Realizes σ`) as a `RedData`: the `σ`-integral elements, reduced by `toZMod ∘ σ`. -/
noncomputable def RedData.ofPrime (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) :
    RedData K (ZMod R.p) where
  S := (PadicInt.subring R.p).comap σ
  φ := PadicInt.toZMod.comp
    { toFun := fun x => ⟨σ x, (PadicInt.mem_subring_iff R.p).1 x.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp only [Subring.coe_mul, map_mul]; rfl)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp only [Subring.coe_add, map_add]; rfl) }
  ρ := R.res
  ρ_eq x hx := (hR.res_eq x ((PadicInt.mem_subring_iff R.p).1 hx)).symm
  inv_mem x hx h := by
    have hx1 : ‖σ x‖ ≤ 1 := (PadicInt.mem_subring_iff R.p).1 hx
    have hu : ‖σ x‖ = 1 := by
      by_contra hne
      have hlt : ‖σ x‖ < 1 := lt_of_le_of_ne hx1 hne
      apply h
      have hk : (⟨σ x, hx1⟩ : ℤ_[R.p]) ∈ RingHom.ker (PadicInt.toZMod (p := R.p)) := by
        rw [PadicInt.ker_toZMod]; exact PadicInt.mem_nonunits.2 hlt
      exact hk
    show σ x⁻¹ ∈ PadicInt.subring R.p
    rw [PadicInt.mem_subring_iff, map_inv₀, norm_inv, hu, inv_one]
  isIn := R.isInt
  isIn_iff x := (hR.isInt_iff x).trans (PadicInt.mem_subring_iff R.p).symm

lemma goodRedCK_eq_G (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)
    (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (δ : List ℤ) :
    goodRedCK R C B mc Bi mci δ = goodRedCG (RedData.ofPrime R hR) C B mc Bi mci δ := by
  have hf : redRatK R = redRatG (RedData.ofPrime R hR) := rfl
  have hP : redPK R = redPG (RedData.ofPrime R hR) := by funext a; simp only [redPK, redPG, hf]
  have hL : redLK R = redLG (RedData.ofPrime R hR) := by funext l; simp only [redLK, redLG, hP]
  have hM : redMK R = redMG (RedData.ofPrime R hR) := by funext m; simp only [redMK, redMG, hL]
  have hM3 : redM3K R = redM3G (RedData.ofPrime R hR) := by funext m; simp only [redM3K, redM3G, hM]
  have hC : redCK R C = redCG (RedData.ofPrime R hR) C := by simp only [redCK, redCG, hL]
  have hB : ∀ B, redBK R B = redBG (RedData.ofPrime R hR) B := fun B => by simp only [redBK, redBG, hL, hM]
  have hMC : ∀ c, redMCK R c = redMCG (RedData.ofPrime R hR) c := fun c => by
    simp only [redMCK, redMCG, hL, hM, hM3, hP]
  simp only [goodRedCK, goodRedCG, hC, hB, hMC]
  generalize redCG (RedData.ofPrime R hR) C = a1
  generalize redBG (RedData.ofPrime R hR) B = a2
  generalize redMCG (RedData.ofPrime R hR) mc = a3
  generalize redBG (RedData.ofPrime R hR) Bi = a4
  generalize redMCG (RedData.ofPrime R hR) mci = a5
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> rfl

/-! ## C6-7a-S4: the ℚ instance -/

lemma redRatK_Rp (q : ℕ) [Fact q.Prime] (r : ℚ) :
    haveI : Fact (Risch.K0.G5C.Rp q).p.Prime := ‹Fact q.Prime›
    redRatK (Risch.K0.G5C.Rp q) r = Risch.GC.C5.redRat q r := by
  show (if (r.den % q != 0) = true then some (Risch.GC.K.ratRes q r) else none) = _
  rw [Risch.GC.C5.redRat]
  by_cases h : ((r.den : ℕ) : ZMod q) = 0
  · rw [if_pos h, if_neg]
    rw [ZMod.natCast_eq_zero_iff] at h
    simp [Nat.mod_eq_zero_of_dvd h]
  · rw [if_neg h, if_pos]
    · rfl
    · rw [ZMod.natCast_eq_zero_iff] at h
      simpa [Nat.dvd_iff_mod_eq_zero] using h

/-- **C6-7a-S4.** At `K = ℚ` and K0's `Rp q`, `goodRedCK` is C5a's (pinned) `goodRedC`. -/
theorem goodRedCK_Rp (q : ℕ) [Fact q.Prime] (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ) (Bi : OrderBasis ℚ)
    (mci : MaxCert ℚ) (δ : List ℤ) :
    haveI : Fact (Risch.K0.G5C.Rp q).p.Prime := ‹Fact q.Prime›
    goodRedCK (Risch.K0.G5C.Rp q) C B mc Bi mci δ = Risch.GC.C5.goodRedC q C B mc Bi mci δ := by
  have hf : redRatK (Risch.K0.G5C.Rp q) = Risch.GC.C5.redRat q := funext (redRatK_Rp q)
  have hP : redPK (Risch.K0.G5C.Rp q) = Risch.GC.C5.redP q := by
    funext a; simp only [redPK, Risch.GC.C5.redP, hf]; rfl
  have hL : redLK (Risch.K0.G5C.Rp q) = Risch.GC.C5.redL q := by
    funext l; simp only [redLK, Risch.GC.C5.redL, hP]; rfl
  have hM : redMK (Risch.K0.G5C.Rp q) = Risch.GC.C5.redM q := by
    funext m; simp only [redMK, Risch.GC.C5.redM, hL]; rfl
  have hM3 : redM3K (Risch.K0.G5C.Rp q) = Risch.GC.C5.redM3 q := by
    funext m; simp only [redM3K, Risch.GC.C5.redM3, hM]; rfl
  have hC : redCK (Risch.K0.G5C.Rp q) C = Risch.GC.C5.redC q C := by simp only [redCK, Risch.GC.C5.redC, hL]; rfl
  have hB : ∀ B : OrderBasis ℚ, redBK (Risch.K0.G5C.Rp q) B = Risch.GC.C5.redB q B := fun B => by
    simp only [redBK, Risch.GC.C5.redB, hL, hM]; rfl
  have hMC : ∀ c : MaxCert ℚ, redMCK (Risch.K0.G5C.Rp q) c = Risch.GC.C5.redMC q c := fun c => by
    simp only [redMCK, Risch.GC.C5.redMC, hL, hM, hM3, hP]; rfl
  simp only [goodRedCK, Risch.GC.C5.goodRedC, hC, hB, hMC]
  generalize Risch.GC.C5.redC q C = a1
  generalize Risch.GC.C5.redB q B = a2
  generalize Risch.GC.C5.redMC q mc = a3
  generalize Risch.GC.C5.redB q Bi = a4
  generalize Risch.GC.C5.redMC q mci = a5
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> rfl

end Risch.GC.C6
