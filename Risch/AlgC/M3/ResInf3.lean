import Risch.AlgC.M1.ResInf
import Risch.AlgC.M3.NonWeier3

/-!
# ADR 0060 stage S3: no residue at infinity off the components `y^{e·m}` (towards M3-S4)

On K1 (`g = gcd(n, d)`, `e = n/g`), `n ∣ k·d ↔ e ∣ k`, so milestone 1's `res_inf_y` argument
(`res_inf_y_of`, generalized in place: subtract a twisted derivative, count orders) shows that
`a(x)·yᵏ dx` has no residue at a place over `∞` unless `e ∣ k`. **Cyclic-specific** (the twisted
derivative reads `yⁿ = T`).
-/

namespace Risch.AlgC.M3

open CompPoly Polynomial Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5
open scoped Differential

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `[L : Ck⟮x⟯] = n` on K1. -/
theorem _root_.Risch.AlgC.AlgReal.deg3 (R : AlgReal inp Ck L) (hS : kumSqf inp.C = true) :
    Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n :=
  R.deg_of (fK_irreducible3 R hS)

/-- `n ∣ k·d ↔ (n/gcd(n, d)) ∣ k`. -/
lemma dvd_mul_iff_div_gcd {n d k : ℕ} (hn : 0 < n) :
    n ∣ k * d ↔ n / Nat.gcd n d ∣ k := by
  have hg : 0 < Nat.gcd n d := Nat.gcd_pos_of_pos_left _ hn
  obtain ⟨n', hn'⟩ := Nat.gcd_dvd_left n d
  obtain ⟨d', hd'⟩ := Nat.gcd_dvd_right n d
  have hcop : Nat.Coprime n' d' := by
    have := Nat.coprime_div_gcd_div_gcd (m := n) (n := d) hg
    rwa [Nat.div_eq_of_eq_mul_right hg hn', Nat.div_eq_of_eq_mul_right hg hd'] at this
  set g := Nat.gcd n d
  rw [Nat.div_eq_of_eq_mul_right hg hn']
  conv_lhs => rw [hn', hd', show k * (g * d') = g * (k * d') by ring]
  rw [Nat.mul_dvd_mul_iff_left hg]
  exact hcop.dvd_mul_right

/-- **No residue at infinity off `y^{e·m}`** on K1: at a place with `ord x = −e' < 0`, `a(x)·yᵏ dx`
(`1 ≤ k < n`, `e ∤ k`) has residue `0`. Cyclic-specific. -/
theorem res_inf_y3 (hS : kumSqf inp.C = true) (R : AlgReal inp Ck L) (p : DPlace Ck L)
    {e' : ℤ} (he : 0 < e') (hx : (p.φ R.x).orderTop = ((-e' : ℤ) : WithTop ℤ)) {T : PQ}
    (hT : superF inp.C = some T) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < inp.C.n)
    (hek : ¬ inp.C.n / Nat.gcd inp.C.n T.natDegree ∣ k) (a : RatFunc Ck) :
    p.res ((R.toGd (R.deg3 hS)).ψ a * R.y ^ k) = 0 := by
  have : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hS hT
  exact res_inf_y_of hT (by omega) R (R.deg3 hS) p he hx hk1 hkn
    (fun h => hek ((dvd_mul_iff_div_gcd (by omega)).1 h)) a

end Risch.AlgC.M3
