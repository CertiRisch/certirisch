import Risch.NumField.ServiceNF

/-!
# ADR 0058 part A, S1: ADR 0057 Appendix D.1's and D.6's texts, machine-checked

The texts S1 builds (ADR 0057 amendment D, signed off 2026-11-25; deferred to milestone 2 by the
lead, 2026-11-26), as signed. Pinning them keeps the declarations from drifting from the signed
texts.
- **D.1, `NF P`'s service (K0-R8, D-R9):** the bodies of `nfCoeffsMod`, `evalMod`, `derivMod`,
  `simpleRootMod`, `isDegOnePrime`, `vpNat` (its equations), `ratModM`, `nfCoeffsModM`,
  `henselRoot`, `nfK`, `nfScaled`, `nfAt`, and `degOnePrimeNF.find`; the statements **K0-R10**
  `nfAt_realizes` and **K0-P4** `exists_degOnePrimeNF`.
- **D.6, Schur:** **K0-P1** `exists_prime_gt_dvd_eval`, **K0-P2** `exists_prime_gt_root_mod_one`,
  **K0-P3** `exists_prime_gt_pow_root`.

Each statement copy is proved by the repository lemma, plus `type_of% copy = type_of% repo := rfl`
and `#same_binders copy repo` (as `Test/Adr57K03Statements.lean`); each body pin is `rfl`. Names are
qualified where the repository's namespaces need it (spelling only). Docstrings are not compared.
Negative control: `scripts/test_adr58as1_statements.py`.
-/

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"

set_option linter.unusedVariables false
set_option autoImplicit false

namespace Adr58AS1Check

open Risch.GC Risch.GC.K Risch.NumField CompPoly CompPoly.Extension Polynomial

section NF

variable (P : ExtensionParams ℚ) [Fact (Irreducible P.poly)]

/-! ## D.1: the bodies -/

example (p : ℕ) : nfCoeffsMod P p =
    (List.finRange P.d).map (fun i => ratRes p (P.lower.get i)) ++ [1] := rfl

example (p : ℕ) (cs : List (ZMod p)) (r : ZMod p) :
    evalMod p cs r = cs.foldr (fun c acc => c + r * acc) 0 := rfl

example (p : ℕ) (cs : List (ZMod p)) :
    derivMod p cs = (cs.drop 1).zipIdx.map fun (c, k) => ((k + 1 : ℕ) : ZMod p) * c := rfl

example (p : ℕ) : simpleRootMod P p =
    (List.range p).find? fun r : ℕ =>
      evalMod p (nfCoeffsMod P p) r == 0 && evalMod p (derivMod p (nfCoeffsMod P p)) r != 0 := rfl

example (n p : ℕ) : isDegOnePrime P n p =
    (decide p.Prime && p % max n 1 == 1 % max n 1 &&
      (List.finRange P.d).all (fun i => (P.lower.get i).den % p != 0) &&
      (simpleRootMod P p).isSome) := rfl

example (p n : ℕ) : vpNat p 0 n = 0 := rfl
example (p fuel n : ℕ) : vpNat p (fuel + 1) n =
    if 1 < p ∧ n ≠ 0 ∧ n % p = 0 then 1 + vpNat p fuel (n / p) else 0 := rfl

example (M : ℕ) (q : ℚ) : ratModM M q = (q.num : ZMod M) * ((q.den : ZMod M))⁻¹ := rfl

example (M : ℕ) : nfCoeffsModM P M =
    (List.finRange P.d).map (fun i => ratModM M (P.lower.get i)) ++ [1] := rfl

example (p k r : ℕ) : henselRoot P p k r =
    (List.range (k + 1)).foldl (fun ρ _ => ρ - evalMod _ (nfCoeffsModM P (p ^ (k + 1))) ρ *
      (evalMod _ (derivMod _ (nfCoeffsModM P (p ^ (k + 1)))) ρ)⁻¹) (r : ZMod _) := rfl

example (p : ℕ) (a : NF P) : nfK P p a =
    (List.finRange P.d).foldl (fun m i => max m (vpNat p (a.coord i).den (a.coord i).den)) 0 := rfl

example (p r : ℕ) (a : NF P) : nfScaled P p r a =
    ((List.finRange P.d).map fun i => ratModM (p ^ (nfK P p a + 1)) ((p : ℚ) ^ nfK P p a * a.coord i) *
      henselRoot P p (nfK P p a) r ^ (i : ℕ)).sum := rfl

example (p : ℕ) : nfAt P p =
    ⟨p, fun a => (nfScaled P p ((simpleRootMod P p).getD 0) a).val % p ^ nfK P p a == 0,
      fun a => (((nfScaled P p ((simpleRootMod P p).getD 0) a).val / p ^ nfK P p a : ℕ) : ZMod p)⟩ :=
  rfl

example (B n : ℕ) : (degOnePrimeNF P).find B n = nfAt P (Nat.find (exists_degOnePrimeNF P B n)) := rfl

end NF

/-! ## D.1: K0-R10, K0-P4 -/

/-- **K0-R10 (v2, review H-1).** -/
theorem nfAt_realizes (P : ExtensionParams ℚ) [Fact (Irreducible P.poly)] (n p : ℕ)
    (hp : isDegOnePrime P n p = true) [hpr : Fact p.Prime] :
    letI : Fact (nfAt P p).p.Prime := hpr
    ∃ σ : NF P →+* ℚ_[(nfAt P p).p], (nfAt P p).Realizes σ := by
  exact _root_.Risch.GC.K.nfAt_realizes P n p hp
example : type_of% @nfAt_realizes = type_of% @_root_.Risch.GC.K.nfAt_realizes := rfl
#same_binders nfAt_realizes _root_.Risch.GC.K.nfAt_realizes

/-- **K0-P4 (new).** -/
theorem exists_degOnePrimeNF (P : ExtensionParams ℚ) [Fact (Irreducible P.poly)] (B n : ℕ) :
    ∃ p, B < p ∧ isDegOnePrime P n p = true := by
  exact _root_.Risch.GC.K.exists_degOnePrimeNF P B n
example : type_of% @exists_degOnePrimeNF = type_of% @_root_.Risch.GC.K.exists_degOnePrimeNF := rfl
#same_binders exists_degOnePrimeNF _root_.Risch.GC.K.exists_degOnePrimeNF

/-! ## D.6: the Schur lemmas -/

theorem exists_prime_gt_dvd_eval (F : Polynomial ℤ) (hF : 0 < F.natDegree) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ m : ℤ, (p : ℤ) ∣ F.eval m := by
  exact _root_.Risch.NumField.Schur.exists_prime_gt_dvd_eval F hF B
example : type_of% @exists_prime_gt_dvd_eval =
    type_of% @_root_.Risch.NumField.Schur.exists_prime_gt_dvd_eval := rfl
#same_binders exists_prime_gt_dvd_eval _root_.Risch.NumField.Schur.exists_prime_gt_dvd_eval

theorem exists_prime_gt_root_mod_one (P : Polynomial ℤ) (hP : 0 < P.natDegree) (n : ℕ)
    (hn : 0 < n) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ p % n = 1 % n ∧
      ∃ r : ZMod p, (P.map (Int.castRingHom (ZMod p))).IsRoot r := by
  exact _root_.Risch.NumField.Schur.exists_prime_gt_root_mod_one P hP n hn B
example : type_of% @exists_prime_gt_root_mod_one =
    type_of% @_root_.Risch.NumField.Schur.exists_prime_gt_root_mod_one := rfl
#same_binders exists_prime_gt_root_mod_one _root_.Risch.NumField.Schur.exists_prime_gt_root_mod_one

theorem exists_prime_gt_pow_root (n : ℕ) (hn : 0 < n) (a : ℚ) (ha : a ≠ 0) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ p % n = 1 % n ∧ ¬ p ∣ n ∧ ¬ (p : ℤ) ∣ a.num ∧ ¬ p ∣ a.den ∧
      ∃ y : ZMod p, y ^ n * (a.den : ZMod p) = (a.num : ZMod p) := by
  exact _root_.Risch.NumField.Schur.exists_prime_gt_pow_root n hn a ha B
example : type_of% @exists_prime_gt_pow_root =
    type_of% @_root_.Risch.NumField.Schur.exists_prime_gt_pow_root := rfl
#same_binders exists_prime_gt_pow_root _root_.Risch.NumField.Schur.exists_prime_gt_pow_root

end Adr58AS1Check
