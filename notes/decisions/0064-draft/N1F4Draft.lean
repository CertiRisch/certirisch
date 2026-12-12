import Risch.S2b.Rad

/-!
# ADR 0064 §13: amendment F4 (the split's multiplier), the amended texts for sign-off

Compiles against branch `adr64-n12` (`lake env lean` from its worktree). The names carry a `4`
suffix here; on the branch they replace `SplitCertR`, `SplitCertR.check` and `radRoute`'s parts.

- **N1-D3 (amended, F4).** The certificate adds a multiplier `d` and witnesses `hs′`, `ks′`, with the
  same side conditions as `hs`, `ks` (denominators free of the dependent symbols). The run computes
  `N₀ := d − rels(hs′, ks′)` and checks that it is nonzero with coefficients free of the dependent
  symbols, and checks `d·top = Σ_e θ^e·f_e + rels(hs, ks)`. `rels` is one function shared by the
  check and the parts, so the `N₀` that is checked is the one that is divided by.
- **`radRoute`'s parts (C-D13's body, amended).** The parts run are `f_e / N₀` (`parts4`), not `f_e`.
- `d = 1` with `hs′ = 0`, `ks′ = 0` gives `N₀ = 1`, and the parts are §12's `f_e` (`f_e / 1`).
-/

namespace Risch.S2b.N1F4Draft

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.S2b

variable {m : ℕ}

/-- **N1-D3 (amended, F4). A split certificate** (witnesses only): the parts' numerators `fs`, the
relation cofactors `hs`, `ks`, the multiplier `d` and its relation cofactors `hs′`, `ks′`. -/
structure SplitCertR4 (m n : ℕ) where
  fs : List (LvlK (FQ m) n)
  hs : List (LvlK (FQ m) n)
  ks : List (LvlK (FQ m) n)
  d : LvlK (FQ m) n
  hs' : List (LvlK (FQ m) n)
  ks' : List (LvlK (FQ m) n)

/-- **N1-D3 (F4). The relation combination** `Σ_g (θ_g^{n_g} − w_g)·h_g + Σ_j (σ_j − Π θ^{cs}·w′_j)·k_j`,
with `θ_g`, `w_g`, `w′_j` computed by the run from the certificate `rc` and the ledger. -/
def rels4 {n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert)
    (hs ks : List (LvlK (FQ m) n)) : LvlK (FQ m) n :=
  let θ := fun (g : RadGen) => LvlK.cst n (g.mono σ Lg)
  let mono := fun (e : List ℕ) => ((rc.gens.zip e).map fun ge => θ ge.1 ^ ge.2).prod
  ((rc.gens.zip hs).map fun gh =>
      (θ gh.1 ^ gh.1.n - LvlK.cst n (freeMono σ Lg gh.1.ns)) * gh.2).sum +
    ((rc.ders.zip ks).map fun dk =>
      (LvlK.cst n (σ.getD dk.1.j 0) - mono dk.1.cs * LvlK.cst n (freeMono σ Lg dk.1.ms)) * dk.2).sum

/-- **N1-D3 (F4). `N₀`, computed by the run**: the multiplier without its relation terms. -/
def SplitCertR4.n0 {n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert)
    (sc : SplitCertR4 m n) : LvlK (FQ m) n :=
  sc.d - rels4 σ Lg rc sc.hs' sc.ks'

/-- **N1-D3 (F4). The parts the run decides**: `f_e / N₀`. -/
def SplitCertR4.parts {n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert)
    (sc : SplitCertR4 m n) : List (LvlK (FQ m) n) :=
  sc.fs.map (· / sc.n0 σ Lg rc)

/-- **N1-D3 (amended, A1 and F4). The run's check of a split** (`top`, the `θ_g`, the `w_g`, the
`w′_j` and `N₀` computed by the run). -/
def SplitCertR4.check (rep : FQRep) (k : ℕ) {n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (rc : RadCert) (top : LvlK (FQ m) n) (sc : SplitCertR4 m n) : Bool :=
  let θ := fun (g : RadGen) => LvlK.cst n (g.mono σ Lg)
  let mono := fun (e : List ℕ) => ((rc.gens.zip e).map fun ge => θ ge.1 ^ ge.2).prod
  let box := boxIdx (rc.gens.map (·.n))
  let side := fun (x : LvlK (FQ m) n) => (denCoeffs n x).all (depFree rep k rc.dep) &&
    (coeffsF n x).all (depDenFree rep k rc.dep)
  let n0 := sc.n0 σ Lg rc
  sc.fs.length == box.length && sc.hs.length == rc.gens.length && sc.ks.length == rc.ders.length &&
  sc.hs'.length == rc.gens.length && sc.ks'.length == rc.ders.length &&
  sc.fs.all (fun fi => (coeffsF n fi).all (depFree rep k rc.dep)) &&
  sc.hs.all side && sc.ks.all side && side sc.d && sc.hs'.all side && sc.ks'.all side &&
  (coeffsF n n0).all (depFree rep k rc.dep) && decide (n0 ≠ 0) &&
  decide (sc.d * top = ((box.zip sc.fs).map fun ef => mono ef.1 * ef.2).sum +
    rels4 σ Lg rc sc.hs sc.ks)

theorem sum_zip_zero {α R : Type*} [CommRing R] (F : α × R → R) (hF : ∀ a, F (a, 0) = 0) :
    ∀ l : List α, ((l.zip (l.map fun _ => (0 : R))).map F).sum = 0
  | [] => rfl
  | _ :: l => by rw [List.map_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, hF, sum_zip_zero F hF l, add_zero]

/-- §12's format is the case `d = 1` with zero cofactors `hs′`, `ks′`: `N₀ = 1`. -/
theorem n0_one {n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert)
    (fs hs ks : List (LvlK (FQ m) n)) :
    SplitCertR4.n0 σ Lg rc ⟨fs, hs, ks, 1, rc.gens.map fun _ => 0, rc.ders.map fun _ => 0⟩ = 1 := by
  simp only [SplitCertR4.n0, rels4]
  rw [sum_zip_zero _ (fun _ => mul_zero _), sum_zip_zero _ (fun _ => mul_zero _), add_zero, sub_zero]

/-- With `N₀ = 1` the parts are the `f_e`. -/
theorem parts_one {n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert)
    (fs hs ks : List (LvlK (FQ m) n)) :
    SplitCertR4.parts σ Lg rc ⟨fs, hs, ks, 1, rc.gens.map fun _ => 0, rc.ders.map fun _ => 0⟩ = fs := by
  simp only [SplitCertR4.parts, n0_one, div_one, List.map_id']

end Risch.S2b.N1F4Draft
