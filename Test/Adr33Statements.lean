import Risch

/-!
# ADR 0033's signed-off statements, machine-checked against the repository

The statements of ADR 0033 (signed off 2026-11-15, Appendix A) proved so far: S1
(`irreducible_of_checkIrrZ`) and its stage lemmas S1a (`exists_int_factor`), S1b
(`natDegree_mem_subSums`), S1c (`hensel_unique`), S1d (`isCoprime_of_map`), S1e (`mignotte_int`),
S1f (`eq_candidate`) and S1g (`remMonic_eq_zero_iff`), stage N1; S3a (`irreducible_of_checkIrrQZ`),
S3b (in-place form, `checkIrrQZ_none`) and S3c (`checkPlace_irr`), stage N3. Each copy is the
signed-off text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0023's, ADR 0025's
and ADR 0029's checks). If a repository statement drifts from its signed-off text, this file stops
compiling. Negative control: `scripts/test_adr33_statements.py`. Docstrings are not compared.

Differences from Appendix A's text (none changes a statement):
* S1c and S1d: Appendix A writes `{R : Type*} [CommRing R]` (S1c) and
  `{R S : Type*} [CommRing R] [CommRing S]` (S1d) as binders of the theorem; the repository
  declares them as section `variable`s, as here. The elaborated binders are the same (checked by
  `#same_binders`).
* S1d, S1e, S3a: line breaks only.
* S3a, S3c: the repository writes `CompPoly.CPolynomial.toPoly` (no `open CompPoly`), Appendix A
  `CPolynomial.toPoly` under `open CompPoly`; S3c is stated in `Risch.GC`, not in Appendix A's
  draft namespace `Risch.GC.Draft33` (the amendment is made in place).
* S3b: Appendix A states `checkPlace_base` (with `πZ = μZ = none`, the amended `checkPlace` equals
  `main`'s, `Risch.GC.checkPlace C B π w.base`) against a copy of `main`'s check in the draft
  namespace `Draft33`. Amended in place, that copy and `PlaceW.base` no longer exist; the
  repository's in-place form is `checkIrrQZ_none` (`checkIrrQZ g c none = checkIrrQ g c`), restated
  here. S3d (`checkFibre_base`) likewise has no repository counterpart (`checkFibre`'s text is
  unchanged).
* S2a–S2g (stage N2) are not in the repository yet and are not checked here.
-/

universe u v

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


namespace Adr33Check

open Polynomial CompPoly Risch.GC Risch.NumField

section N1

-- irreducible_of_checkIrrZ (S1): text of ADR 0033 Appendix A (signed off 2026-11-15)
theorem irreducible_of_checkIrrZ (m : PQ) (c : ZCert) (h : checkIrrZ m c = true) :
    Irreducible (CPolynomial.toPoly m) := by
  exact _root_.Risch.NumField.irreducible_of_checkIrrZ m c h

example : type_of% @irreducible_of_checkIrrZ =
    type_of% @_root_.Risch.NumField.irreducible_of_checkIrrZ := rfl
#same_binders irreducible_of_checkIrrZ _root_.Risch.NumField.irreducible_of_checkIrrZ

-- exists_int_factor (S1a): text of ADR 0033 Appendix A (signed off 2026-11-15)
theorem exists_int_factor (m : PQ) (D : ℕ) (hm : (CPolynomial.toPoly m).Monic) (hD : 1 ≤ D)
    (hint : (scaled m D).all (·.den == 1) = true)
    (hred : ¬ Irreducible (CPolynomial.toPoly m)) (h1 : 1 ≤ m.natDegree) :
    ∃ g h : ℤ[X], g.Monic ∧ h.Monic ∧ g * h = toPolyZ ((scaled m D).map (·.num)) ∧
      0 < g.natDegree ∧ 0 < h.natDegree := by
  exact _root_.Risch.NumField.exists_int_factor m D hm hD hint hred h1

example : type_of% @exists_int_factor = type_of% @_root_.Risch.NumField.exists_int_factor := rfl
#same_binders exists_int_factor _root_.Risch.NumField.exists_int_factor

-- natDegree_mem_subSums (S1b): text of ADR 0033 Appendix A (signed off 2026-11-15)
theorem natDegree_mem_subSums {fz : List ℤ} {c : ModFac} {ds : List ℕ}
    (h : checkModFac fz c = some ds) {g h' : ℤ[X]} (hg : g.Monic) (hh : h'.Monic)
    (hgh : g * h' = toPolyZ fz) : g.natDegree ∈ subSums ds := by
  exact _root_.Risch.NumField.natDegree_mem_subSums h hg hh hgh

example : type_of% @natDegree_mem_subSums =
    type_of% @_root_.Risch.NumField.natDegree_mem_subSums := rfl
#same_binders natDegree_mem_subSums _root_.Risch.NumField.natDegree_mem_subSums

section Unique
variable {R : Type*} [CommRing R]

-- hensel_unique (S1c): text of ADR 0033 Appendix A (signed off 2026-11-15); `R` as a section
-- variable, as in the repository
theorem hensel_unique {A A' B B' : R[X]} (hA : A.Monic) (hA' : A'.Monic)
    (hmul : A * B = A' * B') (hc1 : IsCoprime A' B) (hc2 : IsCoprime A B') : A = A' := by
  exact _root_.Risch.NumField.hensel_unique hA hA' hmul hc1 hc2

-- (`Type*`: both constants are universe-polymorphic, so compare them at the same universe)
example : type_of% @hensel_unique.{u} = type_of% @_root_.Risch.NumField.hensel_unique.{u} := rfl
#same_binders hensel_unique _root_.Risch.NumField.hensel_unique

end Unique

section Lift
variable {R S : Type*} [CommRing R] [CommRing S]

-- isCoprime_of_map (S1d): text of ADR 0033 Appendix A (signed off 2026-11-15); `R`, `S` as section
-- variables, as in the repository
theorem isCoprime_of_map (φ : R →+* S) (hsurj : Function.Surjective φ)
    (hker : ∀ x, φ x = 0 → IsNilpotent x) {a b : R} (h : IsCoprime (φ a) (φ b)) :
    IsCoprime a b := by
  exact _root_.Risch.NumField.isCoprime_of_map φ hsurj hker h

-- (`Type*`: compared at the same universes, as for S1c)
example : type_of% @isCoprime_of_map.{u, v} =
    type_of% @_root_.Risch.NumField.isCoprime_of_map.{u, v} := rfl
#same_binders isCoprime_of_map _root_.Risch.NumField.isCoprime_of_map

end Lift

-- mignotte_int (S1e): text of ADR 0033 Appendix A (signed off 2026-11-15)
theorem mignotte_int {f g h : ℤ[X]} (hh : h.Monic) (hgh : g * h = f) (i : ℕ) :
    ((g.coeff i : ℝ)) ^ 2 ≤ (g.natDegree.choose i : ℝ) ^ 2 * ∑ j ∈ f.support, ((f.coeff j : ℝ)) ^ 2 := by
  exact _root_.Risch.NumField.mignotte_int hh hgh i

example : type_of% @mignotte_int = type_of% @_root_.Risch.NumField.mignotte_int := rfl
#same_binders mignotte_int _root_.Risch.NumField.mignotte_int

open Classical in
-- eq_candidate (S1f): text of ADR 0033 Appendix A (signed off 2026-11-15)
theorem eq_candidate {fz : List ℤ} {n : ℕ} {allowed : List ℕ} {pc : ModFac} {k : ℕ}
    {lifts : List (List ℤ)} {ds : List ℕ} (hpc : checkModFac fz pc = some ds)
    (h : checkLift fz n allowed pc k lifts = true) (hn : n = (toPolyZ fz).natDegree)
    {g h' : ℤ[X]} (hg : g.Monic) (hh : h'.Monic) (hgh : g * h' = toPolyZ fz)
    (hdeg : 2 * g.natDegree ≤ n) :
    ∃ (S : List ℕ) (_ : S.Sublist (List.range lifts.length)) (_ : Fact (1 < pc.p ^ k)),
      toPolyZ (candidate (pc.p ^ k) (lifts.map (polyZ (pc.p ^ k))) S) = g ∧
      (S.map fun j => ((lifts.map (polyZ (pc.p ^ k))).map (·.natDegree)).getD j 0).sum =
        g.natDegree := by
  exact _root_.Risch.NumField.eq_candidate hpc h hn hg hh hgh hdeg

example : type_of% @eq_candidate = type_of% @_root_.Risch.NumField.eq_candidate := rfl
#same_binders eq_candidate _root_.Risch.NumField.eq_candidate

-- remMonic_eq_zero_iff (S1g): text of ADR 0033 Appendix A (signed off 2026-11-15)
theorem remMonic_eq_zero_iff (f g : List ℤ) (hg : g.getLast? = some 1) :
    (remMonic f g).all (· == 0) = true ↔ toPolyZ g ∣ toPolyZ f := by
  exact _root_.Risch.NumField.remMonic_eq_zero_iff f g hg

example : type_of% @remMonic_eq_zero_iff =
    type_of% @_root_.Risch.NumField.remMonic_eq_zero_iff := rfl
#same_binders remMonic_eq_zero_iff _root_.Risch.NumField.remMonic_eq_zero_iff

end N1

section N3

-- irreducible_of_checkIrrQZ (S3a): text of ADR 0033 Appendix A (signed off 2026-11-15)
theorem irreducible_of_checkIrrQZ (g : PQ) (c : IrrCert) (z : Option Risch.NumField.ZCert)
    (h : checkIrrQZ g c z = true) : Irreducible (CompPoly.CPolynomial.toPoly g) := by
  exact _root_.Risch.GC.irreducible_of_checkIrrQZ g c z h

example : type_of% @irreducible_of_checkIrrQZ =
    type_of% @_root_.Risch.GC.irreducible_of_checkIrrQZ := rfl
#same_binders irreducible_of_checkIrrQZ _root_.Risch.GC.irreducible_of_checkIrrQZ

-- checkIrrQZ_none (S3b, in-place form): the repository's form of ADR 0033 Appendix A's
-- `checkPlace_base` (signed off 2026-11-15; see the module docstring)
theorem checkIrrQZ_none (g : PQ) (c : IrrCert) : checkIrrQZ g c none = checkIrrQ g c := by
  exact _root_.Risch.GC.checkIrrQZ_none g c

example : type_of% @checkIrrQZ_none = type_of% @_root_.Risch.GC.checkIrrQZ_none := rfl
#same_binders checkIrrQZ_none _root_.Risch.GC.checkIrrQZ_none

-- checkPlace_irr (S3c): text of ADR 0033 Appendix A (signed off 2026-11-15), in `Risch.GC`
theorem checkPlace_irr (C : Curve) (B : OrderBasis) (π : PQ) (w : PlaceW)
    (h : checkPlace C B π w = true) :
    Irreducible (CompPoly.CPolynomial.toPoly π) ∧ Irreducible (CompPoly.CPolynomial.toPoly w.μ) := by
  exact _root_.Risch.GC.checkPlace_irr C B π w h

example : type_of% @checkPlace_irr = type_of% @_root_.Risch.GC.checkPlace_irr := rfl
#same_binders checkPlace_irr _root_.Risch.GC.checkPlace_irr

end N3

end Adr33Check
