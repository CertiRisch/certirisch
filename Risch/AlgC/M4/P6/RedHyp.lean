import Risch.AlgC.M4.P6.OrdSoundMainP

/-!
# ADR 0062 P6-D14 `RedHypP` (signed off 2026-12-11, §2.27.23–24): the reduction hypotheses of P6-S4/S5

`RedHypP R σ₀ C s` packages what the order search needs of the prime `R` (through `σ₀`), the curve and the support.
For each field, §2.27.24 records why it holds at all but finitely many primes and what computed data decides it.

- `intF`: `F` is `p`-integral; `good`: `F̄` is smooth (projectively); `topSep`: `F̄_n(1, ·)` is separable;
- `hint`, `hintInf`, `piInt`: the witnesses' and fibres' polynomials are `p`-integral; `piSep`: `Π π̄` is separable;
- `ok`: at each finite witness `w` and each root `t` of `μ̄_w`, the point `(ᾱ(t), ȳ(t))` satisfies `PtCondP` with
  `e_w`: it is on `F̄`, `F̄_y ≠ 0` if `e_w = 1`, `F̄_y = 0` and `F̄_x ≠ 0` otherwise, and its multiplicity in
  `F̄(ᾱ(t), ·)` is at most `e_w`;
- `okInf`: at each witness at infinity, `e_w = 1` and `PtCondP` on `F̄* = Fst n F̄` with `e = 1`.

`ordRedP_sound` is P6-S4 on `RedHypP` (`ordRedP_sound_raw` through `hokP_of`, `hokInfP_of`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
  Risch.AlgC.M4
open Risch.AlgC.M1 (PF oRedP oEv)

/-- **P6-D14 (point conditions).** At `(x, y)`: on `G`; `G_y ≠ 0` if `e = 1`; `G_y = 0` and `G_x ≠ 0` otherwise;
multiplicity of `y` in `G(x, ·)` at most `e`. -/
def PtCondP {L : Type} [Field L] (G : L[X][X]) (e : ℕ) (x y : L) : Prop :=
  evalAt G x y = 0 ∧ (e = 1 → evalAt (derivative G) x y ≠ 0) ∧
    (e ≠ 1 → evalAt (derivative G) x y = 0 ∧ evalAt (dXL G) x y ≠ 0) ∧
    (G.map (evalRingHom x)).rootMultiplicity y ≤ e

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

/-- **P6-D14 `RedHypP`.** The reduction hypotheses of P6-S4/S5. -/
structure RedHypP (R : DegOnePrime K) [Fact R.p.Prime] (σ₀ : K →+* ℚ_[R.p]) (C : Curve K)
    (s : WSuppK K W) : Prop where
  intF : BivIntK R C.toPoly
  good : SmoothProjP C.n (redBivσ σ₀ C.toPoly)
  topSep : (topF C.n (redBivσ σ₀ C.toPoly)).Separable
  hint : HintK R s
  hintInf : ∀ w ∈ s.inf.places,
    polyIntK R w.μ = true ∧ polyIntK R w.α = true ∧ polyIntK R (lget w.ys 0) = true
  piInt : ∀ fw ∈ s.fins, polyIntK R fw.π = true
  piSep : (redPolyσ σ₀ (CPolynomial.toPoly (piProdK s))).Separable
  ok : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ∀ t : Valued.ResidueField (PadicAlgCl R.p),
    (redPolyσ σ₀ (CPolynomial.toPoly w.μ)).eval t = 0 →
    PtCondP (redBivσ σ₀ C.toPoly) w.e ((redPolyσ σ₀ (CPolynomial.toPoly w.α)).eval t)
      ((redPolyσ σ₀ (CPolynomial.toPoly (lget w.ys 0))).eval t)
  okInf : ∀ w ∈ s.inf.places, w.e = 1 ∧ ∀ t : Valued.ResidueField (PadicAlgCl R.p),
    (redPolyσ σ₀ (CPolynomial.toPoly w.μ)).eval t = 0 →
    PtCondP (Fst C.n (redBivσ σ₀ C.toPoly)) 1 ((redPolyσ σ₀ (CPolynomial.toPoly w.α)).eval t)
      ((redPolyσ σ₀ (CPolynomial.toPoly (lget w.ys 0))).eval t)

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgRH : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] (s : WSuppK K W)

include hR in
lemma RedHypP.hF (h : RedHypP R σ₀ C s) : ∀ i j, ‖σ₀ ((C.toPoly.coeff i).coeff j)‖ ≤ 1 :=
  fun i j => (hR.isInt_iff _).1 (h.intF i j)

include hR in
/-- The rows' values at a root of `μ̄` are the reduced witness's. -/
lemma oEv_witness (w : PlaceWK K W) (hμm : (CPolynomial.toPoly w.μ).Monic) (hμi : polyIntK R w.μ = true)
    (a : Poly K) (ha : polyIntK R a = true) (t : 𝓀[𝕂]) (ht : oEv t (oRedP R.p (liftP R w.μ)) = 0) :
    oEv t (CPolynomial.modByMonic (oRedP R.p (liftP R a)) (oRedP R.p (liftP R w.μ))) =
      (redPolyσ σ₀ (CPolynomial.toPoly a)).eval t := by
  rw [Risch.AlgC.M1.φ_modByMonic _ _ _ (oRedP_liftP_monic R hR _ hμm).1 ht, oEv_oRedPK R hR a ha]

include hR in
/-- **`ok` gives the rows' point conditions** (`HokP`). -/
lemma hokP_of (hC : ClassPShape C) (h : RedHypP R σ₀ C s) (fw : FibreWK K W) (hfw : fw ∈ s.fins)
    (w : PlaceWK K W) (hw : w ∈ fw.places) (hμm : (CPolynomial.toPoly w.μ).Monic) : HokP R (σ₀ := σ₀) C w := by
  have hR0 := res_zero_of_realizes R hR
  obtain ⟨hμi, hαi, hyi⟩ := h.hint fw hfw w hw
  have hconv : ∀ t : 𝓀[𝕂], oEv t (oRedP R.p (liftP R w.μ)) = 0 →
      PtCondP (redBivσ σ₀ C.toPoly) w.e
        (oEv t (CPolynomial.modByMonic (oRedP R.p (liftP R w.α)) (oRedP R.p (liftP R w.μ))))
        (oEv t (CPolynomial.modByMonic (oRedP R.p (liftP R (lget w.ys 0))) (oRedP R.p (liftP R w.μ)))) := by
    intro t ht
    rw [oEv_witness R hR w hμm hμi _ hαi t ht, oEv_witness R hR w hμm hμi _ hyi t ht]
    exact h.ok fw hfw w hw t (by rw [← oEv_oRedPK R hR _ hμi]; exact ht)
  intro t ht
  refine ⟨?_, (hconv t ht).2.2.2⟩
  have hbiv := bivLL_redListP R hR C hC.2.1 (h.hF R hR C s)
  refine ptOK_of (L := 𝓀[𝕂]) (FlistP R C) (liftW R w) (oRedP_liftP_monic R hR _ hμm).1 (fun t' ht' => ?_) t ht
  obtain ⟨h0, h1, h2, -⟩ := hconv t' ht'
  rw [liftW_α, liftW_μ, liftW_e, lget_liftW_ys R w 0 hR0, hbiv]
  exact ⟨h0, h1, h2⟩

include hR in
/-- **`okInf` gives the rows' conditions at infinity** (`HokInfP`). -/
lemma hokInfP_of (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable) (h : RedHypP R σ₀ C s)
    (w : PlaceWK K W) (hw : w ∈ s.inf.places) (hμm : (CPolynomial.toPoly w.μ).Monic) : HokInfP R C w := by
  have hR0 := res_zero_of_realizes R hR
  obtain ⟨hμi, hαi, hyi⟩ := h.hintInf w hw
  obtain ⟨he, hpt⟩ := h.okInf w hw
  refine ⟨he, fun t ht => ?_⟩
  have hbiv := bivLL_redListP_inf R hR C hC hsq (h.hF R hR C s)
  refine ptOK_of (L := 𝓀[𝕂]) (FsListP R C) (liftW R w) (oRedP_liftP_monic R hR _ hμm).1 (fun t' ht' => ?_) t ht
  rw [liftW_α, liftW_μ, liftW_e, lget_liftW_ys R w 0 hR0, hbiv, oEv_witness R hR w hμm hμi _ hαi t' ht',
    oEv_witness R hR w hμm hμi _ hyi t' ht']
  obtain ⟨h0, h1, -, -⟩ := hpt t' (by rw [← oEv_oRedPK R hR _ hμi]; exact ht')
  exact ⟨h0, fun _ => h1 rfl, fun hne => absurd he hne⟩

variable (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)

include hR in
/-- **P6-S4 `ordRedP_sound`.** Under `RedHypP`, with `degWK s m = 0`: if `ordRedP` answers `N`, then `1 ≤ N` and
`N·D̄` is principal on `C̄`. -/
theorem ordRedP_sound (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsF : SuppFacts S C B mc Bi mci s) (m : Mults) (hm : checkMults s m = true)
    (hdeg : Risch.AlgC.M2.degWK s m = 0) (h : RedHypP R σ₀ C s)
    (fuel N : ℕ) (hN : ordRedP R C s m fuel = some N) (D : Divisor C) (hD : ⇑D = wdivFun C s m) :
    1 ≤ N ∧ LinEqP C.n (redBivσ σ₀ C.toPoly) (N • redDivσP σ₀ C D) 0 := by
  refine ordRedP_sound_raw R hR C hC hsq hsm (h.hF R hR C s) h.good h.topSep B mc Bi mci s hsF m hm hdeg h.hint
    h.hintInf h.piInt h.piSep (fun fw hfw w hw => ?_) (fun w hw => ?_) fuel N hN D hD
  · have pc := placeCheck_of (S := S) (C := C) (B := B) (π := fw.π) (w := w) ((checkFibre_spec (hsF.fibs fw hfw)).1 w hw)
    exact hokP_of R hR C s hC h fw hfw w hw (monic_of_lc pc.μlc)
  · have pc := placeCheck_of (S := S) (C := C.atInf) (B := Bi) (π := s.inf.π) (w := w)
      ((checkFibre_spec hsF.fibInf).1 w hw)
    exact hokInfP_of R hR C s hC hsq h w hw (monic_of_lc pc.μlc)

end Risch.AlgC.M4.P6
