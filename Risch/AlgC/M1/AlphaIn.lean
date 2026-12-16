import Risch.AlgC.M1.FibreQ

/-!
# ADR 0054 stage M1c: `α` in the residue field `ℚ(θ)` (`alphaIn`)

(ADR 0065 amendment D, G3: `alphaIn` first tries a checked candidate from the first subresultant over `ℚ[z]`
(`alphaCand`, `alphaCand_spec`), and falls back to the gcd route (`alphaGcd`) proved below; `alphaIn_spec` holds in
both branches through `spec_of_roots`.)

For a monic irreducible factor `g` of `Yⁿ − T(α)` over `ℚ(α) = NF P` and a shift `s` with
`μ = Norm(g(z − sα))` squarefree, `θ = β + sα` generates `ℚ(α)[Y]/(g)` and
`gcd(π(X), g^X(θ − sX))` over `ℚ(θ) = ℚ[z]/(μ)` is `X − A` with `A = α` (Trager's primitive element,
GCL §8.8; the spike's "norm-and-shift"). Proof: map `ℚ(θ)` into an algebraically closed field at a
root `z₀` of `μ`; the product formula `μ = Π_σ g^σ(z − sσα)` (F2's `map_normQ_shift`) gives a root
`σα` of `π` with `g^σ(z₀ − sσα) = 0`, unique because `μ` is squarefree; so the gcd has exactly one
root, and it divides the separable `π` (`gcd_linear`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Risch.AlgC.F2 Polynomial

local notation "tp" => CPolynomial.toPoly

variable {P : CompPoly.Extension.ExtensionParams ℚ}

/-! ## Evaluating `NF P` at a root of `P.poly` -/

/-- `α ↦ a`, for a root `a` of `P.poly` in a `ℚ`-algebra. -/
noncomputable def nfLift {R : Type*} [CommRing R] [Algebra ℚ R] (a : R) (ha : Polynomial.aeval a P.poly = 0) :
    NF P →+* R :=
  (AdjoinRoot.lift (algebraMap ℚ R) a (by rwa [← Polynomial.aeval_def])).comp (NF.equivAdjoinRoot P).toRingHom

section
variable {R : Type*} [CommRing R] [Algebra ℚ R] {a : R} (ha : Polynomial.aeval a P.poly = 0)

lemma nfLift_apply (x : NF P) : nfLift a ha x = Polynomial.aeval a (tp x.toCPoly) := by
  simp only [nfLift, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    equivAdjoinRoot_apply, AdjoinRoot.lift_mk, Polynomial.aeval_def]

lemma nfLift_ofCPoly (p : PQ) : nfLift a ha (NF.ofCPoly p) = Polynomial.aeval a (tp p) := by
  simp only [nfLift, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    equivAdjoinRoot_ofCPoly, AdjoinRoot.lift_mk, Polynomial.aeval_def]

lemma nfLift_gen : nfLift a ha NF.gen = a := by
  simp only [nfLift, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    equivAdjoinRoot_gen, AdjoinRoot.lift_root]

lemma nfLift_comp_algebraMap [Fact (Irreducible P.poly)] :
    (nfLift a ha).comp (algebraMap ℚ (NF P)) = algebraMap ℚ R := Subsingleton.elim _ _

lemma nfLift_algebraMap [Fact (Irreducible P.poly)] (q : ℚ) :
    nfLift a ha (algebraMap ℚ (NF P) q) = algebraMap ℚ R q :=
  RingHom.congr_fun (nfLift_comp_algebraMap ha) q

end

/-! ## The gcd has exactly one root -/

/-- **The gcd is linear.** Over a field `M` mapped into an algebraically closed `E`, if `p` and `h`
have exactly one common root `r` in `E` and `p` is separable there, then `G = normalize(gcd p h)` is
`X − A` with `p(A) = h(A) = 0`. -/
lemma gcd_linear {M E : Type*} [Field M] [DecidableEq M] [Field E] [IsAlgClosed E] (κ : M →+* E) (p h : M[X])
    (hp : p ≠ 0) (hsep : (p.map κ).Separable) (r : E) (hpr : p.eval₂ κ r = 0) (hhr : h.eval₂ κ r = 0)
    (huniq : ∀ r', p.eval₂ κ r' = 0 → h.eval₂ κ r' = 0 → r' = r) :
    (normalize (EuclideanDomain.gcd p h)).natDegree = 1 ∧
      p.eval (-(normalize (EuclideanDomain.gcd p h)).coeff 0) = 0 ∧
      h.eval (-(normalize (EuclideanDomain.gcd p h)).coeff 0) = 0 := by
  classical
  set D := EuclideanDomain.gcd p h with hD
  set G := normalize D with hG
  have hD0 : D ≠ 0 := fun h0 => hp (EuclideanDomain.gcd_eq_zero_iff.1 h0).1
  have hGm : G.Monic := Polynomial.monic_normalize hD0
  have hGp : G ∣ p := normalize_dvd_iff.2 (EuclideanDomain.gcd_dvd_left p h)
  have hGh : G ∣ h := normalize_dvd_iff.2 (EuclideanDomain.gcd_dvd_right p h)
  have hdeg1 : G.natDegree = 1 := by
    have hge : G.natDegree ≠ 0 := by
      intro h0
      have hu : IsUnit D := normalize_eq_one.1 ((hGm.natDegree_eq_zero).1 h0)
      have hev := congrArg (Polynomial.eval₂RingHom κ r) (EuclideanDomain.gcd_eq_gcd_ab p h)
      rw [← hD, map_add, map_mul, map_mul] at hev
      simp only [Polynomial.coe_eval₂RingHom, hpr, hhr, zero_mul, add_zero] at hev
      have := hu.map (Polynomial.eval₂RingHom κ r)
      rw [Polynomial.coe_eval₂RingHom, hev] at this
      exact not_isUnit_zero this
    have hle : G.natDegree ≤ 1 := by
      set Gk := G.map κ with hGk
      have hdvd : Gk ∣ p.map κ := Polynomial.map_dvd κ hGp
      have hnd : Gk.roots.Nodup := Polynomial.nodup_roots (hsep.of_dvd hdvd)
      have hGk0 : Gk ≠ 0 := (hGm.map κ).ne_zero
      have hall : ∀ ρ ∈ Gk.roots, ρ = r := by
        intro ρ hρ
        have hρ' : Gk.eval ρ = 0 := (Polynomial.mem_roots hGk0).1 hρ
        refine huniq ρ ?_ ?_
        · rw [← Polynomial.eval_map]; exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hρ'
        · rw [← Polynomial.eval_map]
          exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd κ hGh) hρ'
      have hcard : Gk.roots.card ≤ 1 := by
        rw [← Multiset.toFinset_card_of_nodup hnd]
        refine (Finset.card_le_card (s := Gk.roots.toFinset) (t := {r}) fun x hx => ?_).trans
          (Finset.card_singleton r).le
        rw [Finset.mem_singleton]; exact hall x (Multiset.mem_toFinset.1 hx)
      rw [← Polynomial.natDegree_map κ, (IsAlgClosed.splits Gk).natDegree_eq_card_roots]
      exact hcard
    omega
  have hGX := hGm.eq_X_add_C hdeg1
  have hroot : G.eval (-G.coeff 0) = 0 := by
    conv_lhs => rw [hGX]
    simp
  exact ⟨hdeg1, Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hGp hroot,
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hGh hroot⟩

/-! ## The roots of `π` and the factors of `μ` in `E = EF P` -/

section Roots
variable [Fact (Irreducible P.poly)]

local notation "ιE" => algebraMap (LF P) (EF P)

/-- Every root of `P.poly` in `E` comes from `rts P`. -/
lemma root_mem_rts {r : EF P} (hr : Polynomial.aeval r P.poly = 0) : ∃ θ ∈ rts P, r = ιE θ := by
  have hsplit : (P.poly.map (algebraMap ℚ (LF P))).Splits := Polynomial.SplittingField.splits P.poly
  have hq : algebraMap ℚ (EF P) = RingHom.comp ιE (algebraMap ℚ (LF P)) := Subsingleton.elim _ _
  have hmap : P.poly.map (algebraMap ℚ (EF P)) = (P.poly.map (algebraMap ℚ (LF P))).map ιE := by
    rw [Polynomial.map_map, ← hq]
  have h0 : P.poly.map (algebraMap ℚ (EF P)) ≠ 0 := Polynomial.map_ne_zero P.monic_poly.ne_zero
  have hmem : r ∈ (P.poly.map (algebraMap ℚ (EF P))).roots := by
    rw [Polynomial.mem_roots h0, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, hr]
  rw [hmap, hsplit.roots_map ιE] at hmem
  obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 hmem
  exact ⟨θ, hθ, rfl⟩

lemma aeval_ιE_rts {θ : LF P} (hθ : θ ∈ rts P) : Polynomial.aeval (ιE θ) P.poly = 0 := by
  rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, eval₂_of_mem_rts hθ, map_zero]

lemma ψ_eq_nfLift {θ : LF P} (hθ : θ ∈ rts P) : ψ hθ = nfLift (ιE θ) (aeval_ιE_rts hθ) := by
  ext x
  rw [ψ, RingHom.comp_apply, φ_apply, nfLift_apply, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def]

/-- `g(z₀ − s·r)` with `α ↦ r`: the `θ`-factor of `μ` at `z₀`. -/
lemma eval_factor {θ : LF P} (hθ : θ ∈ rts P) (g : Poly (NF P)) (s : ℚ) (z₀ : EF P) :
    (((tp g).map (ψ hθ)).comp (Polynomial.X - Polynomial.C ((s : EF P) * ιE θ))).eval z₀ =
      (tp g).eval₂ (nfLift (ιE θ) (aeval_ιE_rts hθ)) (z₀ - (s : EF P) * ιE θ) := by
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_map,
    ψ_eq_nfLift]

/-- **Uniqueness** (`μ` squarefree): at most one root `σα` of `π` has `g^σ(z₀ − sσα) = 0`. -/
lemma factor_root_unique (g : Poly (NF P)) (s : ℚ) (hsq : Squarefree (tp (normQ (shiftNF s g)))) (z₀ : EF P)
    {θ₁ θ₂ : LF P} (h₁ : θ₁ ∈ rts P) (h₂ : θ₂ ∈ rts P)
    (hz₁ : (((tp g).map (ψ h₁)).comp (Polynomial.X - Polynomial.C ((s : EF P) * ιE θ₁))).eval z₀ = 0)
    (hz₂ : (((tp g).map (ψ h₂)).comp (Polynomial.X - Polynomial.C ((s : EF P) * ιE θ₂))).eval z₀ = 0) :
    θ₁ = θ₂ := by
  classical
  by_contra hne
  set F : {x // x ∈ rts P} → (EF P)[X] := fun θ =>
    ((tp g).map (ψ θ.2)).comp (Polynomial.X - Polynomial.C ((s : EF P) * ιE θ.1)) with hF
  have hx : (⟨θ₁, h₁⟩ : {x // x ∈ rts P}) ≠ ⟨θ₂, h₂⟩ := fun h => hne (congrArg Subtype.val h)
  have hle : ((⟨θ₁, h₁⟩ : {x // x ∈ rts P}) ::ₘ {⟨θ₂, h₂⟩}) ≤ (rts P).attach := by
    rw [Multiset.le_iff_subset (Multiset.nodup_cons.2 ⟨by simpa using hx, Multiset.nodup_singleton _⟩)]
    intro y _; exact Multiset.mem_attach _ _
  have hdvd := Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (f := F) hle)
  rw [← map_normQ_shift] at hdvd
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton] at hdvd
  have hd₁ : Polynomial.X - Polynomial.C z₀ ∣ F ⟨θ₁, h₁⟩ := Polynomial.dvd_iff_isRoot.2 hz₁
  have hd₂ : Polynomial.X - Polynomial.C z₀ ∣ F ⟨θ₂, h₂⟩ := Polynomial.dvd_iff_isRoot.2 hz₂
  have hsqE : Squarefree ((tp (normQ (shiftNF s g))).map (algebraMap ℚ (EF P))) :=
    ((PerfectField.separable_iff_squarefree.2 hsq).map).squarefree
  exact Polynomial.not_isUnit_X_sub_C z₀ (hsqE _ ((mul_dvd_mul hd₁ hd₂).trans hdvd))

/-- **Existence**: a root `z₀` of `μ` lies on the `θ`-factor of some root `θ` of `π`. -/
lemma factor_root_exists (g : Poly (NF P)) (s : ℚ) (z₀ : EF P)
    (hz : Polynomial.aeval z₀ (tp (normQ (shiftNF s g))) = 0) :
    ∃ θ, ∃ hθ : θ ∈ rts P,
      (((tp g).map (ψ hθ)).comp (Polynomial.X - Polynomial.C ((s : EF P) * ιE θ))).eval z₀ = 0 := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, map_normQ_shift, Polynomial.eval_multiset_prod,
    Multiset.prod_eq_zero_iff, Multiset.map_map] at hz
  obtain ⟨θ, -, hθ⟩ := Multiset.mem_map.1 hz
  exact ⟨θ.1, θ.2, hθ⟩

end Roots

/-! ## `alphaIn` -/

/-- `g`'s coefficients as polynomials in `α` (as `resNF` passes them). -/
def csOf (g : Poly (NF P)) : List PQ := (List.range (g.natDegree + 1)).map fun k => (g.coeff k).toCPoly

/-- `g^X(θ − sX)` over `ℚ(θ) = NF Pμ` (`alphaIn`'s second gcd argument). -/
def Hpoly (Pμ : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible Pμ.poly)] (s : ℕ) (cs : List PQ) :
    Poly (NF Pμ) :=
  ((List.range cs.length).map fun k =>
    liftQ (P := Pμ) (lget cs k) * (CPolynomial.C (NF.gen : NF Pμ) - CPolynomial.C (NF.ofRat (s : ℚ)) * CPolynomial.X) ^ k).sum

lemma alphaGcd_eq (Pμ : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible Pμ.poly)] (π : PQ) (s : ℕ) (cs : List PQ) :
    alphaGcd Pμ π s cs = -((CPolynomial.normXgcd (liftQ (P := Pμ) π) (Hpoly Pμ s cs)).1.coeff 0) := rfl

/-- **G3's check.** A candidate `alphaCand` returns is a root of `π` and of `Hpoly` in `ℚ(θ)`. -/
lemma alphaCand_spec {Pμ : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible Pμ.poly)] {π : PQ} {s : ℕ}
    {cs : List PQ} {A : NF Pμ} (h : alphaCand Pμ π s cs = some A) :
    (tp (liftQ (P := Pμ) π)).eval A = 0 ∧ (tp (Hpoly Pμ s cs)).eval A = 0 := by
  unfold alphaCand at h
  dsimp only at h
  split at h
  · simp at h
  · split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨by rw [CPolynomial.toPoly_eval]; exact hc.1, by rw [CPolynomial.toPoly_eval]; exact hc.2⟩


/-- **`H(x) = g^{α ↦ x}(κθ − s·x)`**, for any `κ : ℚ(θ) → R` and any root `x` of `π`. -/
lemma eval₂_Hpoly [Fact (Irreducible P.poly)] {Pμ : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible Pμ.poly)]
    {R : Type*} [CommRing R] [Algebra ℚ R] (κ : NF Pμ →+* R) (x : R) (hx : Polynomial.aeval x P.poly = 0)
    (g : Poly (NF P)) (s : ℕ) :
    (tp (Hpoly Pμ s (csOf g))).eval₂ κ x = (tp g).eval₂ (nfLift x hx) (κ NF.gen - (s : R) * x) := by
  have hκ : κ.comp (algebraMap ℚ (NF Pμ)) = algebraMap ℚ R := Subsingleton.elim _ _
  rw [Hpoly, Risch.GC.toPoly_list_sum, ← Polynomial.coe_eval₂RingHom, map_list_sum, List.map_map, List.map_map,
    Risch.GC.list_sum_range, csOf, List.length_map, List.length_range, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_eq_sum_range' _ (n := g.natDegree + 1) (by rw [← CPolynomial.natDegree_toPoly]; omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Function.comp_apply]
  rw [lget_map_range _ (Finset.mem_range.1 hk)]
  simp only [Polynomial.coe_eval₂RingHom, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow,
    CPolynomial.toPoly_sub, CPolynomial.C_toPoly, CPolynomial.X_toPoly, toPoly_liftQ, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_map, hκ,
    ← Polynomial.aeval_def, ← nfLift_apply hx, CPolynomial.coeff_toPoly, ofRat_eq_algebraMap]
  rw [← RingHom.comp_apply κ (algebraMap ℚ (NF Pμ)), hκ, map_natCast]

/-- Any common root of `π` and `Hpoly` in `ℚ(θ)` gives `alphaIn_spec`'s conclusion. -/
lemma spec_of_roots [Fact (Irreducible P.poly)] (π : PQ) (hP : P.poly = tp π) (g : Poly (NF P)) (s : ℕ)
    {Pμ : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible Pμ.poly)] (A : NF Pμ)
    (h1 : (tp (liftQ (P := Pμ) π)).eval A = 0) (h2 : (tp (Hpoly Pμ s (csOf g))).eval A = 0) :
    ∃ hA : Polynomial.aeval A P.poly = 0, (tp g).eval₂ (nfLift _ hA) (NF.gen - (s : NF Pμ) * A) = 0 := by
  have hA : Polynomial.aeval A P.poly = 0 := by
    rw [hP, Polynomial.aeval_def, ← Polynomial.eval_map, ← toPoly_liftQ]; exact h1
  refine ⟨hA, ?_⟩
  have := eval₂_Hpoly (RingHom.id (NF Pμ)) _ hA g s
  rw [RingHom.id_apply, Polynomial.eval₂_id] at this
  rw [← this]; exact h2

/-- **`alphaIn` is `α`** (Trager's primitive element): with `μ = Norm(g(z − sα))` squarefree and
`Pμ.poly = μ`, `A = alphaIn` has `π(A) = 0` and `g^{α ↦ A}(θ − s·A) = 0` in `ℚ(θ)`. -/
theorem alphaIn_spec [Fact (Irreducible P.poly)] (π : PQ) (hP : P.poly = tp π) (g : Poly (NF P))
    (s : ℕ) (hsq : Squarefree (tp (normQ (shiftNF (s : ℚ) g))))
    {Pμ : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible Pμ.poly)] (hPμ : Pμ.poly = tp (normQ (shiftNF (s : ℚ) g))) :
    ∃ hA : Polynomial.aeval (alphaIn Pμ π s (csOf g)) P.poly = 0,
      (tp g).eval₂ (nfLift _ hA) (NF.gen - (s : NF Pμ) * alphaIn Pμ π s (csOf g)) = 0 := by
  classical
  -- G3: a checked candidate is a common root (`alphaCand_spec`); otherwise the gcd route
  cases hc : alphaCand Pμ π s (csOf g) with
  | some A =>
    have hAin : alphaIn Pμ π s (csOf g) = A := by simp only [alphaIn, hc]
    rw [hAin]
    exact spec_of_roots π hP g s A (alphaCand_spec hc).1 (alphaCand_spec hc).2
  | none =>
  have hAin : alphaIn Pμ π s (csOf g) = alphaGcd Pμ π s (csOf g) := by simp only [alphaIn, hc]
  rw [hAin]
  set μ := normQ (shiftNF (s : ℚ) g) with hμ
  set p : (NF Pμ)[X] := tp (liftQ (P := Pμ) π) with hp
  set h : (NF Pμ)[X] := tp (Hpoly Pμ s (csOf g)) with hh
  -- a root `z₀` of `μ` in `E` and `κ : ℚ(θ) → E`, `θ ↦ z₀`
  have hdeg : ((tp μ).map (algebraMap ℚ (EF P))).degree ≠ 0 := by
    rw [Polynomial.degree_map, ← hPμ]
    have := Pμ.monic_poly.natDegree_pos_of_not_isUnit (Fact.out : Irreducible Pμ.poly).not_isUnit
    rw [Polynomial.degree_eq_natDegree Pμ.monic_poly.ne_zero]; exact_mod_cast this.ne'
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root _ hdeg
  have hz₀' : Polynomial.aeval z₀ Pμ.poly = 0 := by
    rw [hPμ, Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz₀
  set κ := nfLift z₀ hz₀' with hκdef
  have hκg : κ NF.gen = z₀ := nfLift_gen hz₀'
  have hpE : ∀ r : EF P, p.eval₂ κ r = Polynomial.aeval r P.poly := by
    intro r
    rw [hp, toPoly_liftQ, Polynomial.eval₂_map, show κ.comp (algebraMap ℚ (NF Pμ)) = algebraMap ℚ (EF P) from
      Subsingleton.elim _ _, ← Polynomial.aeval_def]
    exact congrArg (Polynomial.aeval r) hP.symm
  have hp0 : p ≠ 0 := by
    rw [hp, toPoly_liftQ]; exact Polynomial.map_ne_zero (by rw [← hP]; exact P.monic_poly.ne_zero)
  have hsep : (p.map κ).Separable := by
    rw [hp, toPoly_liftQ, Polynomial.map_map, show κ.comp (algebraMap ℚ (NF Pμ)) = algebraMap ℚ (EF P) from
      Subsingleton.elim _ _, ← hP]
    exact (Fact.out : Irreducible P.poly).separable.map
  obtain ⟨θ, hθ, hθz⟩ := factor_root_exists g (s : ℚ) z₀ (by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz₀)
  have key : ∀ r : EF P, ∀ hr : Polynomial.aeval r P.poly = 0,
      h.eval₂ κ r = (tp g).eval₂ (nfLift r hr) (z₀ - (s : EF P) * r) := by
    intro r hr; rw [hh, eval₂_Hpoly κ r hr, hκg]
  have hgl := gcd_linear κ p h hp0 hsep (algebraMap (LF P) (EF P) θ)
    (by rw [hpE]; exact aeval_ιE_rts hθ)
    (by rw [key _ (aeval_ιE_rts hθ), ← Rat.cast_natCast, ← eval_factor hθ]; exact hθz)
    (fun r' hr'p hr'h => by
      rw [hpE] at hr'p
      obtain ⟨θ', hθ', rfl⟩ := root_mem_rts hr'p
      rw [key _ (aeval_ιE_rts hθ'), ← Rat.cast_natCast, ← eval_factor hθ'] at hr'h
      rw [factor_root_unique g (s : ℚ) hsq z₀ hθ' hθ hr'h hθz])
  obtain ⟨-, hpA, hhA⟩ := hgl
  have hA_eq : alphaGcd Pμ π s (csOf g) = -(normalize (EuclideanDomain.gcd p h)).coeff 0 := by
    rw [alphaGcd_eq, CPolynomial.coeff_toPoly, CPolynomial.normXgcd_fst_toPoly]
  exact spec_of_roots π hP g s _ (by rw [hA_eq]; exact hpA) (by rw [hA_eq]; exact hhA)

end Risch.AlgC.M1
