import Risch.S2b.ConstWP
import Risch.B1.RootComplete
import Risch.S2b.CanonFree
import Risch.TB.Support

/-!
# ADR 0064 N1-S4: the mirror's simulation of the checker, its tools

`descendLv` is correct: when it succeeds, its result maps back to its input along the inclusion
`subD m D ⊆ FQ m`. The proof goes through a coefficient-map composition lemma (`LvlK.mapF` along any
function, then along a ring hom) and a congruence lemma (`LvlK.mapF` reads only `coeffsF`).
-/

namespace Risch.S2b.RadDyn

open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I
open CompPoly CPolynomial

section Coeffs

variable {A B C : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B] [Field C] [DecidableEq C]

/-- `polyMapF` along any function, on the meanings. -/
theorem polyMapF_toPoly_fun (φ : A → B) (p : CPolynomial A) :
    (polyMapF φ p).toPoly =
      ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (φ (p.coeff i)) * Polynomial.X ^ i := by
  have hl : ∀ l : List ℕ,
      (l.foldr (fun i acc => CPolynomial.C (φ (p.coeff i)) * CPolynomial.X ^ i + acc) 0).toPoly =
        (l.map fun i => Polynomial.C (φ (p.coeff i)) * Polynomial.X ^ i).sum := by
    intro l
    induction l with
    | nil => simp [CPolynomial.toPoly_zero]
    | cons a l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, CPolynomial.toPoly_add,
        CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, CPolynomial.C_toPoly,
        CPolynomial.X_toPoly, ih]
  have hr : ∀ (n : ℕ) (f : ℕ → Polynomial B),
      ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
  rw [polyMapF, hl, hr]

/-- `polyMapF` along a function, then along a ring hom. -/
theorem polyMapF_comp_toPoly (f : A → B) (g : B →+* C) (p : CPolynomial A) :
    (polyMapF g (polyMapF f p)).toPoly = (polyMapF (g ∘ f) p).toPoly := by
  rw [polyMapF_toPoly, polyMapF_toPoly_fun, polyMapF_toPoly_fun, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem Frac.mapF_comp_fun (f : A → B) (g : B →+* C) (x : Frac A) :
    Frac.mapF g (Frac.mapF f x) = Frac.mapF (g ∘ f) x := by
  have e : ∀ {D : Type} [Field D] [DecidableEq D] (P : Poly D),
      Frac.toRF (Frac.ofP P) = algebraMap _ (RatFunc D) P.toPoly := fun P => by
    rw [Frac.toRF_ofP, RatFn.toRatFunc_ofPoly]
  apply Frac.toRF_injective
  rw [Frac.toRF_mapF, Frac.mapF, Frac.mapF, ← Frac.toRFHom_apply, ← Frac.toRFHom_apply, map_div₀,
    map_div₀, map_div₀]
  simp only [Frac.toRFHom_apply, e, ratFuncMap_algebraMap, ← polyMapF_toPoly, polyMapF_comp_toPoly]

/-- `polyMapF` reads only the coefficients up to the degree. -/
theorem polyMapF_congr (φ ψ : A → B) (p : CPolynomial A)
    (h : ∀ i ≤ p.natDegree, φ (p.coeff i) = ψ (p.coeff i)) : polyMapF φ p = polyMapF ψ p := by
  unfold polyMapF
  have : ∀ l : List ℕ, (∀ i ∈ l, i ≤ p.natDegree) →
      l.foldr (fun i acc => CPolynomial.C (φ (p.coeff i)) * CPolynomial.X ^ i + acc) 0 =
        l.foldr (fun i acc => CPolynomial.C (ψ (p.coeff i)) * CPolynomial.X ^ i + acc) 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.foldr_cons]
      rw [h a (hl a List.mem_cons_self), ih fun i hi => hl i (List.mem_cons_of_mem _ hi)]
  exact this _ fun i hi => Nat.lt_succ_iff.mp (List.mem_range.mp hi)

end Coeffs

variable {K K' K'' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K'] [Field K''] [DecidableEq K''] [CharZero K'']

/-- `LvlK.mapF` along a function, then along a ring hom. -/
theorem LvlK.mapF_comp_fun (f : K → K') (g : K' →+* K'') :
    ∀ (n : ℕ) (x : LvlK K n), LvlK.mapF g n (LvlK.mapF f n x) = LvlK.mapF (g ∘ f) n x
  | 0, x => Frac.mapF_comp_fun f g x
  | n + 1, x => by
    show Frac.mapF (LvlK.mapF g n) (Frac.mapF (LvlK.mapF f n) x) = Frac.mapF (LvlK.mapF (g ∘ f) n) x
    rw [← LvlK.mapRH_coe]
    refine (Frac.mapF_comp_fun (LvlK.mapF f n) (LvlK.mapRH g n) (x : Frac (LvlK K n))).trans ?_
    congr 1
    funext y
    simp only [Function.comp_apply, LvlK.mapRH_coe]
    exact LvlK.mapF_comp_fun f g n y

/-- `LvlK.mapF` reads only `coeffsF`. -/
theorem LvlK.mapF_congr (φ ψ : K → K') :
    ∀ (n : ℕ) (v : LvlK K n), (∀ c ∈ coeffsF n v, φ c = ψ c) → LvlK.mapF φ n v = LvlK.mapF ψ n v
  | 0, v, h => by
    show Frac.ofP (polyMapF φ v.1.num) / Frac.ofP (polyMapF φ v.1.den) =
      Frac.ofP (polyMapF ψ v.1.num) / Frac.ofP (polyMapF ψ v.1.den)
    rw [polyMapF_congr φ ψ v.1.num fun i hi => h _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)),
      polyMapF_congr φ ψ v.1.den fun i hi => h _ (List.mem_append_right _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))]
  | n + 1, v, h => by
    have hc : ∀ c, c ∈ (List.range (v.1.num.natDegree + 1)).map v.1.num.coeff ++
        (List.range (v.1.den.natDegree + 1)).map v.1.den.coeff →
        LvlK.mapF φ n c = LvlK.mapF ψ n c := fun c hc =>
      LvlK.mapF_congr φ ψ n c fun d hd => h d (List.mem_flatMap.mpr ⟨c, hc, hd⟩)
    show Frac.ofP (polyMapF (LvlK.mapF φ n) v.1.num) / Frac.ofP (polyMapF (LvlK.mapF φ n) v.1.den) =
      Frac.ofP (polyMapF (LvlK.mapF ψ n) v.1.num) / Frac.ofP (polyMapF (LvlK.mapF ψ n) v.1.den)
    rw [polyMapF_congr _ _ v.1.num fun i hi => hc _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)),
      polyMapF_congr _ _ v.1.den fun i hi => hc _ (List.mem_append_right _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))]

variable {m : ℕ} {D : List ℕ}

theorem toKF_coe {rep : FQRep} {y : FQ m} {c : ↥(subD m D)} (h : toKF rep D y = some c) :
    (c : FQ m) = y := by
  unfold toKF at h
  split_ifs at h
  cases h; rfl

/-- **`descendLv` is correct**: its result maps back to its input. -/
theorem descendLv_spec (rep : FQRep) {n : ℕ} {v : LvlK (FQ m) n} {w : LvlK ↥(subD m D) n}
    (h : descendLv rep v = some w) : LvlK.mapF (subD m D).subtype n w = v := by
  unfold descendLv at h
  split_ifs at h with hall
  cases h
  rw [LvlK.mapF_comp_fun]
  conv_rhs => rw [← LvlK.mapF_id' n v]
  apply LvlK.mapF_congr
  intro c hc
  have hs := List.all_eq_true.mp hall c hc
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hs
  simp only [Function.comp_apply, hc', Option.getD_some, RingHom.id_apply]
  exact toKF_coe hc'

/-- Along a ring hom, `Frac.mapF` maps the reduced form to the reduced form. -/
theorem Frac.mapF_num_den {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B]
    (φ : A →+* B) (w : Frac A) :
    (Frac.mapF φ w).1.num = polyMapF φ w.1.num ∧ (Frac.mapF φ w).1.den = polyMapF φ w.1.den := by
  have hM : (polyMapF φ w.1.den).toPoly.Monic := by
    rw [polyMapF_toPoly]; exact ((monic_toPoly_iff _).mp w.2.1).map φ
  refine Risch.B1.Frac.eq_of_toRF (fun h0 => hM.ne_zero (by rw [h0, toPoly_zero]))
    ((monic_toPoly_iff _).mpr hM) ?_ ?_
  · rw [polyMapF_toPoly, polyMapF_toPoly]
    have h := (Poly.isCoprime_of_gcdMonic_eq_one w.2.2).map (Polynomial.mapRingHom φ)
    simpa only [Polynomial.coe_mapRingHom] using h
  · have hw : Frac.toRF w = algebraMap (Polynomial A) (RatFunc A) w.1.num.toPoly /
        algebraMap (Polynomial A) (RatFunc A) w.1.den.toPoly := by
      conv_lhs => rw [Frac.eq_ofP_div w]
      rw [← Frac.toRFHom_apply, map_div₀, Frac.toRFHom_apply, Frac.toRFHom_apply, Frac.toRF_ofP,
        Frac.toRF_ofP, RatFn.toRatFunc_ofPoly, RatFn.toRatFunc_ofPoly]
    rw [Frac.toRF_mapF, hw, map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap, polyMapF_toPoly,
      polyMapF_toPoly]

/-- Every coefficient of a mapped level element is in the image. -/
theorem coeffsF_mapF_mem (φ : K →+* K') :
    ∀ (n : ℕ) (w : LvlK K n), ∀ c ∈ coeffsF n (LvlK.mapF φ n w), c ∈ φ.range
  | 0, w, c, hc => by
    obtain ⟨hn, hd⟩ := Frac.mapF_num_den φ w
    have key : ∀ (p : CPolynomial K) (i : ℕ), (polyMapF φ p).coeff i ∈ φ.range := fun p i =>
      ⟨p.coeff i, by rw [coeff_toPoly (polyMapF _ p), polyMapF_toPoly, Polynomial.coeff_map, ← coeff_toPoly]⟩
    simp only [coeffsF, List.mem_append, List.mem_map] at hc
    show c ∈ φ.range
    rcases hc with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
    · show (Frac.mapF φ w).1.num.coeff i ∈ φ.range
      rw [hn]; exact key _ i
    · show (Frac.mapF φ w).1.den.coeff i ∈ φ.range
      rw [hd]; exact key _ i
  | n + 1, w, c, hc => by
    have hw : LvlK.mapF φ (n + 1) w = Frac.mapF (LvlK.mapRH φ n) (w : Frac (LvlK K n)) := by
      show Frac.mapF (LvlK.mapF φ n) _ = _
      rw [LvlK.mapRH_coe]
    obtain ⟨hn, hd⟩ := Frac.mapF_num_den (LvlK.mapRH φ n) (w : Frac (LvlK K n))
    simp only [coeffsF, List.mem_flatMap, List.mem_append, List.mem_map] at hc
    obtain ⟨c', hc', hcc⟩ := hc
    have key : ∀ (p : CPolynomial (LvlK K n)) (i : ℕ),
        ∃ a, (polyMapF (LvlK.mapRH φ n) p).coeff i = LvlK.mapF φ n a := fun p i =>
      ⟨p.coeff i, by rw [coeff_toPoly (polyMapF _ p), polyMapF_toPoly, Polynomial.coeff_map,
        ← coeff_toPoly, LvlK.mapRH_coe]⟩
    rw [hw] at hc'
    rcases hc' with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
    · rw [hn] at hcc
      obtain ⟨a, ha⟩ := key _ i
      rw [ha] at hcc
      exact coeffsF_mapF_mem φ n a c hcc
    · rw [hd] at hcc
      obtain ⟨a, ha⟩ := key _ i
      rw [ha] at hcc
      exact coeffsF_mapF_mem φ n a c hcc

/-- **`descendLv` succeeds on the free elements** (read on the canonical representative). -/
theorem descendLv_isSome {n : ℕ} (w : LvlK ↥(subD m D) n) :
    ∃ w', descendLv (D := D) canonRep (LvlK.mapF (subD m D).subtype n w) = some w' := by
  have hall : (coeffsF n (LvlK.mapF (subD m D).subtype n w)).all
      (fun c => (toKF (m := m) canonRep D c).isSome) = true := by
    refine List.all_eq_true.mpr fun c hc => ?_
    obtain ⟨c₀, rfl⟩ := coeffsF_mapF_mem (subD m D).subtype n w c hc
    have hf : ∀ v ∈ D, freeOfVar canonRep v ((subD m D).subtype c₀) = true := fun v hv =>
      (freeOfVar_canonRep_of_mem D (by rw [← subD_eq]; exact c₀.2) hv).1
    unfold toKF
    split_ifs with h
    · rfl
    · exact absurd hf h
  unfold descendLv
  simp only [hall, ↓reduceIte, Option.some.injEq, exists_eq']

/-! ## `constWP` succeeds (on the canonical representative) -/

mutual
/-- An `SP` mentioning no variable of `D` evaluates into `FQ.otherSubD m D`. -/
theorem spToFQ_memD (D : List ℕ) : ∀ s : SP, (∀ v ∈ D, spMentions v s = false) →
    spToFQ (m := m) s ∈ FQ.otherSubD m D
  | .c z, _ => by simp only [spToFQ]; exact Subfield.intCast_mem _ z
  | .p w ts, h => by
    have h1 : w ∉ D := fun hw => by have := h w hw; simp [spMentions] at this
    have h2 : ∀ v ∈ D, spMentionsTs v ts = false := fun v hv => by
      have := h v hv
      simp only [spMentions, Bool.or_eq_false_iff] at this
      exact this.2
    simp only [spToFQ]
    exact spToFQT_memD D w h1 ts h2
theorem spToFQT_memD (D : List ℕ) (w : ℕ) (hw : w ∉ D) :
    ∀ ts : List (ℕ × SP), (∀ v ∈ D, spMentionsTs v ts = false) →
    spToFQ.spToFQT (m := m) w ts ∈ FQ.otherSubD m D
  | [], _ => by simp only [spToFQ.spToFQT]; exact Subfield.zero_mem _
  | (e, a) :: ts, h => by
    have h1 : ∀ v ∈ D, spMentions v a = false := fun v hv => by
      have := h v hv
      simp only [spMentionsTs, Bool.or_eq_false_iff] at this
      exact this.1
    have h2 : ∀ v ∈ D, spMentionsTs v ts = false := fun v hv => by
      have := h v hv
      simp only [spMentionsTs, Bool.or_eq_false_iff] at this
      exact this.2
    simp only [spToFQ.spToFQT]
    refine Subfield.add_mem _ (Subfield.mul_mem _ (Subfield.pow_mem _ ?_ _) (spToFQ_memD D a h1))
      (spToFQT_memD D w hw ts h2)
    split_ifs with hl
    · exact Subfield.subset_closure ⟨⟨w, hl⟩, hw, rfl⟩
    · exact Subfield.zero_mem _
end

mutual
/-- `splitSP`'s coefficients mention no variable of `D`. -/
theorem splitSP_free (D : List ℕ) : ∀ s : SP, ∀ t ∈ splitSP D s, ∀ v ∈ D, spMentions v t.2 = false
  | .c z, t, ht, v, _ => by
    simp only [splitSP, List.mem_singleton] at ht; subst ht; rfl
  | .p w ts, t, ht, v, hv => by
    simp only [splitSP] at ht
    exact splitT_free D w ts t ht v hv
theorem splitT_free (D : List ℕ) (w : ℕ) : ∀ ts : List (ℕ × SP),
    ∀ t ∈ splitSP.splitT D w ts, ∀ v ∈ D, spMentions v t.2 = false
  | [], t, ht, _, _ => by simp [splitSP.splitT] at ht
  | (e, a) :: ts, t, ht, v, hv => by
    simp only [splitSP.splitT, List.mem_append] at ht
    rcases ht with ht | ht
    · cases hi : D.idxOf? w with
      | some i =>
        rw [hi] at ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact splitSP_free D a u hu v hv
      | none =>
        rw [hi] at ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        have hwD : w ∉ D := fun hw => by
          rw [List.idxOf?_eq_none_iff] at hi; exact hi hw
        simp only [spMentions, spMentionsTs, splitSP_free D a u hu v hv, Bool.or_false,
          decide_eq_false_iff_not]
        rintro rfl; exact hwD hv
    · exact splitT_free D w ts t ht v hv
end

theorem mapM_isSome_of {α β : Type*} (f : α → Option β) :
    ∀ l : List α, (∀ a ∈ l, ∃ b, f a = some b) → ∃ bs, l.mapM f = some bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨bs, hbs⟩ := mapM_isSome_of f l fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨b :: bs, by simp [List.mapM_cons, hb, hbs]⟩

/-- **`constWP` succeeds on the canonical representative.** -/
theorem constWP_isSome (G n : ℕ) (y : FQ m) : ∃ ab, constWP (D := D) canonRep G n y = some ab := by
  have hf : ∀ s : SP, ∃ l, (splitSP D s).mapM (fun t =>
      (toKF canonRep D (spToFQ (m := m) t.2)).map fun c =>
        ((t.1 ++ List.replicate G 0, LvlK.cst n c) : List ℕ × LvlK ↥(subD m D) n)) = some l := by
    intro s
    refine mapM_isSome_of _ _ fun t ht => ?_
    have hmem := spToFQ_memD (m := m) D t.2 (splitSP_free D s t ht)
    have hk : ∀ v ∈ D, freeOfVar canonRep v (spToFQ (m := m) t.2) = true := fun v hv =>
      (freeOfVar_canonRep_of_mem D hmem hv).1
    unfold toKF
    split_ifs with h
    · exact ⟨_, rfl⟩
    · exact absurd hk h
  obtain ⟨a, ha⟩ := hf (repCanon y).n.val
  obtain ⟨b, hb⟩ := hf (repCanon y).d.val
  refine ⟨(WP.norm a, WP.norm b), ?_⟩
  unfold constWP
  rw [rep?_canonRep]
  simp only [Option.bind_eq_bind, Option.bind_some, ha, hb]
  rfl

/-! ## `wpEmb`'s arithmetic -/

section EmbArith

variable {n : ℕ} {V : ℕ}

theorem wpEmb_cst (a : LvlK ↥(subD m D) n) :
    wpEmb (WP.cst V a : WP m D n) = LvlK.mapF (subD m D).subtype n a := by
  rw [wpEmb_eq_evalW, evalW_cst, LvlK.mapRH_coe]

theorem wpEmb_add (p q : WP m D n) : wpEmb (WP.add p q) = wpEmb p + wpEmb q := by
  rw [wpEmb_eq_evalW, wpEmb_eq_evalW, wpEmb_eq_evalW, evalW_add]

theorem wpEmb_neg (p : WP m D n) : wpEmb (WP.neg p) = - wpEmb p := by
  rw [wpEmb_eq_evalW, wpEmb_eq_evalW, evalW_neg]

theorem wpEmb_mul {p q : WP m D n} (hp : WfV V p) (hq : WfV V q) :
    wpEmb (WP.mul p q) = wpEmb p * wpEmb q := by
  rw [wpEmb_eq_evalW, wpEmb_eq_evalW, wpEmb_eq_evalW, evalW_mul _ _ hp hq]

theorem wpEmb_pow {p : WP m D n} (hp : WfV V p) (e : ℕ) :
    wpEmb (WP.pow V p e) = wpEmb p ^ e := by
  rw [wpEmb_eq_evalW, wpEmb_eq_evalW, evalW_pow _ _ hp]

theorem wpEmb_fadd {a b : WP m D n × WP m D n} (ha1 : WfV V a.1) (ha2 : WfV V a.2) (hb1 : WfV V b.1)
    (hb2 : WfV V b.2) :
    wpEmb (fadd a b).1 = wpEmb a.1 * wpEmb b.2 + wpEmb b.1 * wpEmb a.2 ∧
      wpEmb (fadd a b).2 = wpEmb a.2 * wpEmb b.2 := by
  refine ⟨?_, wpEmb_mul ha2 hb2⟩
  show wpEmb (WP.add (WP.mul a.1 b.2) (WP.mul b.1 a.2)) = _
  rw [wpEmb_add, wpEmb_mul ha1 hb2, wpEmb_mul hb1 ha2]

theorem wf_fadd {a b : WP m D n × WP m D n} (ha1 : WfV V a.1) (ha2 : WfV V a.2) (hb1 : WfV V b.1)
    (hb2 : WfV V b.2) : WfV V (fadd a b).1 ∧ WfV V (fadd a b).2 :=
  ⟨wf_add (wf_mul ha1 hb2) (wf_mul hb1 ha2), wf_mul ha2 hb2⟩

/-- The level lift of a `WP`'s coefficients. -/
def WP.up (p : WP m D n) : WP m D (n + 1) := p.map fun u => (u.1, LvlK.up u.2)

theorem wf_up {p : WP m D n} (hp : WfV V p) : WfV V (WP.up p) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact hp u hu

theorem wpEmb_up (p : WP m D n) : wpEmb (WP.up p) = LvlK.up (wpEmb p) := by
  unfold wpEmb WP.up
  rw [List.map_map, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, map_mul, LvlK.mapF_up]
  rfl

end EmbArith

/-! ## Zero exponents -/

section ZeroAt
variable {n : ℕ}

/-- Every key is zero at the positions `Z`. -/
def ZeroAt (Z : ℕ → Prop) (p : WP m D n) : Prop := ∀ t ∈ p, ∀ j, Z j → t.1.getD j 0 = 0

theorem zeroAt_norm {Z : ℕ → Prop} {p : WP m D n} (h : ZeroAt Z p) : ZeroAt Z (WP.norm p) := by
  intro u hu j hj
  obtain ⟨v, hv, hvu⟩ := keys_norm hu
  rw [← hvu]; exact h v hv j hj

theorem zeroAt_add {Z : ℕ → Prop} {p q : WP m D n} (hp : ZeroAt Z p) (hq : ZeroAt Z q) :
    ZeroAt Z (WP.add p q) := by
  intro u hu j hj
  rcases keys_add hu with ⟨v, hv, hvu⟩ | ⟨v, hv, hvu⟩
  · rw [← hvu]; exact hp v hv j hj
  · rw [← hvu]; exact hq v hv j hj

theorem getD_zipWith_add : ∀ (a b : List ℕ) (j : ℕ), a.getD j 0 = 0 → b.getD j 0 = 0 →
    (List.zipWith (· + ·) a b).getD j 0 = 0
  | [], _, _, _, _ => by simp
  | _ :: _, [], _, _, _ => by simp
  | x :: a, y :: b, 0, ha, hb => by simp_all
  | x :: a, y :: b, j + 1, ha, hb => by
    simp only [List.zipWith_cons_cons, List.getD_cons_succ] at ha hb ⊢
    exact getD_zipWith_add a b j ha hb

theorem zeroAt_mul {Z : ℕ → Prop} {p q : WP m D n} (hp : ZeroAt Z p) (hq : ZeroAt Z q) :
    ZeroAt Z (WP.mul p q) := by
  intro u hu j hj
  obtain ⟨s, hs, t, ht, he⟩ := keys_mul hu
  rw [he]; exact getD_zipWith_add _ _ j (hp s hs j hj) (hq t ht j hj)

theorem zeroAt_cst (Z : ℕ → Prop) (V : ℕ) (a : LvlK ↥(subD m D) n) : ZeroAt Z (WP.cst V a : WP m D n) := by
  intro t ht j _
  simp only [WP.cst, List.mem_singleton] at ht
  subst ht; simp

theorem zeroAt_pow {Z : ℕ → Prop} {V : ℕ} {p : WP m D n} (hp : ZeroAt Z p) :
    ∀ e, ZeroAt Z (WP.pow V p e)
  | 0 => zeroAt_cst Z V 1
  | e + 1 => zeroAt_mul (zeroAt_pow hp e) hp

theorem zeroAt_mono {Z Z' : ℕ → Prop} {p : WP m D n} (h : ZeroAt Z p) (hZ : ∀ j, Z' j → Z j) :
    ZeroAt Z' p := fun t ht j hj => h t ht j (hZ j hj)

end ZeroAt

/-! ## The simulation invariant -/

section Sim

/-- **The checker state a mirror state stands for**: the tower mapped along `subD m D ⊆ FQ m`, each
pair `(A, B)` read as `wpEmb A / wpEmb B`, and the shifts `sh`. -/
noncomputable abbrev embSt (s : MSt m D) (sh : List (FQ m)) : StC (FQ m) :=
  ⟨s.n, TowerK.mapF (subD m D).subtype s.T,
    s.val.map fun pv => (pv.1, wpEmb pv.2.1 / wpEmb pv.2.2), sh⟩

/-- Every pair well formed (`V` variables), its denominator nonzero. -/
def MGood (V : ℕ) (s : MSt m D) : Prop :=
  ∀ pv ∈ s.val, WfV V pv.2.1 ∧ WfV V pv.2.2 ∧ wpEmb pv.2.2 ≠ 0

theorem embSt_n (s : MSt m D) (sh : List (FQ m)) : (embSt s sh).n = s.n := rfl

theorem embSt_get (s : MSt m D) (sh : List (FQ m)) (p : ℕ) :
    (embSt s sh).get p = (s.get p).map fun ab => wpEmb ab.1 / wpEmb ab.2 := by
  unfold StC.get MSt.get embSt
  simp only [List.find?_map, Option.map_map]
  rfl

theorem MGood.get {V : ℕ} {s : MSt m D} (h : MGood V s) {p : ℕ} {ab : WP m D s.n × WP m D s.n}
    (hg : s.get p = some ab) : WfV V ab.1 ∧ WfV V ab.2 ∧ wpEmb ab.2 ≠ 0 := by
  unfold MSt.get at hg
  cases hf : s.val.find? (·.1 = p) with
  | none => rw [hf] at hg; cases hg
  | some pv =>
    rw [hf] at hg
    simp only [Option.map_some, Option.some.injEq] at hg
    subst hg
    exact h pv (List.mem_of_find?_eq_some hf)

/-- A child read in the checker is a pair read in the mirror. -/
theorem embSt_get_some {V : ℕ} {s : MSt m D} {sh : List (FQ m)} (h : MGood V s) {p : ℕ}
    {v : LvlK (FQ m) s.n} (hg : (embSt s sh).get p = some v) :
    ∃ ab, s.get p = some ab ∧ v = wpEmb ab.1 / wpEmb ab.2 ∧ WfV V ab.1 ∧ WfV V ab.2 ∧
      wpEmb ab.2 ≠ 0 := by
  rw [embSt_get] at hg
  cases hs : s.get p with
  | none => rw [hs] at hg; cases hg
  | some ab =>
    rw [hs, Option.map_some] at hg
    exact ⟨ab, rfl, (Option.some.inj hg).symm, h.get hs⟩

theorem embSt_set (s : MSt m D) (sh : List (FQ m)) (p : ℕ) (ab : WP m D s.n × WP m D s.n) :
    embSt (s.set p ab) sh = (embSt s sh).set p (wpEmb ab.1 / wpEmb ab.2) := by
  simp only [embSt, MSt.set, StC.set]
  congr 1
  exact List.map_append ..

theorem MGood.set {V : ℕ} {s : MSt m D} (h : MGood V s) {p : ℕ} {ab : WP m D s.n × WP m D s.n}
    (h1 : WfV V ab.1) (h2 : WfV V ab.2) (h3 : wpEmb ab.2 ≠ 0) : MGood V (s.set p ab) := by
  show ∀ pv ∈ (s.val ++ [(p, ab)] : List (ℕ × WP m D s.n × WP m D s.n)),
    WfV V pv.2.1 ∧ WfV V pv.2.2 ∧ wpEmb pv.2.2 ≠ 0
  intro pv hpv
  rw [List.mem_append, List.mem_singleton] at hpv
  rcases hpv with hpv | rfl
  · exact h pv hpv
  · exact ⟨h1, h2, h3⟩

theorem MGood.push {V : ℕ} {s : MSt m D} (h : MGood V s) {st : StepK ↥(subD m D) s.n} {p : ℕ}
    {f : WP m D (s.n + 1) × WP m D (s.n + 1)} (h1 : WfV V f.1) (h2 : WfV V f.2)
    (h3 : wpEmb f.2 ≠ 0) : MGood V (s.push st p f) := by
  show ∀ pv ∈ ((s.val.map fun pv => (pv.1, (WP.up pv.2.1, WP.up pv.2.2))) ++ [(p, f)] :
      List (ℕ × WP m D (s.n + 1) × WP m D (s.n + 1))),
    WfV V pv.2.1 ∧ WfV V pv.2.2 ∧ wpEmb pv.2.2 ≠ 0
  intro pv hpv
  rw [List.mem_append, List.mem_singleton, List.mem_map] at hpv
  rcases hpv with ⟨pv0, hpv0, rfl⟩ | rfl
  · obtain ⟨g1, g2, g3⟩ := h pv0 hpv0
    refine ⟨wf_up g1, wf_up g2, ?_⟩
    show wpEmb (WP.up pv0.2.2) ≠ 0
    rw [wpEmb_up]
    exact (map_ne_zero LvlK.up).mpr g3
  · exact ⟨h1, h2, h3⟩

/-- The pushed state, read in the checker. -/
theorem embSt_push (s : MSt m D) (sh : List (FQ m)) (st : StepK ↥(subD m D) s.n) (p : ℕ)
    (f : WP m D (s.n + 1) × WP m D (s.n + 1)) (h : FQ m) :
    embSt (s.push st p f) (sh ++ [h]) =
      ⟨s.n + 1, TowerK.mapF (subD m D).subtype (s.T.snoc st),
        (s.val.map fun pv => (pv.1, LvlK.up (wpEmb pv.2.1 / wpEmb pv.2.2))) ++
          [(p, wpEmb f.1 / wpEmb f.2)],
        sh ++ [h]⟩ := by
  simp only [embSt, MSt.push, List.map_append, List.map_map, List.map_cons, List.map_nil]
  congr 2
  refine List.map_congr_left fun pv _ => ?_
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  show wpEmb (WP.up pv.2.1) / wpEmb (WP.up pv.2.2) = _
  rw [wpEmb_up, wpEmb_up, map_div₀]

theorem shK_zero {s : StC (FQ m)} (hsh : ∀ x ∈ s.sh, x = 0) (k : List ℤ) : s.shK k = 0 := by
  unfold StC.shK
  generalize s.sh = l at hsh
  induction k generalizing l with
  | nil => simp
  | cons a k ih =>
    cases l with
    | nil => simp
    | cons x l =>
      simp only [List.zip_cons_cons, List.foldr_cons]
      rw [hsh x List.mem_cons_self, ih l fun y hy => hsh y (List.mem_cons_of_mem _ hy)]
      simp

/-- Coefficients free of `D` (read on `canonRep`): the element is the image of one over `subD`. -/
theorem descend_of_coeffs {n : ℕ} {x : LvlK (FQ m) n}
    (h : ∀ c ∈ coeffsF n x, ∀ v ∈ D, freeOfVar canonRep v c = true) :
    ∃ w, descendLv (D := D) canonRep x = some w ∧ LvlK.mapF (subD m D).subtype n w = x := by
  obtain ⟨w0, hw0⟩ := mem_fieldRange_of_coeffsF (subD m D).subtype n x fun c hc =>
    ⟨⟨c, by show c ∈ FQ.otherSubD m D; exact freeOfVar_memOtherD canonRep D (h c hc)⟩, rfl⟩
  rw [LvlK.mapRH_coe] at hw0
  obtain ⟨w, hw⟩ := descendLv_isSome (D := D) w0
  rw [hw0] at hw
  exact ⟨w, hw, descendLv_spec canonRep hw⟩

end Sim

/-! ## One mirrored visit simulates one checker visit -/

/-- A `set` step of the mirror stands for the checker's `set`. -/
theorem sim_set {V : ℕ} {s : MSt m D} {sh : List (FQ m)} {p : ℕ} {ab : WP m D s.n × WP m D s.n}
    {v : LvlK (FQ m) s.n} (hG : MGood V s) (h1 : WfV V ab.1) (h2 : WfV V ab.2)
    (h3 : wpEmb ab.2 ≠ 0) (hv : wpEmb ab.1 / wpEmb ab.2 = v) :
    embSt (s.set p ab) ((embSt s sh).set p v).sh = (embSt s sh).set p v ∧ MGood V (s.set p ab) :=
  ⟨by rw [← hv]; exact embSt_set s sh p ab, hG.set h1 h2 h3⟩

theorem mapF_one' (n : ℕ) : LvlK.mapF (subD m D).subtype n 1 = 1 := by
  rw [← LvlK.mapRH_coe, map_one]

/-- Tower freeness of a pushed log step gives the step's coefficients free. -/
theorem free_log_coeffs {n : ℕ} {T : TowerK (FQ m) n} {u : LvlK (FQ m) n} {hu : u ≠ 0}
    (h : ∀ v ∈ D, towerFreeOfVar canonRep v (T.snoc (.log u hu)) = true) :
    ∀ c ∈ coeffsF n u, ∀ v ∈ D, freeOfVar canonRep v c = true := fun c hc v hv => by
  have := h v hv
  simp only [towerFreeOfVar, Bool.and_eq_true, List.all_eq_true] at this
  exact this.2 c hc

theorem free_exp_coeffs {n : ℕ} {T : TowerK (FQ m) n} {b : LvlK (FQ m) n}
    (h : ∀ v ∈ D, towerFreeOfVar canonRep v (T.snoc (.exp b)) = true) :
    ∀ c ∈ coeffsF n b, ∀ v ∈ D, freeOfVar canonRep v c = true := fun c hc v hv => by
  have := h v hv
  simp only [towerFreeOfVar, Bool.and_eq_true, List.all_eq_true] at this
  exact this.2 c hc

theorem embSt_push_eq (s : MSt m D) (sh : List (FQ m)) (st : StepK ↥(subD m D) s.n)
    (st' : StepK (FQ m) s.n) (p : ℕ) (h : FQ m) (f : WP m D (s.n + 1) × WP m D (s.n + 1))
    (g : LvlK (FQ m) (s.n + 1) → LvlK (FQ m) (s.n + 1))
    (hT : TowerK.mapF (subD m D).subtype (s.T.snoc st) = (TowerK.mapF (subD m D).subtype s.T).snoc st')
    (hg : g (LvlK.t s.n) = wpEmb f.1 / wpEmb f.2) :
    embSt (s.push st p f) (sh ++ [h]) = (embSt s sh).push st' p h g := by
  rw [embSt_push]
  unfold StC.push
  show _ = (⟨s.n + 1, (TowerK.mapF (subD m D).subtype s.T).snoc st',
    ((s.val.map fun pv => (pv.1, wpEmb pv.2.1 / wpEmb pv.2.2)).map fun pv => (pv.1, LvlK.up pv.2)) ++
      [(p, g (LvlK.t s.n))], sh ++ [h]⟩ : StC (FQ m))
  rw [hT, hg, List.map_map]
  rfl

section MapLemmas
variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']

theorem mapRH_combQK (φ : K →+* K') {n k : ℕ} (r : Fin k → ℚ) (g : Fin k → LvlK K n) :
    LvlK.mapRH φ n (combQK r g) = combQK r fun j => LvlK.mapRH φ n (g j) := by
  unfold combQK
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_ratCast]

theorem mapRH_combZ (φ : K →+* K') {n : ℕ} (e : Fin n → ℤ) (g : Fin n → LvlK K n) :
    LvlK.mapRH φ n (combZ e g) = combZ e fun j => LvlK.mapRH φ n (g j) :=
  mapRH_combQK φ _ g

theorem mapRH_radProdK (φ : K →+* K') {n k : ℕ} (e : Fin k → ℤ) (ρ : Fin k → LvlK K n) :
    LvlK.mapRH φ n (radProdK e ρ) = radProdK e fun j => LvlK.mapRH φ n (ρ j) := by
  unfold radProdK
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_zpow₀]

end MapLemmas

theorem theta_embSt (s : MSt m D) (sh : List (FQ m)) :
    (embSt s sh).T.theta = fun j => LvlK.mapRH (subD m D).subtype s.n (s.T.theta j) :=
  funext fun j => Risch.TB.Sup.mapF_theta _ s.T j

theorem rad_embSt (s : MSt m D) (sh : List (FQ m)) :
    (embSt s sh).T.rad = fun j => LvlK.mapRH (subD m D).subtype s.n (s.T.rad j) :=
  funext fun j => Risch.TB.Sup.mapF_rad _ s.T j

/-- **One mirrored visit simulates one checker visit.** From a mirror state standing for the checker's
state (`embSt`), a successful checker visit is matched by a successful mirrored visit whose state
stands for the checker's new state, provided the new tower is free of `D` (read on `canonRep`) and
the shifts so far are `0`. The mirror's pairs stay well formed with nonzero denominators. -/
theorem mvisit_sim (G : ℕ) {σ : List (FQ m)} {L : List (LedgerE (FQ m))} {sub : List (ExprK (FQ m))}
    {s : MSt m D} {sh : List (FQ m)} {p : ℕ} {a : AnnC (FQ m)} {c' : StC (FQ m)}
    (hG : MGood (D.length + G) s) (hsh : ∀ x ∈ sh, x = 0)
    (hv : VisitedC σ L sub (embSt s sh) p a c')
    (hfree : ∀ v ∈ D, towerFreeOfVar canonRep v c'.T = true) :
    ∃ s', mvisitW canonRep G σ L sub s p a = some s' ∧ embSt s' c'.sh = c' ∧
      MGood (D.length + G) s' := by
  cases hv with
  | x hn =>
    refine ⟨s.set p (WP.cst _ (LvlK.x s.n), WP.cst _ 1), ?_,
      sim_set hG (wf_cst _ _) (wf_cst _ _) ?_ ?_⟩
    · unfold mvisitW
      simp only [hn, Option.bind_eq_bind, Option.bind_some]
      rfl
    · rw [wpEmb_cst, ← LvlK.mapRH_coe, map_one]; exact one_ne_zero
    · rw [wpEmb_cst, wpEmb_cst, ← LvlK.mapRH_coe (n := s.n) _, map_one, div_one, LvlK.mapRH_coe]
      obtain ⟨ψ, hψ, hx, -⟩ := LvlK.mapF_hom (subD m D).subtype s.n
      rw [← hψ, hx]
  | cst c hn =>
    obtain ⟨ab, hab⟩ := constWP_isSome (D := D) G s.n c
    obtain ⟨w1, w2, -, -, -, -, hne, heq⟩ := constWP_spec canonRep G c hab
    refine ⟨s.set p ab, ?_, sim_set hG w1 w2 hne ?_⟩
    · unfold mvisitW
      simp only [hn, Option.bind_eq_bind, Option.bind_some, hab]
      rfl
    · rw [heq, mul_div_cancel_right₀ _ hne]
  | add b c vb vc hn hb hc =>
    obtain ⟨x, hx, rfl, x1, x2, x3⟩ := embSt_get_some hG hb
    obtain ⟨y, hy, rfl, y1, y2, y3⟩ := embSt_get_some hG hc
    obtain ⟨f1, f2⟩ := wf_fadd x1 x2 y1 y2
    obtain ⟨e1, e2⟩ := wpEmb_fadd x1 x2 y1 y2
    refine ⟨s.set p (fadd x y), ?_, sim_set hG f1 f2 (by rw [e2]; exact mul_ne_zero x3 y3) ?_⟩
    · unfold mvisitW
      simp only [hn, Option.bind_eq_bind, Option.bind_some, hx, hy]
      rfl
    · rw [e1, e2]; show _ = wpEmb x.1 / wpEmb x.2 + wpEmb y.1 / wpEmb y.2
      rw [div_add_div _ _ x3 y3]; congr 1; ring
  | mul b c vb vc hn hb hc =>
    obtain ⟨x, hx, rfl, x1, x2, x3⟩ := embSt_get_some hG hb
    obtain ⟨y, hy, rfl, y1, y2, y3⟩ := embSt_get_some hG hc
    refine ⟨s.set p (WP.mul x.1 y.1, WP.mul x.2 y.2), ?_,
      sim_set hG (wf_mul x1 y1) (wf_mul x2 y2) (by rw [wpEmb_mul x2 y2]; exact mul_ne_zero x3 y3) ?_⟩
    · unfold mvisitW
      simp only [hn, Option.bind_eq_bind, Option.bind_some, hx, hy]
      rfl
    · show wpEmb (WP.mul x.1 y.1) / wpEmb (WP.mul x.2 y.2) = _
      rw [wpEmb_mul x1 y1, wpEmb_mul x2 y2]; show _ = wpEmb x.1 / wpEmb x.2 * (wpEmb y.1 / wpEmb y.2)
      rw [div_mul_div_comm]
  | neg b vb hn hb =>
    obtain ⟨x, hx, rfl, x1, x2, x3⟩ := embSt_get_some hG hb
    refine ⟨s.set p (WP.neg x.1, x.2), ?_, sim_set hG (wf_neg x1) x2 x3 ?_⟩
    · unfold mvisitW
      simp only [hn, Option.bind_eq_bind, Option.bind_some, hx]
      rfl
    · show wpEmb (WP.neg x.1) / wpEmb x.2 = _
      rw [wpEmb_neg, neg_div]
  | inv b vb hn hb h0 =>
    obtain ⟨x, hx, rfl, x1, x2, x3⟩ := embSt_get_some hG hb
    have hA : wpEmb x.1 ≠ 0 := fun h => h0 (by rw [h, zero_div])
    refine ⟨s.set p (x.2, x.1), ?_, sim_set hG x2 x1 hA ?_⟩
    · unfold mvisitW
      simp only [hn, Option.bind_eq_bind, Option.bind_some, hx]
      rfl
    · show wpEmb x.2 / wpEmb x.1 = _
      exact (inv_div _ _).symm
  | zpow b z vb hn hb h0 =>
    obtain ⟨x, hx, rfl, x1, x2, x3⟩ := embSt_get_some hG hb
    by_cases hz : 0 ≤ z
    · refine ⟨s.set p (WP.pow _ x.1 z.toNat, WP.pow _ x.2 z.toNat), ?_,
        sim_set hG (wf_pow x1 _) (wf_pow x2 _) (by rw [wpEmb_pow x2]; exact pow_ne_zero _ x3) ?_⟩
      · unfold mvisitW
        simp only [hn, Option.bind_eq_bind, Option.bind_some, hx, hz, ↓reduceIte]
        rfl
      · show wpEmb (WP.pow _ x.1 z.toNat) / wpEmb (WP.pow _ x.2 z.toNat) = _
        rw [wpEmb_pow x1, wpEmb_pow x2, ← div_pow]
        conv_rhs => rw [← Int.toNat_of_nonneg hz]
        exact (zpow_natCast _ _).symm
    · have hA : wpEmb x.1 ≠ 0 := fun h => h0 (by omega) (by rw [h, zero_div])
      refine ⟨s.set p (WP.pow _ x.2 z.natAbs, WP.pow _ x.1 z.natAbs), ?_,
        sim_set hG (wf_pow x2 _) (wf_pow x1 _) (by rw [wpEmb_pow x1]; exact pow_ne_zero _ hA) ?_⟩
      · unfold mvisitW
        simp only [hn, Option.bind_eq_bind, Option.bind_some, hx, hz, ↓reduceIte]
        rfl
      · show wpEmb (WP.pow _ x.2 z.natAbs) / wpEmb (WP.pow _ x.1 z.natAbs) = _
        rw [wpEmb_pow x1, wpEmb_pow x2, ← div_pow]
        have : z = -(z.natAbs : ℤ) := by omega
        conv_rhs => rw [this]
        change _ = (wpEmb x.1 / wpEmb x.2 : LvlK (FQ m) s.n) ^ (-(z.natAbs : ℤ))
        rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div]
  | genL b vb hv0 h hn hb =>
    obtain ⟨x, hx, hvx, x1, x2, x3⟩ := embSt_get_some hG hb
    obtain ⟨w, hw, hmw⟩ := descend_of_coeffs (n := s.n) (D := D) (free_log_coeffs hfree)
    subst hmw
    have hw0 : w ≠ 0 := fun h0 => hv0 (by rw [h0, ← LvlK.mapRH_coe, map_zero])
    obtain ⟨hc, hhc⟩ := constWP_isSome (D := D) G (s.n + 1) h
    obtain ⟨c1, c2, -, -, -, -, cne, ceq⟩ := constWP_spec canonRep G h hhc
    let t : WP m D (s.n + 1) × WP m D (s.n + 1) :=
      (WP.cst (D.length + G) (LvlK.t s.n), WP.cst (D.length + G) 1)
    have t1 : WfV (D.length + G) t.1 := wf_cst _ _
    have t2 : WfV (D.length + G) t.2 := wf_cst _ _
    obtain ⟨f1, f2⟩ := wf_fadd (b := (WP.neg hc.1, hc.2)) t1 t2 (wf_neg c1) c2
    obtain ⟨e1, e2⟩ := wpEmb_fadd (b := (WP.neg hc.1, hc.2)) t1 t2 (wf_neg c1) c2
    have ht1 : wpEmb t.1 = LvlK.t s.n := by
      show wpEmb (WP.cst _ (LvlK.t s.n) : WP m D (s.n + 1)) = _
      rw [wpEmb_cst, LvlK.mapF_t]
    have ht2 : wpEmb t.2 = 1 := by
      show wpEmb (WP.cst _ 1 : WP m D (s.n + 1)) = _
      rw [wpEmb_cst, mapF_one']
    have hB : wpEmb (fadd t (WP.neg hc.1, hc.2)).2 ≠ 0 := by rw [e2, ht2, one_mul]; exact cne
    refine ⟨s.push (.log w hw0) p (fadd t (WP.neg hc.1, hc.2)), ?_, ?_, hG.push f1 f2 hB⟩
    · unfold mvisitW
      simp only [hn, Option.bind_eq_bind, Option.bind_some, hx, hhc]
      rw [← hvx, hw]
      simp only [Option.bind_some, hw0, ↓reduceDIte]
      rfl
    · refine embSt_push_eq s sh _ _ p h _ _ (TowerK.mapF_log (subD m D).subtype s.T w hw0) ?_
      rw [e1, e2, ht1, ht2, one_mul, wpEmb_neg, ceq]
      show LvlK.t s.n - LvlK.cst (s.n + 1) h = _
      rw [eq_div_iff cne]
      have key : ∀ a b c : LvlK (FQ m) (s.n + 1), (a - b) * c = a * c + -(b * c) * 1 :=
        fun a b c => by ring
      exact key _ _ _
  | genE b vb d c q m' hn hb hd hlen hq =>
    obtain ⟨x, hx, hvx, x1, x2, x3⟩ := embSt_get_some hG hb
    obtain ⟨a1, -, ha1⟩ := descend_of_coeffs (n := s.n) (D := D) (free_exp_coeffs hfree)
    have hd' : ((d : ℕ) : LvlK (FQ m) s.n) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hy : vb - LvlK.cst s.n q = LvlK.mapF (subD m D).subtype s.n
        ((d : LvlK ↥(subD m D) s.n) * a1 - combZ (vecOf c s.n) s.T.theta) := by
      rw [← LvlK.mapRH_coe, map_sub, map_mul, map_natCast, mapRH_combZ, ← theta_embSt s sh,
        LvlK.mapRH_coe, ha1]
      have key : ∀ (u v z dd : LvlK (FQ m) s.n), dd ≠ 0 → u - v = dd * ((u - v + z) / dd) - z :=
        fun u v z dd h => by field_simp; ring
      exact key _ _ _ _ hd'
    obtain ⟨w, hw⟩ := descendLv_isSome (D := D) (n := s.n)
      ((d : LvlK ↥(subD m D) s.n) * a1 - combZ (vecOf c s.n) s.T.theta)
    have hmw := descendLv_spec canonRep hw
    rw [← hy] at hw hmw
    obtain ⟨cb, hcb⟩ := constWP_isSome (D := D) G (s.n + 1) (combB σ L m')
    obtain ⟨c1, c2, -, -, -, -, cne, ceq⟩ := constWP_spec canonRep G _ hcb
    let r : LvlK ↥(subD m D) (s.n + 1) :=
      npowB (LvlK.t s.n) d * LvlK.up (radProdK (fun j => - vecOf c s.n j) s.T.rad)
    let arg' : LvlK ↥(subD m D) s.n :=
      (w + combZ (vecOf c s.n) s.T.theta) / ((d : ℕ) : LvlK ↥(subD m D) s.n)
    have harg : LvlK.mapF (subD m D).subtype s.n arg' =
        (vb - LvlK.cst s.n q + combZ (vecOf c s.n) (embSt s sh).T.theta) /
          ((d : ℕ) : LvlK (FQ m) s.n) := by
      show LvlK.mapF _ s.n ((w + combZ (vecOf c s.n) s.T.theta) / ((d : ℕ) : LvlK ↥(subD m D) s.n)) = _
      rw [← LvlK.mapRH_coe, map_div₀, map_add, map_natCast, mapRH_combZ, LvlK.mapRH_coe, hmw,
        theta_embSt s sh]
      simp only [LvlK.mapRH_coe]
    have hr : LvlK.mapF (subD m D).subtype (s.n + 1) r =
        npowB (LvlK.t s.n) d * LvlK.up (radProdK (fun j => - vecOf c s.n j) (embSt s sh).T.rad) := by
      show LvlK.mapF _ (s.n + 1) (npowB (LvlK.t s.n) d *
        LvlK.up (radProdK (fun j => - vecOf c s.n j) s.T.rad)) = _
      rw [← LvlK.mapRH_coe, map_mul, npowB_eq, npowB_eq, map_pow, LvlK.mapRH_coe, LvlK.mapF_t,
        LvlK.mapF_up, ← LvlK.mapRH_coe, mapRH_radProdK, rad_embSt s sh]
    have hB : wpEmb (WP.mul (WP.cst (D.length + G) r) cb.1, cb.2).2 ≠ 0 := cne
    refine ⟨s.push (.exp arg') p (WP.mul (WP.cst (D.length + G) r) cb.1, cb.2), ?_, ?_,
      hG.push (wf_mul (wf_cst _ _) c1) c2 hB⟩
    · unfold mvisitW
      simp only [hn, Option.bind_eq_bind, Option.bind_some, hx, hcb]
      rw [← hvx, hw]
      rfl
    · refine embSt_push_eq s sh _ _ p 0 _ _ ?_ ?_
      · show TowerK.snoc _ (.exp (LvlK.mapF _ s.n arg')) = _
        rw [harg]
      · show _ = wpEmb (WP.mul (WP.cst (D.length + G) r) cb.1) / wpEmb cb.2
        rw [wpEmb_mul (wf_cst _ _) c1, wpEmb_cst, hr, ceq]
        have key : ∀ (A : LvlK (FQ m) (s.n + 1)) (R Y : LvlK (FQ m) s.n) (B : LvlK (FQ m) (s.n + 1)),
            B ≠ 0 → A * LvlK.up (R * Y) = A * LvlK.up R * (LvlK.up Y * B) / B := fun A R Y B h => by
          rw [map_mul]; field_simp
        exact key _ _ _ _ cne
  | rwE b vb k m' q hn hb hlen hvq hq =>
    obtain ⟨x, hx, hvx, x1, x2, x3⟩ := embSt_get_some hG hb
    obtain ⟨cb, hcb⟩ := constWP_isSome (D := D) G s.n (combB σ L m')
    obtain ⟨c1, c2, -, -, -, -, cne, ceq⟩ := constWP_spec canonRep G _ hcb
    refine ⟨s.set p (WP.mul (WP.cst (D.length + G) (radProdK (vecOf k s.n) s.T.rad)) cb.1, cb.2), ?_,
      sim_set hG (wf_mul (wf_cst _ _) c1) c2 cne ?_⟩
    · unfold mvisitW
      simp only [hn, Option.bind_eq_bind, Option.bind_some, hcb]
      rfl
    · show wpEmb (WP.mul (WP.cst (D.length + G) (radProdK (vecOf k s.n) s.T.rad)) cb.1) / wpEmb cb.2 = _
      rw [wpEmb_mul (wf_cst _ _) c1, wpEmb_cst, ceq, ← LvlK.mapRH_coe, mapRH_radProdK, ← rad_embSt s sh]
      have key : ∀ (R Y B : LvlK (FQ m) s.n), B ≠ 0 → R * (Y * B) / B = R * Y :=
        fun R Y B h => by field_simp
      exact key _ _ _ cne
  | rwL b vb N k m' hn hb hv0 hN hlen hpow =>
    obtain ⟨lam, hlam⟩ := constWP_isSome (D := D) G s.n ((combA σ L m' - 0) / (N : FQ m))
    obtain ⟨l1, l2, -, -, -, -, lne, leq⟩ := constWP_spec canonRep G _ hlam
    let pc : WP m D s.n × WP m D s.n :=
      (WP.cst (D.length + G) (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta),
        WP.cst (D.length + G) 1)
    obtain ⟨f1, f2⟩ := wf_fadd (a := pc) (wf_cst _ _) (wf_cst _ _) l1 l2
    obtain ⟨e1, e2⟩ := wpEmb_fadd (a := pc) (wf_cst _ _) (wf_cst _ _) l1 l2
    have hp2 : wpEmb pc.2 = 1 := by
      show wpEmb (WP.cst _ 1 : WP m D s.n) = _
      rw [wpEmb_cst, mapF_one']
    refine ⟨s.set p (fadd pc lam), ?_,
      sim_set hG f1 f2 (by rw [e2, hp2, one_mul]; exact lne) ?_⟩
    · unfold mvisitW
      simp only [hn, Option.bind_eq_bind, Option.bind_some, hlam]
      rfl
    · rw [e1, e2, hp2, leq, shK_zero (s := embSt s sh) hsh, sub_zero]
      have hp1 : wpEmb pc.1 = combQK (fun j => (vecOf k s.n j : ℚ) / N) (embSt s sh).T.theta := by
        show wpEmb (WP.cst _ (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta) : WP m D s.n) = _
        rw [wpEmb_cst, ← LvlK.mapRH_coe, mapRH_combQK, ← theta_embSt s sh]
      rw [hp1]
      have key : ∀ (Q Y B : LvlK (FQ m) s.n), B ≠ 0 → (Q * B + Y * B * 1) / (1 * B) = Q + Y :=
        fun Q Y B h => by field_simp
      exact key _ _ _ lne

/-! ## The mirrored walk simulates the checker's walk -/

/-- A checker visit only extends the tower (by one step) and the shifts. -/
theorem visited_mono {σ : List (FQ m)} {L : List (LedgerE (FQ m))} {sub : List (ExprK (FQ m))}
    {c c' : StC (FQ m)} {p : ℕ} {a : AnnC (FQ m)} (h : VisitedC σ L sub c p a c') :
    (∀ v, towerFreeOfVar canonRep v c'.T = true → towerFreeOfVar canonRep v c.T = true) ∧
      ∃ l, c'.sh = c.sh ++ l := by
  cases h with
  | genL b vb hv h' hn hb =>
    refine ⟨fun v hv' => ?_, [h'], rfl⟩
    simp only [StC.push, towerFreeOfVar, Bool.and_eq_true] at hv'
    exact hv'.1
  | genE b vb d c q m hn hb hd hl hq =>
    refine ⟨fun v hv' => ?_, [0], rfl⟩
    simp only [StC.push, towerFreeOfVar, Bool.and_eq_true] at hv'
    exact hv'.1
  | _ => exact ⟨fun _ h => h, [], by simp [StC.set]⟩

theorem foldlM_ok_cons {α β ε : Type*} (f : β → α → Except ε β) (a : α) (l : List α) (b c : β)
    (h : (a :: l).foldlM f b = .ok c) : ∃ b', f b a = .ok b' ∧ l.foldlM f b' = .ok c := by
  rw [List.foldlM_cons] at h
  cases hf : f b a with
  | error e => rw [hf] at h; cases h
  | ok b' => rw [hf] at h; exact ⟨b', rfl, h⟩

/-- The checker's walk only extends the tower and the shifts. -/
theorem walk_mono {σ : List (FQ m)} {L : List (LedgerE (FQ m))} {sub : List (ExprK (FQ m))} :
    ∀ (vs : List (ℕ × AnnC (FQ m))) (c c' : StC (FQ m)), (∀ pa ∈ vs, ∀ u h, pa.2 ≠ .genW u h) →
      vs.foldlM (fun s pa => visitC σ L sub s pa.1 pa.2) c = .ok c' →
      (∀ v, towerFreeOfVar canonRep v c'.T = true → towerFreeOfVar canonRep v c.T = true) ∧
        ∃ l, c'.sh = c.sh ++ l
  | [], c, c', _, h => by cases h; exact ⟨fun _ h => h, [], by simp⟩
  | pa :: vs, c, c', hw, h => by
    obtain ⟨c1, h1, h2⟩ := foldlM_ok_cons _ _ _ _ _ h
    obtain ⟨-, hV⟩ := visitC_ok (hw pa List.mem_cons_self) h1
    obtain ⟨t1, l1, e1⟩ := visited_mono hV
    obtain ⟨t2, l2, e2⟩ := walk_mono vs c1 c' (fun x hx => hw x (List.mem_cons_of_mem _ hx)) h2
    exact ⟨fun v hv => t1 v (t2 v hv), l1 ++ l2, by rw [e2, e1, List.append_assoc]⟩

/-- **The mirrored walk simulates the checker's walk.** -/
theorem mwalk_sim (G : ℕ) {σ : List (FQ m)} {L : List (LedgerE (FQ m))} {sub : List (ExprK (FQ m))} :
    ∀ (vs : List (ℕ × AnnC (FQ m))) (s : MSt m D) (c' : StC (FQ m)) (sh : List (FQ m)),
      MGood (D.length + G) s → (∀ pa ∈ vs, ∀ u h, pa.2 ≠ .genW u h) →
      vs.foldlM (fun s pa => visitC σ L sub s pa.1 pa.2) (embSt s sh) = .ok c' →
      (∀ v ∈ D, towerFreeOfVar canonRep v c'.T = true) → (∀ x ∈ c'.sh, x = 0) →
      ∃ s', vs.foldlM (fun s pa => mvisitW canonRep G σ L sub s pa.1 pa.2) s = some s' ∧
        embSt s' c'.sh = c' ∧ MGood (D.length + G) s'
  | [], s, c', sh, hG, _, h, _, _ => by
    cases h; exact ⟨s, rfl, rfl, hG⟩
  | pa :: vs, s, c', sh, hG, hw, h, hT, hsh => by
    obtain ⟨c1, h1, h2⟩ := foldlM_ok_cons _ _ _ _ _ h
    obtain ⟨-, hV⟩ := visitC_ok (hw pa List.mem_cons_self) h1
    have hw' : ∀ x ∈ vs, ∀ u h, x.2 ≠ .genW u h := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    obtain ⟨t2, l2, e2⟩ := walk_mono vs c1 c' hw' h2
    obtain ⟨-, l1, e1⟩ := visited_mono hV
    have hsh1 : ∀ x ∈ sh, x = 0 := fun x hx => hsh x (by
      rw [e2, e1]; exact List.mem_append_left _ (List.mem_append_left _ hx))
    obtain ⟨s1, hs1, he1, hG1⟩ := mvisit_sim G hG hsh1 hV fun v hv => t2 v (hT v hv)
    rw [← he1] at h2
    obtain ⟨s', hs', he', hG'⟩ := mwalk_sim G vs s1 c' c1.sh hG1 hw' h2 hT hsh
    refine ⟨s', ?_, he', hG'⟩
    rw [List.foldlM_cons, hs1]
    exact hs'

/-! ## The mirror's pair for the run's `top` -/

theorem noW_of_hasW {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {c : RepCertC K₀ (FQ m)}
    (h : c.hasW = false) : ∀ pa ∈ c.visit, ∀ u hh, pa.2 ≠ .genW u hh := by
  intro pa hpa u hh he
  have := List.any_eq_false.mp h pa hpa
  rw [he] at this
  exact this rfl

/-- **The mirror's pair for `top`.** On a checked certificate without a witness generator, whose tower
is free of `D` and whose shifts are `0`, the mirrored walk returns a well-formed pair `(A, B)` with
`wpEmb B ≠ 0` and `top = wpEmb A / wpEmb B`. -/
theorem mwalk_top {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀] (G : ℕ) (ι : K₀ → FQ m)
    (J : ℕ) (σ : List (FQ m)) (e : ExprK (FQ m)) (c : RepCertC K₀ (FQ m)) (o : RepOutC K₀ (FQ m))
    (h : repOfC ι J σ e c = .ok o) (hw : c.hasW = false)
    (hT : ∀ v ∈ D, towerFreeOfVar canonRep v o.T = true) (hsh : ∀ x ∈ o.sh, x = 0) :
    ∃ A B, mwalkW (D := D) canonRep G o.n σ c.ledger e.subterms c.visit = some (A, B) ∧
      WfV (D.length + G) A ∧ WfV (D.length + G) B ∧ wpEmb B ≠ 0 ∧ o.top = wpEmb A / wpEmb B := by
  obtain ⟨-, -, -, s, hwk, -, v, dsc, hgv, rfl⟩ := repOfC_ok_walk h
  have hinit : (StC.init : StC (FQ m)) = embSt (⟨0, .base, []⟩ : MSt m D) [] := rfl
  unfold walkC at hwk
  rw [hinit] at hwk
  obtain ⟨s', hs', he, hG⟩ := mwalk_sim G c.visit ⟨0, .base, []⟩ s [] (fun _ h => by simp at h)
    (noW_of_hasW hw) hwk hT hsh
  generalize s.sh = sh0 at he
  subst he
  obtain ⟨ab, hab, rfl, h1, h2, h3⟩ := embSt_get_some hG hgv
  refine ⟨ab.1, ab.2, ?_, h1, h2, h3, rfl⟩
  unfold mwalkW
  simp only [Option.bind_eq_bind, hs', Option.bind_some, hab, dite_true]
  rfl

end Risch.S2b.RadDyn
