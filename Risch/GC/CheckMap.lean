import Risch.GC.Defs

/-!
# L1: `checkMax` commutes with injective field maps (ADR 0065 §11.5, §11.7; C0 obligation O3, injective case)

For an injective ring hom of fields `φ : K →+* L`, map a curve, an order basis and a maximality certificate
coefficientwise (`CPolynomial.mapRingHom φ` on every polynomial). Then `checkMaxAt` and `checkMax` give the same
answer before and after (`checkMaxAt_map`, `checkMax_map`), and `Curve.atInf` commutes with the map
(`atInf_map`). Every operation the checker performs (ring operations, `==`, Laplace determinants, `yreduce`,
`cmul`, `derivative`, `%` by a polynomial, `natDegree`) commutes with `φ` or is preserved by its injectivity.
-/

namespace Risch.GC.CM

open CompPoly

variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]

/-- Coefficients along `φ`. -/
abbrev pm (φ : K →+* L) : Poly K →+* Poly L := CPolynomial.mapRingHom φ

section Poly

variable (φ : K →+* L)

lemma toPoly_pm (a : Poly K) : (pm φ a).toPoly = (a.toPoly).map φ := CPolynomial.toPoly_mapRingHom φ a

lemma pm_injective : Function.Injective (pm φ) := by
  intro a b h
  apply CPolynomial.toPoly_injective
  have := congrArg CPolynomial.toPoly h
  rw [toPoly_pm, toPoly_pm] at this
  exact Polynomial.map_injective φ φ.injective this

lemma beq_pm (a b : Poly K) : (pm φ a == pm φ b) = (a == b) := by
  by_cases h : a = b
  · simp [h]
  · have : pm φ a ≠ pm φ b := fun h' => h (pm_injective φ h')
    simp [h, this]

lemma bne_pm (a b : Poly K) : (pm φ a != pm φ b) = (a != b) := by
  simp only [bne, beq_pm]

lemma natDegree_pm (a : Poly K) : (pm φ a).natDegree = a.natDegree := by
  rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly, toPoly_pm,
    Polynomial.natDegree_map_eq_of_injective φ.injective]

lemma coeff_pm (a : Poly K) (i : ℕ) : (pm φ a).coeff i = φ (a.coeff i) := by
  rw [CPolynomial.coeff_toPoly, CPolynomial.coeff_toPoly, toPoly_pm, Polynomial.coeff_map]

lemma leadingCoeff_pm (a : Poly K) : (pm φ a).leadingCoeff = φ a.leadingCoeff := by
  rw [CPolynomial.leadingCoeff_toPoly, CPolynomial.leadingCoeff_toPoly, toPoly_pm,
    Polynomial.leadingCoeff_map_of_injective φ.injective]

lemma derivative_pm (a : Poly K) : pm φ (CPolynomial.derivative a) = CPolynomial.derivative (pm φ a) := by
  apply CPolynomial.toPoly_injective
  rw [toPoly_pm, CPolynomial.derivative_toPoly, CPolynomial.derivative_toPoly, toPoly_pm, Polynomial.derivative_map]

lemma mod_pm (a b : Poly K) : pm φ (a % b) = pm φ a % pm φ b := by
  apply CPolynomial.toPoly_injective
  show (pm φ (a.mod b)).toPoly = ((pm φ a).mod (pm φ b)).toPoly
  rw [toPoly_pm, CPolynomial.mod_toPoly_eq_smul_mod, CPolynomial.mod_toPoly_eq_smul_mod, toPoly_pm, toPoly_pm,
    leadingCoeff_pm, Polynomial.map_smul, Polynomial.map_mod, map_inv₀]

lemma pCK_pm (c : K) : pm φ (pCK c) = pCK (φ c) := CPolynomial.mapRingHom_C φ c

lemma pXK_pm : pm φ (pXK : Poly K) = pXK := CPolynomial.mapRingHom_X φ

end Poly

section Lists

variable (φ : K →+* L)

/-- Lists and matrices mapped entrywise. -/
abbrev LM (u : List (Poly K)) : List (Poly L) := u.map (pm φ)
abbrev MM (A : Mat K) : Mat L := A.map (LM φ)

lemma lget_LM (u : List (Poly K)) (i : ℕ) : lget (LM φ u) i = pm φ (lget u i) := by
  simp only [lget, LM, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases u[i]? <;> simp

lemma ladd_LM (u v : List (Poly K)) : ladd (LM φ u) (LM φ v) = LM φ (ladd u v) := by
  simp only [ladd, LM, List.length_map, List.map_map]
  congr 1; funext i; simp [lget_LM]

lemma lscale_LM (a : Poly K) (u : List (Poly K)) : lscale (pm φ a) (LM φ u) = LM φ (lscale a u) := by
  simp [lscale, LM, List.map_map, Function.comp_def]

lemma lneg_LM (u : List (Poly K)) : lneg (LM φ u) = LM φ (lneg u) := by
  simp [lneg, LM, List.map_map, Function.comp_def]

lemma sum_pm (l : List (Poly K)) : (l.map (pm φ)).sum = pm φ l.sum := (map_list_sum (pm φ) l).symm

lemma lmul_LM (u v : List (Poly K)) : lmul (LM φ u) (LM φ v) = LM φ (lmul u v) := by
  simp only [lmul, LM, List.length_map, List.map_map]
  congr 1; funext k
  simp only [Function.comp_apply, lget_LM, ← map_mul]
  rw [← sum_pm, List.map_map]; rfl

lemma leqN_LM (n : ℕ) (u v : List (Poly K)) : leqN n (LM φ u) (LM φ v) = leqN n u v := by
  simp [leqN, lget_LM, beq_pm, LM]

lemma take_LM (u : List (Poly K)) (d : ℕ) : (LM φ u).take d = LM φ (u.take d) := by
  simp [LM, List.map_take]

lemma replicate_LM (k : ℕ) : List.replicate k (0 : Poly L) = LM φ (List.replicate k 0) := by
  simp [LM, List.map_replicate]

lemma yreduce_LM (n : ℕ) (low u : List (Poly K)) :
    yreduce n (LM φ low) (LM φ u) = LM φ (yreduce n low u) := by
  simp only [yreduce]
  have key : ∀ (l : List ℕ) (w : List (Poly K)),
      l.foldl (fun w _ =>
          let d := w.length - 1
          let c := lget w d
          ladd (w.take d) (List.replicate (d - n) 0 ++ (LM φ low).map fun a => -(c * a))) (LM φ w) =
        LM φ (l.foldl (fun w _ =>
          let d := w.length - 1
          let c := lget w d
          ladd (w.take d) (List.replicate (d - n) 0 ++ low.map fun a => -(c * a))) w) := by
    intro l
    induction l with
    | nil => intro w; rfl
    | cons x l ih =>
      intro w
      simp only [List.foldl_cons]
      rw [← ih]
      congr 1
      simp only [LM, List.length_map, lget_LM]
      have h2 : List.replicate (w.length - 1 - n) 0 ++
          List.map (fun a => -((pm φ) (lget w (w.length - 1)) * a)) (List.map (pm φ) low) =
          LM φ (List.replicate (w.length - 1 - n) 0 ++ List.map (fun a => -(lget w (w.length - 1) * a)) low) := by
        simp [LM, List.map_append, List.map_replicate, List.map_map, Function.comp_def]
      have h1 : List.take (w.length - 1) (List.map (pm φ) w) = LM φ (List.take (w.length - 1) w) := take_LM φ w _
      rw [h1, h2]; exact ladd_LM φ _ _
  simp only [LM, List.length_map] at key ⊢
  rw [key]
  simp [List.map_map, Function.comp_def, lget_LM]

lemma mget_MM (A : Mat K) (i j : ℕ) : mget (MM φ A) i j = pm φ (mget A i j) := by
  simp only [mget, MM, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : A[i]? with
  | none => simp
  | some r => simpa [lget, List.getD_eq_getElem?_getD] using lget_LM φ r j

lemma mmul_MM (A B : Mat K) (r s c : ℕ) : mmul (MM φ A) (MM φ B) r s c = MM φ (mmul A B r s c) := by
  simp only [mmul, MM, LM, List.map_map]
  congr 1; funext i; simp only [Function.comp_apply, List.map_map]; congr 1; funext j
  simp only [Function.comp_apply, mget_MM, ← map_mul]
  rw [← sum_pm, List.map_map]; rfl

lemma mid_MM (n : ℕ) : (mid n : Mat L) = MM φ (mid n) := by
  simp only [mid, MM, LM, List.map_map]
  congr 1; funext i; simp only [Function.comp_apply, List.map_map]; congr 1; funext j
  simp only [Function.comp_apply]; split_ifs <;> simp

lemma meq_MM (A B : Mat K) (r c : ℕ) : meq (MM φ A) (MM φ B) r c = meq A B r c := by
  simp [meq, mget_MM, beq_pm]

lemma detAux_pm (a : ℕ → ℕ → Poly K) :
    ∀ rs cols, detAux (fun i j => pm φ (a i j)) rs cols = pm φ (detAux a rs cols)
  | [], _ => by simp [detAux]
  | r :: rs, cols => by
    simp only [detAux]
    rw [← sum_pm, List.map_map]
    congr 1
    apply List.map_congr_left; intro j _
    simp only [Function.comp_apply, detAux_pm a rs, map_mul]
    split_ifs <;> simp

lemma mdet_MM (A : Mat K) (n : ℕ) : mdet (MM φ A) n = pm φ (mdet A n) := by
  simp only [mdet]
  have : mget (MM φ A) = fun i j => pm φ (mget A i j) := by funext i j; exact mget_MM φ A i j
  rw [this, detAux_pm]

end Lists

section Structs

variable (φ : K →+* L)

/-- A curve, an order basis and a certificate with coefficients mapped along `φ`. -/
def mapC (C : Curve K) : Curve L := ⟨C.n, LM φ C.low⟩
def mapB (B : OrderBasis K) : OrderBasis L := ⟨B.num.map (LM φ), LM φ B.den⟩
def mapMC (c : MaxCert K) : MaxCert L where
  one := LM φ c.one
  m := c.m.map (MM φ)
  p := pm φ c.p
  e := c.e
  a := pm φ c.a
  a₂ := pm φ c.a₂
  w := pm φ c.w
  al' := pm φ c.al'
  be' := pm φ c.be'
  s := pm φ c.s
  t := pm φ c.t
  U := MM φ c.U
  V := MM φ c.V
  Vi := MM φ c.Vi
  d := LM φ c.d
  g := LM φ c.g
  h := LM φ c.h
  al := LM φ c.al
  be := LM φ c.be
  k := c.k
  ch := c.ch.map (MM φ)
  chW := c.chW.map (·.map (MM φ))
  Cw := c.Cw.map (MM φ)
  Psi := MM φ c.Psi
  R := MM φ c.R

@[simp] lemma mapMC_one (c : MaxCert K) : (mapMC φ c).one = LM φ c.one := rfl
@[simp] lemma mapMC_m (c : MaxCert K) : (mapMC φ c).m = c.m.map (MM φ) := rfl
@[simp] lemma mapMC_p (c : MaxCert K) : (mapMC φ c).p = pm φ c.p := rfl
@[simp] lemma mapMC_e (c : MaxCert K) : (mapMC φ c).e = c.e := rfl
@[simp] lemma mapMC_a (c : MaxCert K) : (mapMC φ c).a = pm φ c.a := rfl
@[simp] lemma mapMC_a2 (c : MaxCert K) : (mapMC φ c).a₂ = pm φ c.a₂ := rfl
@[simp] lemma mapMC_w (c : MaxCert K) : (mapMC φ c).w = pm φ c.w := rfl
@[simp] lemma mapMC_alq (c : MaxCert K) : (mapMC φ c).al' = pm φ c.al' := rfl
@[simp] lemma mapMC_beq (c : MaxCert K) : (mapMC φ c).be' = pm φ c.be' := rfl
@[simp] lemma mapMC_s (c : MaxCert K) : (mapMC φ c).s = pm φ c.s := rfl
@[simp] lemma mapMC_t (c : MaxCert K) : (mapMC φ c).t = pm φ c.t := rfl
@[simp] lemma mapMC_U (c : MaxCert K) : (mapMC φ c).U = MM φ c.U := rfl
@[simp] lemma mapMC_V (c : MaxCert K) : (mapMC φ c).V = MM φ c.V := rfl
@[simp] lemma mapMC_Vi (c : MaxCert K) : (mapMC φ c).Vi = MM φ c.Vi := rfl
@[simp] lemma mapMC_d (c : MaxCert K) : (mapMC φ c).d = LM φ c.d := rfl
@[simp] lemma mapMC_g (c : MaxCert K) : (mapMC φ c).g = LM φ c.g := rfl
@[simp] lemma mapMC_h (c : MaxCert K) : (mapMC φ c).h = LM φ c.h := rfl
@[simp] lemma mapMC_al (c : MaxCert K) : (mapMC φ c).al = LM φ c.al := rfl
@[simp] lemma mapMC_be (c : MaxCert K) : (mapMC φ c).be = LM φ c.be := rfl
@[simp] lemma mapMC_k (c : MaxCert K) : (mapMC φ c).k = c.k := rfl
@[simp] lemma mapMC_ch (c : MaxCert K) : (mapMC φ c).ch = c.ch.map (MM φ) := rfl
@[simp] lemma mapMC_chW (c : MaxCert K) : (mapMC φ c).chW = c.chW.map (·.map (MM φ)) := rfl
@[simp] lemma mapMC_Cw (c : MaxCert K) : (mapMC φ c).Cw = c.Cw.map (MM φ) := rfl
@[simp] lemma mapMC_Psi (c : MaxCert K) : (mapMC φ c).Psi = MM φ c.Psi := rfl
@[simp] lemma mapMC_R (c : MaxCert K) : (mapMC φ c).R = MM φ c.R := rfl

lemma getD_LM (A : Mat K) (j : ℕ) : (A.map (LM φ)).getD j [] = LM φ (A.getD j []) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases A[j]? <;> simp

lemma getD_MM (T : List (Mat K)) (j : ℕ) : (T.map (MM φ)).getD j [] = MM φ (T.getD j []) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases T[j]? <;> simp

lemma getD_MML (T : List (List (Mat K))) (j : ℕ) :
    (T.map (·.map (MM φ))).getD j [] = (T.getD j []).map (MM φ) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases T[j]? <;> simp

lemma map_pm {α : Type*} (l : List α) (f : α → Poly K) : l.map (fun i => pm φ (f i)) = LM φ (l.map f) := by
  simp [LM, List.map_map, Function.comp_def]

lemma map_LMf {α : Type*} (l : List α) (f : α → List (Poly K)) :
    l.map (fun i => LM φ (f i)) = MM φ (l.map f) := by
  simp [MM, List.map_map, Function.comp_def]

lemma singleton_pm (x : Poly K) : [pm φ x] = LM φ [x] := rfl

lemma sum_LM (l : List (Poly K)) : (LM φ l).sum = pm φ l.sum := sum_pm φ l

lemma meq_mid_MM (A : Mat K) (n r c : ℕ) : meq (MM φ A) (mid n) r c = meq A (mid n) r c := by
  rw [mid_MM φ, meq_MM]

lemma ite_pm (c : Prop) [Decidable c] (a b : Poly K) : (if c then pm φ a else pm φ b) = pm φ (if c then a else b) := by
  split_ifs <;> rfl

lemma bne_zero_pm (a : Poly K) : (pm φ a != 0) = (a != 0) := by
  rw [← map_zero (pm φ), bne_pm]

lemma beq_zero_pm (a : Poly K) : (pm φ a == 0) = (a == 0) := by
  rw [← map_zero (pm φ), beq_pm]

lemma foldl_ladd_LM {α : Type*} (l : List α) (f : α → List (Poly K)) (init : List (Poly K)) :
    l.foldl (fun acc j => ladd acc (LM φ (f j))) (LM φ init) = LM φ (l.foldl (fun acc j => ladd acc (f j)) init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x l ih => simp only [List.foldl_cons]; rw [ladd_LM, ih]

lemma foldl_ladd_LM0 {α : Type*} (l : List α) (f : α → List (Poly K)) :
    l.foldl (fun acc j => ladd acc (LM φ (f j))) [] = LM φ (l.foldl (fun acc j => ladd acc (f j)) []) :=
  foldl_ladd_LM φ l f []

lemma denExcept_map (B : OrderBasis K) (n j : ℕ) : denExcept (mapB φ B) n j = pm φ (denExcept B n j) := by
  simp only [denExcept, mapB, lget_LM]
  have : ∀ (l : List ℕ) (a : Poly K), l.foldl (fun a k => a * pm φ (lget B.den k)) (pm φ a) =
      pm φ (l.foldl (fun a k => a * lget B.den k) a) := by
    intro l; induction l with
    | nil => intro a; rfl
    | cons x l ih => intro a; simp only [List.foldl_cons, ← map_mul]; exact ih _
  rw [← map_one (pm φ), this]

lemma m3_map (c : MaxCert K) (i j k : ℕ) : m3 (mapMC φ c) i j k = pm φ (m3 c i j k) := by
  simp only [m3, mapMC, getD_MM, MM, getD_LM, lget_LM]

lemma cmul_map (c : MaxCert K) (n : ℕ) (u v : List (Poly K)) :
    cmul (mapMC φ c) n (LM φ u) (LM φ v) = LM φ (cmul c n u v) := by
  simp only [cmul, lget_LM, m3_map, ← map_mul, LM, List.map_map]
  congr 1; funext s
  simp only [Function.comp_apply, List.flatMap]
  rw [← sum_pm]; simp [List.map_map, Function.comp_def, List.map_flatten]

lemma chLevel_map (ch : List (Mat K)) (G : Mat K) (j : ℕ) :
    chLevel (ch.map (MM φ)) (MM φ G) j = MM φ (chLevel ch G j) := by
  simp only [chLevel]; split_ifs
  · rfl
  · exact getD_MM φ ch (j - 1)

lemma checkChain_map (c : MaxCert K) (k : ℕ) (ch : List (Mat K)) (chW : List (List (Mat K))) (n : ℕ) (G : Mat K) :
    checkChain (mapMC φ c) k (ch.map (MM φ)) (chW.map (·.map (MM φ))) n (MM φ G) = checkChain c k ch chW n G := by
  have hp : (mapMC φ c).p = pm φ c.p := rfl
  simp only [checkChain, chLevel_map, List.length_map, getD_MML, getD_MM, getD_LM, lget_LM, lscale_LM,
    foldl_ladd_LM0, cmul_map, leqN_LM, List.all_map, Function.comp_def, hp, ← mod_pm, beq_zero_pm]

end Structs

section Main

variable (φ : K →+* L)

/-- **L1 (ADR 0065 §11.5).** `checkMaxAt` is unchanged by an injective change of coefficients. -/
theorem checkMaxAt_map (C : Curve K) (B : OrderBasis K) (c : MaxCert K) :
    checkMaxAt (mapC φ C) (mapB φ B) (mapMC φ c) = checkMaxAt C B c := by
  have hn : (mapC φ C).n = C.n := rfl
  have hlow : (mapC φ C).low = LM φ C.low := rfl
  have hnum : (mapB φ B).num = B.num.map (LM φ) := rfl
  have hden : (mapB φ B).den = LM φ B.den := rfl
  have hV : (mapC φ C).Valid = C.Valid := by simp [Curve.Valid, hn, hlow]
  simp only [checkMaxAt, hV, hn, hlow, hnum, hden, mapMC_one, mapMC_p, mapMC_e, mapMC_a, mapMC_a2, mapMC_w,
    mapMC_alq, mapMC_beq, mapMC_s, mapMC_t, mapMC_U, mapMC_V, mapMC_Vi, mapMC_d, mapMC_g, mapMC_h, mapMC_al,
    mapMC_be, mapMC_k, mapMC_ch, mapMC_chW, mapMC_Cw, mapMC_Psi, mapMC_R, List.length_map, getD_LM, lget_LM, bne_zero_pm,
    mdet_MM, map_pm, map_LMf, denExcept_map, lscale_LM, foldl_ladd_LM0, leqN_LM, lmul_LM, yreduce_LM,
    ← map_mul, m3_map, ← map_add, ← map_pow, ← map_sub, beq_pm, ← derivative_pm, mmul_MM, meq_MM, ite_pm,
    ← map_one (pm φ), ← map_zero (pm φ), getD_MM, cmul_map, checkChain_map, meq_mid_MM, bne_pm, singleton_pm,
    sum_LM, mget_MM]
  done

/-- **L1 (ADR 0065 §11.5).** `checkMax` is unchanged by an injective change of coefficients. -/
theorem checkMax_map (C : Curve K) (B : OrderBasis K) (c : MaxCert K) :
    checkMax (mapC φ C) (mapB φ B) (mapMC φ c) = checkMax C B c := by
  simp only [checkMax, checkMaxAt_map, mapMC_w, natDegree_pm, bne_zero_pm]

lemma getD0_LM (u : List (Poly K)) (i : ℕ) : (LM φ u).getD i 0 = pm φ (u.getD i 0) := lget_LM φ u i

lemma infExp_map (C : Curve K) : (mapC φ C).infExp = C.infExp := by
  simp only [Curve.infExp, mapC, getD0_LM, beq_zero_pm, natDegree_pm]

lemma recip_pm (a : Poly K) (k : ℕ) : recip (pm φ a) k = pm φ (recip a k) := by
  simp only [recip, coeff_pm, ← pCK_pm, ← pXK_pm φ, ← map_pow, ← map_mul]
  rw [← sum_pm, List.map_map]; rfl

/-- The curve at infinity commutes with the change of coefficients (for the certificate at infinity). -/
theorem atInf_map (C : Curve K) : (mapC φ C).atInf = mapC φ C.atInf := by
  simp only [Curve.atInf, infExp_map]
  simp only [mapC, getD0_LM, recip_pm, LM, List.map_map, Function.comp_def]

/-- So the certificate at infinity transfers too. -/
theorem checkMaxAt_atInf_map (C : Curve K) (B : OrderBasis K) (c : MaxCert K) :
    checkMaxAt (mapC φ C).atInf (mapB φ B) (mapMC φ c) = checkMaxAt C.atInf B c := by
  rw [atInf_map, checkMaxAt_map]

end Main

end Risch.GC.CM
