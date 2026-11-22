import Risch.Fac.ZCertComplete

/-!
# F1c: Zassenhaus recombination is complete (for ADR 0052 F-S5)

* `zquotMonic_spec`: the exact quotient by a monic divisor (long division over `ℤ`, F-D3's helper);
* `eq_candidate_rem`: ADR 0033's `eq_candidate`, re-indexed to a sublist `rem` of the lifts and a
  factor of the current `f` (GCL Theorem 6.4 with Hensel uniqueness, GCL Theorem 6.2's corollary);
* `recombine_spec`: `recombine` returns the monic irreducible factors of `fz` over `ℤ`.
-/

open Polynomial CompPoly Risch.GC Risch.NumField UniqueFactorizationMonoid

namespace Risch.AlgC

/-! ### Exact division by a monic polynomial -/

theorem toPolyZ_shiftC (k : ℕ) (c : ℤ) :
    toPolyZ (List.replicate k 0 ++ [c]) = C c * X ^ k := by
  ext i
  rw [coeff_toPolyZ, coeff_C_mul_X_pow]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate,
    List.getElem?_replicate, List.getElem?_singleton]
  split_ifs <;> first | rfl | omega

/-- `remStep`'s exact identity: one step subtracts `c X^(d − dg) g`. -/
theorem remStep_eq (g r : List ℤ) (hg : g.getLast? = some 1) (hr : g.length ≤ r.length) :
    toPolyZ r - toPolyZ (remStep g r) =
      toPolyZ g * (C (r.getD (r.length - 1) 0) * X ^ (r.length - 1 - (g.length - 1))) := by
  have hgl : 0 < g.length := by
    rcases g with _ | _ <;> simp_all
  have hg1 : g.getD (g.length - 1) 0 = 1 := by
    rw [List.getLast?_eq_getElem?] at hg; simp [List.getD_eq_getElem?_getD, hg]
  obtain ⟨dg, hdg⟩ : ∃ dg, g.length = dg + 1 := ⟨g.length - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, r.length = d + 1 := ⟨r.length - 1, by omega⟩
  have hdd : dg ≤ d := by omega
  rw [hdg, Nat.add_sub_cancel] at hg1
  rw [hd, hdg, Nat.add_sub_cancel, Nat.add_sub_cancel]
  ext i
  rw [Polynomial.coeff_sub, coeff_toPolyZ, coeff_toPolyZ, remStep, getD_range_map,
    show toPolyZ g * (C (r.getD d 0) * X ^ (d - dg)) = C (r.getD d 0) * (X ^ (d - dg) * toPolyZ g)
      by ring,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', coeff_toPolyZ]
  simp only [hd, hdg, Nat.add_sub_cancel]
  rw [getD_shift]
  rcases lt_trichotomy i d with h | h | h
  · split_ifs <;> omega
  · subst h
    split_ifs <;> try omega
    rw [show i - (i - dg) = dg by omega, hg1]; ring
  · rw [List.getD_eq_default r _ (by omega)]
    split_ifs <;> try omega
    rw [List.getD_eq_default g _ (by omega)]; simp

/-- `zquotMonic`'s step (F-D3's body). -/
def qstep (g : List ℤ) (qr : List ℤ × List ℤ) : List ℤ × List ℤ :=
  let (q, r) := qr
  let dg := g.length - 1
  let d := r.length - 1
  if d < dg then (q, r) else
  let c := r.getD d 0
  let sh := List.replicate (d - dg) 0 ++ g.map (c * ·)
  (zadd q (List.replicate (d - dg) 0 ++ [c]),
   ztrim ((List.range d).map fun i => r.getD i 0 - sh.getD i 0))

theorem zquotMonic_eq (f g : List ℤ) :
    zquotMonic f g = ((List.range (f.length - (g.length - 1))).foldl (fun qr _ => qstep g qr)
      ([], f)).1 := by
  unfold zquotMonic qstep
  rfl

theorem qstep_spec (g : List ℤ) (hg : g.getLast? = some 1) (q r : List ℤ) :
    toPolyZ (qstep g (q, r)).1 * toPolyZ g + toPolyZ (qstep g (q, r)).2 =
        toPolyZ q * toPolyZ g + toPolyZ r ∧
      ((qstep g (q, r)) = (q, r) ∧ r.length ≤ g.length - 1 ∨
        (qstep g (q, r)).2.length + 1 ≤ r.length ∨ (r = [] ∧ (qstep g (q, r)).2 = [])) ∧
      ((qstep g (q, r)).1 = q ∨ ∃ x, (qstep g (q, r)).1 = ztrim x) := by
  have hgl : 0 < g.length := by rcases g with _ | _ <;> simp_all
  unfold qstep
  simp only
  by_cases hd : r.length - 1 < g.length - 1
  · rw [iteP hd]
    refine ⟨rfl, Or.inl ⟨rfl, by omega⟩, Or.inl rfl⟩
  · rw [iteN hd]
    have hrs : (List.range (r.length - 1)).map (fun i => r.getD i 0 -
        (List.replicate (r.length - 1 - (g.length - 1)) 0 ++
          g.map (r.getD (r.length - 1) 0 * ·)).getD i 0) = remStep g r := rfl
    rw [hrs]
    refine ⟨?_, ?_, Or.inr ⟨_, rfl⟩⟩
    · rw [toPolyZ_ztrim, toPolyZ_zadd, toPolyZ_shiftC]
      by_cases hr0 : r = []
      · subst hr0
        simp [remStep, toPolyZ]
      · have hlen : g.length ≤ r.length := by
          have : 0 < r.length := List.length_pos_iff.2 hr0
          omega
        have := remStep_eq g r hg hlen
        linear_combination -this
    · by_cases hr0 : r = []
      · subst hr0
        exact Or.inr (Or.inr ⟨rfl, by simp [remStep, ztrim]⟩)
      · right; left
        have : 0 < r.length := List.length_pos_iff.2 hr0
        have h1 : (ztrim (remStep g r)).length ≤ (remStep g r).length := by
          unfold ztrim
          rw [List.length_reverse]
          exact (List.length_dropWhile_le _ _).trans (by rw [List.length_reverse])
        have h2 : (remStep g r).length = r.length - 1 := by simp [remStep]
        show (ztrim (remStep g r)).length + 1 ≤ r.length
        omega

theorem qstep_len (g : List ℤ) (hg : g.getLast? = some 1) (q r : List ℤ) :
    (qstep g (q, r)).2.length ≤ max (g.length - 1) (r.length - 1) := by
  obtain ⟨-, h, -⟩ := qstep_spec g hg q r
  rcases h with ⟨h1, h2⟩ | h | ⟨-, h⟩
  · rw [h1]; simp only; omega
  · omega
  · rw [h]; simp

theorem foldl_qstep (g : List ℤ) (hg : g.getLast? = some 1) :
    ∀ (L : List ℕ) (q0 r0 : List ℤ),
      let st := L.foldl (fun qr _ => qstep g qr) (q0, r0)
      toPolyZ st.1 * toPolyZ g + toPolyZ st.2 = toPolyZ q0 * toPolyZ g + toPolyZ r0 ∧
        st.2.length ≤ max (g.length - 1) (r0.length - L.length) ∧
        (st.1 = q0 ∨ ∃ x, st.1 = ztrim x) := by
  intro L
  induction L with
  | nil => intro q0 r0; simp
  | cons a L ih =>
    intro q0 r0
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨h1, -, h3⟩ := qstep_spec g hg q0 r0
    have hl := qstep_len g hg q0 r0
    obtain ⟨i1, i2, i3⟩ := ih (qstep g (q0, r0)).1 (qstep g (q0, r0)).2
    simp only [Prod.mk.eta] at i1 i2 i3
    refine ⟨i1.trans h1, ?_, ?_⟩
    · simp only [Nat.max_def] at i2 hl ⊢
      split_ifs at i2 hl ⊢ <;> omega
    rcases i3 with i3 | i3
    · rw [i3]; exact h3
    · exact Or.inr i3

/-- **Exact division**: for `g` monic (ending in `1`) dividing `f`, `zquotMonic f g` is the
quotient, `[]` or a trimmed list. -/
theorem zquotMonic_spec (f g : List ℤ) (hg : g.getLast? = some 1) (hdvd : toPolyZ g ∣ toPolyZ f) :
    toPolyZ (zquotMonic f g) * toPolyZ g = toPolyZ f ∧
      (zquotMonic f g = [] ∨ ∃ x, zquotMonic f g = ztrim x) := by
  obtain ⟨hgm, hgd⟩ := W1.toPolyZ_monic_of_getLast g hg
  obtain ⟨i1, i2, i3⟩ := foldl_qstep g hg (List.range (f.length - (g.length - 1))) [] f
  rw [List.length_range] at i2
  rw [zquotMonic_eq]
  set st := (List.range (f.length - (g.length - 1))).foldl (fun qr _ => qstep g qr) ([], f)
  have i1' : toPolyZ st.1 * toPolyZ g + toPolyZ st.2 = toPolyZ f := by simpa [toPolyZ] using i1
  have hr0 : toPolyZ st.2 = 0 := by
    have hdeg : (toPolyZ st.2).degree < (toPolyZ g).degree := by
      rw [degree_eq_natDegree hgm.ne_zero, hgd]
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_toPolyZ, List.getD_eq_default _ _ (by
        simp only [Nat.max_def] at i2
        split_ifs at i2 <;> omega)]
    have hdv : toPolyZ g ∣ toPolyZ st.2 := by
      have : toPolyZ st.2 = toPolyZ f - toPolyZ st.1 * toPolyZ g := by
        rw [← i1']; ring
      rw [this]; exact dvd_sub hdvd (dvd_mul_left _ _)
    exact eq_zero_of_dvd_of_degree_lt hdv hdeg
  refine ⟨?_, ?_⟩
  · rw [← add_zero (toPolyZ st.1 * toPolyZ g), ← hr0, i1']
  · rcases i3 with h | h
    · exact Or.inl h
    · exact Or.inr h

/-! ### The candidate of a factor of the current `f` -/

theorem prod_map_ite {α M : Type*} [CommMonoid M] (l : List α) (q : α → Prop) [DecidablePred q]
    (F : α → M) : (l.map fun j => if q j then F j else 1).prod = ((l.filter fun j => decide (q j)).map F).prod := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases hq : q a <;> simp [hq, ih]

theorem prod_filter_getD {α M : Type*} [CommMonoid M] (l : List α) (d : α) (q : α → Prop)
    [DecidablePred q] (F : α → M) :
    ∏ i ∈ (Finset.range l.length).filter (fun i => q (l.getD i d)), F (l.getD i d) =
      ((l.filter fun j => decide (q j)).map F).prod := by
  rw [Finset.prod_filter, S1f.prod_range_getD l d (fun j => if q j then F j else 1), prod_map_ite]

open Classical in
/-- **ADR 0033's `eq_candidate`, re-indexed** to the lifts listed in `rem` and a monic factor `g`
of the current `f` (with `f ≡ Π_{j∈rem} L_j` mod `p^k`): `g` is the candidate of the sublist of
`rem` whose factors mod `p` divide `g`, with degree sum `deg g`. -/
theorem eq_candidate_rem (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) [Fact (1 < p ^ k)]
    (lifts : List (List ℤ)) (rem : List ℕ) (hrem : rem.Nodup)
    (hremlt : ∀ j ∈ rem, j < lifts.length)
    (hLm : ∀ j < lifts.length, (S1f.red (p ^ k) (lifts.getD j [])).Monic)
    (hGm : ∀ j < lifts.length, (S1f.red p (lifts.getD j [])).Monic)
    (hGi : ∀ j < lifts.length, Irreducible (S1f.red p (lifts.getD j [])))
    (hGd : ∀ i < lifts.length, ∀ j < lifts.length, i ≠ j →
      S1f.red p (lifts.getD i []) ≠ S1f.red p (lifts.getD j []))
    (f : List ℤ)
    (hfN : S1f.red (p ^ k) f = (rem.map fun j => S1f.red (p ^ k) (lifts.getD j [])).prod)
    {g h' : ℤ[X]} (hg : g.Monic) (hgh : g * h' = toPolyZ f)
    (hcoef : ∀ i, 2 * |g.coeff i| < p ^ k) :
    toPolyZ (candidate (p ^ k) (lifts.map (polyZ (p ^ k)))
        (rem.filter fun j => decide (S1f.red p (lifts.getD j []) ∣ g.map (Int.castRingHom (ZMod p))))) = g ∧
      ((rem.filter fun j => decide (S1f.red p (lifts.getD j []) ∣ g.map (Int.castRingHom (ZMod p)))).map
        fun j => ((lifts.map (polyZ (p ^ k))).map (·.natDegree)).getD j 0).sum = g.natDegree := by
  have hk0 : k ≠ 0 := by omega
  set m := rem.length with hm
  set e : ℕ → ℕ := fun i => rem.getD i 0 with he
  have hem : ∀ i < m, e i ∈ rem := fun i hi => by
    simp only [he]; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have helt : ∀ i < m, e i < lifts.length := fun i hi => hremlt _ (hem i hi)
  set G : ℕ → (ZMod p)[X] := fun i => S1f.red p (lifts.getD (e i) []) with hG
  set L : ℕ → (ZMod (p ^ k))[X] := fun i => S1f.red (p ^ k) (lifts.getD (e i) []) with hL
  have hcomp : (ZMod.castHom (dvd_pow_self p hk0) (ZMod p)).comp
      (Int.castRingHom (ZMod (p ^ k))) = Int.castRingHom (ZMod p) := RingHom.ext_int _ _
  have hred : ∀ P : ℤ[X], (P.map (Int.castRingHom (ZMod (p ^ k)))).map
      (ZMod.castHom (dvd_pow_self p hk0) (ZMod p)) = P.map (Int.castRingHom (ZMod p)) :=
    fun P => by rw [Polynomial.map_map, hcomp]
  have hGm' : ∀ i < m, (G i).Monic := fun i hi => hGm _ (helt i hi)
  have hGi' : ∀ i < m, Irreducible (G i) := fun i hi => hGi _ (helt i hi)
  have hGd' : ∀ i < m, ∀ i' < m, i ≠ i' → G i ≠ G i' := fun i hi i' hi' hne => by
    apply hGd _ (helt i hi) _ (helt i' hi')
    intro heq
    apply hne
    simp only [he] at heq
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at heq
    exact (List.Nodup.getElem_inj_iff hrem).1 heq
  have hLm' : ∀ i < m, (L i).Monic := fun i hi => hLm _ (helt i hi)
  have hLG : ∀ i < m, (L i).map (ZMod.castHom (dvd_pow_self p hk0) (ZMod p)) = G i := by
    intro i _; simp only [hL, hG, S1f.red]; rw [hred]
  have hprodL : ∏ i ∈ Finset.range m, L i = S1f.red (p ^ k) f := by
    rw [hfN, hm]; exact S1f.prod_range_getD rem 0 (fun j => S1f.red (p ^ k) (lifts.getD j []))
  have hprodG : ∏ i ∈ Finset.range m, G i = (toPolyZ f).map (Int.castRingHom (ZMod p)) := by
    have := congrArg (Polynomial.map (ZMod.castHom (dvd_pow_self p hk0) (ZMod p))) hprodL
    rw [Polynomial.map_prod] at this
    rw [← Finset.prod_congr rfl fun i hi => hLG i (Finset.mem_range.1 hi), this]
    simp only [S1f.red]; rw [hred]
  -- mod `p`: the subset
  have hABp : g.map (Int.castRingHom (ZMod p)) * h'.map (Int.castRingHom (ZMod p)) =
      ∏ i ∈ Finset.range m, G i := by rw [← Polynomial.map_mul, hgh, hprodG]
  obtain ⟨hAp, hBp⟩ := S1f.subset_step m G hGm' hGi' hGd' (hg.map _) hABp
  -- mod `N`: Hensel uniqueness
  have hAN := S1f.hensel_step p k hk m L G hLm' hLG hGm' hGi' hGd'
    (fun i => G i ∣ g.map (Int.castRingHom (ZMod p)))
    (A := g.map (Int.castRingHom (ZMod (p ^ k))))
    (B := h'.map (Int.castRingHom (ZMod (p ^ k)))) (hg.map _)
    (by rw [← Polynomial.map_mul, hgh, hprodL]; rfl) (by rw [hred]; exact hAp)
    (by rw [hred]; exact hBp)
  -- back to the global indices
  set q : ℕ → Prop := fun j => S1f.red p (lifts.getD j []) ∣ g.map (Int.castRingHom (ZMod p))
    with hq
  set S := rem.filter fun j => decide (q j) with hS
  have hAN' : g.map (Int.castRingHom (ZMod (p ^ k))) =
      (S.map fun j => S1f.red (p ^ k) (lifts.getD j [])).prod := by
    rw [hAN, hS]
    exact prod_filter_getD rem 0 q (fun j => S1f.red (p ^ k) (lifts.getD j []))
  have hSlt : ∀ j ∈ S, j < lifts.length := fun j hj => hremlt j (List.mem_of_mem_filter hj)
  have hprodS : CPolynomial.toPoly ((S.map fun j => (lifts.map (polyZ (p ^ k))).getD j 0).prod) =
      (S.map fun j => S1f.red (p ^ k) (lifts.getD j [])).prod := by
    rw [← CPolynomial.ringEquiv_apply, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj2 : j < (lifts.map (polyZ (p ^ k))).length := by simpa using hSlt j hj
    simp only [Function.comp_apply, CPolynomial.ringEquiv_apply, S1f.red]
    rw [List.getD_eq_getElem _ _ hj2, List.getElem_map, toPoly_polyZ,
      List.getD_eq_getElem _ _ (hSlt j hj)]
  refine ⟨?_, ?_⟩
  · have hmapeq : (toPolyZ (candidate (p ^ k) (lifts.map (polyZ (p ^ k))) S)).map
        (Int.castRingHom (ZMod (p ^ k))) = g.map (Int.castRingHom (ZMod (p ^ k))) := by
      rw [map_toPolyZ_candidate, hprodS, hAN']
    ext i
    rw [S1f.coeff_candidate]
    have hi := congrArg (·.coeff i) hmapeq
    simp only [Polynomial.coeff_map, eq_intCast] at hi
    rw [hi, symRep_intCast _ _ (hcoef i)]
  · have hdeg := congrArg Polynomial.natDegree hAN'
    rw [hg.natDegree_map, W1.natDegree_list_prod_of_monic _ (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact hLm j (hSlt j hj)), List.map_map] at hdeg
    rw [hdeg]
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj2 : j < ((lifts.map (polyZ (p ^ k))).map (·.natDegree)).length := by simpa using hSlt j hj
    simp only [Function.comp_apply, S1f.red]
    rw [List.getD_eq_getElem _ _ hj2, List.getElem_map, List.getElem_map,
      CPolynomial.natDegree_toPoly, toPoly_polyZ, List.getD_eq_getElem _ _ (hSlt j hj)]

/-! ### The recombination loop -/

/-- `recombine`'s step (F-D6's body). -/
def rstep (N : ℕ) [Fact (1 < N)] (ls : List (Poly (ZMod N)))
    (st : List ℤ × List ℕ × List (List ℤ)) : List ℤ × List ℕ × List (List ℤ) :=
  let (f, rem, out) := st
  let df := f.length - 1
  let cands := (rem.sublists.filter fun S => !S.isEmpty && S.length < rem.length).filter fun S =>
    2 * (S.map fun j => (ls.getD j 0).natDegree).sum ≤ df
  let sorted := cands.mergeSort fun a b => a.length ≤ b.length
  match sorted.find? (fun S => (remMonic f (candidate N ls S)).all (· == 0)) with
  | none => (f, rem, out)
  | some S =>
    let G := candidate N ls S
    (zquotMonic f G, rem.filter (fun j => !S.contains j), out ++ [G])

theorem recombine_eq (N : ℕ) [Fact (1 < N)] (fz : List ℤ) (lifts : List (List ℤ)) :
    recombine N fz lifts =
      (let st := (List.range lifts.length).foldl (fun st _ => rstep N (lifts.map (polyZ N)) st)
        (fz, List.range lifts.length, [])
       st.2.2 ++ [st.1]) := by
  unfold recombine rstep
  rfl

/-- The fixed data of a recombination: Hensel lifts of a squarefree factorization mod `p`. -/
structure RCtx (p k : ℕ) [Fact p.Prime] (fz : List ℤ) (lifts : List (List ℤ)) : Prop where
  hk : 1 ≤ k
  fzl : fz.getLast? = some 1
  bound : 4 * ((fz.length - 1) / 2).choose ((fz.length - 1) / 4) ^ 2 *
    (fz.map fun a => a.natAbs ^ 2).sum < (p ^ k) ^ 2
  Lm : ∀ j < lifts.length, (S1f.red (p ^ k) (lifts.getD j [])).Monic
  Gm : ∀ j < lifts.length, (S1f.red p (lifts.getD j [])).Monic
  Gi : ∀ j < lifts.length, Irreducible (S1f.red p (lifts.getD j []))
  Gd : ∀ i < lifts.length, ∀ j < lifts.length, i ≠ j →
    S1f.red p (lifts.getD i []) ≠ S1f.red p (lifts.getD j [])
  prod : S1f.red (p ^ k) fz =
    ((List.range lifts.length).map fun j => S1f.red (p ^ k) (lifts.getD j [])).prod

/-- The loop invariant: `fz = f · Π out`, `f ≡ Π_{j ∈ rem} L_j`, the outputs irreducible. -/
structure RecInv (p k : ℕ) [Fact p.Prime] (fz : List ℤ) (lifts : List (List ℤ))
    (st : List ℤ × List ℕ × List (List ℤ)) : Prop where
  fl : st.1.getLast? = some 1
  fac : toPolyZ fz = toPolyZ st.1 * (st.2.2.map toPolyZ).prod
  nd : st.2.1.Nodup
  lt : ∀ j ∈ st.2.1, j < lifts.length
  ne : st.2.1 ≠ []
  red : S1f.red (p ^ k) st.1 = (st.2.1.map fun j => S1f.red (p ^ k) (lifts.getD j [])).prod
  out : ∀ G ∈ st.2.2, G.getLast? = some 1 ∧ Irreducible (toPolyZ G)

section Loop

variable {p k : ℕ} [Fact p.Prime] {fz : List ℤ} {lifts : List (List ℤ)}

theorem RCtx.natDegree_L (hc : RCtx p k fz lifts) [Fact (1 < p ^ k)] (j : ℕ) (hj : j < lifts.length) :
    (S1f.red (p ^ k) (lifts.getD j [])).natDegree = (S1f.red p (lifts.getD j [])).natDegree ∧
      1 ≤ (S1f.red p (lifts.getD j [])).natDegree := by
  have hk0 : k ≠ 0 := by have := hc.hk; omega
  refine ⟨?_, (hc.Gi j hj).natDegree_pos⟩
  have hcomp : (ZMod.castHom (dvd_pow_self p hk0) (ZMod p)).comp
      (Int.castRingHom (ZMod (p ^ k))) = Int.castRingHom (ZMod p) := RingHom.ext_int _ _
  have : S1f.red p (lifts.getD j []) =
      (S1f.red (p ^ k) (lifts.getD j [])).map (ZMod.castHom (dvd_pow_self p hk0) (ZMod p)) := by
    simp only [S1f.red]; rw [Polynomial.map_map, hcomp]
  rw [this, (hc.Lm j hj).natDegree_map]

theorem natDegree_ls (N : ℕ) [Fact (1 < N)] (lifts : List (List ℤ)) (j : ℕ) (hj : j < lifts.length) :
    ((lifts.map (polyZ N)).getD j 0).natDegree = (S1f.red N (lifts.getD j [])).natDegree ∧
      ((lifts.map (polyZ N)).map (·.natDegree)).getD j 0 = (S1f.red N (lifts.getD j [])).natDegree := by
  have hj2 : j < (lifts.map (polyZ N)).length := by simpa using hj
  have hj3 : j < ((lifts.map (polyZ N)).map (·.natDegree)).length := by simpa using hj
  constructor
  · rw [List.getD_eq_getElem _ _ hj2, List.getElem_map, CPolynomial.natDegree_toPoly, toPoly_polyZ,
      List.getD_eq_getElem _ _ hj]; rfl
  · rw [List.getD_eq_getElem _ _ hj3, List.getElem_map, List.getElem_map,
      CPolynomial.natDegree_toPoly, toPoly_polyZ, List.getD_eq_getElem _ _ hj]; rfl

theorem RecInv.natDegree_f (hc : RCtx p k fz lifts) [Fact (1 < p ^ k)]
    {st : List ℤ × List ℕ × List (List ℤ)} (h : RecInv p k fz lifts st) :
    (toPolyZ st.1).natDegree = st.1.length - 1 ∧
      (toPolyZ st.1).natDegree = (st.2.1.map fun j => (S1f.red (p ^ k) (lifts.getD j [])).natDegree).sum := by
  obtain ⟨hm, hd⟩ := W1.toPolyZ_monic_of_getLast _ h.fl
  refine ⟨hd, ?_⟩
  have := congrArg Polynomial.natDegree h.red
  rw [S1f.red, hm.natDegree_map, W1.natDegree_list_prod_of_monic _ (by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact hc.Lm j (h.lt j hj)), List.map_map] at this
  exact this

/-- Facts about the candidate of a sublist of `rem`. -/
theorem cand_facts (hc : RCtx p k fz lifts) [Fact (1 < p ^ k)]
    {st : List ℤ × List ℕ × List (List ℤ)} (h : RecInv p k fz lifts st) (S : List ℕ)
    (hS : S.Sublist st.2.1) :
    (candidate (p ^ k) (lifts.map (polyZ (p ^ k))) S).getLast? = some 1 ∧
      S1f.red (p ^ k) (candidate (p ^ k) (lifts.map (polyZ (p ^ k))) S) =
        (S.map fun j => S1f.red (p ^ k) (lifts.getD j [])).prod ∧
      (toPolyZ (candidate (p ^ k) (lifts.map (polyZ (p ^ k))) S)).natDegree =
        (S.map fun j => (S1f.red (p ^ k) (lifts.getD j [])).natDegree).sum ∧
      (S.map fun j => ((lifts.map (polyZ (p ^ k))).getD j 0).natDegree).sum =
        (S.map fun j => (S1f.red (p ^ k) (lifts.getD j [])).natDegree).sum := by
  have hSlt : ∀ j ∈ S, j < lifts.length := fun j hj => h.lt j (hS.subset hj)
  have hprodS : CPolynomial.toPoly ((S.map fun j => (lifts.map (polyZ (p ^ k))).getD j 0).prod) =
      (S.map fun j => S1f.red (p ^ k) (lifts.getD j [])).prod := by
    rw [← CPolynomial.ringEquiv_apply, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj2 : j < (lifts.map (polyZ (p ^ k))).length := by simpa using hSlt j hj
    simp only [Function.comp_apply, CPolynomial.ringEquiv_apply, S1f.red]
    rw [List.getD_eq_getElem _ _ hj2, List.getElem_map, toPoly_polyZ,
      List.getD_eq_getElem _ _ (hSlt j hj)]
  have hmon : ((S.map fun j => S1f.red (p ^ k) (lifts.getD j [])).prod).Monic :=
    W1.monic_list_prod _ fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact hc.Lm j (hSlt j hj)
  have hlast : (candidate (p ^ k) (lifts.map (polyZ (p ^ k))) S).getLast? = some 1 :=
    candidate_getLast _ _ S (by rw [CPolynomial.leadingCoeff_toPoly, hprodS]; exact hmon)
  have hred : S1f.red (p ^ k) (candidate (p ^ k) (lifts.map (polyZ (p ^ k))) S) =
      (S.map fun j => S1f.red (p ^ k) (lifts.getD j [])).prod := by
    rw [S1f.red, map_toPolyZ_candidate, hprodS]
  refine ⟨hlast, hred, ?_, ?_⟩
  · have hm := (W1.toPolyZ_monic_of_getLast _ hlast).1
    have := congrArg Polynomial.natDegree hred
    rw [S1f.red, hm.natDegree_map, W1.natDegree_list_prod_of_monic _ (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact hc.Lm j (hSlt j hj)), List.map_map] at this
    exact this
  · congr 1
    apply List.map_congr_left
    intro j hj
    exact (natDegree_ls (p ^ k) lifts j (hSlt j hj)).1

open Classical in
/-- **Every small factor is a dividing candidate.** A monic factor `b` of the current `f` with
`0 < deg b` and `2 deg b ≤ deg f` is the candidate of a sublist `S₁` of `rem`, which is among
`rstep`'s candidates and passes its division test. -/
theorem exists_cand (hc : RCtx p k fz lifts) [Fact (1 < p ^ k)]
    {st : List ℤ × List ℕ × List (List ℤ)} (h : RecInv p k fz lifts st) {a b : ℤ[X]}
    (ha : a.Monic) (hb : b.Monic) (hab : b * a = toPolyZ st.1) (hb0 : 0 < b.natDegree)
    (hb2 : 2 * b.natDegree ≤ st.1.length - 1) :
    let S1 := st.2.1.filter fun j =>
      decide (S1f.red p (lifts.getD j []) ∣ b.map (Int.castRingHom (ZMod p)))
    toPolyZ (candidate (p ^ k) (lifts.map (polyZ (p ^ k))) S1) = b ∧
      S1.Sublist st.2.1 ∧ S1 ≠ [] ∧ S1.length < st.2.1.length ∧
      2 * (S1.map fun j => ((lifts.map (polyZ (p ^ k))).getD j 0).natDegree).sum ≤ st.1.length - 1 ∧
      (remMonic st.1 (candidate (p ^ k) (lifts.map (polyZ (p ^ k))) S1)).all (· == 0) = true := by
  intro S1
  obtain ⟨hdf, hdsum⟩ := h.natDegree_f hc
  have hfm := (W1.toPolyZ_monic_of_getLast _ h.fl).1
  have hout : ((st.2.2.map toPolyZ).prod).Monic := W1.monic_list_prod _ fun x hx => by
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hx
    exact (W1.toPolyZ_monic_of_getLast _ (h.out G hG).1).1
  -- the coefficient bound, through `fz`
  have hcoef : ∀ i, 2 * |b.coeff i| < p ^ k := by
    intro i
    have hfzn : (toPolyZ fz).natDegree = fz.length - 1 := (W1.toPolyZ_monic_of_getLast _ hc.fzl).2
    have hdeg : (toPolyZ st.1).natDegree ≤ (toPolyZ fz).natDegree := by
      rw [h.fac, hfm.natDegree_mul hout]; omega
    exact S1f.coeff_bound (ha.mul hout) (by rw [← mul_assoc, hab, ← h.fac])
      (by omega : 2 * b.natDegree ≤ fz.length - 1) hc.bound i
  obtain ⟨hcand, hsum⟩ := eq_candidate_rem p k hc.hk lifts st.2.1 h.nd h.lt
    (fun j hj => hc.Lm j hj) (fun j hj => hc.Gm j hj) (fun j hj => hc.Gi j hj)
    (fun i hi j hj hij => hc.Gd i hi j hj hij) st.1 h.red hb hab hcoef
  have hsub : S1.Sublist st.2.1 := List.filter_sublist
  obtain ⟨hlast, -, -, hds⟩ := cand_facts hc h S1 hsub
  have hsum' : (S1.map fun j => ((lifts.map (polyZ (p ^ k))).getD j 0).natDegree).sum =
      b.natDegree := by
    rw [hds, ← hsum]
    congr 1
    apply List.map_congr_left
    intro j hj
    exact ((natDegree_ls (p ^ k) lifts j (h.lt j (hsub.subset hj))).2).symm
  refine ⟨hcand, hsub, ?_, ?_, by rw [hsum']; exact hb2, ?_⟩
  · intro h0
    rw [h0] at hsum'
    simp at hsum'
    omega
  · by_contra hge
    have heq : S1 = st.2.1 := hsub.eq_of_length (le_antisymm hsub.length_le (by omega))
    have : b.natDegree = (toPolyZ st.1).natDegree := by
      rw [← hsum', hdsum, heq]
      congr 1
      apply List.map_congr_left
      intro j hj
      exact (natDegree_ls (p ^ k) lifts j (h.lt j hj)).1
    omega
  · rw [remMonic_eq_zero_iff _ _ hlast, hcand]
    exact ⟨a, hab.symm⟩

open Classical in
/-- **One recombination step.** It keeps the invariant; either nothing divides and `f` is
irreducible, or an irreducible factor is split off and `rem` shrinks. -/
theorem rstep_spec (hc : RCtx p k fz lifts) [Fact (1 < p ^ k)]
    (st : List ℤ × List ℕ × List (List ℤ)) (h : RecInv p k fz lifts st) :
    RecInv p k fz lifts (rstep (p ^ k) (lifts.map (polyZ (p ^ k))) st) ∧
      ((rstep (p ^ k) (lifts.map (polyZ (p ^ k))) st = st ∧ Irreducible (toPolyZ st.1)) ∨
        ((rstep (p ^ k) (lifts.map (polyZ (p ^ k))) st).2.1.length < st.2.1.length ∧
          ¬ Irreducible (toPolyZ st.1))) := by
  obtain ⟨f, rem, out⟩ := st
  set N := p ^ k with hN
  set ls := lifts.map (polyZ N) with hls
  set degL : ℕ → ℕ := fun j => (S1f.red N (lifts.getD j [])).natDegree with hdegL
  obtain ⟨hdf, hdsum⟩ := h.natDegree_f hc
  simp only at hdf hdsum
  have hfm : (toPolyZ f).Monic := (W1.toPolyZ_monic_of_getLast _ h.fl).1
  have hdegpos : ∀ j ∈ rem, 1 ≤ degL j := fun j hj => by
    have := hc.natDegree_L j (h.lt j hj)
    show 1 ≤ (S1f.red (p ^ k) (lifts.getD j [])).natDegree
    rw [this.1]; exact this.2
  have hsumpos : ∀ S : List ℕ, S ≠ [] → (∀ j ∈ S, j ∈ rem) → 1 ≤ (S.map degL).sum := by
    intro S hS hsub
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil S hS
    exact (hdegpos j (hsub j hj)).trans (List.le_sum_of_mem (List.mem_map_of_mem hj))
  have hdf1 : 1 ≤ f.length - 1 := by
    rw [← hdf, hdsum]; exact hsumpos rem h.ne fun j hj => hj
  set P : List ℕ → Bool := fun S => (remMonic f (candidate N ls S)).all (· == 0) with hP
  set cands := (rem.sublists.filter fun S => !S.isEmpty && S.length < rem.length).filter fun S =>
    2 * (S.map fun j => (ls.getD j 0).natDegree).sum ≤ f.length - 1 with hcands
  set sorted := cands.mergeSort fun a b => a.length ≤ b.length with hsorted
  have hmemc : ∀ S, S ∈ sorted ↔ S.Sublist rem ∧ S ≠ [] ∧ S.length < rem.length ∧
      2 * (S.map fun j => (ls.getD j 0).natDegree).sum ≤ f.length - 1 := by
    intro S
    simp only [hsorted, hcands, List.mem_mergeSort, List.mem_filter, List.mem_sublists,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.isEmpty_eq_false_iff]
    tauto
  have hunf : rstep N ls (f, rem, out) = match sorted.find? P with
      | none => (f, rem, out)
      | some S => (zquotMonic f (candidate N ls S), rem.filter (fun j => !S.contains j),
          out ++ [candidate N ls S]) := rfl
  rw [hunf]
  cases hfind : sorted.find? P with
  | none =>
    simp only
    have hirr : Irreducible (toPolyZ f) := by
      rw [hfm.irreducible_iff_natDegree']
      refine ⟨fun h1 => by rw [h1, natDegree_one] at hdf; omega, fun a b ha hb hab hdeg => ?_⟩
      rw [Finset.mem_Ioc] at hdeg
      obtain ⟨-, hsub, hne, hlt, hle, hPS⟩ :=
        exists_cand hc h ha hb (by rw [mul_comm]; exact hab) hdeg.1
          (by show 2 * b.natDegree ≤ f.length - 1; omega)
      exact List.find?_eq_none.1 hfind _ ((hmemc _).2 ⟨hsub, hne, hlt, hle⟩) hPS
    exact ⟨h, Or.inl ⟨by trivial, hirr⟩⟩
  | some S =>
    simp only
    obtain ⟨hPS, as, bs, hsrt, has⟩ := List.find?_eq_some_iff_append.1 hfind
    have hSmem : S ∈ sorted := by rw [hsrt]; simp
    obtain ⟨hSsub, hSne, hSlt, hSle⟩ := (hmemc S).1 hSmem
    obtain ⟨hGl, hGred, hGdeg, hGds⟩ := cand_facts hc h S hSsub
    set G := candidate N ls S with hG
    have hGm : (toPolyZ G).Monic := (W1.toPolyZ_monic_of_getLast _ hGl).1
    have hGdvd : toPolyZ G ∣ toPolyZ f := (remMonic_eq_zero_iff _ _ hGl).1 hPS
    obtain ⟨hq, hqform⟩ := zquotMonic_spec f G hGl hGdvd
    set f' := zquotMonic f G with hf'
    have hf'm : (toPolyZ f').Monic := Monic.of_mul_monic_right hGm (by rw [hq]; exact hfm)
    have hf'l : f'.getLast? = some 1 := by
      rcases hqform with h0 | ⟨x, hx⟩
      · exfalso; rw [h0] at hf'm; simp [toPolyZ] at hf'm
      · rw [hx]; apply getLast?_ztrim_of_monic; rw [← toPolyZ_ztrim, ← hx]; exact hf'm
    -- degrees
    have hSin : ∀ j ∈ S, j ∈ rem := fun j hj => hSsub.subset hj
    have hGdeg1 : 1 ≤ (toPolyZ G).natDegree := by rw [hGdeg]; exact hsumpos S hSne hSin
    have hGdeg2 : 2 * (toPolyZ G).natDegree ≤ f.length - 1 := by rw [hGdeg, ← hGds]; exact hSle
    -- the remaining indices
    set rem' := rem.filter (fun j => !S.contains j) with hrem'
    have hSnd : S.Nodup := h.nd.sublist hSsub
    have hperm : rem.Perm (S ++ rem') := by
      have h1 := (List.filter_append_perm (fun j => S.contains j) rem).symm
      refine h1.trans (List.Perm.append_right _ ?_)
      rw [List.perm_ext_iff_of_nodup (h.nd.filter _) hSnd]
      intro a
      simp only [List.mem_filter, List.contains_iff_mem]
      exact ⟨fun h' => h'.2, fun h' => ⟨hSin a h', h'⟩⟩
    have hsplit : (rem.map fun j => S1f.red N (lifts.getD j [])).prod =
        (S.map fun j => S1f.red N (lifts.getD j [])).prod *
          (rem'.map fun j => S1f.red N (lifts.getD j [])).prod := by
      rw [(hperm.map _).prod_eq, List.map_append, List.prod_append]
    have hSmon : ((S.map fun j => S1f.red N (lifts.getD j [])).prod).Monic :=
      W1.monic_list_prod _ fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact hc.Lm j (h.lt j (hSin j hj))
    have hred' : S1f.red N f' = (rem'.map fun j => S1f.red N (lifts.getD j [])).prod := by
      have e1 : S1f.red N f = S1f.red N G * S1f.red N f' := by
        simp only [S1f.red]; rw [← Polynomial.map_mul, mul_comm, hq]
      have e2 := h.red
      simp only at e2
      rw [e1, hsplit, hGred] at e2
      have : (S.map fun j => S1f.red N (lifts.getD j [])).prod *
          (S1f.red N f' - (rem'.map fun j => S1f.red N (lifts.getD j [])).prod) = 0 := by
        rw [mul_sub, e2, sub_self]
      exact sub_eq_zero.1 ((hSmon.mul_right_eq_zero_iff).1 this)
    -- `G` is irreducible: a smaller factor would be found first
    have hGirr : Irreducible (toPolyZ G) := by
      rw [hGm.irreducible_iff_natDegree']
      refine ⟨fun h1 => by rw [h1, natDegree_one] at hGdeg1; omega, fun a b ha hb hab hdeg => ?_⟩
      rw [Finset.mem_Ioc] at hdeg
      have hab' : b * (a * toPolyZ f') = toPolyZ f := by rw [← hq, ← hab]; ring
      obtain ⟨hcand1, hsub1, hne1, hlt1, hle1, hP1⟩ :=
        exists_cand hc h (ha.mul hf'm) hb hab' hdeg.1
          (by show 2 * b.natDegree ≤ f.length - 1; omega)
      simp only at hcand1 hsub1 hne1 hlt1 hle1 hP1
      set S1 := rem.filter fun j =>
        decide (S1f.red p (lifts.getD j []) ∣ b.map (Int.castRingHom (ZMod p))) with hS1
      -- `S1 ⊆ S`
      have hk0 : k ≠ 0 := by have := hc.hk; omega
      have hcomp : (ZMod.castHom (dvd_pow_self p hk0) (ZMod p)).comp
          (Int.castRingHom (ZMod (p ^ k))) = Int.castRingHom (ZMod p) := RingHom.ext_int _ _
      have hredp : ∀ P : List ℤ, S1f.red p P =
          (S1f.red N P).map (ZMod.castHom (dvd_pow_self p hk0) (ZMod p)) := fun P => by
        simp only [S1f.red]; rw [Polynomial.map_map, hcomp]
      have hGp : (toPolyZ G).map (Int.castRingHom (ZMod p)) =
          (S.map fun j => S1f.red p (lifts.getD j [])).prod := by
        have := congrArg (Polynomial.map (ZMod.castHom (dvd_pow_self p hk0) (ZMod p))) hGred
        rw [Polynomial.map_list_prod, List.map_map] at this
        rw [show (toPolyZ G).map (Int.castRingHom (ZMod p)) = S1f.red p G from rfl, hredp, this]
        exact congrArg List.prod (List.map_congr_left fun j _ => (hredp _).symm)
      have hS1S : ∀ j ∈ S1, j ∈ S := by
        intro j hj
        rw [hS1, List.mem_filter, decide_eq_true_eq] at hj
        obtain ⟨hjr, hjd⟩ := hj
        have hjL := h.lt j hjr
        have hd : S1f.red p (lifts.getD j []) ∣ (toPolyZ G).map (Int.castRingHom (ZMod p)) :=
          hjd.trans (Polynomial.map_dvd _ ⟨a, by rw [← hab, mul_comm]⟩)
        rw [hGp, (hc.Gi j hjL).prime.dvd_prod_iff] at hd
        obtain ⟨x, hx, hdx⟩ := hd
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        have hiL := h.lt i (hSin i hi)
        have heq := eq_of_monic_of_associated (hc.Gm j hjL) (hc.Gm i hiL)
          ((hc.Gi j hjL).associated_of_dvd (hc.Gi i hiL) hdx)
        by_cases hji : j = i
        · rw [hji]; exact hi
        · exact absurd heq (hc.Gd j hjL i hiL hji)
      -- `S1` is strictly shorter than `S`
      have hremnd : rem.Nodup := h.nd
      have hS1nd : S1.Nodup := by rw [hS1]; exact hremnd.filter _
      have hlt : S1.length < S.length := by
        by_contra hge
        have hSS1 : ∀ j ∈ S, j ∈ S1 := by
          by_contra hn
          push Not at hn
          obtain ⟨x, hxS, hx1⟩ := hn
          have : S1.length ≤ (S.erase x).length := hS1nd.length_le_of_subset fun j hj => by
            rw [hSnd.mem_erase_iff]; exact ⟨fun h' => hx1 (h' ▸ hj), hS1S j hj⟩
          rw [List.length_erase_of_mem hxS] at this
          have := List.length_pos_of_mem hxS
          omega
        have hperm1 : S1.Perm S := (List.perm_ext_iff_of_nodup hS1nd hSnd).2 fun j =>
          ⟨hS1S j, hSS1 j⟩
        have hdeg1 : b.natDegree = (toPolyZ G).natDegree := by
          rw [← hcand1, (cand_facts hc h S1 hsub1).2.2.1, hGdeg, (hperm1.map _).sum_eq]
        omega
      -- the order of `sorted`
      have hS1mem : S1 ∈ sorted := (hmemc S1).2 ⟨hsub1, hne1, hlt1, hle1⟩
      have hpw : sorted.Pairwise (fun a b => decide (a.length ≤ b.length) = true) :=
        List.pairwise_mergeSort (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
          (fun a b => by simp; omega) cands
      rw [hsrt] at hS1mem hpw
      rcases List.mem_append.1 hS1mem with h1 | h1
      · have h3 := has S1 h1
        simp only [hP, Bool.not_eq_true'] at h3
        rw [h3] at hP1; exact Bool.false_ne_true hP1
      · rcases List.mem_cons.1 h1 with h2 | h2
        · rw [h2] at hlt; omega
        · have := (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 S1 h2
          simp at this; omega
    have hremnd : rem.Nodup := h.nd
    have hrem'nd : rem'.Nodup := by rw [hrem']; exact hremnd.filter _
    have hrem'lt : ∀ j ∈ rem', j < lifts.length := fun j hj => by
      rw [hrem'] at hj; exact h.lt j (List.mem_of_mem_filter hj)
    refine ⟨⟨hf'l, ?_, hrem'nd, hrem'lt, ?_, hred', ?_⟩, Or.inr ⟨?_, ?_⟩⟩
    · show toPolyZ fz = toPolyZ f' * ((out ++ [G]).map toPolyZ).prod
      have := h.fac
      simp only at this
      rw [this, List.map_append, List.prod_append, ← hq]
      simp; ring
    · intro h0
      have h0' : rem' = [] := h0
      have hsub : ∀ j ∈ rem, j ∈ S := fun j hj => by
        by_contra hn
        have : j ∈ rem' := List.mem_filter.2 ⟨hj, by simpa [List.contains_iff_mem] using hn⟩
        rw [h0'] at this; exact List.not_mem_nil this
      have := hremnd.length_le_of_subset hsub
      omega
    · intro G' hG'
      rcases List.mem_append.1 hG' with h1 | h1
      · exact h.out G' h1
      · rw [List.mem_singleton.1 h1]; exact ⟨hGl, hGirr⟩
    · show rem'.length < rem.length
      rw [List.length_filter_lt_length_iff_exists]
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil S hSne
      exact ⟨x, hSin x hx, by simp [hx]⟩
    · intro hirr
      rw [hfm.irreducible_iff_natDegree'] at hirr
      apply hirr.2 _ _ hf'm hGm hq
      rw [Finset.mem_Ioc]
      omega

/-- **Zassenhaus recombination is complete**: `recombine` returns monic factors of `fz`, each
irreducible over `ℤ`, with product `fz`. -/
theorem recombine_spec (hc : RCtx p k fz lifts) [Fact (1 < p ^ k)] (hL : lifts ≠ []) :
    toPolyZ fz = ((recombine (p ^ k) fz lifts).map toPolyZ).prod ∧
      ∀ G ∈ recombine (p ^ k) fz lifts, G.getLast? = some 1 ∧ Irreducible (toPolyZ G) := by
  set L := lifts.length with hLdef
  have hL1 : 1 ≤ L := List.length_pos_iff.2 hL
  set step := fun (st : List ℤ × List ℕ × List (List ℤ)) (_ : ℕ) =>
    rstep (p ^ k) (lifts.map (polyZ (p ^ k))) st with hstep
  have h0 : RecInv p k fz lifts (fz, List.range L, []) := by
    refine ⟨hc.fzl, by simp, List.nodup_range, fun j hj => List.mem_range.1 hj, ?_, hc.prod, by simp⟩
    intro h'; rw [List.range_eq_nil] at h'; omega
  have hfold : ∀ t, let st := (List.range t).foldl step (fz, List.range L, [])
      RecInv p k fz lifts st ∧ (Irreducible (toPolyZ st.1) ∨ st.2.1.length + t ≤ L) := by
    intro t
    induction t with
    | zero => exact ⟨h0, Or.inr (by simp)⟩
    | succ t ih =>
      obtain ⟨hI, hD⟩ := ih
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range t).foldl step (fz, List.range L, [])
      obtain ⟨hI', hS⟩ := rstep_spec hc st hI
      refine ⟨hI', ?_⟩
      rcases hD with hirr | hlen
      · rcases hS with ⟨heq, -⟩ | ⟨-, hn⟩
        · left; rw [show step st t = st from heq]; exact hirr
        · exact absurd hirr hn
      · rcases hS with ⟨heq, hirr⟩ | ⟨hlt, -⟩
        · left; rw [show step st t = st from heq]; exact hirr
        · right; show (step st t).2.1.length + (t + 1) ≤ L
          have : (step st t).2.1.length < st.2.1.length := hlt
          omega
  obtain ⟨hI, hD⟩ := hfold L
  set st := (List.range L).foldl step (fz, List.range L, [])
  have hirr : Irreducible (toPolyZ st.1) := by
    rcases hD with h' | h'
    · exact h'
    · exfalso
      have : st.2.1.length = 0 := by omega
      exact hI.ne (List.eq_nil_of_length_eq_zero this)
  rw [recombine_eq]
  simp only
  refine ⟨?_, fun G hG => ?_⟩
  · rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hI.fac, mul_comm]
  · rcases List.mem_append.1 hG with h' | h'
    · exact hI.out G h'
    · rw [List.mem_singleton.1 h']; exact ⟨hI.fl, hirr⟩

end Loop

end Risch.AlgC
