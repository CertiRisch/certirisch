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

end Loop

end Risch.AlgC
