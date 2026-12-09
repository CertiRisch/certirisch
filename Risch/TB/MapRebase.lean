
import Risch.TB.Walk
import Risch.TB.RebaseLawful
import Risch.TB.Spec2b
import Risch.TB.Absorbed

/-!
# Known debt 27 (ADR 0051, the restart alternative): the re-basing map commutes with the walk

`BSt.mapRebase` maps a builder state through `ψ = rebaseMap cf fd`. Under `RebaseLawful cf`, `ψ` is
an injective ring hom fixing `ι`'s image, with `ψ σⱼ = σⱼ^{dⱼ}` on the re-based symbols and the
other symbols fixed. This file proves:
- the facts about `ψ` (`rebaseRH`, `rebaseMap_injective`, `rebaseMap_ι`, `rebaseMap_sym`);
- that the ledger combinations commute with the re-basing (`combA_mapRebase`, `combB_mapRebase`,
  `absEven_mapRebase`): coordinate `j` times `dⱼ` against exponent `j` divided by `dⱼ`;
- that one visit, and so the walk, commutes with `ψ` (`visitC_mapK`, `walkC_mapK`).
-/

namespace Risch.TB

set_option linter.unusedSectionVars false

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

section MapDefs

open CompPoly CPolynomial

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-! ## The re-basing map on states (proof-only definitions)

`BSt.mapRebase cf fd b` is the state `b` re-based through `ψ = Π ψ_{j,dⱼ}` (`ψ_{j,d} :=
cf.ops.rebase j d`, `σⱼ ↦ σⱼᵈ`): every `K` field goes through `ψ`, entry `j`'s exponent is divided by
`dⱼ`, and every ledger vector's coordinate `j` is multiplied by `dⱼ`. The cross-pass lemma (known
debt 27, the restart alternative) says the pass after a re-basing restart is this map of the pass
before it, up to the restart's position. -/

/-- The re-basing map `ψ` of a list of (ledger index, divisor) pairs. -/
def rebaseMap (cf : BCfg K₀ K) (fd : List (ℕ × ℕ)) (x : K) : K :=
  fd.foldr (fun jd y => cf.ops.rebase jd.1 jd.2 y) x

/-- A ledger vector after the re-basing: coordinate `j` times `dⱼ`. -/
def scaleV (fd : List (ℕ × ℕ)) (m : List ℤ) : List ℤ :=
  m.zipIdx.map fun zi => zi.1 * ((lookD fd zi.2 1 : ℕ) : ℤ)

/-- A witness's constants along a map. -/
def LW.mapK (φ : K → K) : LW K → LW K
  | .x => .x
  | .t i => .t i
  | .cst c => .cst (φ c)
  | .add a b => .add (a.mapK φ) (b.mapK φ)
  | .mul a b => .mul (a.mapK φ) (b.mapK φ)
  | .inv a => .inv (a.mapK φ)

/-- An annotation after the re-basing: its constants by `φ`, its ledger vectors scaled. -/
def AnnC.mapRebase {X : Type} (φ : X → X) (fd : List (ℕ × ℕ)) (mapW : LW X → LW X) :
    AnnC X → AnnC X
  | .plain => .plain
  | .genL h => .genL (φ h)
  | .genE d c q m => .genE d c (φ q) (scaleV fd m)
  | .rwE k m => .rwE k (scaleV fd m)
  | .rwL N k m => .rwL N k (scaleV fd m)
  | .genW u h => .genW (mapW u) (φ h)

/-- A ledger after the re-basing: constants by `φ`, entry `j`'s exponent divided by `dⱼ`. -/
def LedgerE.mapRebase {X : Type} [Field X] (φ : X → X) (fd : List (ℕ × ℕ)) (L : List (LedgerE X)) :
    List (LedgerE X) :=
  L.zipIdx.map fun ei => match ei.1 with
    | .logK i c bb ab => .logK i (φ c) (φ bb) ab
    | .expK i a => .expK i (φ a / ((lookD fd ei.2 1 : ℕ) : X))

/-- A polynomial piece's coefficients along a map. -/
def PolyLv.mapF (φ : K → K) : (j : ℕ) → PolyLv K j → PolyLv K j
  | 0, a => polyMapF φ (show Poly K from a)
  | j + 1, a => polyMapF (LvlK.mapF φ j) (show Poly (LvlK K j) from a)

/-- The re-basing of fractional coordinates `rr` on the ledger's exponents: each entry `j` with
`den rⱼ ≠ 1`, with divisor `den rⱼ`. -/
def inpassFd {m : ℕ} (rr : Fin m → ℚ) : List (ℕ × ℕ) :=
  ((List.finRange m).filter fun j => (rr j).den ≠ 1).map fun j => (j.1, (rr j).den)

/-- A walk state's constants along a map. -/
def StC.mapK (φ : K → K) (s : StC K) : StC K :=
  ⟨s.n, TowerK.mapF φ s.T, s.val.map (fun pv => (pv.1, LvlK.mapF φ s.n pv.2)), s.sh.map φ⟩

/-- **The state after the re-basing** (the mirror's values are over `K₀` and do not change; its
annotations' vectors are scaled and its exp entries divided). -/
def BSt.mapRebase (cf : BCfg K₀ K) (fd : List (ℕ × ℕ)) (b : BSt K₀ K) : BSt K₀ K :=
  let φ := rebaseMap cf fd
  ⟨b.s.mapK φ,
    b.anns.map (fun pa => (pa.1, AnnC.mapRebase φ fd (LW.mapK φ) pa.2)),
    LedgerE.mapRebase φ fd b.L, b.epos, b.isExp, b.gpos, b.ev,
    b.m0.map (fun m => (m.1, m.2.1.map (fun pa => (pa.1, AnnC.mapRebase id fd id pa.2)),
      LedgerE.mapRebase id fd m.2.2)),
    b.base.map fun pc => (⟨pc.1.1, PolyLv.mapF φ pc.1.1 pc.1.2⟩, pc.2)⟩

end MapDefs

/-! ## Moved from `L17.lean` (used here) -/

section Moved

open CompPoly CPolynomial

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem natDegree_one' {R : Type} [Field R] [DecidableEq R] : (1 : CPolynomial R).natDegree = 0 := by
  have := natDegree_C (R := R) 1
  first | (rw [show (1 : CPolynomial R) = C 1 from rfl]; exact this) | (simpa using this)

theorem constOfK_cst : ∀ (n : ℕ) (c : K), constOfK (LvlK.cst n c) = some c
  | 0, c => by
    have hn : (show Frac K from LvlK.cst 0 c).1.num = C c := rfl
    have hd : (show Frac K from LvlK.cst 0 c).1.den = 1 := rfl
    unfold constOfK
    simp only [hn, hd, natDegree_C, natDegree_one', coeff_C, coeff_one, ite_true, div_one, and_self]
  | n + 1, c => by
    have hn : (show Frac (LvlK K n) from LvlK.cst (n + 1) c).1.num = C (LvlK.cst n c) := rfl
    have hd : (show Frac (LvlK K n) from LvlK.cst (n + 1) c).1.den = 1 := rfl
    unfold constOfK
    simp only [hn, hd, natDegree_C, natDegree_one', coeff_C, coeff_one, ite_true, div_one, and_self,
      constOfK_cst n c]

theorem visitC_of_visited {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K}
    {p : ℕ} {a : AnnC K} (hg : s.get p = none) (hv : VisitedC σ L sub s p a s') :
    visitC σ L sub s p a = .ok s' := by
  have hg' : (s.get p).isSome = false := by simp [hg]
  cases hv with
  | x hn => simp [visitC, hg', hn, pure, Except.pure]
  | cst c hn => simp [visitC, hg', hn, pure, Except.pure]
  | add b c vb vc hn hb hc =>
    simp [visitC, hg', hn, StC.getE, hb, hc, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  | mul b c vb vc hn hb hc =>
    simp [visitC, hg', hn, StC.getE, hb, hc, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  | neg b vb hn hb =>
    simp [visitC, hg', hn, StC.getE, hb, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  | inv b vb hn hb h0 =>
    simp [visitC, hg', hn, StC.getE, hb, h0, bind, Except.bind, pure, Except.pure]
  | zpow b z vb hn hb h0 =>
    have : ¬(z < 0 ∧ vb = 0) := fun h => h0 h.1 h.2
    simp [visitC, hg', hn, StC.getE, hb, this, bind, Except.bind, pure, Except.pure]
  | genL b vb hv0 h hn hb =>
    simp [visitC, hg', hn, StC.getE, hb, hv0, bind, Except.bind, pure, Except.pure]
  | genE b vb d c q m hn hb hd hl hq =>
    obtain ⟨h1, h2, h3⟩ := hl
    simp [visitC, hg', hn, StC.getE, hb, hd, h1, h2, h3, hq, bind, Except.bind, pure, Except.pure, map_mul]
  | rwE b vb k m q hn hb hl hvq hq =>
    obtain ⟨h1, h2, h3⟩ := hl
    have hc : constOfK (vb - combZ (vecOf k s.n) s.T.theta) = some q := by
      rw [hvq, add_sub_cancel_left]; exact constOfK_cst _ _
    simp [visitC, hg', hn, StC.getE, hb, h1, h2, h3, hc, hq, bind, Except.bind, pure, Except.pure]
  | rwL b vb N k m hn hb hv0 hN hl hpow =>
    obtain ⟨h1, h2, h3⟩ := hl
    have hp : npowB vb N = LvlK.cst s.n (combB σ L m) * radProdK (vecOf k s.n) s.T.rad := by
      rw [npowB_eq]; exact hpow
    simp [visitC, hg', hn, StC.getE, hb, hv0, hN, h1, h2, h3, hp, bind, Except.bind, pure, Except.pure,
      map_sub, map_div₀]

end Moved

/-! ## The map `ψ` -/

section Psi

variable (cf : BCfg K₀ K)

theorem rebaseMap_cons (jd : ℕ × ℕ) (fd : List (ℕ × ℕ)) (x : K) :
    rebaseMap cf (jd :: fd) x = cf.ops.rebase jd.1 jd.2 (rebaseMap cf fd x) := rfl

theorem rebaseMap_hom (h : RebaseLawful cf) : ∀ fd : List (ℕ × ℕ), ∃ f : K →+* K, ⇑f = rebaseMap cf fd
  | [] => ⟨RingHom.id K, rfl⟩
  | jd :: fd => by
    obtain ⟨g, hg⟩ := h.hom jd.1 jd.2
    obtain ⟨f, hf⟩ := rebaseMap_hom h fd
    exact ⟨g.comp f, by funext x; rw [rebaseMap_cons, RingHom.coe_comp, Function.comp_apply, hf, hg]⟩

/-- `ψ` as a ring hom (proofs only). -/
noncomputable def rebaseRH (h : RebaseLawful cf) (fd : List (ℕ × ℕ)) : K →+* K :=
  (rebaseMap_hom cf h fd).choose

theorem rebaseRH_coe (h : RebaseLawful cf) (fd : List (ℕ × ℕ)) :
    ⇑(rebaseRH cf h fd) = rebaseMap cf fd :=
  (rebaseMap_hom cf h fd).choose_spec

theorem rebaseMap_injective (h : RebaseLawful cf) :
    ∀ fd : List (ℕ × ℕ), Function.Injective (rebaseMap cf fd)
  | [] => Function.injective_id
  | jd :: fd => fun x y hxy => rebaseMap_injective h fd (h.inj jd.1 jd.2 hxy)

theorem rebaseMap_ι (h : RebaseLawful cf) (x : K₀) :
    ∀ fd : List (ℕ × ℕ), (∀ jd ∈ fd, jd.1 < cf.σ.length) → rebaseMap cf fd (cf.ι x) = cf.ι x
  | [], _ => rfl
  | jd :: fd, hk => by
    rw [rebaseMap_cons, rebaseMap_ι h x fd (fun jd' h' => hk jd' (List.mem_cons_of_mem _ h')),
      h.fixι _ _ _ (hk jd List.mem_cons_self)]

theorem lookD_cons {α : Type} (j : ℕ) (a : α) (l : List (ℕ × α)) (i : ℕ) (d : α) :
    lookD ((j, a) :: l) i d = if j = i then a else lookD l i d := by
  unfold lookD
  by_cases h : j = i <;> simp [List.find?_cons, h]

theorem lookD_not_mem {α : Type} (l : List (ℕ × α)) (i : ℕ) (d : α) (h : i ∉ l.map (·.1)) :
    lookD l i d = d := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨j, a⟩ := x
    rw [lookD_cons]
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [if_neg (fun e => h.1 e.symm)]
    exact ih h.2

/-- **`ψ` on the symbols:** `σᵢ ↦ σᵢ^{dᵢ}` (`dᵢ = 1` off the re-based symbols). -/
theorem rebaseMap_sym (h : RebaseLawful cf) :
    ∀ fd : List (ℕ × ℕ), (fd.map (·.1)).Nodup → (∀ jd ∈ fd, jd.1 < cf.σ.length ∧ 0 < jd.2) →
      ∀ i < cf.σ.length, rebaseMap cf fd (cf.σ.getD i 0) = cf.σ.getD i 0 ^ lookD fd i 1
  | [], _, _, i, _ => by simp [rebaseMap, lookD]
  | (j, d) :: fd, hnd, hk, i, hi => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hk' : ∀ jd ∈ fd, jd.1 < cf.σ.length ∧ 0 < jd.2 := fun jd h' => hk jd (List.mem_cons_of_mem _ h')
    obtain ⟨hj, hd⟩ := hk (j, d) List.mem_cons_self
    rw [rebaseMap_cons, rebaseMap_sym h fd hnd.2 hk' i hi, lookD_cons]
    obtain ⟨g, hg⟩ := h.hom j d
    simp only at hg ⊢
    rw [← hg, map_pow, hg]
    by_cases hji : j = i
    · subst hji
      rw [lookD_not_mem fd j 1 hnd.1, pow_one, if_pos rfl, h.self j d hj hd]
    · rw [if_neg hji, h.other i j d hi hj (Ne.symm hji)]

end Psi

/-! ## The ledger after the re-basing -/

/-- An entry's index. -/
def LedgerE.idx {X : Type} : LedgerE X → ℕ
  | .logK i .. | .expK i _ => i

section Ledger

/-- What the ledger combinations need of `ψ`, entry by entry: the multiplier `dᵢ = lookD fd i 1` is
positive, `ψ` raises the entry's symbol to `dᵢ`, and `dᵢ = 1` on log entries. -/
def RebaseOK (φ : K → K) (σ : List K) (fd : List (ℕ × ℕ)) (L : List (LedgerE K)) : Prop :=
  ∀ i (e : LedgerE K), L[i]? = some e → 0 < lookD fd i 1 ∧
    φ (σ.getD e.idx 0) = σ.getD e.idx 0 ^ lookD fd i 1 ∧
    (∀ i' c bb ab, e = .logK i' c bb ab → lookD fd i 1 = 1)

theorem scaleV_length (fd : List (ℕ × ℕ)) (m : List ℤ) : (scaleV fd m).length = m.length := by
  simp [scaleV]

theorem mapRebase_length {X : Type} [Field X] (φ : X → X) (fd : List (ℕ × ℕ)) (L : List (LedgerE X)) :
    (LedgerE.mapRebase φ fd L).length = L.length := by
  simp [LedgerE.mapRebase]

/-- One entry after the re-basing (entry index `i`). -/
def LedgerE.reb {X : Type} [Field X] (φ : X → X) (fd : List (ℕ × ℕ)) (ei : LedgerE X × ℕ) : LedgerE X :=
  match ei.1 with
  | .logK i c bb ab => .logK i (φ c) (φ bb) ab
  | .expK i a => .expK i (φ a / ((lookD fd ei.2 1 : ℕ) : X))

theorem mapRebase_eq {X : Type} [Field X] (φ : X → X) (fd : List (ℕ × ℕ)) (L : List (LedgerE X)) :
    LedgerE.mapRebase φ fd L = L.zipIdx.map (LedgerE.reb φ fd) := by
  unfold LedgerE.mapRebase LedgerE.reb; rfl

variable (φ : K →+* K) (σ : List K) (fd : List (ℕ × ℕ))

/-- The combinations with the index offset (the induction's form). -/
theorem combAB_reb : ∀ (L : List (LedgerE K)) (m : List ℤ) (k : ℕ),
    (∀ i (e : LedgerE K), L[i]? = some e → 0 < lookD fd (k + i) 1 ∧
      φ (σ.getD e.idx 0) = σ.getD e.idx 0 ^ lookD fd (k + i) 1 ∧
      (∀ i' c bb ab, e = .logK i' c bb ab → lookD fd (k + i) 1 = 1)) →
    combA σ ((L.zipIdx k).map (LedgerE.reb φ fd))
        ((m.zipIdx k).map fun zi => zi.1 * ((lookD fd zi.2 1 : ℕ) : ℤ)) = φ (combA σ L m) ∧
      combB σ ((L.zipIdx k).map (LedgerE.reb φ fd))
        ((m.zipIdx k).map fun zi => zi.1 * ((lookD fd zi.2 1 : ℕ) : ℤ)) = φ (combB σ L m) ∧
      absEven ((L.zipIdx k).map (LedgerE.reb φ fd))
        ((m.zipIdx k).map fun zi => zi.1 * ((lookD fd zi.2 1 : ℕ) : ℤ)) = absEven L m
  | [], m, k, _ => by cases m <;> simp [combA, combB, absEven]
  | e :: L, [], k, _ => by simp [combA, combB, absEven]
  | e :: L, z :: m, k, hL => by
    have ih := combAB_reb L m (k + 1) (fun i e' he' => by
      have := hL (i + 1) e' (by simpa using he'); rwa [show k + (i + 1) = k + 1 + i by omega] at this)
    obtain ⟨hd, hσ, hlog⟩ := hL 0 e (by simp)
    simp only [add_zero] at hd hσ hlog
    simp only [List.zipIdx_cons, List.map_cons, combA, combB, absEven, List.zip_cons_cons,
      List.foldr_cons, List.all_cons] at ih ⊢
    obtain ⟨ihA, ihB, ihE⟩ := ih
    have hD : ((lookD fd k 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [ihA, map_add]
      congr 1
      cases e with
      | logK i' c bb ab =>
        have h1 := hlog i' c bb ab rfl
        simp only [LedgerE.reb, LedgerE.a, LedgerE.idx] at hσ ⊢
        rw [h1, pow_one] at hσ
        rw [h1, map_mul, map_mul, map_intCast, hσ]; push_cast; ring
      | expK i' a =>
        simp only [LedgerE.reb, LedgerE.a]
        rw [map_mul, map_intCast]; push_cast
        field_simp
    · rw [ihB, map_mul]
      congr 1
      rw [zpowB_eq, zpowB_eq, map_zpow₀]
      cases e with
      | logK i' c bb ab =>
        have h1 := hlog i' c bb ab rfl
        simp only [LedgerE.reb, LedgerE.b, h1, Nat.cast_one, mul_one]
      | expK i' a =>
        simp only [LedgerE.reb, LedgerE.b, LedgerE.idx] at hσ ⊢
        rw [hσ, ← zpow_natCast, ← zpow_mul, mul_comm]
    · rw [ihE]
      congr 1
      cases e with
      | logK i' c bb ab =>
        have h1 := hlog i' c bb ab rfl
        simp only [LedgerE.reb, h1, Nat.cast_one, mul_one]
        cases ab <;> rfl
      | expK i' a => simp [LedgerE.reb, absOK]

variable {φ σ fd}

theorem combAB_mapRebase {L : List (LedgerE K)} (hL : RebaseOK φ σ fd L) (m : List ℤ) :
    combA σ (LedgerE.mapRebase φ fd L) (scaleV fd m) = φ (combA σ L m) ∧
      combB σ (LedgerE.mapRebase φ fd L) (scaleV fd m) = φ (combB σ L m) ∧
      absEven (LedgerE.mapRebase φ fd L) (scaleV fd m) = absEven L m := by
  rw [mapRebase_eq]
  exact combAB_reb φ σ fd L m 0 (fun i e he => by simpa using hL i e he)

end Ledger

/-! ## One visit commutes with `ψ` -/

section Visit

open CompPoly CPolynomial

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable (φ : K →+* K)

theorem mapF_eq_RH (n : ℕ) : LvlK.mapF φ n = ⇑(LvlK.mapRH φ n) := (LvlK.mapRH_coe φ n).symm

theorem mapF_cst' (n : ℕ) (c : K) : LvlK.mapF φ n (LvlK.cst n c) = LvlK.cst n (φ c) := by
  obtain ⟨ψ, hψ, -, hc⟩ := LvlK.mapF_hom φ n; rw [← hψ, hc]

theorem mapF_x' (n : ℕ) : LvlK.mapF φ n (LvlK.x n) = LvlK.x n := by
  obtain ⟨ψ, hψ, hx, -⟩ := LvlK.mapF_hom φ n; rw [← hψ, hx]

theorem StC.get_mapK (s : StC K) (p : ℕ) :
    (s.mapK φ).get p = (s.get p).map (LvlK.mapF φ s.n) := by
  unfold StC.get StC.mapK
  simp only [List.find?_map, Option.map_map]
  rfl

theorem shK_fold (l : List (ℤ × K)) :
    φ (l.foldr (fun kh acc => (kh.1 : K) * kh.2 + acc) 0) =
      (l.map (Prod.map id φ)).foldr (fun kh acc => (kh.1 : K) * kh.2 + acc) 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, map_add, map_mul, map_intCast]

theorem StC.shK_mapK (s : StC K) (k : List ℤ) : (s.mapK φ).shK k = φ (s.shK k) := by
  unfold StC.shK StC.mapK
  simp only
  rw [shK_fold, List.zip_map_right]

theorem theta_mapK : ∀ {n : ℕ} (T : TowerK K n) (j : Fin n),
    (TowerK.mapF φ T).theta j = LvlK.mapF φ n (T.theta j)
  | 0, .base, j => Fin.elim0 j
  | _, .snoc T (.log u hu), j => by
    rw [TowerK.mapF_log]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [TowerK.theta, Fin.lastCases_last, LvlK.mapF_t]
    · simp only [TowerK.theta, Fin.lastCases_castSucc]
      rw [LvlK.mapF_up, theta_mapK T i]
  | _, .snoc T (.exp b), j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [TowerK.mapF, TowerK.theta, Fin.lastCases_last]
      rw [LvlK.mapF_up]
    · simp only [TowerK.mapF, TowerK.theta, Fin.lastCases_castSucc]
      rw [LvlK.mapF_up, theta_mapK T i]

theorem rad_mapK : ∀ {n : ℕ} (T : TowerK K n) (j : Fin n),
    (TowerK.mapF φ T).rad j = LvlK.mapF φ n (T.rad j)
  | 0, .base, j => Fin.elim0 j
  | _, .snoc T (.log u hu), j => by
    rw [TowerK.mapF_log]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [TowerK.rad, Fin.lastCases_last]
      rw [LvlK.mapF_up]
    · simp only [TowerK.rad, Fin.lastCases_castSucc]
      rw [LvlK.mapF_up, rad_mapK T i]
  | _, .snoc T (.exp b), j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [TowerK.mapF, TowerK.rad, Fin.lastCases_last, LvlK.mapF_t]
    · simp only [TowerK.mapF, TowerK.rad, Fin.lastCases_castSucc]
      rw [LvlK.mapF_up, rad_mapK T i]

theorem combQK_mapK {n m : ℕ} (r : Fin m → ℚ) (g : Fin m → LvlK K n) :
    LvlK.mapF φ n (combQK r g) = combQK r (fun j => LvlK.mapF φ n (g j)) := by
  rw [mapF_eq_RH]; simp [combQK, map_sum, map_mul, map_ratCast]

theorem combZ_mapK {n : ℕ} (k : Fin n → ℤ) (g : Fin n → LvlK K n) :
    LvlK.mapF φ n (combZ k g) = combZ k (fun j => LvlK.mapF φ n (g j)) :=
  combQK_mapK φ _ g

theorem radProdK_mapK {n m : ℕ} (e : Fin m → ℤ) (g : Fin m → LvlK K n) :
    LvlK.mapF φ n (radProdK e g) = radProdK e (fun j => LvlK.mapF φ n (g j)) := by
  rw [mapF_eq_RH]; simp [radProdK, map_prod, map_zpow₀]

theorem genAt_mapK : ∀ (n i : ℕ), LvlK.mapF φ n (LvlK.genAt n i) = LvlK.genAt n i := by
  have hg : ∀ (n : ℕ) (j : Fin (n + 1)), LvlK.mapF φ n (LvlK.gens n j) = LvlK.gens n j := by
    intro n
    induction n with
    | zero => intro j; simp only [LvlK.gens]; exact mapF_x' φ 0
    | succ n ih =>
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [LvlK.gens, Fin.lastCases_last]; exact LvlK.mapF_t φ n
      · simp only [LvlK.gens, Fin.lastCases_castSucc]; rw [LvlK.mapF_up, ih i]
  intro n i
  unfold LvlK.genAt
  split
  · exact hg n _
  · rw [mapF_eq_RH, map_zero]

theorem LW.eval_mapK (n : ℕ) : ∀ u : LW K, (u.mapK φ).eval n = LvlK.mapF φ n (u.eval n)
  | .x => (mapF_x' φ n).symm
  | .t i => (genAt_mapK φ n i).symm
  | .cst c => (mapF_cst' φ n c).symm
  | .add a b => by
    simp only [LW.mapK, LW.eval, LW.eval_mapK n a, LW.eval_mapK n b]; rw [mapF_eq_RH, map_add]
  | .mul a b => by
    simp only [LW.mapK, LW.eval, LW.eval_mapK n a, LW.eval_mapK n b]; rw [mapF_eq_RH, map_mul]
  | .inv a => by
    simp only [LW.mapK, LW.eval, LW.eval_mapK n a]; rw [mapF_eq_RH, map_inv₀]

theorem StC.set_mapK (s : StC K) (p : ℕ) (v : LvlK K s.n) :
    (s.set p v).mapK φ = (s.mapK φ).set p (LvlK.mapF φ s.n v) := by
  simp only [StC.set, StC.mapK, List.map_append, List.map_cons, List.map_nil]; rfl

theorem mapF_ne_zero (hφ : Function.Injective φ) {n : ℕ} {v : LvlK K n} (hv : v ≠ 0) :
    LvlK.mapF φ n v ≠ 0 := by
  rw [mapF_eq_RH]; exact (map_ne_zero_iff _ (LvlK.mapRH φ n).injective).mpr hv

theorem StC.push_mapK (s : StC K) (st : StepK K s.n) (p : ℕ) (h : K)
    (f : LvlK K (s.n + 1) → LvlK K (s.n + 1)) (st' : StepK K s.n)
    (f' : LvlK K (s.n + 1) → LvlK K (s.n + 1))
    (hT : TowerK.mapF φ (s.T.snoc st) = (TowerK.mapF φ s.T).snoc st')
    (hf : f' (LvlK.t s.n) = LvlK.mapF φ (s.n + 1) (f (LvlK.t s.n))) :
    (s.push st p h f).mapK φ = (s.mapK φ).push st' p (φ h) f' := by
  have hv : (s.val.map fun pv => (pv.1, LvlK.up pv.2)).map
      (fun pv => (pv.1, LvlK.mapF φ (s.n + 1) pv.2)) =
      (s.val.map fun pv => (pv.1, LvlK.mapF φ s.n pv.2)).map fun pv => (pv.1, LvlK.up pv.2) := by
    simp only [List.map_map]
    congr 1; funext pv; simp [LvlK.mapF_up]
  simp only [StC.push, StC.mapK, List.map_append, List.map_cons, List.map_nil, hT, hf, hv]; rfl

theorem StC.pushW_mapK (s : StC K) (st : StepK K s.n) (h : K) (st' : StepK K s.n)
    (hT : TowerK.mapF φ (s.T.snoc st) = (TowerK.mapF φ s.T).snoc st') :
    (s.pushW st h).mapK φ = (s.mapK φ).pushW st' (φ h) := by
  have hv : (s.val.map fun pv => (pv.1, LvlK.up pv.2)).map
      (fun pv => (pv.1, LvlK.mapF φ (s.n + 1) pv.2)) =
      (s.val.map fun pv => (pv.1, LvlK.mapF φ s.n pv.2)).map fun pv => (pv.1, LvlK.up pv.2) := by
    simp only [List.map_map]
    congr 1; funext pv; simp [LvlK.mapF_up]
  simp only [StC.pushW, StC.mapK, List.map_append, List.map_cons, List.map_nil, hT, hv]; rfl

variable {φ}

/-- **One visit commutes with the re-basing**: the mapped state, the re-based ledger and the mapped
annotation give the mapped result. -/
theorem visitC_mapK (hφ : Function.Injective φ) {fd : List (ℕ × ℕ)} {σ : List K}
    {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K} {p : ℕ} {a : AnnC K}
    (hsub : ∀ c, sub[p]? = some (.cst c) → φ c = c) (hL : RebaseOK φ σ fd L)
    (h : visitC σ L sub s p a = .ok s') :
    visitC σ (LedgerE.mapRebase φ fd L) sub (s.mapK φ) p (AnnC.mapRebase φ fd (LW.mapK φ) a) =
      .ok (s'.mapK φ) := by
  by_cases hw : ∃ u hh, a = .genW u hh
  · obtain ⟨u, hh, rfl⟩ := hw
    simp only [visitC] at h
    by_cases h0 : LW.eval s.n u = 0
    · simp [h0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    simp [h0, pure, Except.pure] at h
    subst h
    have h0' : LW.eval (s.mapK φ).n (u.mapK φ) ≠ 0 := by
      show LW.eval s.n (u.mapK φ) ≠ 0
      rw [LW.eval_mapK]; exact mapF_ne_zero φ hφ h0
    simp only [AnnC.mapRebase, visitC]
    rw [dif_neg h0']
    show Except.ok _ = Except.ok _
    rw [StC.pushW_mapK φ s _ hh (.log (LW.eval s.n (u.mapK φ)) h0')
      (by rw [TowerK.mapF_log φ s.T _ h0]; congr 2; exact (LW.eval_mapK φ s.n u).symm)]
    rfl
  push Not at hw
  obtain ⟨hg, hv⟩ := visitC_ok (fun u hh => hw u hh) h
  have hg' : (s.mapK φ).get p = none := by rw [StC.get_mapK, hg]; rfl
  have hch : ∀ q v, s.get q = some v → (s.mapK φ).get q = some (LvlK.mapF φ s.n v) := by
    intro q v hq; rw [StC.get_mapK, hq]; rfl
  have hlen : ∀ k m, lenOK s L k m → lenOK (s.mapK φ) (LedgerE.mapRebase φ fd L) k (scaleV fd m) := by
    rintro k m ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [scaleV_length, mapRebase_length]; exact h2,
      by rw [(combAB_mapRebase hL m).2.2]; exact h3⟩
  have hA := fun m => (combAB_mapRebase (φ := φ) (σ := σ) (fd := fd) hL m).1
  have hB := fun m => (combAB_mapRebase (φ := φ) (σ := σ) (fd := fd) hL m).2.1
  have hth : (s.mapK φ).T.theta = fun j => LvlK.mapF φ s.n (s.T.theta j) :=
    funext fun j => theta_mapK φ s.T j
  have hrd : (s.mapK φ).T.rad = fun j => LvlK.mapF φ s.n (s.T.rad j) :=
    funext fun j => rad_mapK φ s.T j
  rw [mapF_eq_RH] at hth hrd hch
  refine visitC_of_visited hg' ?_
  cases hv with
  | x hn =>
    rw [StC.set_mapK, mapF_x']; exact .x hn
  | cst c hn =>
    rw [StC.set_mapK, mapF_cst', hsub c hn]; exact .cst c hn
  | add b c vb vc hn hb hc =>
    rw [StC.set_mapK, mapF_eq_RH, map_add]; exact .add b c _ _ hn (hch _ _ hb) (hch _ _ hc)
  | mul b c vb vc hn hb hc =>
    rw [StC.set_mapK, mapF_eq_RH, map_mul]; exact .mul b c _ _ hn (hch _ _ hb) (hch _ _ hc)
  | neg b vb hn hb =>
    rw [StC.set_mapK, mapF_eq_RH, map_neg]; exact .neg b _ hn (hch _ _ hb)
  | inv b vb hn hb h0 =>
    rw [StC.set_mapK, mapF_eq_RH, map_inv₀]
    exact .inv b _ hn (hch _ _ hb) (by rw [← mapF_eq_RH]; exact mapF_ne_zero φ hφ h0)
  | zpow b z vb hn hb h0 =>
    rw [StC.set_mapK, mapF_eq_RH, map_zpow₀]
    exact .zpow b z _ hn (hch _ _ hb) (fun hz => by rw [← mapF_eq_RH]; exact mapF_ne_zero φ hφ (h0 hz))
  | genL b vb hv0 hh hn hb =>
    simp only [AnnC.mapRebase]
    have hv' : LvlK.mapRH φ s.n vb ≠ 0 := by rw [← mapF_eq_RH]; exact mapF_ne_zero φ hφ hv0
    rw [StC.push_mapK φ s _ p hh _ (.log (LvlK.mapRH φ s.n vb) hv')
      (fun t => t - LvlK.cst (s.n + 1) (φ hh))
      (by rw [TowerK.mapF_log φ s.T _ hv0]; congr 2; exact congrFun (LvlK.mapRH_coe φ s.n).symm vb)
      (by simp only [mapF_eq_RH, map_sub]; simp only [← mapF_eq_RH, LvlK.mapF_t, mapF_cst'])]
    exact VisitedC.genL (σ := σ) (L := LedgerE.mapRebase φ fd L) (s := s.mapK φ) b _ hv' (φ hh) hn
      (hch _ _ hb)
  | genE b vb d c q m hn hb hd hl hq =>
    simp only [AnnC.mapRebase]
    have hq' : φ q - (s.mapK φ).shK c = combA σ (LedgerE.mapRebase φ fd L) (scaleV fd m) := by
      rw [StC.shK_mapK, hA, ← map_sub, hq]
    have e1 : LvlK.mapF φ s.n ((vb - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta) /
        ((d : ℕ) : LvlK K s.n)) =
        (LvlK.mapRH φ s.n vb - LvlK.cst s.n (φ q) + combZ (vecOf c s.n) (TowerK.mapF φ s.T).theta) /
          ((d : ℕ) : LvlK K s.n) := by
      have : (TowerK.mapF φ s.T).theta = fun j => LvlK.mapF φ s.n (s.T.theta j) :=
        funext fun j => theta_mapK φ s.T j
      rw [this, ← combZ_mapK, ← mapF_cst']
      simp only [mapF_eq_RH, map_add, map_sub, map_div₀, map_natCast]
    have e2 : LvlK.mapF φ s.n (radProdK (fun j => -vecOf c s.n j) s.T.rad * LvlK.cst s.n (combB σ L m)) =
        radProdK (fun j => -vecOf c s.n j) (TowerK.mapF φ s.T).rad *
          LvlK.cst s.n (combB σ (LedgerE.mapRebase φ fd L) (scaleV fd m)) := by
      have : (TowerK.mapF φ s.T).rad = fun j => LvlK.mapF φ s.n (s.T.rad j) :=
        funext fun j => rad_mapK φ s.T j
      rw [this, hB, ← radProdK_mapK, ← mapF_cst']
      simp only [mapF_eq_RH, map_mul]
    rw [StC.push_mapK φ s _ p 0 _ (.exp (LvlK.mapF φ s.n ((vb - LvlK.cst s.n q +
        combZ (vecOf c s.n) s.T.theta) / ((d : ℕ) : LvlK K s.n))))
      (fun t => npowB t d * LvlK.up (LvlK.mapF φ s.n (radProdK (fun j => -vecOf c s.n j) s.T.rad *
        LvlK.cst s.n (combB σ L m)))) rfl
      (by simp only [mapF_eq_RH, map_mul, npowB_eq, map_pow]
          simp only [← mapF_eq_RH, LvlK.mapF_t, LvlK.mapF_up]), map_zero, e1, e2]
    exact VisitedC.genE (σ := σ) (L := LedgerE.mapRebase φ fd L) (s := s.mapK φ) b _ d c (φ q)
      (scaleV fd m) hn (hch _ _ hb) hd (hlen c m hl) hq'
  | rwE b vb k m q hn hb hl hvq hq =>
    simp only [AnnC.mapRebase]
    have hth' : (TowerK.mapF φ s.T).theta = fun j => LvlK.mapF φ s.n (s.T.theta j) :=
      funext fun j => theta_mapK φ s.T j
    have hrd' : (TowerK.mapF φ s.T).rad = fun j => LvlK.mapF φ s.n (s.T.rad j) :=
      funext fun j => rad_mapK φ s.T j
    have hvq' : LvlK.mapRH φ s.n vb = combZ (vecOf k s.n) (TowerK.mapF φ s.T).theta +
        LvlK.cst s.n (φ q) := by
      rw [hth', ← combZ_mapK, ← mapF_cst']
      simp only [mapF_eq_RH]; rw [← map_add, hvq]
    have hq' : φ q + (s.mapK φ).shK k = combA σ (LedgerE.mapRebase φ fd L) (scaleV fd m) := by
      rw [StC.shK_mapK, hA, ← map_add, hq]
    have ev : LvlK.mapF φ s.n (radProdK (vecOf k s.n) s.T.rad * LvlK.cst s.n (combB σ L m)) =
        radProdK (vecOf k s.n) (TowerK.mapF φ s.T).rad *
          LvlK.cst s.n (combB σ (LedgerE.mapRebase φ fd L) (scaleV fd m)) := by
      rw [hrd', hB, ← radProdK_mapK, ← mapF_cst']
      simp only [mapF_eq_RH, map_mul]
    rw [StC.set_mapK, ev]
    exact VisitedC.rwE (σ := σ) (L := LedgerE.mapRebase φ fd L) (s := s.mapK φ) b _ k (scaleV fd m)
      (φ q) hn (hch _ _ hb) (hlen k m hl) hvq' hq'
  | rwL b vb N k m hn hb hv0 hN hl hpow =>
    simp only [AnnC.mapRebase]
    have hth' : (TowerK.mapF φ s.T).theta = fun j => LvlK.mapF φ s.n (s.T.theta j) :=
      funext fun j => theta_mapK φ s.T j
    have hrd' : (TowerK.mapF φ s.T).rad = fun j => LvlK.mapF φ s.n (s.T.rad j) :=
      funext fun j => rad_mapK φ s.T j
    have hpow' : LvlK.mapRH φ s.n vb ^ N =
        LvlK.cst s.n (combB σ (LedgerE.mapRebase φ fd L) (scaleV fd m)) * radProdK (vecOf k s.n)
          (TowerK.mapF φ s.T).rad := by
      rw [hrd', hB, ← radProdK_mapK, ← mapF_cst']
      simp only [mapF_eq_RH]; rw [← map_mul, ← map_pow, hpow]
    have ev : LvlK.mapF φ s.n (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta +
        LvlK.cst s.n ((combA σ L m - s.shK k) / (N : K))) =
        combQK (fun j => (vecOf k s.n j : ℚ) / N) (TowerK.mapF φ s.T).theta +
          LvlK.cst s.n ((combA σ (LedgerE.mapRebase φ fd L) (scaleV fd m) - (s.mapK φ).shK k) / (N : K)) := by
      rw [hth', hA, StC.shK_mapK, ← combQK_mapK, ← map_sub, ← map_natCast φ N, ← map_div₀,
        ← mapF_cst']
      simp only [mapF_eq_RH, map_add]
      rw [map_natCast]
    rw [StC.set_mapK, ev]
    exact VisitedC.rwL (σ := σ) (L := LedgerE.mapRebase φ fd L) (s := s.mapK φ) b _ N k (scaleV fd m)
      hn (hch _ _ hb) (by rw [← mapF_eq_RH]; exact mapF_ne_zero φ hφ hv0) hN (hlen k m hl) hpow'

end Visit

/-! ## The walk commutes with `ψ` -/

section Walk

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {φ : K →+* K}

theorem foldlM_visit_mapK (hφ : Function.Injective φ) {fd : List (ℕ × ℕ)} {σ : List K}
    {L : List (LedgerE K)} {sub : List (ExprK K)}
    (hsub : ∀ (q : ℕ) (c : K), sub[q]? = some (ExprK.cst c) → φ c = c) (hL : RebaseOK φ σ fd L) :
    ∀ (anns : List (ℕ × AnnC K)) (s0 s : StC K),
      anns.foldlM (fun s pa => visitC σ L sub s pa.1 pa.2) s0 = .ok s →
      (anns.map fun pa => (pa.1, AnnC.mapRebase φ fd (LW.mapK φ) pa.2)).foldlM
        (fun s pa => visitC σ (LedgerE.mapRebase φ fd L) sub s pa.1 pa.2) (s0.mapK φ) = .ok (s.mapK φ)
  | [], s0, s, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | pa :: anns, s0, s, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hv : visitC σ L sub s0 pa.1 pa.2 with
    | error m => rw [hv] at h; cases h
    | ok s1 =>
      rw [hv] at h
      simp only [List.map_cons, List.foldlM_cons, bind, Except.bind]
      rw [visitC_mapK hφ (hsub pa.1) hL hv]
      exact foldlM_visit_mapK hφ hsub hL anns s1 s h

theorem walkC_mapK (hφ : Function.Injective φ) {fd : List (ℕ × ℕ)} {σ : List K}
    {L : List (LedgerE K)} {sub : List (ExprK K)} {anns : List (ℕ × AnnC K)} {s : StC K}
    (hsub : ∀ (q : ℕ) (c : K), sub[q]? = some (ExprK.cst c) → φ c = c) (hL : RebaseOK φ σ fd L)
    (h : walkC σ L sub anns = .ok s) :
    walkC σ (LedgerE.mapRebase φ fd L) sub (anns.map fun pa => (pa.1, AnnC.mapRebase φ fd (LW.mapK φ) pa.2)) =
      .ok (s.mapK φ) :=
  foldlM_visit_mapK hφ hsub hL anns StC.init s h

end Walk

/-! ## The builder's re-basing -/

section Builder

/-- **The hypotheses of the in-pass re-basing's lemmas** (known debt 27 step 2, the lead
2026-12-09: `RebaseLawful` as a hypothesis on the statements that need it): a lawful re-basing, at
least `J` symbols, and the walk's constants in `ι`'s image (`sub = (e₀.mapC ι).subterms`). -/
def RebaseCtx (cf : BCfg K₀ K) (sub : List (ExprK K)) : Prop :=
  RebaseLawful cf ∧ cf.J ≤ cf.σ.length ∧ ∀ (q : ℕ) (c : K), sub[q]? = some (ExprK.cst c) → ∃ c₀, c = cf.ι c₀

theorem lookD_pos (fd : List (ℕ × ℕ)) (hd : ∀ jd ∈ fd, 0 < jd.2) (i : ℕ) : 0 < lookD fd i 1 := by
  induction fd with
  | nil => simp [lookD]
  | cons x fd ih =>
    obtain ⟨j, d⟩ := x
    rw [lookD_cons]
    split_ifs
    · exact hd (j, d) List.mem_cons_self
    · exact ih fun jd h => hd jd (List.mem_cons_of_mem _ h)

/-- A re-basing of exp entries only (distinct, in range, positive) is `RebaseOK` on a ledger with
entry `i` at index `i` within the symbols. -/
theorem rebaseOK_of {cf : BCfg K₀ K} (h : RebaseLawful cf) {fd : List (ℕ × ℕ)} {L : List (LedgerE K)}
    (hnd : (fd.map (·.1)).Nodup) (hfd : ∀ jd ∈ fd, jd.1 < L.length ∧ 0 < jd.2 ∧ isLogAt L jd.1 = false)
    (hidx : ∀ (i : ℕ) (e : LedgerE K), L[i]? = some e → e.idx = i) (hlen : L.length ≤ cf.σ.length) :
    RebaseOK (rebaseMap cf fd) cf.σ fd L := by
  intro i e he
  have hi : i < L.length := (List.getElem?_eq_some_iff.mp he).1
  refine ⟨lookD_pos fd (fun jd h' => (hfd jd h').2.1) i, ?_, ?_⟩
  · rw [hidx i e he]
    exact rebaseMap_sym cf h fd hnd (fun jd h' => ⟨by have := (hfd jd h').1; omega, (hfd jd h').2.1⟩)
      i (by omega)
  · intro i' c bb ab hab
    subst hab
    apply lookD_not_mem
    intro hm
    obtain ⟨jd, hjd, rfl⟩ := List.mem_map.mp hm
    have := (hfd jd hjd).2.2
    simp [isLogAt, he] at this


theorem lookD_map_fin {m : ℕ} (f : Fin m → ℕ) : ∀ (l : List (Fin m)), l.Nodup → ∀ j ∈ l,
    lookD (l.map fun j => (j.1, f j)) j.1 1 = f j
  | [], _, j, hj => by simp at hj
  | x :: l, hnd, j, hj => by
    rw [List.map_cons, lookD_cons]
    by_cases hx : x.1 = j.1
    · rw [if_pos hx, Fin.ext hx]
    · rw [if_neg hx]
      exact lookD_map_fin f l (List.nodup_cons.mp hnd).2 j
        ((List.mem_cons.mp hj).resolve_left (fun e => hx (by rw [e])))

/-- The divisor of every entry is its coordinate's denominator (`1` off the re-based entries). -/
theorem lookD_inpassFd {m : ℕ} (rr : Fin m → ℚ) (j : Fin m) : lookD (inpassFd rr) j.1 1 = (rr j).den := by
  unfold inpassFd
  by_cases hd : (rr j).den = 1
  · rw [hd]
    apply lookD_not_mem
    simp only [List.map_map, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      Function.comp_apply, decide_eq_true_eq]
    rintro ⟨i, hi, hij⟩
    exact hi (by rw [show i = j from Fin.ext hij]; exact hd)
  · exact lookD_map_fin (fun j => (rr j).den) _ ((List.nodup_finRange m).filter _) j
      (by simp [hd])

/-- **The in-pass re-basing's data** (`bstep`'s exp branch): the fractional coordinates `rr` on the
ledger's exponents, none on a log entry, give a lawful re-basing of the ledger. -/
theorem inpass_ok {cf : BCfg K₀ K} {sub : List (ExprK K)} (hR : RebaseCtx cf sub) {L : List (LedgerE K)}
    (hidx : ∀ (i : ℕ) (e : LedgerE K), L[i]? = some e → e.idx = i) (hJ : L.length ≤ cf.J)
    {m : ℕ} (hm : m = L.length) {rr : Fin m → ℚ}
    (hlog : (!(((List.finRange m).filter fun j => (rr j).den ≠ 1).any fun j => isLogAt L j.1)) = true) :
    RebaseOK (rebaseMap cf (inpassFd rr)) cf.σ (inpassFd rr) L ∧
      ∀ jd ∈ inpassFd rr, jd.1 < cf.σ.length := by
  obtain ⟨h, hσ, -⟩ := hR
  subst hm
  have hkeys : ∀ jd ∈ inpassFd rr, jd.1 < L.length ∧ 0 < jd.2 ∧ isLogAt L jd.1 = false := by
    intro jd hjd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hjd
    simp only [Bool.not_eq_true', List.any_eq_false] at hlog
    exact ⟨j.2, (rr j).den_pos, by simpa using hlog j hj⟩
  refine ⟨rebaseOK_of h ?_ hkeys hidx (by omega), fun jd hjd => by have := (hkeys jd hjd).1; omega⟩
  unfold inpassFd
  rw [List.map_map]
  exact (List.nodup_finRange _).filter _ |>.map Fin.val_injective

/-- **The builder's walk invariant survives the re-basing.** -/
theorem walkC_mapRebase {cf : BCfg K₀ K} {sub : List (ExprK K)} (hR : RebaseCtx cf sub)
    {fd : List (ℕ × ℕ)} {b : BSt K₀ K} (hok : RebaseOK (rebaseMap cf fd) cf.σ fd b.L)
    (hfd : ∀ jd ∈ fd, jd.1 < cf.σ.length) (hw : walkC cf.σ b.L sub b.anns = .ok b.s) :
    walkC cf.σ (b.mapRebase cf fd).L sub (b.mapRebase cf fd).anns = .ok (b.mapRebase cf fd).s := by
  obtain ⟨h, -, hsub⟩ := hR
  have hok' : RebaseOK (rebaseRH cf h fd) cf.σ fd b.L := by rw [rebaseRH_coe]; exact hok
  have := walkC_mapK (φ := rebaseRH cf h fd) (by rw [rebaseRH_coe]; exact rebaseMap_injective cf h fd)
    (fun q c hq => by
      obtain ⟨c₀, rfl⟩ := hsub q c hq
      rw [rebaseRH_coe]; exact rebaseMap_ι cf h c₀ fd hfd) hok' hw
  rw [rebaseRH_coe] at this
  exact this

end Builder

/-! ## The re-based state's fields -/

section Fields

variable {cf : BCfg K₀ K} {fd : List (ℕ × ℕ)} {b : BSt K₀ K}

theorem mapRebase_n : (b.mapRebase cf fd).s.n = b.s.n := rfl
theorem mapRebase_L : (b.mapRebase cf fd).L = LedgerE.mapRebase (rebaseMap cf fd) fd b.L := rfl
theorem mapRebase_s : (b.mapRebase cf fd).s = b.s.mapK (rebaseMap cf fd) := rfl
theorem mapRebase_epos : (b.mapRebase cf fd).epos = b.epos := rfl
theorem mapRebase_isExp : (b.mapRebase cf fd).isExp = b.isExp := rfl
theorem mapRebase_gpos : (b.mapRebase cf fd).gpos = b.gpos := rfl
theorem mapRebase_ev : (b.mapRebase cf fd).ev = b.ev := rfl
theorem mapRebase_anns :
    (b.mapRebase cf fd).anns = b.anns.map fun pa =>
      (pa.1, AnnC.mapRebase (rebaseMap cf fd) fd (LW.mapK (rebaseMap cf fd)) pa.2) := rfl

theorem mapRebase_L_length : (b.mapRebase cf fd).L.length = b.L.length := mapRebase_length _ _ _

theorem mapRebase_fst : (b.mapRebase cf fd).s.val.map Prod.fst = b.s.val.map Prod.fst := by
  simp [BSt.mapRebase, StC.mapK, List.map_map, Function.comp_def]

theorem mapRebase_anns_fst : (b.mapRebase cf fd).anns.map Prod.fst = b.anns.map Prod.fst := by
  simp [BSt.mapRebase, List.map_map, Function.comp_def]

theorem mapRebase_sh_zero (h : RebaseLawful cf) (hs : ∀ y ∈ b.s.sh, y = 0) :
    ∀ y ∈ (b.mapRebase cf fd).s.sh, y = 0 := by
  intro y hy
  simp only [BSt.mapRebase, StC.mapK, List.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [hs x hx, ← rebaseRH_coe cf h fd, map_zero]

theorem scaleV_getD (fd : List (ℕ × ℕ)) (m : List ℤ) (i : ℕ) :
    (scaleV fd m).getD i 0 = m.getD i 0 * ((lookD fd i 1 : ℕ) : ℤ) := by
  unfold scaleV
  rcases lt_or_ge i m.length with hi | hi
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
    simp [List.getElem_zipIdx]
  · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ hi, zero_mul]

theorem isLogAt_mapRebase {X : Type} [Field X] (φ : X → X) (fd : List (ℕ × ℕ)) (L : List (LedgerE X))
    (i : ℕ) : isLogAt (LedgerE.mapRebase φ fd L) i = isLogAt L i := by
  unfold isLogAt LedgerE.mapRebase
  rw [List.getElem?_map, List.getElem?_zipIdx]
  cases h : L[i]? with
  | none => rfl
  | some e => cases e <;> rfl

theorem getElem?_mapRebase {X : Type} [Field X] (φ : X → X) (fd : List (ℕ × ℕ)) (L : List (LedgerE X))
    (i : ℕ) : (LedgerE.mapRebase φ fd L)[i]? = L[i]?.map fun e => LedgerE.reb φ fd (e, i) := by
  rw [mapRebase_eq, List.getElem?_map, List.getElem?_zipIdx]
  cases L[i]? <;> simp

theorem idx_reb {X : Type} [Field X] (φ : X → X) (fd : List (ℕ × ℕ)) (e : LedgerE X) (i : ℕ) :
    (LedgerE.reb φ fd (e, i)).idx = e.idx := by
  cases e <;> rfl

end Fields

/-! ## `RebaseCtx` for the builder over `FQ` (the lead, 2026-12-09: a proved lemma) -/

/-- **The in-pass re-basing's hypotheses hold for the builder over `FQ k`**: the re-basing is
lawful (`rebaseLawful_cfFQ`), there are `J` symbols, and the walk's constants are images of `ι`. -/
theorem rebaseCtx_cfFQ (rep : FQRep) (k J : ℕ) (e₀ : ExprK (FQ k)) :
    RebaseCtx (cfFQ rep k J) (e₀.mapC (cfFQ rep k J).ι).subterms := by
  have hι : Function.Injective (cfFQ rep k J).ι := (liftHom k J).injective
  refine ⟨rebaseLawful_cfFQ rep k J, by simp [cfFQ, symsFQ_length], fun q c hq => ?_⟩
  rw [subterms_mapC hι, List.getElem?_map] at hq
  cases h0 : e₀.subterms[q]? with
  | none => simp [h0] at hq
  | some y =>
    rw [h0] at hq
    simp only [Option.map_some, Option.some.injEq] at hq
    cases y <;> simp only [ExprK.mapC, reduceCtorEq, ExprK.cst.injEq] at hq
    exact ⟨_, hq.symm⟩

end Risch.TB
