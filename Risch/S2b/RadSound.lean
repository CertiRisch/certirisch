import Risch.S2b.RelSound
import Risch.S2b.Rad

/-!
# ADR 0064 N1-S1, N1-S1′: checked generators and derived symbols hold under every consistent reading

`radGen_sound` (C-S4 for a generator): `ψ(θ)ⁿ = ψ(w)` for `θ = σ_j`, `n·a_j = Σ nᵢ·aᵢ` over the free
entries, `w = Π bᵢ^{nᵢ}`, under every reading `ψ` of a subring containing the ledger's data that is
consistent with the entries. `ψ(w)` is read through the positive and negative parts of the exponents
(`map_foldr_zpow`): a base `b` need not have its inverse in the subring (`log(1 + √2)`), but every base
read is nonzero (it is a value of `E`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

variable {k : ℕ}

section ZpowRead

variable {K C : Type*} [Field K] [Field C]

theorem zpow_eq_pos_div_neg {x : K} (hx : x ≠ 0) (n : ℤ) :
    x ^ n = x ^ n.toNat / x ^ (-n).toNat := by
  rw [eq_div_iff (pow_ne_zero _ hx), ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hx]
  congr 1; omega

theorem foldr_zpow_mul_neg {ι : Type*} (b : ι → K) (l : List (ι × ℤ))
    (hne : ∀ en ∈ l, en.2 ≠ 0 → b en.1 ≠ 0) :
    l.foldr (fun en acc => b en.1 ^ en.2 * acc) 1 *
        l.foldr (fun en acc => b en.1 ^ (-en.2).toNat * acc) 1 =
      l.foldr (fun en acc => b en.1 ^ en.2.toNat * acc) 1 := by
  induction l with
  | nil => simp
  | cons en l ih =>
    simp only [List.foldr_cons]
    have ih' := ih fun e he => hne e (List.mem_cons_of_mem _ he)
    by_cases h0 : en.2 = 0
    · simp only [h0, zpow_zero, one_mul, Int.toNat_zero, neg_zero, pow_zero]; exact ih'
    · have hx := hne en List.mem_cons_self h0
      have hpn : b en.1 ^ en.2 * b en.1 ^ (-en.2).toNat = b en.1 ^ en.2.toNat := by
        rw [zpow_eq_pos_div_neg hx, div_mul_cancel₀ _ (pow_ne_zero _ hx)]
      rw [← ih', ← hpn]
      ring

/-- **Reading `Π b^n` through a ring hom of a subring.** Every base in the subring, nonzero readings
where the exponent is nonzero, and the product itself in the subring: its reading is the product of
the readings. -/
theorem map_foldr_zpow (R : Subring K) (ψ : R →+* C) {ι : Type*} (b : ι → K) (hb : ∀ x, b x ∈ R)
    (l : List (ι × ℤ)) (hne : ∀ en ∈ l, en.2 ≠ 0 → ψ ⟨b en.1, hb _⟩ ≠ 0)
    (hw : l.foldr (fun en acc => b en.1 ^ en.2 * acc) 1 ∈ R) :
    ψ ⟨_, hw⟩ = l.foldr (fun en acc => ψ ⟨b en.1, hb _⟩ ^ en.2 * acc) 1 := by
  have hpart : ∀ (f : ℤ → ℕ) (l' : List (ι × ℤ)),
      ∃ h : l'.foldr (fun en acc => b en.1 ^ f en.2 * acc) 1 ∈ R,
        ψ ⟨_, h⟩ = l'.foldr (fun en acc => ψ ⟨b en.1, hb _⟩ ^ f en.2 * acc) 1 := by
    intro f l'
    induction l' with
    | nil => exact ⟨R.one_mem, map_one ψ⟩
    | cons en l' ih =>
      obtain ⟨h, hψ⟩ := ih
      refine ⟨R.mul_mem (R.pow_mem (hb en.1) _) h, ?_⟩
      have : (⟨_, R.mul_mem (R.pow_mem (hb en.1) _) h⟩ : R) = ⟨b en.1, hb _⟩ ^ f en.2 * ⟨_, h⟩ :=
        Subtype.ext (by rw [Subring.coe_mul, SubmonoidClass.coe_pow])
      simp only [List.foldr_cons]
      rw [this, map_mul, map_pow, hψ]
  obtain ⟨hP, hψP⟩ := hpart Int.toNat l
  obtain ⟨hN, hψN⟩ := hpart (fun n => (-n).toNat) l
  have hne' : ∀ en ∈ l, en.2 ≠ 0 → b en.1 ≠ 0 := fun en h h0 h1 =>
    hne en h h0 (by rw [show (⟨b en.1, hb _⟩ : R) = 0 from Subtype.ext h1, map_zero])
  have hid := foldr_zpow_mul_neg b l hne'
  have hmul : ψ ⟨_, hw⟩ * ψ ⟨_, hN⟩ = ψ ⟨_, hP⟩ := by
    rw [← map_mul]; congr 1; exact Subtype.ext hid
  have hC : ∀ l' : List (ι × ℤ), (∀ en ∈ l', en.2 ≠ 0 → ψ ⟨b en.1, hb _⟩ ≠ 0) →
      l'.foldr (fun en acc => ψ ⟨b en.1, hb _⟩ ^ en.2 * acc) 1 *
        l'.foldr (fun en acc => ψ ⟨b en.1, hb _⟩ ^ (-en.2).toNat * acc) 1 =
      l'.foldr (fun en acc => ψ ⟨b en.1, hb _⟩ ^ en.2.toNat * acc) 1 ∧
      l'.foldr (fun en acc => ψ ⟨b en.1, hb _⟩ ^ (-en.2).toNat * acc) 1 ≠ 0 := by
    intro l' hl'
    induction l' with
    | nil => simp
    | cons en l' ih =>
      obtain ⟨ih1, ih2⟩ := ih fun e he => hl' e (List.mem_cons_of_mem _ he)
      simp only [List.foldr_cons]
      by_cases h0 : en.2 = 0
      · simp only [h0, zpow_zero, one_mul, Int.toNat_zero, neg_zero, pow_zero]
        exact ⟨ih1, ih2⟩
      · have hx := hl' en List.mem_cons_self h0
        refine ⟨?_, mul_ne_zero (pow_ne_zero _ hx) ih2⟩
        have hpn : ψ ⟨b en.1, hb _⟩ ^ en.2 * ψ ⟨b en.1, hb _⟩ ^ (-en.2).toNat =
            ψ ⟨b en.1, hb _⟩ ^ en.2.toNat := by
          rw [zpow_eq_pos_div_neg hx, div_mul_cancel₀ _ (pow_ne_zero _ hx)]
        rw [← ih1, ← hpn]
        ring
  obtain ⟨h1, h2⟩ := hC l hne
  have hψN' : ψ ⟨_, hN⟩ ≠ 0 := by rw [hψN]; exact h2
  rw [eq_div_of_mul_eq hψN' hmul, hψP, hψN, div_eq_iff h2]
  exact h1.symm

end ZpowRead

section LedgerRead

variable {m : ℕ} {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L]

/-- **Reading an integer combination of the ledger.** Under a reading `ψ` of a subring containing
the ledger's data and consistent with its entries, an integer combination `Σ zᵢ·aᵢ` with `zᵢ = 0` on
absolute log entries is read into `A`, and its exponential is the reading of `Π bᵢ^{zᵢ}` (when that
lies in the subring). -/
theorem ledger_read (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (S : ExpLog L)
    (R : Subring (FQ m)) (ψ : R →+* C)
    (ha : ∀ ent ∈ Lg, ent.a σ ∈ R) (hb : ∀ ent ∈ Lg, ent.b σ ∈ R)
    (hE : ∀ ent (he : ent ∈ Lg), algebraMap C L (ψ ⟨_, ha ent he⟩) ∈ S.A ∧
      ((∀ i c b, ent ≠ .logK i c b true) →
        S.E (algebraMap C L (ψ ⟨_, ha ent he⟩)) = algebraMap C L (ψ ⟨_, hb ent he⟩)))
    (zs : List ℤ) (hz : ∀ en ∈ Lg.zip zs, en.2 ≠ 0 → ∀ i c b, en.1 ≠ .logK i c b true)
    (hw : freeMono σ Lg zs ∈ R) :
    ∃ hs : (Lg.zip zs).foldr (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0 ∈ R,
      algebraMap C L (ψ ⟨_, hs⟩) ∈ S.A ∧
      S.E (algebraMap C L (ψ ⟨_, hs⟩)) = algebraMap C L (ψ ⟨_, hw⟩) := by
  classical
  set ψL : R →+* L := (algebraMap C L).comp ψ with hψL
  set l₀ := Lg.attach.zip zs with hl₀
  have hzip : Lg.zip zs = l₀.map (fun en => (en.1.1, en.2)) := by
    conv_lhs => rw [← List.attach_map_subtype_val Lg]
    rw [List.zip_map_left]
    rfl
  have hmem₀ : ∀ en ∈ l₀, (en.1.1, en.2) ∈ Lg.zip zs := fun en hen => by
    rw [hzip]; exact List.mem_map_of_mem hen
  have hsum : ∀ l : List ({x // x ∈ Lg} × ℤ), ∃ hs : l.foldr
      (fun en acc => (en.2 : FQ m) * en.1.1.a σ + acc) 0 ∈ R,
      ψL ⟨_, hs⟩ = l.foldr (fun en acc => (en.2 : L) * ψL ⟨en.1.1.a σ, ha _ en.1.2⟩ + acc) 0 := by
    intro l
    induction l with
    | nil => exact ⟨R.zero_mem, by simp only [List.foldr_nil]; exact map_zero ψL⟩
    | cons en l ih =>
      obtain ⟨hs, hψs⟩ := ih
      have hmem : (en.2 : FQ m) * en.1.1.a σ ∈ R := R.mul_mem (intCast_mem R _) (ha _ en.1.2)
      refine ⟨R.add_mem hmem hs, ?_⟩
      have : (⟨_, R.add_mem hmem hs⟩ : R) = (en.2 : R) * ⟨_, ha _ en.1.2⟩ + ⟨_, hs⟩ :=
        Subtype.ext (by simp)
      simp only [List.foldr_cons]
      rw [this, map_add, map_mul, map_intCast, hψs]
  obtain ⟨hs, hψs⟩ := hsum l₀
  have hseq : (Lg.zip zs).foldr (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0 =
      l₀.foldr (fun en acc => (en.2 : FQ m) * en.1.1.a σ + acc) 0 := by
    rw [hzip, List.foldr_map]
  have hread : ∀ en ∈ l₀, en.2 ≠ 0 → ψL ⟨en.1.1.a σ, ha _ en.1.2⟩ ∈ S.A ∧
      S.E (ψL ⟨en.1.1.a σ, ha _ en.1.2⟩) = ψL ⟨en.1.1.b σ, hb _ en.1.2⟩ := by
    intro en hen h0
    obtain ⟨hA, hEe⟩ := hE _ en.1.2
    exact ⟨hA, hEe (hz _ (hmem₀ en hen) h0)⟩
  have key := ExpLog.E_foldr S (fun e : {x // x ∈ Lg} => ψL ⟨e.1.a σ, ha _ e.2⟩)
    (fun e : {x // x ∈ Lg} => ψL ⟨e.1.b σ, hb _ e.2⟩) l₀ hread
  have hwl : freeMono σ Lg zs =
      l₀.foldr (fun en acc => (fun x : {x // x ∈ Lg} => x.1.b σ) en.1 ^ en.2 * acc) 1 := by
    rw [freeMono, hzip, List.foldr_map]
  have hne : ∀ en ∈ l₀, en.2 ≠ 0 → ψ ⟨(fun x : {x // x ∈ Lg} => x.1.b σ) en.1, hb _ en.1.2⟩ ≠ 0 := by
    intro en hen h0 h1
    obtain ⟨hA, hEe⟩ := hread en hen h0
    have : ψL ⟨en.1.1.b σ, hb _ en.1.2⟩ = 0 := by
      show algebraMap C L _ = 0; rw [h1, map_zero]
    rw [← hEe] at this
    exact S.P_ne_zero _ (S.E_mem _ hA) this
  have hw' : l₀.foldr (fun en acc => (fun x : {x // x ∈ Lg} => x.1.b σ) en.1 ^ en.2 * acc) 1 ∈ R :=
    hwl ▸ hw
  have hψw := map_foldr_zpow R ψ (fun x : {x // x ∈ Lg} => x.1.b σ) (fun x => hb _ x.2) l₀ hne hw'
  have hs' : (Lg.zip zs).foldr (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0 ∈ R := hseq ▸ hs
  have e1 : (⟨_, hs'⟩ : R) = ⟨_, hs⟩ := Subtype.ext hseq
  have e2 : (⟨_, hw⟩ : R) = ⟨_, hw'⟩ := Subtype.ext hwl
  refine ⟨hs', ?_, ?_⟩
  · show ψL _ ∈ S.A
    rw [e1, hψs]; exact key.1
  · show S.E (ψL _) = algebraMap C L _
    rw [e1, hψs, key.2, e2, hψw]
    have hmap : ∀ l : List ({x // x ∈ Lg} × ℤ),
        l.foldr (fun en acc => ψL ⟨en.1.1.b σ, hb _ en.1.2⟩ ^ en.2 * acc) 1 =
        algebraMap C L (l.foldr (fun en acc => ψ ⟨en.1.1.b σ, hb _ en.1.2⟩ ^ en.2 * acc) 1) := by
      intro l
      induction l with
      | nil => simp
      | cons en l ih => simp only [List.foldr_cons, map_mul, map_zpow₀, ih]; rfl
    exact hmap l₀

end LedgerRead

theorem foldr_zip_natCast {α R : Type*} [CommRing R] (f : α → R) :
    ∀ (l : List α) (us : List ℕ),
      (l.zip us).foldr (fun eu acc => (eu.2 : R) * f eu.1 + acc) 0 =
        (l.zip (us.map (fun u : ℕ => (u : ℤ)))).foldr (fun en acc => (en.2 : R) * f en.1 + acc) 0
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, u :: us => by
    simp only [List.zip_cons_cons, List.map_cons, List.foldr_cons, Int.cast_natCast]
    rw [foldr_zip_natCast f l us]

theorem foldr_zip_pow_natCast {α R : Type*} [DivisionRing R] (f : α → R) :
    ∀ (l : List α) (us : List ℕ),
      (l.zip us).foldr (fun eu acc => f eu.1 ^ eu.2 * acc) 1 =
        (l.zip (us.map (fun u : ℕ => (u : ℤ)))).foldr (fun en acc => f en.1 ^ en.2 * acc) 1
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, u :: us => by
    simp only [List.zip_cons_cons, List.map_cons, List.foldr_cons, zpow_natCast]
    rw [foldr_zip_pow_natCast f l us]

/-- A generator's monomial is `freeMono` of its exponents. -/
theorem RadGen.mono_eq {m : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (g : RadGen) :
    g.mono σ Lg = freeMono σ Lg (g.us.map (fun u : ℕ => (u : ℤ))) :=
  foldr_zip_pow_natCast (fun e : LedgerE (FQ m) => e.b σ) Lg g.us

/-- A generator's exponent is the integer combination of its exponents. -/
theorem RadGen.expo_eq {m : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (g : RadGen) :
    g.expo σ Lg = (Lg.zip (g.us.map (fun u : ℕ => (u : ℤ)))).foldr
      (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0 :=
  foldr_zip_natCast (fun e : LedgerE (FQ m) => e.a σ) Lg g.us

/-- `coeffsOK` excludes absolute log entries. -/
theorem coeffsOK_nonabs {m : ℕ} {dep : List ℕ} {Lg : List (LedgerE (FQ m))} {zs : List ℤ}
    (h : coeffsOK dep Lg zs = true) :
    ∀ en ∈ Lg.zip zs, en.2 ≠ 0 → ∀ i c b, en.1 ≠ .logK i c b true := by
  intro en hen h0 i c b he
  unfold coeffsOK at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 en hen
  rw [he] at this
  simp [h0] at this

/-- The generators' exponent lists touch only exp entries. -/
theorem RadGen.check_us_nonabs {m k : ℕ} {rep : FQRep} {dep : List ℕ} {σ : List (FQ m)}
    {Lg : List (LedgerE (FQ m))} {g : RadGen} (hc : g.check rep k dep σ Lg = true) :
    ∀ en ∈ Lg.zip (g.us.map (fun u : ℕ => (u : ℤ))), en.2 ≠ 0 → ∀ i c b, en.1 ≠ .logK i c b true := by
  intro en hen h0 i c b he
  unfold RadGen.check at hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  have hall := hc.1.1.1.2
  rw [List.zip_map_right] at hen
  obtain ⟨eu, heu, rfl⟩ := List.mem_map.mp hen
  have := hall eu heu
  simp only [Prod.map_fst, id_eq] at he
  rw [he] at this
  have h0' : eu.2 ≠ 0 := by intro h; apply h0; simp [h]
  simp [h0'] at this

/-- **N1-S1 (amended at §10 and A1, 2026-12-12; C-S4 for generators).** A checked generator's
monomial exponentiates to `θⁿ = w` under any reading consistent with the ledger. -/
theorem radGen_sound (rep : FQRep) {m : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (dep : List ℕ) (g : RadGen) (hc : g.check rep k dep σ Lg = true)
    {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L] (S : ExpLog L)
    (R : Subring (FQ m)) (ψ : R →+* C)
    (ha : ∀ ent ∈ Lg, ent.a σ ∈ R) (hb : ∀ ent ∈ Lg, ent.b σ ∈ R)
    (hE : ∀ ent (he : ent ∈ Lg), algebraMap C L (ψ ⟨_, ha ent he⟩) ∈ S.A ∧
      ((∀ i c b, ent ≠ .logK i c b true) →
        S.E (algebraMap C L (ψ ⟨_, ha ent he⟩)) = algebraMap C L (ψ ⟨_, hb ent he⟩)))
    (hθ : g.mono σ Lg ∈ R) (hw : freeMono σ Lg g.ns ∈ R) :
    ψ ⟨_, hθ⟩ ^ g.n = ψ ⟨_, hw⟩ := by
  classical
  have hc' := hc
  unfold RadGen.check at hc'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨_, hok⟩, hrel⟩, -⟩ := hc'
  have hθ' : freeMono σ Lg (g.us.map (fun u : ℕ => (u : ℤ))) ∈ R := RadGen.mono_eq σ Lg g ▸ hθ
  obtain ⟨hs1, hA1, hE1⟩ := ledger_read σ Lg S R ψ ha hb hE _ (RadGen.check_us_nonabs hc) hθ'
  obtain ⟨hs2, -, hE2⟩ := ledger_read σ Lg S R ψ ha hb hE g.ns (coeffsOK_nonabs hok) hw
  have e1 : (⟨_, hθ⟩ : R) = ⟨_, hθ'⟩ := Subtype.ext (RadGen.mono_eq σ Lg g)
  have e2 : (⟨_, hs2⟩ : R) = (g.n : R) * ⟨_, hs1⟩ := Subtype.ext (by
    simp only [Subring.coe_mul, Subring.coe_natCast]
    rw [← hrel, RadGen.expo_eq])
  apply (algebraMap C L).injective
  rw [map_pow, e1, ← hE1, ← ExpLog.E_nsmul' S hA1, ← hE2, e2, map_mul, map_natCast, map_mul,
    map_natCast, nsmul_eq_mul]

/-- `E(Σ c_g·x_g) = Π E(x_g)^{c_g}` over a list. -/
theorem ExpLog.E_list_nsmul {L : Type} [Field L] [Differential L] (S : ExpLog L) {ι : Type*}
    (x : ι → L) : ∀ l : List (ι × ℕ), (∀ p ∈ l, x p.1 ∈ S.A) →
      (l.map fun p => (p.2 : L) * x p.1).sum ∈ S.A ∧
      S.E ((l.map fun p => (p.2 : L) * x p.1).sum) = (l.map fun p => S.E (x p.1) ^ p.2).prod
  | [], _ => ⟨S.A.zero_mem, by simp [S.E_zero]⟩
  | p :: l, h => by
    obtain ⟨hA, hE⟩ := ExpLog.E_list_nsmul S x l fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hx := h p List.mem_cons_self
    have hm : (p.2 : L) * x p.1 = p.2 • x p.1 := (nsmul_eq_mul _ _).symm
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [hm]
    refine ⟨S.A.add_mem (S.A.nsmul_mem hx _) hA, ?_⟩
    rw [S.E_add _ (S.A.nsmul_mem hx _) _ hA, ExpLog.E_nsmul' S hx, hE]

/-- **N1-S1′ (new at §10, 2026-12-12; C-S4 for derived symbols).** A checked derived symbol is the
product of its generators' monomials and its free factor under any reading consistent with the
ledger. -/
theorem radDer_sound (rep : FQRep) {m : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (dep : List ℕ) (gens : List RadGen) (d : RadDer) (hd : d.check rep k dep σ Lg gens = true)
    (hgc : ∀ g ∈ gens, g.check rep k dep σ Lg = true)
    {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L] (S : ExpLog L)
    (R : Subring (FQ m)) (ψ : R →+* C)
    (ha : ∀ ent ∈ Lg, ent.a σ ∈ R) (hb : ∀ ent ∈ Lg, ent.b σ ∈ R)
    (hE : ∀ ent (he : ent ∈ Lg), algebraMap C L (ψ ⟨_, ha ent he⟩) ∈ S.A ∧
      ((∀ i c b, ent ≠ .logK i c b true) →
        S.E (algebraMap C L (ψ ⟨_, ha ent he⟩)) = algebraMap C L (ψ ⟨_, hb ent he⟩)))
    (hθ : ∀ g ∈ gens, g.mono σ Lg ∈ R) (hσ : σ.getD d.j 0 ∈ R) (hw : freeMono σ Lg d.ms ∈ R) :
    ψ ⟨_, hσ⟩ = ((gens.attach.zip d.cs).map fun gc =>
      ψ ⟨gc.1.1.mono σ Lg, hθ gc.1.1 gc.1.2⟩ ^ gc.2).prod * ψ ⟨_, hw⟩ := by
  classical
  have hd' := hd
  unfold RadDer.check at hd'
  simp only [Bool.and_eq_true] at hd'
  obtain ⟨⟨⟨_, hok⟩, hfind⟩, -⟩ := hd'
  obtain ⟨i, aj, hmemj, hij, hrel⟩ : ∃ i aj, LedgerE.expK i aj ∈ Lg ∧ i = d.j ∧
      aj = ((gens.zip d.cs).map fun gc => (gc.2 : FQ m) * gc.1.expo σ Lg).sum +
        (Lg.zip d.ms).foldr (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0 := by
    revert hfind
    cases hf : Lg.find? (fun e => e.idx == d.j) with
    | none => simp
    | some e =>
      rcases e with ⟨_, _, _, _⟩ | ⟨i, aj⟩
      · simp
      · intro h
        simp only [decide_eq_true_eq] at h
        refine ⟨i, aj, List.mem_of_find?_eq_some hf, ?_, h⟩
        have := List.find?_some hf
        simpa [LedgerE.idx] using this
  set ψL : R →+* L := (algebraMap C L).comp ψ with hψL
  -- each generator's exponent, read
  have hgr : ∀ g (hg : g ∈ gens), ∃ hs : g.expo σ Lg ∈ R, ψL ⟨_, hs⟩ ∈ S.A ∧
      S.E (ψL ⟨_, hs⟩) = ψL ⟨_, hθ g hg⟩ := by
    intro g hg
    have hθ' : freeMono σ Lg (g.us.map (fun u : ℕ => (u : ℤ))) ∈ R := RadGen.mono_eq σ Lg g ▸ hθ g hg
    obtain ⟨hs1, hA1, hE1⟩ :=
      ledger_read σ Lg S R ψ ha hb hE _ (RadGen.check_us_nonabs (hgc g hg)) hθ'
    have hs : g.expo σ Lg ∈ R := (RadGen.expo_eq σ Lg g).symm ▸ hs1
    have e1 : (⟨_, hs⟩ : R) = ⟨_, hs1⟩ := Subtype.ext (RadGen.expo_eq σ Lg g)
    have e2 : (⟨_, hθ g hg⟩ : R) = ⟨_, hθ'⟩ := Subtype.ext (RadGen.mono_eq σ Lg g)
    exact ⟨hs, by rw [e1]; exact hA1, by rw [e1, e2]; exact hE1⟩
  choose hsg hAg hEg using hgr
  obtain ⟨hs2, hA2, hE2⟩ := ledger_read σ Lg S R ψ ha hb hE d.ms (coeffsOK_nonabs hok) hw
  -- the generator sum, as a list over the attached generators
  have hzipg : (gens.zip d.cs).map (fun gc => (gc.2 : FQ m) * gc.1.expo σ Lg) =
      (gens.attach.zip d.cs).map (fun gc => (gc.2 : FQ m) * gc.1.1.expo σ Lg) := by
    conv_lhs => rw [← List.attach_map_subtype_val gens]
    rw [List.zip_map_left, List.map_map]; rfl
  have hsumR : ∀ l : List ({g // g ∈ gens} × ℕ), ∃ h : (l.map fun gc =>
      (gc.2 : FQ m) * gc.1.1.expo σ Lg).sum ∈ R, ψL ⟨_, h⟩ =
        (l.map fun gc => (gc.2 : L) * ψL ⟨_, hsg gc.1.1 gc.1.2⟩).sum := by
    intro l
    induction l with
    | nil => exact ⟨R.zero_mem, by simp only [List.map_nil, List.sum_nil]; exact map_zero ψL⟩
    | cons gc l ih =>
      obtain ⟨h, hψ⟩ := ih
      have hmem : (gc.2 : FQ m) * gc.1.1.expo σ Lg ∈ R := R.mul_mem (natCast_mem R _) (hsg _ gc.1.2)
      simp only [List.map_cons, List.sum_cons]
      refine ⟨R.add_mem hmem h, ?_⟩
      have : (⟨_, R.add_mem hmem h⟩ : R) = (gc.2 : R) * ⟨_, hsg _ gc.1.2⟩ + ⟨_, h⟩ :=
        Subtype.ext (by simp)
      rw [this, map_add, map_mul, map_natCast, hψ]
  obtain ⟨hS, hψS⟩ := hsumR (gens.attach.zip d.cs)
  have key := ExpLog.E_list_nsmul S (fun g : {g // g ∈ gens} => ψL ⟨_, hsg g.1 g.2⟩)
    (gens.attach.zip d.cs) (fun p _ => hAg _ p.1.2)
  have haj : aj ∈ R := ha _ hmemj
  have e3 : (⟨aj, haj⟩ : R) = ⟨_, hS⟩ + ⟨_, hs2⟩ := Subtype.ext (by
    simp only [Subring.coe_add]; rw [hrel, hzipg])
  have hEj := ((hE _ hmemj).2 (fun _ _ _ h => by cases h))
  have hσj : algebraMap C L (ψ ⟨_, hσ⟩) = S.E (ψL ⟨aj, haj⟩) := by
    have : (⟨_, hσ⟩ : R) = ⟨(LedgerE.expK i aj).b σ, hb _ hmemj⟩ :=
      Subtype.ext (by simp [LedgerE.b, hij])
    rw [this]; exact hEj.symm
  have hSA : ψL ⟨_, hS⟩ ∈ S.A := by rw [hψS]; exact key.1
  have hE2' : S.E (ψL ⟨_, hs2⟩) = ψL ⟨_, hw⟩ := hE2
  apply (algebraMap C L).injective
  rw [hσj, e3, map_add, S.E_add (ψL ⟨_, hS⟩) hSA (ψL ⟨_, hs2⟩) hA2, hψS, key.2, hE2', map_mul,
    map_list_prod, List.map_map]
  congr 1
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  simp only [Function.comp_apply, map_pow]
  rw [hEg _ p.1.2]
  rfl

end Risch.S2b
