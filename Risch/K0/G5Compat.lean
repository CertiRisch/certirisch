import Risch.G5.K.Sound
import Risch.G5.K.ServiceQ
import Risch.K0.Compat
import Risch.K0.DivToK
import Risch.G5.RouteBDefs
import Risch.G5.RedDefs
import Risch.GCInt5.Defs

/-!
# Debt 21 S5–S8: G5's ℚ layer read through its generic (`K`) layer at `K = ℚ`

The conversion layer a wrapper of a ℚ G5 theorem needs to prove it from its `K` version at `K = ℚ`,
`S = irrQZ`, `D = degOnePrimeQ` (from the S0 spike, 2026-11-26). No ℚ definition is aliased: the ℚ
executable layer stays as it is; this file only proves equalities. It imports the generic chain and
ℚ's definition modules only, so every ℚ G5 proof module can import it.

* the degree-1 prime of ℚ at `p` (`Rp`) and ℚ's canonical embedding realizing it;
* the readings (`pInt` … `leftInvP`, `goodRed5`, `nilP`, `inDisc`, `taylorM`);
* the service at a prime `p ≡ 1 (mod n)`: `degOnePrimeQ.atPrime p n = some (Rp p)`
  (`findPrime (p - 1) n = p`; the `ZMod` transport is avoided by rewriting `Rp`'s index);
* the input and certificate conversions and `checkK5`'s (one direction: what soundness needs);
* `PessTorsion` against `PessTorsionK`.
-/

set_option linter.unusedSectionVars false

namespace Risch.K0.G5C

open Risch.G5 Risch.GC.K CompPoly
open Risch.AlgC (IrrCertSystem)

abbrev WQ := Risch.GC.IrrCert × Option Risch.NumField.ZCert

/-! ## The degree-1 prime of ℚ at `p` -/

/-- The degree-1 prime of ℚ at `p` (ℚ's service returns these: `degOnePrimeQ.find B n` is
`Rp (findPrime B n)` by definition). -/
def Rp (p : ℕ) : DegOnePrime ℚ := ⟨p, fun a => a.den % p != 0, ratRes p⟩

theorem find_eq (B n : ℕ) : degOnePrimeQ.find B n = Rp (findPrime B n) := rfl

/-- At a prime `p ≡ 1 (mod n)`, `n ≥ 2`, the service's least prime past `p − 1` is `p`. -/
theorem findPrime_eq {p n : ℕ} (hp : p.Prime) (hn : p % n = 1) : findPrime (p - 1) n = p := by
  have hn2 : 2 ≤ n := by
    rcases n with _ | _ | n
    · simp at hn; exact absurd hn (by have := hp.two_le; omega)
    · rw [Nat.mod_one] at hn; omega
    · omega
  have hmax : max n 1 = n := by omega
  have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  apply le_antisymm
  · exact findPrime_le _ _ _ ⟨by have := hp.two_le; omega, hp, by rw [hmax, hn, h1]⟩
  · have := (findPrime_spec (p - 1) n).1
    have := hp.two_le
    omega

theorem atPrime_eq {p n : ℕ} (hp : p.Prime) (hn : p % n = 1) :
    degOnePrimeQ.atPrime p n = some (Rp p) := by
  unfold DegOnePrimeSystem.atPrime
  rw [find_eq, show Rp (findPrime (p - 1) n) = Rp p by rw [findPrime_eq hp hn]]
  simp [Rp]

variable {p : ℕ} [hp : Fact p.Prime]

instance : Fact (Rp p).p.Prime := hp

theorem realizes_alg : (Rp p).Realizes (algebraMap ℚ ℚ_[p]) := by
  refine ⟨fun a => ?_, fun a h => ?_⟩
  · show (a.den % p != 0) = true ↔ ‖((a : ℚ) : ℚ_[p])‖ ≤ 1
    rw [norm_rat_le_one_iff, bne_iff_ne, ne_eq, Nat.dvd_iff_mod_eq_zero]
  · exact toZMod_rat (p := p) a h

/-! ## The readings -/

theorem pIntK_eq (q : ℚ) : pIntK (Rp p) q = pInt p q := rfl

/-- The residue reading: at a `p`-integral `q`, `ratRes p q = 0` iff `p ∣ num q`. -/
theorem res_zero_eq (q : ℚ) (hi : pInt p q = true) :
    (ratRes p q == 0) = (q.num % (p : ℤ) == 0) := by
  have hd : ((q.den : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    simpa [pInt, bne_iff_ne] using hi
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ratRes, mul_eq_zero, or_iff_left (inv_ne_zero hd),
    ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]

theorem pZeroK_eq (q : ℚ) : pZeroK (Rp p) q = pZero p q := by
  show (pInt p q && (ratRes p q == 0)) = (pInt p q && q.num % (p : ℤ) == 0)
  by_cases hi : pInt p q = true
  · rw [hi, Bool.true_and, Bool.true_and, res_zero_eq q hi]
  · simp only [Bool.not_eq_true] at hi; simp [hi]

theorem pUnitK_eq (q : ℚ) : pUnitK (Rp p) q = pUnit p q := by
  show (pInt p q && (ratRes p q != 0)) = (pInt p q && q.num % (p : ℤ) != 0)
  by_cases hi : pInt p q = true
  · rw [hi, Bool.true_and, Bool.true_and, bne, bne, res_zero_eq q hi]
  · simp only [Bool.not_eq_true] at hi; simp [hi]

theorem polyIntK_eq (a : Risch.GC.PQ) : polyIntK (Rp p) a = polyInt p a := rfl

theorem polyZeroK_eq (a : Risch.GC.PQ) : polyZeroK (Rp p) a = polyZero p a := by
  simp only [polyZeroK, polyZero, pZeroK_eq]

theorem goodRed5K_eq (n : ℕ) (f : Risch.GC.PQ) (w : GoodW) :
    goodRed5K (Rp p) n f ⟨w.s, w.t⟩ = goodRed5 p n f w := by
  simp only [goodRed5K, goodRed5, polyIntK_eq, pUnitK_eq, decide_eq_true hp.out, Bool.true_and]
  rfl

theorem powModK_eq (μ a : Risch.GC.PQ) (k : ℕ) : powModK μ a k = powMod μ a k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [powModK, powMod, ih]

theorem nilPK_eq (μ a : Risch.GC.PQ) : nilPK (Rp p) μ a = nilP p μ a := by
  simp only [nilPK, nilP, polyIntK_eq, polyZeroK_eq, powModK_eq]

theorem taylorMK_eq (n : ℕ) (f : Risch.GC.PQ) (xA yA : ℚ) (N : ℕ) :
    taylorMK n f xA yA N = taylorM n f xA yA N := rfl

theorem leftInvPK_eq (L M : List (List ℚ)) (N : ℕ) : leftInvPK (Rp p) L M N = leftInvP p L M N := by
  simp only [leftInvPK, leftInvP, pIntK_eq, pZeroK_eq]
  rfl

/-! ## The conversions -/

def TorInput5.toK (inp : TorInput5) : TorInput5K ℚ WQ :=
  ⟨inp.C, inp.B, inp.mc, inp.Bi, inp.mci, WSupp.toK inp.s, inp.D⟩

def KCert5.toK (c : KCert5) : KCert5K ℚ WQ :=
  ⟨c.p, c.m, c.ext.map FibreW.toK, c.A, c.E, c.pc, ⟨c.gw.s, c.gw.t⟩, c.L, SRep.toK c.rep⟩

theorem extSK_toK (s : Risch.GC.WSupp) (ext : List Risch.GC.FibreW) :
    extSK (WSupp.toK s) (ext.map FibreW.toK) = WSupp.toK (extS s ext) := by
  simp only [extSK, Risch.G5.extS, WSupp.toK, List.map_append]

theorem extDK_toK (D : Risch.GC.Mults) (ext : List Risch.GC.FibreW) :
    extDK D (ext.map FibreW.toK) = extD D ext := by
  simp only [extDK, Risch.G5.extD, List.map_map, Function.comp_def, FibreW.toK]

theorem degEK_toK (s : Risch.GC.WSupp) (E : Risch.GC.Mults) : degEK (WSupp.toK s) E = degE s E := by
  simp only [degEK, degE, WSupp.toK, FibreW.toK, List.zip_map_left, List.flatMap_map,
    List.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]
  rfl

theorem getD_toK (s : Risch.GC.WSupp) (i j : ℕ) :
    ((WSupp.toK s).fins.getD i default).places.getD j default =
      PlaceW.toK ((s.fins.getD i default).places.getD j default) := by
  have hd : PlaceW.toK default = default := rfl
  have hfd : FibreW.toK default = default := rfl
  simp only [WSupp.toK]
  rw [← hfd, List.getD_map]
  simp only [FibreW.toK]
  rw [← hd, List.getD_map]

theorem ratPtK_toK (w : Risch.GC.PlaceW) : ratPtK (PlaceW.toK w) = ratPt w := rfl

theorem inDiscK_toK (xA yA : ℚ) (w : Risch.GC.PlaceW) :
    inDiscK (Rp p) xA yA (PlaceW.toK w) = inDisc p xA yA w := by
  simp only [inDiscK, inDisc, nilPK_eq]
  rfl

theorem discAllK_toK (xA yA : ℚ) (s : Risch.GC.WSupp) (E : Risch.GC.Mults) :
    discAllK (Rp p) xA yA (WSupp.toK s) E = discAll p xA yA s E := by
  simp only [discAllK, discAll, WSupp.toK, FibreW.toK, List.zip_map_left, List.all_map,
    Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, inDiscK_toK]

theorem baseOKK_toK (s : Risch.GC.WSupp) (A : ℕ × ℕ) :
    baseOKK (Rp p) (WSupp.toK s) A = baseOK p s A := by
  have hfd : FibreW.toK default = default := rfl
  have hl : ∀ i, ((WSupp.toK s).fins.getD i default).places.length =
      (s.fins.getD i default).places.length := by
    intro i; simp only [WSupp.toK]; rw [← hfd, List.getD_map]; simp [FibreW.toK]
  simp only [baseOKK, baseOK, getD_toK, hl, ratPtK_toK, pIntK_eq, pUnitK_eq]
  simp [WSupp.toK, PlaceW.toK]

theorem superF_eq (C : Risch.GC.Curve) : Risch.GC.K.superF C = Risch.G5.superF C := rfl

/-- **`checkK5` read through the generic check**, wherever the service answers `Rp c.p`. -/
theorem checkK5K_toK' (inp : TorInput5) (c : KCert5) [Fact c.p.Prime]
    (ha : degOnePrimeQ.atPrime c.p inp.C.n = some (Rp c.p)) :
    checkK5K irrQZ degOnePrimeQ (TorInput5.toK inp) (KCert5.toK c) = checkK5 inp c := by
  unfold checkK5K checkK5
  rw [show (KCert5.toK c).p = c.p from rfl, show (TorInput5.toK inp).C = inp.C from rfl, ha,
    superF_eq]
  rcases Risch.G5.superF inp.C with _ | f
  · rfl
  · simp only [TorInput5.toK, KCert5.toK, repS_toK, extSK_toK, getD_toK, ratPtK_toK, degEK_toK,
      checkRepOld_toK, goodRed5K_eq, baseOKK_toK, checkMults_toK, discAllK_toK, extDK_toK,
      ← checkPrin_toK, taylorMK_eq, leftInvPK_eq]
    rfl

/-- **`checkK5` read through the generic check** at a prime `p ≡ 1 (mod n)`. -/
theorem checkK5K_toK (inp : TorInput5) (c : KCert5) (hpr : c.p.Prime) (hn : c.p % inp.C.n = 1) :
    checkK5K irrQZ degOnePrimeQ (TorInput5.toK inp) (KCert5.toK c) = checkK5 inp c := by
  have : Fact c.p.Prime := ⟨hpr⟩
  exact checkK5K_toK' inp c (atPrime_eq hpr hn)

theorem checkK5_toK (inp : TorInput5) (c : KCert5) (h : checkK5 inp c = true) :
    checkK5K irrQZ degOnePrimeQ (TorInput5.toK inp) (KCert5.toK c) = true := by
  have hg : ∃ f, goodRed5 c.p inp.C.n f c.gw = true := by
    unfold checkK5 at h
    rcases hs : Risch.G5.superF inp.C with _ | f
    · simp [hs] at h
    · simp only [hs, Bool.and_eq_true] at h
      exact ⟨f, h.1.1.1.1.1.1.1.2⟩
  obtain ⟨f, hg⟩ := hg
  simp only [goodRed5, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  rw [checkK5K_toK inp c hg.1.1.1.1.1.1.1 hg.1.1.1.1.1.2]
  exact h


/-- Wherever ℚ's service answers at `p`, it answers `Rp p`, and `p` is prime. -/
theorem atPrime_some {p n : ℕ} {R : DegOnePrime ℚ} (h : degOnePrimeQ.atPrime p n = some R) :
    R = Rp p ∧ p.Prime := by
  unfold DegOnePrimeSystem.atPrime at h
  rw [find_eq] at h
  dsimp only at h
  split at h
  · rename_i hp
    simp only [Option.some.injEq] at h
    have hp' : findPrime (p - 1) n = p := by simpa [Rp] using hp
    refine ⟨?_, ?_⟩
    · rw [← h, hp']
    · rw [← hp']; exact (findPrime_spec (p - 1) n).2.1
  · simp at h

/-- **`checkK5` read through the generic check, for every certificate.** -/
theorem checkK5K_eq (inp : TorInput5) (c : KCert5) :
    checkK5K irrQZ degOnePrimeQ (TorInput5.toK inp) (KCert5.toK c) = checkK5 inp c := by
  cases h : checkK5 inp c with
  | true => exact checkK5_toK inp c h
  | false =>
    rcases ha : degOnePrimeQ.atPrime c.p inp.C.n with _ | R
    · unfold checkK5K
      rw [show (KCert5.toK c).p = c.p from rfl, show (TorInput5.toK inp).C = inp.C from rfl, ha]
      rcases Risch.GC.K.superF inp.C <;> rfl
    · obtain ⟨rfl, hpr⟩ := atPrime_some ha
      have : Fact c.p.Prime := ⟨hpr⟩
      rw [checkK5K_toK' inp c ha, h]

/-- `checkK5Rest` read through the generic one, wherever the service answers `Rp c.p`. -/
theorem checkK5RestK_toK' (inp : TorInput5) (c : KCert5) [Fact c.p.Prime]
    (ha : degOnePrimeQ.atPrime c.p inp.C.n = some (Rp c.p)) :
    Risch.G5.K.checkK5RestK irrQZ degOnePrimeQ (TorInput5.toK inp) (KCert5.toK c) = checkK5Rest inp c := by
  unfold Risch.G5.K.checkK5RestK checkK5Rest
  rw [show (KCert5.toK c).p = c.p from rfl, show (TorInput5.toK inp).C = inp.C from rfl, ha,
    superF_eq]
  rcases Risch.G5.superF inp.C with _ | f
  · rfl
  · simp only [TorInput5.toK, KCert5.toK, repS_toK, extSK_toK, getD_toK, ratPtK_toK, degEK_toK,
      checkRepOld_toK, goodRed5K_eq, baseOKK_toK, checkMults_toK, discAllK_toK, extDK_toK,
      ← Risch.GC.checkPrinRest_toK, taylorMK_eq, leftInvPK_eq]
    rfl

theorem checkK5RestK_toK (inp : TorInput5) (c : KCert5) (h : checkK5Rest inp c = true) :
    Risch.G5.K.checkK5RestK irrQZ degOnePrimeQ (TorInput5.toK inp) (KCert5.toK c) = true := by
  have hg : ∃ f, goodRed5 c.p inp.C.n f c.gw = true := by
    unfold checkK5Rest at h
    rcases hs : Risch.G5.superF inp.C with _ | f
    · simp [hs] at h
    · simp only [hs, Bool.and_eq_true] at h
      exact ⟨f, h.1.1.1.1.1.1.1.2⟩
  obtain ⟨f, hg⟩ := hg
  simp only [goodRed5, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  have : Fact c.p.Prime := ⟨hg.1.1.1.1.1.1.1⟩
  rw [checkK5RestK_toK' inp c (atPrime_eq hg.1.1.1.1.1.1.1 hg.1.1.1.1.1.2)]
  exact h

/-! ## The torsion certificate and the run -/

def TCert5.toK (c : TCert5) : TCert5K ℚ WQ := ⟨c.m, c.ext.map FibreW.toK, c.pc, SRep.toK c.rep⟩

theorem checkTor5K_toK (inp : TorInput5) (c : TCert5) :
    checkTor5K irrQZ (TorInput5.toK inp) (TCert5.toK c) = checkTor5 inp c := by
  unfold checkTor5K checkTor5
  simp only [TorInput5.toK, TCert5.toK, repS_toK, extSK_toK, checkRepOld_toK, extDK_toK,
    ← checkPrin_toK]
  rfl

def G5Result.toK : G5Result → G5ResultK ℚ WQ
  | .nonTorsion c => .nonTorsion (KCert5.toK c)
  | .torsion t => .torsion (TCert5.toK t)
  | .refused r => .refused r

/-- The producer read over `K = ℚ`, at the input `inp` (the run only calls it there). -/
def prodToK (prod : Prod5) (inp : TorInput5) : Prod5K ℚ WQ :=
  fun _ p => (prod inp p).map (Sum.map KCert5.toK TCert5.toK)

theorem stepG5K_toK (prod : Prod5) (inp : TorInput5) (p : ℕ) :
    stepG5K irrQZ degOnePrimeQ (prodToK prod inp) (TorInput5.toK inp) p =
      (stepG5 prod inp p).map G5Result.toK := by
  unfold stepG5K stepG5 prodToK
  rcases prod inp p with _ | c | t
  · rfl
  · simp only [Option.map_some, Sum.map_inl, checkK5K_eq, show (KCert5.toK c).p = c.p from rfl]
    split <;> rfl
  · simp only [Option.map_some, Sum.map_inr, checkTor5K_toK]
    split <;> rfl

theorem inScope5K_eq (C : Risch.GC.Curve) : inScope5K C = inScope5 C := by
  unfold inScope5K inScope5
  rw [superF_eq]
  cases G5.superF C <;> simp

theorem rischG5K_toK (prod : Prod5) (inp : TorInput5) (b : Bounds5) :
    rischG5K irrQZ degOnePrimeQ (prodToK prod inp) (TorInput5.toK inp) b =
      G5Result.toK (rischG5 prod inp b) := by
  have hs : searchG5K irrQZ degOnePrimeQ (prodToK prod inp) (TorInput5.toK inp) b =
      (searchG5 prod inp b).map G5Result.toK := by
    unfold searchG5K searchG5
    simp only [stepG5K_toK, ← List.map_filterMap, List.head?_map]
  unfold rischG5K rischG5
  rw [show (TorInput5.toK inp).C = inp.C from rfl, inScope5K_eq, hs]
  split
  · rfl
  · rcases searchG5 prod inp b <;> rfl


/-! ## Injectivity of the certificate readings (for the run's provenance) -/

theorem PlaceW.toK_injective : Function.Injective PlaceW.toK := by
  rintro ⟨⟩ ⟨⟩ h
  simp only [PlaceW.toK, PlaceWK.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

theorem FibreW.toK_injective : Function.Injective FibreW.toK := by
  rintro ⟨⟩ ⟨⟩ h
  simp only [FibreW.toK, FibreWK.mk.injEq, (List.map_injective_iff.2 PlaceW.toK_injective).eq_iff]
    at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

theorem SRep.toK_injective : Function.Injective SRep.toK := by
  have h1 : Function.Injective (List.map PlaceW.toK) := List.map_injective_iff.2 PlaceW.toK_injective
  have h2 : Function.Injective (Option.map (List.map PlaceW.toK)) := Option.map_injective h1
  rintro ⟨⟩ ⟨⟩ h
  simp only [SRep.toK, SRepK.mk.injEq, (List.map_injective_iff.2 h2).eq_iff, h2.eq_iff] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem KCert5.toK_injective : Function.Injective KCert5.toK := by
  rintro ⟨⟩ ⟨⟩ h
  simp only [KCert5.toK, KCert5K.mk.injEq, (List.map_injective_iff.2 FibreW.toK_injective).eq_iff,
    SRep.toK_injective.eq_iff, GoodWK.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨h1, h2⟩, rfl, rfl⟩ := h
  cases ‹GoodW›; cases ‹GoodW›
  simp_all

theorem TCert5.toK_injective : Function.Injective TCert5.toK := by
  rintro ⟨⟩ ⟨⟩ h
  simp only [TCert5.toK, TCert5K.mk.injEq, (List.map_injective_iff.2 FibreW.toK_injective).eq_iff,
    SRep.toK_injective.eq_iff] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

theorem toK_eq_refused (r : G5Result) (x : G5Refuse) : G5Result.toK r = .refused x ↔ r = .refused x := by
  rcases r with _ | _ | _ <;> simp [G5Result.toK]

theorem prodToK_inl (prod : Prod5) (inp : TorInput5) (p : ℕ) (c : KCert5) :
    prodToK prod inp (TorInput5.toK inp) p = some (.inl (KCert5.toK c)) ↔ prod inp p = some (.inl c) := by
  unfold prodToK
  rcases prod inp p with _ | c' | t
  · simp
  · simp [KCert5.toK_injective.eq_iff]
  · simp

theorem prodToK_inr (prod : Prod5) (inp : TorInput5) (p : ℕ) (t : TCert5) :
    prodToK prod inp (TorInput5.toK inp) p = some (.inr (TCert5.toK t)) ↔ prod inp p = some (.inr t) := by
  unfold prodToK
  rcases prod inp p with _ | c | t'
  · simp
  · simp
  · simp [TCert5.toK_injective.eq_iff]

theorem stepG5K_none (prod : Prod5) (inp : TorInput5) (p : ℕ) :
    stepG5K irrQZ degOnePrimeQ (prodToK prod inp) (TorInput5.toK inp) p = none ↔
      stepG5 prod inp p = none := by
  rw [stepG5K_toK, Option.map_eq_none_iff]

/-! ## `discRank5` -/

theorem prime_of_checkK5 (inp : TorInput5) (c : KCert5) (h : checkK5 inp c = true) :
    c.p.Prime ∧ c.p % inp.C.n = 1 := by
  unfold checkK5 at h
  rcases hs : Risch.G5.superF inp.C with _ | f
  · simp [hs] at h
  · simp only [hs, Bool.and_eq_true] at h
    have hg := h.1.1.1.1.1.1.1.2
    simp only [goodRed5, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    exact ⟨hg.1.1.1.1.1.1.1, hg.1.1.1.1.1.2⟩

theorem discRank5K_toK' (inp : TorInput5) (c : KCert5) [Fact c.p.Prime]
    (ha : degOnePrimeQ.atPrime c.p inp.C.n = some (Rp c.p)) :
    discRank5K irrQZ degOnePrimeQ (TorInput5.toK inp) (KCert5.toK c) = discRank5 inp c := by
  unfold discRank5K discRank5
  rw [show (KCert5.toK c).p = c.p from rfl, show (TorInput5.toK inp).C = inp.C from rfl, ha,
    superF_eq]
  rcases Risch.G5.superF inp.C with _ | f
  · rfl
  · simp only [TorInput5.toK, KCert5.toK, repS_toK, extSK_toK, getD_toK, ratPtK_toK, degEK_toK,
      goodRed5K_eq, baseOKK_toK, checkMults_toK, discAllK_toK, ← checkSupp_toK, taylorMK_eq,
      leftInvPK_eq]


theorem prime_of_discRank5 (inp : TorInput5) (c : KCert5) (h : discRank5 inp c = true) :
    c.p.Prime ∧ c.p % inp.C.n = 1 := by
  unfold discRank5 at h
  rcases hs : Risch.G5.superF inp.C with _ | f
  · simp [hs] at h
  · simp only [hs, Bool.and_eq_true] at h
    have hg := h.1.1.1.1.1.1.2
    simp only [goodRed5, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    exact ⟨hg.1.1.1.1.1.1.1, hg.1.1.1.1.1.2⟩

theorem discRank5K_toK (inp : TorInput5) (c : KCert5) (h : discRank5 inp c = true) :
    discRank5K irrQZ degOnePrimeQ (TorInput5.toK inp) (KCert5.toK c) = true := by
  obtain ⟨hpr, hn⟩ := prime_of_discRank5 inp c h
  have : Fact c.p.Prime := ⟨hpr⟩
  rw [discRank5K_toK' inp c (atPrime_eq hpr hn)]
  exact h

/-! ## The meaning -/

theorem pessTorsion_iff (C : Risch.GC.Curve) [Fact (Irreducible C.toPolyK)] (s : Risch.GC.WSupp)
    (D : Risch.GC.Mults) :
    PessTorsionK C (WSupp.toK s) D ↔ Risch.GCInt.PessTorsion C s D := by
  simp only [PessTorsionK, Risch.GCInt.PessTorsion, Risch.K0.Wrap.wdivFun_eq]
  refine not_congr ⟨fun ⟨k, hk, E, a, hE, hP⟩ => ⟨k, hk, E, a, hE, (Risch.K0.Wrap.PrincipalRel_iff C E 0 a).1 hP⟩,
    fun ⟨k, hk, E, a, hE, hP⟩ => ⟨k, hk, E, a, hE, (Risch.K0.Wrap.PrincipalRel_iff C E 0 a).2 hP⟩⟩

/-- The torsion claim read over `K = ℚ`. -/
theorem torsionClaim_iff (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)] (m : ℕ) :
    (∃ (E : Risch.GC.K.Divisor (TorInput5.toK inp).C) (a : Risch.GC.FF inp.C),
      ⇑E = (fun P => (m : ℤ) * Risch.GC.K.wdivFun inp.C (TorInput5.toK inp).s inp.D P) ∧
        Risch.GC.K.PrincipalRel inp.C E 0 a) ↔
    ∃ (E : Risch.GC.Divisor inp.C) (a : Risch.GC.FF inp.C),
      ⇑E = (fun P => (m : ℤ) * Risch.GC.wdivFun inp.C inp.s inp.D P) ∧
        Risch.GC.PrincipalRel inp.C E 0 a := by
  simp only [TorInput5.toK, Risch.K0.Wrap.wdivFun_eq]
  exact ⟨fun ⟨E, a, hE, hP⟩ => ⟨E, a, hE, (Risch.K0.Wrap.PrincipalRel_iff inp.C E 0 a).1 hP⟩,
    fun ⟨E, a, hE, hP⟩ => ⟨E, a, hE, (Risch.K0.Wrap.PrincipalRel_iff inp.C E 0 a).2 hP⟩⟩

theorem holds_toK (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)] (r : G5Result) :
    have : Fact (Irreducible (TorInput5.toK inp).C.toPolyK) := ‹_›
    (G5Result.toK r).Holds (TorInput5.toK inp) ↔ r.Holds inp := by
  rcases r with c | t | r
  · exact pessTorsion_iff inp.C inp.s inp.D
  · exact torsionClaim_iff inp t.m
  · exact Iff.rfl

/-- Theorem K′'s claim read over `K = ℚ`. -/
theorem kprimeClaim_iff (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)] (c : KCert5) (N : ℕ) :
    (∃ (Y : Risch.GC.K.Divisor (TorInput5.toK inp).C) (a : Risch.GC.FF inp.C),
      ⇑Y = (fun P => (N : ℤ) * Risch.GC.K.wdivFun inp.C
        (extSK (Risch.GC.K.repS (TorInput5.toK inp).s (KCert5.toK c).rep) (KCert5.toK c).ext)
        (xMults c.E c.A (degEK (extSK (Risch.GC.K.repS (TorInput5.toK inp).s (KCert5.toK c).rep)
          (KCert5.toK c).ext) c.E)) P) ∧ Risch.GC.K.PrincipalRel inp.C Y 0 a) ↔
    ∃ (Y : Risch.GC.Divisor inp.C) (a : Risch.GC.FF inp.C),
      ⇑Y = (fun P => (N : ℤ) * Risch.GC.wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
        (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P) ∧
        Risch.GC.PrincipalRel inp.C Y 0 a := by
  simp only [TorInput5.toK, KCert5.toK, repS_toK, extSK_toK, degEK_toK, Risch.K0.Wrap.wdivFun_eq]
  exact ⟨fun ⟨E, a, hE, hP⟩ => ⟨E, a, hE, (Risch.K0.Wrap.PrincipalRel_iff inp.C E 0 a).1 hP⟩,
    fun ⟨E, a, hE, hP⟩ => ⟨E, a, hE, (Risch.K0.Wrap.PrincipalRel_iff inp.C E 0 a).2 hP⟩⟩

/-! ## The Mathlib-side definitions (`𝕂 = PadicAlgCl p`) -/

section MathlibSide

open Risch.G5.K Risch.GC

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- The embedding `ℚ → ℚ_p → 𝕂` is `ℚ`'s canonical map (`ℚ →+* 𝕂` is unique). -/
theorem embσ_alg : embσ (algebraMap ℚ ℚ_[p]) = algebraMap ℚ 𝕂 := Subsingleton.elim _ _

theorem toKKσ_eq (P : Polynomial ℚ) : toKKσ (embσ (algebraMap ℚ ℚ_[p])) P = toKK (p := p) P := by
  rw [toKKσ, toKK, embσ_alg]

theorem redPolyσ_eq (P : Polynomial ℚ) :
    redPolyσ (algebraMap ℚ ℚ_[p]) P = redPoly (p := p) P := by
  rw [redPolyσ, redPoly, toKKσ_eq]

theorem InRK_iff (C : Risch.GC.Curve) [Fact (Irreducible C.toPolyK)] (z : FF C)
    (b : Fin C.n → Polynomial ℚ) : InRK C z b ↔ InR C z b := Iff.rfl

theorem overPlσ_iff (C : Risch.GC.Curve) [Fact (Irreducible C.toPolyK)] (f : Risch.GC.PQ)
    (v : Risch.GC.Place C) (P : PtK 𝕂) :
    OverPlσ (embσ (algebraMap ℚ ℚ_[p])) C f v P ↔ OverPl (p := p) C f v P := by
  rw [embσ_alg]
  rcases v with v | w <;> rcases P with _ | ⟨ξ, η⟩
  · exact Iff.rfl
  · simp only [OverPlσ, OverPl, onCurveK, toKK, Polynomial.eval_map, evKσ, InRK_iff,
      Risch.K0.Wrap.placeVal_eq]
    exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl

open Classical in
theorem ptsRedσ_eq (C : Risch.GC.Curve) [Fact (Irreducible C.toPolyK)] (f : Risch.GC.PQ)
    (v : Risch.GC.Place C) :
    ptsRedσ (algebraMap ℚ ℚ_[p]) C f v = ptsRed (p := p) C f v := by
  have hs : {P | OverPlσ (embσ (algebraMap ℚ ℚ_[p])) C f v P} = {P | OverPl (p := p) C f v P} := by
    ext P; exact overPlσ_iff C f v P
  unfold ptsRedσ ptsRed
  simp only [hs]

theorem redDivσ_eq (C : Risch.GC.Curve) [Fact (Irreducible C.toPolyK)] (f : Risch.GC.PQ)
    (D : Risch.GC.Divisor C) :
    redDivσ (algebraMap ℚ ℚ_[p]) C f D = redDiv (p := p) C f D := by
  unfold redDivσ redDiv
  congr 1
  funext v m
  exact congrArg (m • ·) (ptsRedσ_eq C f v)

theorem pContσ_eq {n : ℕ} (b : Fin n → Polynomial ℚ) :
    pContσ (algebraMap ℚ ℚ_[p]) b = pCont p b := by
  simp only [pContσ, pCont, eq_ratCast, Padic.valuation_ratCast]

/-- `f(x_A + t)` through the canonical map is `shiftQp` (debt 21 S8). -/
theorem shiftQpσ_eq (f : Risch.GC.PQ) (xA : ℚ) :
    shiftQpσ (algebraMap ℚ ℚ_[p]) f xA = Risch.G5.shiftQp p f xA := by
  unfold shiftQpσ Risch.G5.shiftQp qpPolyσ Risch.G5.qpPoly; rw [eq_ratCast]

/-- The sheet expansion through the canonical map is `sheetExp` (debt 21 S8). -/
theorem sheetExpσ_eq (xA : ℚ) (Y : PowerSeries ℚ_[p]) {n : ℕ} (b : Fin n → Polynomial ℚ) :
    sheetExpσ (algebraMap ℚ ℚ_[p]) xA Y b = Risch.G5.sheetExp xA Y b := by
  unfold sheetExpσ Risch.G5.sheetExp; rw [eq_ratCast]

end MathlibSide

/-- The generic Laplace determinant at `K = ℚ` is `detQ` (debt 21 S8). -/
theorem detK_eq : ∀ M : List (List ℚ), Risch.GC.K.detK M = Risch.G5.detQ M
  | [] => by rw [Risch.GC.K.detK, Risch.G5.detQ]
  | r :: rs => by
    rw [Risch.GC.K.detK, Risch.G5.detQ]
    congr 1; congr 1; funext j
    rw [detK_eq (rs.map fun row => row.eraseIdx j)]; rfl
termination_by M => M.length
decreasing_by simp

theorem nonWeier5K_eq (n : ℕ) (f : Risch.GC.PQ) (xA yA : ℚ) :
    Risch.GC.K.nonWeier5K n f xA yA = Risch.G5.nonWeier5 n f xA yA := by
  unfold Risch.GC.K.nonWeier5K Risch.G5.nonWeier5; rw [detK_eq, taylorMK_eq]

end Risch.K0.G5C
