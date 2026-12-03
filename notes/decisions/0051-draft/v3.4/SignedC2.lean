/-!
# ADR 0051, S2b-C2: the signed statements (not compiled)

From the v3.4 draft at `3f4cbe34` (branch `s2b-c`, before S2b-C2 moved them; signed in v3.4 and as
amended: C-S1 restated for any `P`, `rel`, `zr`, `pp`, the guards `relRoute_hasW` and `runCert_hasW`
with decisions (a) and (1), the lead 2026-12-03): the draft's `Risch.TB` block (`last_zero_of_not_span`,
C-S9a′ `outSpanAt_sound`, `indep_of_prefixes`), C-S9b `ledgerFreeAt_sound`, C-S9b′ `freeE_sound`, the two
guards, C-S1 `hyp_real`, C-S7 `integrateE_sound`, C-S3 `integrateE_conservative`. New in S2b-C2 and
signed off by the lead (2026-12-03), from the repository at `4c686eeb`: `ranRel_integral_sound`. C-S3b
`integrateE_conservative_builder` as amended with `hlog` (option (B), signed off by the lead 2026-12-03),
from the draft at `f5724cee`.
`scripts/gen_s2b_statements.py` pins each. Proofs elided.
-/

/-- A vector outside the span of the earlier ones has coefficient `0` in every vanishing
combination. -/
theorem last_zero_of_not_span (n : ℕ) (g : Fin (n + 1) → V)
    (hg : ∀ r : Fin n → ℚ, (∑ j, (r j : V) * g j.castSucc) ≠ g (Fin.last n))
    (m : Fin (n + 1) → ℚ) (hm : ∑ i, (m i : V) * g i = 0) : m (Fin.last n) = 0 := by
  sorry

/-- **C-S9a′ (v3.3, R-2; proved).** `outSpanAt` is sound for every representative and point: in every
multiplicative relation modulo `±1` among `bs ++ [κ]`, `κ`'s exponent is `0`. -/
theorem outSpanAt_sound (rep : FQRep) (k J : ℕ) (pt : ℕ → ℚ) (bs : List (FQ (k + J)))
    (κ : FQ (k + J)) (hpt : outSpanAt rep pt bs κ = true) :
    ∀ m : Fin (bs ++ [κ]).length → ℤ, (∏ i, (bs ++ [κ]).get i ^ m i) ^ 2 = 1 →
      m ⟨bs.length, by simp⟩ = 0 := by
  sorry

/-- **(v3.3, R-2; proved) Induction over prefixes**: if in every relation among `bs`'s first `i + 1`
entries the `i`-th exponent is `0`, for every `i`, then `bs` is multiplicatively independent modulo
`±1`. -/
theorem indep_of_prefixes {K : Type*} [Field K] (bs : List K)
    (h : ∀ i (hi : i < bs.length), ∀ m : Fin (bs.take i ++ [bs.getD i 0]).length → ℤ,
      (∏ j, (bs.take i ++ [bs.getD i 0]).get j ^ m j) ^ 2 = 1 → m ⟨i, by simp; omega⟩ = 0) :
    ∀ m : Fin bs.length → ℤ, (∏ j, bs.get j ^ m j) ^ 2 = 1 → m = 0 := by
  sorry

/-- **C-S9b (proved; v3.3: per entry). `ledgerFreeAt` is sound** for every representative and every
point list (C-S9a′ for each entry, then `indep_of_prefixes`). -/
theorem ledgerFreeAt_sound (rep : FQRep) (k J : ℕ) (pts : List (ℕ → ℚ))
    (Lg : List (LedgerE (FQ (k + J)))) (h : ledgerFreeAt rep k J pts Lg = true) :
    LedgerFree (symsFQ k J) Lg := by
  sorry

/-- **C-S9b′ (proved). `freeE` is sound** for every representative and every proposer. -/
theorem freeE_sound (rep : FQRep) (pp : PtProp) (k J : ℕ) (Lg : List (LedgerE (FQ (k + J))))
    (h : freeE rep pp k J Lg = true) : LedgerFree (symsFQ k J) Lg := by
  sorry

/-- **(S2b-C1, the lead 2026-12-03, decision (a)) Guard: the relation route refuses a witness
certificate** (`c.hasW`), whatever the proposer, so `ranRel`'s answers come only from certificates
without witness generators (C-S7's `ranRel` branch, `ranRel_notElementary_sound`'s `hW`). -/
theorem relRoute_hasW (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp)
    (pp : PtProp) (kummer : Bool) (rep : FQRep) (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none) (hW : c.hasW = true) :
    integrateE.relRoute (P := P) (rel := rel) (pp := pp) (kummer := kummer) (rep := rep) (e₀ := e₀)
      c o h hd = ResultE.refused .notFree := by
  sorry

/-- **(S2b-C2, the lead 2026-12-03, decision (1)) Guard: `runCert` refuses a witness certificate**
(`c.hasW`), whatever the parameters and `onNotFree`, so no `ranAbsW`/`ranGenW` answer is given until
S2b-W. -/
theorem runCert_hasW (P : (m : ℕ) → RunParamsE (FQ m)) (pp : PtProp) (rep : FQRep) (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
    (onNotFree : o.descent = none → ResultE rep e₀) (hW : c.hasW = true) :
    integrateE.runCert (P := P) (pp := pp) (rep := rep) (e₀ := e₀) c o h onNotFree =
      ResultE.refused .notFree := by
  sorry

/-- **C-S1 (goal; v2, the fix; S2b-C, the lead 2026-12-03).** At real parameter values the
hypotheses of every `viaP`, `ranAbs` and `ranAbsW` answer hold on in-scope inputs. (Every
`ranGen`/`ranGenW`/`ranRel` answer needs the symbols' values independent: the Schanuel boundary,
stated in `Hyp`; v1's C-S1 was false there, the spike W-3: `x·log 2` at `κ(c₀) = log 2`. v2 also
claimed every `integral` answer's hypothesis at real values; S2b-C's spike found that unjustified
(`1/((x − σ₀)(x − c₀))`, `σ₀ = log 2`, at `κ c₀ = log 2`), so `integral` answers carry `κ'` too, and
C-S1 no longer covers them; a follow-up ADR's transfer theorem would restore it.) **(S2b-C2, the lead
2026-12-03, decision (2))** Restated for any run parameters `P`, proposers `rel`, `zr`, `pp` and
builder (with `kummer := true`), strictly stronger than v3's statement over `runE` (whose `relDyn`,
`zrDyn` are S2b-W's and `ptDyn` S2b-P's): the hypotheses it claims depend only on the certificate. **(v3)** M19/M20
(the witness certificates rerouted to `ranAbs`/`ranGen`) are listed against this statement: a
rerouted witness certificate's `CertInA` in `L` itself is false (multi-piece splits are unrealizable
in `L`, ADR 0055 v2 H3). -/
theorem hyp_real (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp) (zr : ZeroRebuild k)
    (pp : PtProp) (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hcase : match integrateE P rel zr pp true B rep e₀ with
      | .viaP .. | .ranAbs .. | .ranAbsW .. => True
      | .ranGen .. | .ranGenW .. | .ranRel .. => False
      | .refused _ => True) :
    (integrateE P rel zr pp true B rep e₀).Hyp κ (cS r) := by
  sorry

/-- **C-S7 (goal; v3, re-review N-6, rule 9c). The run is sound for any run parameters meeting
B-S1, any relation proposer, any zero-log rebuild and either `kummer`**, every builder and
representative (as ADR 0039's `rischK₀_sound` for any `P`): every witness and proposal that passes
the run's checks gives a true answer. C-S2's `sound` is this at `dyn` (B-S6). -/
theorem integrateE_sound (P : (m : ℕ) → RunParamsE (FQ m))
    (hP : ∀ m, (P m).SoundE.{0} checkTowerS) (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool)
    (B : TowerBuilderFQ k) (rep : FQRep) : ExpSound (integrateE P rel zr pp kummer B rep) := by
  sorry

/-- **C-S3 (goal; v2, H-1: agreement on log towers).** Where ADR 0044's checked producer gives a
log tower, S2b's answer is ADR 0044's, for any run parameters agreeing with `PD` on log towers. -/
theorem integrateE_conservative (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp)
    (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool)
    (hag : AgreeOnLog (P k) PD) (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k))
    (c : RepCertK) (o : RepOutK (FQ k)) (h : repOfS e₀ c = .ok o) (hL : logTowerB o.T = true)
    (hb : buildS e₀ = some c) :
    integrateE P rel zr pp kummer B rep e₀ = .viaP c o h (rischK₀ PD checkTowerS o.T o.top) := by
  sorry

/-- **C-S7's `ranRel` `integral` case (new statement, for the lead's sign-off).** For any run
parameters meeting B-S1 (`SoundE`), a `ranRel` answer built as C-D3's `relRoute` builds it — a checked
certificate `c` without a descent and without a witness generator (`hW`), a relation `rc`, a split
`sc` passing the route's checks (`hrc`, `hsc`, `htf`; the irreducibility check and `freeE` are not
needed here) — means, when every
part is `integral`, that `e₀`'s value has an elementary integral over `L` (C-D4's `Holds`, first
conjunct), in every structure meeting `ExpSound`'s premises and the answer's `Hyp`. -/
theorem ranRel_integral_sound (P : (m : ℕ) → RunParamsE (FQ m))
    (hP : ∀ m, (P m).SoundE.{0} checkTowerS) (rep : FQRep) {k : ℕ} (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
    (hd : o.descent = none) (hW : c.hasW = false) (rc : RelCert)
    (sc : SplitCert (m := k + nEL e₀) o.n)
    (hrc : rc.check rep (symVar k rc.j) (cfFQ rep k (nEL e₀)).σ o.ledger = true)
    (hsc : sc.check rep (symVar k rc.j) rc.p ((cfFQ rep k (nEL e₀)).σ.getD rc.j 0)
      (rc.beta (cfFQ rep k (nEL e₀)).σ o.ledger) o.top = true)
    (htf : towerFreeOfVar rep (symVar k rc.j) o.T = true)
    {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : FQ k →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X)
    (hyp : (ResultE.ranRel (rep := rep) c o h hd rc sc
      (sc.fs.map fun fi => ⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩)).Hyp κ S)
    (hall : (sc.fs.map fun fi => (⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩ :
        Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f)).all
      (fun pr => match pr.2 with | .integral .. => true | _ => false) = true) :
    HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X) := by
  sorry

/-- **C-S3b (goal; v3, re-review N-7, checklist item 11). Conservativity over ADR 0055's builder
route:** where `integrateC` (over the instance builder) answers `ranAbs` or `ranGen` (S2's run with
`PD` on a log tower), S2b answers with the same kind, for any run parameters agreeing with `PD` on
log towers at every `FQ m`, any proposers and either `kummer` (the zero-log hook runs only where
`integrateC` answers `notFree`). **(S2b-C2, the lead 2026-12-03, option (B))** On the inputs where
ADR 0044's producer succeeds (`hlog`: its tower is then a log tower). Where it succeeds with an exp
step, `integrateE` answers `viaP` and `integrateC` goes on to the builder; the C-S3b spike found the
builder never answers `ranAbs`/`ranGen` there (326 such corpus inputs, 304 run: all `toS2b`), and a
permanent guard checks it, but the simulation lemma proving it (~1,000–1,500 lines) is known debt,
listed with ADR 0061 and C-S8 for the later strengthening milestone. -/
theorem integrateE_conservative_builder (P : (m : ℕ) → RunParamsE (FQ m))
    (hag : ∀ m, AgreeOnLog (P m) PD) (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool)
    (rep : FQRep) (e₀ : ExprK (FQ k)) (n : ℕ)
    (hlog : ∀ (c : RepCertK) (o : RepOutK (FQ k)), buildS e₀ = some c → repOfS e₀ c = .ok o →
      logTowerB o.T = true) :
    (match integrateC (⟨cfFQ rep k (nEL e₀)⟩ : RunC (FQ k) (FQ (k + nEL e₀))) e₀ with
      | .ranAbs _ _ _ _ _ _ r | .ranGen _ _ _ _ r => some (kindN r)
      | _ => none) = some n →
    (integrateE P rel zr pp kummer (towerBuilderFQ k) rep e₀).kind = some n := by
  sorry
