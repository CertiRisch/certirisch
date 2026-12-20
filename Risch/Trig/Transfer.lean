import Risch.Trig.TransferLemmas

/-!
# Trig descent: S2, the transfer (ADR 0022, stage S2)

S2 `toTrig_sound` (signed off 2026-11-12, verbatim from Appendix A): in any `ExpLog` structure
where `e` is defined, the front end's problem means `e`: `u = e^{iqx}` is defined, `u ∉ {0, −1}`,
`t = tan(qx/2)` has `t′ = (q/2)(1 + t²) ≠ 0`, `e_t` is defined at `t`, and `e = t′·e_t(t)`.
The lemmas are in `Risch/Trig/TransferLemmas.lean`.
-/

namespace Risch.Trig

open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route
open scoped Differential

universe u

variable {L : Type u} [Field L] [Differential L]

/-- **S2 (the transfer: the front end's meaning).** In any `ExpLog` structure where `e` is defined
(`X′ = 1`, `σ` landing in the constants; no hypothesis on the constants, review N-1): with
`u = uOf σ S X q` (defined) and `t = tOf σ u`, we have `u ∉ {0, −1}`, `t′ = (q/2)(1 + t²) ≠ 0`,
`e_t` is defined at `t`, and `e = t′·e_t(t)`. -/
theorem toTrig_sound (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1) (e : ExprK QI)
    (hdef : e.Defined σ S X) (p : TrigProblem) (hp : toTrig e = some p) :
    σ (ι * (p.q : QI)) * X ∈ S.A ∧
    let u := uOf σ S X p.q
    let t := tOf σ u
    u ≠ 0 ∧ u + 1 ≠ 0 ∧ t′ = ((p.q / 2 : ℚ) : L) * (1 + t ^ 2) ∧ t′ ≠ 0 ∧
    p.et.Defined S t ∧ e.eval σ S X = t′ * p.et.eval S t := by
  have _ : CharZero L := charZero_of_sigma σ
  simp only [toTrig, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨q, hq, s, hs, hp⟩ := hp
  -- T2-gcd: `q` is an integer combination of the trig nodes' exponents (S-T2a), each node's `σ(ir)X ∈ S.A`, so
  -- `σ(i·q)·X ∈ S.A` (S-T2b)
  obtain ⟨hq0, hqcl, -⟩ := chooseQ_spec hq
  have hA : σ (ι * (q : QI)) * X ∈ S.A := by
    refine sigma_mul_mem_of_closure σ S X (fun r hr => ?_) hqcl
    obtain ⟨s0, hs0, hs0q⟩ := List.mem_filterMap.mp hr
    obtain ⟨a0, rfl, hlin0, -⟩ := trigNode?_spec hs0q
    have := (ExprK.defined_of_mem_subterms hs0 hdef).2
    rwa [linK_eval σ S X a0 _ _ hlin0, map_zero, add_zero] at this
  obtain ⟨hu0, hu1, ht', ht'0, -, -, hmob⟩ := uOf_tOf σ hσ S X hX hq0 hA
  -- transcendence of `u` and `t`, and the evaluations
  have hu' : (uOf σ S X q)′ ≠ 0 := by
    rw [uOf_deriv σ hσ S X hX hA]
    exact mul_ne_zero (mul_ne_zero (sigma_iota_ne_zero σ) (Rat.cast_ne_zero.mpr hq0)) hu0
  have htU := eval₂_ne_zero_of_deriv σ hσ hu'
  have htK := eval₂_ne_zero_of_deriv σ hσ ht'0
  have htQ := eval₂_ne_zero_of_deriv (Rat.castHom L) (fun c => by
    change ((c : ℚ) : L)′ = 0
    rw [← map_ratCast σ c]
    exact hσ _) ht'0
  set u := uOf σ S X q with hu
  set t := tOf σ u with ht
  set φ := evK σ u htU with hφ
  have hφx : φ (LvlK.x 0) = uOf σ S X q := evK_x σ u htU
  have hφc : ∀ c, φ (LvlK.const c) = σ c := evK_const σ u htU
  -- the radicand: its value is in `P` and is `φ aK`; `aT` reads it at `t`
  have key : ∀ (Aexp : ExprK QI) (aK : LvlK QI 0) (aT : Lvl 0),
      Aexp.eval σ S X ∈ S.P → φ aK = Aexp.eval σ S X → realQ (toT aK) = some aT →
      nf q Aexp e = some s →
      ∀ terms : List (ℚ × Lvl 0),
        List.mapM (fun p => (realQ (toT p.2 * invTp q)).bind fun a => some (p.1, a)) s =
          some terms →
      (etOf aT terms).Defined S t ∧ e.eval σ S X = t′ * (etOf aT terms).eval S t := by
    intro Aexp aK aT hP hφA haT hs terms hterms
    obtain ⟨hok, heval⟩ := nf_sound hq0 hA φ hφx hφc e s hs hdef
    have hAT : evK (Rat.castHom L) t htQ aT = Aexp.eval σ S X := by
      rw [realQ_eval σ htK htQ haT, evK_toT σ htU htK hmob, ← hφA]
    have hR : List.Forall₂ (fun a b => b.1 = a.1 ∧ t′ * evK (Rat.castHom L) t htQ b.2 = φ a.2)
        s terms := (mapM_forall₂ _ s terms hterms).imp (fun {a b} h => by
      obtain ⟨g, hg, hb⟩ := Option.bind_eq_some_iff.mp h
      cases hb
      refine ⟨rfl, ?_⟩
      change t′ * evK (Rat.castHom L) t htQ g = φ a.2
      rw [realQ_eval σ htK htQ hg, map_mul, evK_toT σ htU htK hmob, evK_invTp, ht']
      have h1t : 1 + t ^ 2 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at ht'; exact ht'0 ht'
      have hq2 : ((q / 2 : ℚ) : L) * ((2 / q : ℚ) : L) = 1 := by
        rw [← Rat.cast_mul, div_mul_div_comm, mul_comm q 2, div_self (by positivity), Rat.cast_one]
      calc _ = (((q / 2 : ℚ) : L) * ((2 / q : ℚ) : L)) * φ a.2 * ((1 + t ^ 2) / (1 + t ^ 2)) := by
            ring
        _ = φ a.2 := by rw [hq2, div_self h1t]; ring)
    obtain ⟨h1, h2⟩ := etOf_sound S htQ φ (t′) aT hAT hP s terms hR hok.1 (.rat 0) trivial
    refine ⟨h1, ?_⟩
    have h2' : t′ * (etOf aT terms).eval S t = tval φ (wA σ S X Aexp) s := by
      rw [etOf, h2]; simp [Expr.eval]
    rw [h2', heval]
  rcases hr : radicandK e with _ | a
  · simp only [hr, Option.pure_def, Option.bind_eq_some_iff] at hp
    obtain ⟨aK, haK, aT, haT, terms, hterms, hp⟩ := hp
    cases haK
    cases hp
    simp only [hr, Option.getD_none] at hs
    refine ⟨hA, hu0, hu1, ht', ht'0, key (.cst 1) 1 aT ?_ ?_ haT hs terms hterms⟩
    · rw [ExprK.eval, map_one, ← S.E_zero]; exact S.E_mem _ S.A.zero_mem
    · rw [ExprK.eval, map_one, map_one]
  · simp only [hr, Option.pure_def, Option.bind_eq_some_iff] at hp
    obtain ⟨sa, hna, hp⟩ := hp
    split at hp
    · rename_i c
      simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨aK, haK, aT, haT, terms, hterms, hp⟩ := hp
      cases haK
      cases hp
      simp only [hr, Option.getD_some] at hs hna
      change nf q a a = some [((0 : ℚ), c)] at hna
      obtain ⟨hadef, haP⟩ := radicandK_defined hdef hr
      obtain ⟨-, haval⟩ := nf_sound hq0 hA φ hφx hφc a _ hna hadef
      refine ⟨hA, hu0, hu1, ht', ht'0, key a c aT haP ?_ haT hs terms hterms⟩
      rw [haval, tval_cons, tval_nil, wA_zero, mul_one, add_zero]
    · simp at hp

end Risch.Trig
