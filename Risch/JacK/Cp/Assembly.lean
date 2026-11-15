import Risch.JacK.Cp.BaseChange
import Risch.JacK.ResidueAll

/-!
# ADR 0027 K5: tiny Abel assembled with the residue theorem

`tiny_abel_assembled`: the discs (rational pair, Weierstrass and `∞` discs mapped from `ℤ_p` by
`Disc.ofZp`; the two discs of each conjugate pair over `𝒪₂ ⊂ 𝒪`) grouped by `x`-line pole factor;
per-group residue identities (`pair_disc_res`, `wdisc_disc_res`, `conj_disc_res`, `infdisc_res`) and
`residue_sum_abstract` give tiny Abel's residue hypothesis, hence `∑ λ = 0`.
-/

open Polynomial

namespace Risch.JacK.Cp

variable {p : ℕ} [hp : Fact p.Prime]

/-- `ℤ_p → ℂ_p`. -/
noncomputable abbrev jz : ℤ_[p] →+* ℂ_[p] := jq.comp PadicInt.Coe.ringHom

/-- **Tiny Abel, assembled with the residue theorem.** Discs `d` are grouped by the `x`-line pole
factor `G i` they lie over (`owner d = some i`) or by `∞` (`owner d = none`). If, for each `j ≥ 1`,
each group's residue terms are `c^j·resP(G_i^j, rr)` for every partial-fraction numerator `rr` of
`N_j` and the `∞` group's are `−c^j·resP(∏ G^j, N_j)`, then `∑ λ = 0`. -/
theorem tiny_abel_assembled {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (s : Finset ι)
    (G : ι → ℤ_[p][X]) (hGm : ∀ i ∈ s, (G i).Monic)
    (hGc : (s : Set ι).Pairwise fun i k => IsCoprime (G i) (G k))
    (discs : Finset κ) (δ : κ → Disc p) (hδ : ∀ d ∈ discs, (δ d).Hyp)
    (owner : κ → Option ι) (howner : ∀ d ∈ discs, ∀ i, owner d = some i → i ∈ s)
    (N : ℕ → ℤ_[p][X]) (c : ℂ_[p])
    (hloc : ∀ j, 1 ≤ j → ∀ i ∈ s, ∀ rr : ℤ_[p][X],
      G i ^ j ∣ N j - rr * ∏ k ∈ s.erase i, G k ^ j →
        ∑ d ∈ discs.filter (fun d => owner d = some i), res ((δ d).D ^ j) ((δ d).ω * (δ d).B ^ j) =
          c ^ j * jz (Risch.Jac.Padic.resP (G i ^ j) rr))
    (hinf : ∀ j, 1 ≤ j →
      ∑ d ∈ discs.filter (fun d => owner d = none), res ((δ d).D ^ j) ((δ d).ω * (δ d).B ^ j) =
        -(c ^ j * jz (Risch.Jac.Padic.resP (∏ k ∈ s, G k ^ j) (N j)))) :
    ∑ d ∈ discs, (δ d).lam = 0 := by
  classical
  refine tiny_abel discs δ hδ fun j hj => ?_
  set f : κ → ℂ_[p] := fun d => res ((δ d).D ^ j) ((δ d).ω * (δ d).B ^ j)
  -- split by owner
  have hsplit : ∑ d ∈ discs, f d = ∑ i ∈ s, ∑ d ∈ discs.filter (fun d => owner d = some i), f d +
      ∑ d ∈ discs.filter (fun d => owner d = none), f d := by
    have hmaps : ∀ d ∈ discs, owner d ∈ insert none (s.map ⟨some, Option.some_injective _⟩) := by
      intro d hd
      rcases h : owner d with _ | i
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (howner d hd i h))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_insert (by simp), Finset.sum_map,
      add_comm]
    rfl
  rw [hsplit]
  have hφ := residue_sum_abstract s (fun i => G i ^ j) (fun i hi => (hGm i hi).pow j)
    (fun i hi k hk hik => (hGc hi hk hik).pow) (N j)
    ((AddMonoidHom.mulLeft (c ^ j)).comp (jz (p := p)).toAddMonoidHom)
    (fun i => ∑ d ∈ discs.filter (fun d => owner d = some i), f d)
    (∑ d ∈ discs.filter (fun d => owner d = none), f d)
    (fun i hi rr hrr => hloc j hj i hi rr hrr) (by rw [hinf j hj]; rfl)
  exact hφ

end Risch.JacK.Cp
