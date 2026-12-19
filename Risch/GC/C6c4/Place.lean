import Risch.GC.C6c4.Layer
import Risch.GC.C6c4.Value

/-!
# ADR 0065 C6c-4b L1, place and fibre level: reduced places pass, the separator rows

Signed statement draft v1 (2026-12-18, sha256 `2e7882e2664a5e94…`; ADR 0065 §28.25), texts verbatim.
-/


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Gate

open CompPoly Risch Risch.GC Risch.AlgC Polynomial
open Risch.GC.C6 (RedData PI rc rcL rPoly IL rcC rcB rcMC IC IB IMC)
open Risch.GC.K (DegOnePrime DegOnePrimeSystem PlaceWK FibreWK WSuppK checkPlaceK)
open Risch.GC.C6c.Ord

local notation "tp" => CPolynomial.toPoly

/-! ## Generic helpers (fork A): `ZRp` constructions and the `G`-conjuncts of the place check -/

namespace PlaceA

section Gen

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] {q : RedData K Fk}

theorem SRp_one (μk : Poly Fk) : SRp q μk [1] [1] := by
  have : ([1] : List (Poly Fk)) = rcL q [1] := by simp [Risch.GC.C6.rc_one]
  rw [this]
  exact SRp_rcL μk (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact (PI q).one_mem)

theorem ZRp_nil (μk : Poly Fk) : ZRp q μk [] [] :=
  ⟨rfl, fun i => by simp only [zget, List.getD_nil]; exact SRp_nil μk⟩

theorem ZRp_pair (μk : Poly Fk) {a b : List (Poly K)} {a' b' : List (Poly Fk)}
    (ha : SRp q μk a a') (hb : SRp q μk b b') : ZRp q μk [a, b] [a', b'] := by
  refine ⟨rfl, fun i => ?_⟩
  match i with
  | 0 => exact ha
  | 1 => exact hb
  | i + 2 => simp only [zget, List.getD_cons_succ, List.getD_nil]; exact SRp_nil μk

theorem ZRp_one (μk : Poly Fk) : ZRp q μk [[1]] [[1]] := by
  refine ⟨rfl, fun i => ?_⟩
  match i with
  | 0 => exact SRp_one μk
  | i + 1 => simp only [zget, List.getD_cons_succ, List.getD_nil]; exact SRp_nil μk

theorem ZRp_map_smul' {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (T : ℕ) {a : List (Poly K)}
    {a' : List (Poly Fk)} (ha : SRp q μk a a') {U : SZ K} {V : SZ Fk} (h : ZRp q μk U V) :
    ZRp q μk (U.map fun s => smul' μ T a s) (V.map fun s => smul' μk T a' s) := by
  refine ⟨by simp [h.1], fun i => ?_⟩
  rw [Risch.AlgC.M2.cbc_zget_map, Risch.AlgC.M2.cbc_zget_map, h.1]
  split_ifs
  · exact SRp_smul' hm T ha (h.2 i)
  · exact SRp_nil μk

theorem SRp_range_lget (μk : Poly Fk) (T : ℕ) {ys : List (Poly K)} (hys : IL q ys) :
    SRp q μk ((List.range T).map (lget ys)) ((List.range T).map (lget (rcL q ys))) := by
  have : (List.range T).map (lget (rcL q ys)) = rcL q ((List.range T).map (lget ys)) := by
    simp only [List.map_map]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, Risch.GC.C6.lget_rcL]
  rw [this]
  exact SRp_rcL μk (Risch.GC.C6.IL_map q _ _ fun k _ => Risch.GC.C6.lget_mem q hys k)

theorem Gall_red {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) {G : SZ K} {G' : SZ Fk}
    (hZ : ZRp q μk G G') (M : ℕ)
    (h : (G.all fun s => (List.range M).all fun j => nred μ (lget s j) == 0) = true) :
    (G'.all fun s => (List.range M).all fun j => nred μk (lget s j) == 0) = true := by
  rw [List.all_eq_true] at h ⊢
  intro s' hs'
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs'
  have hiG : i < G.length := hZ.1 ▸ hi
  have h1 := h _ (List.getElem_mem hiG)
  rw [List.all_eq_true] at h1 ⊢
  intro j hj
  have h0 := h1 j hj
  simp only [beq_iff_eq] at h0 ⊢
  have hs := hZ.2 i j
  rw [Risch.AlgC.M2.cbc_zget_eq G' hi, Risch.AlgC.M2.cbc_zget_eq G hiG] at hs
  exact nred_zero_red hm hs.1 hs.2 h0

theorem hZ_rel (μk : Poly Fk) {G : SZ K} {G' : SZ Fk} (hZ : ZRp q μk G G') (M i : ℕ) :
    lget (G.map fun s => lget s M) i ∈ PI q ∧
      rq μk (lget (G'.map fun s => lget s M) i) = rq μk (rc q (lget (G.map fun s => lget s M) i)) := by
  rw [Risch.AlgC.M2.cbc_lget_hZ, Risch.AlgC.M2.cbc_lget_hZ]
  exact hZ.2 i M

theorem hv_red {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) {G : SZ K} {G' : SZ Fk} (hZ : ZRp q μk G G')
    (M : ℕ) {z0 : Poly K} (hz : z0 ∈ PI q)
    (h : nred μ ((List.range (G.map fun s => lget s M).length).foldl
      (fun a i => a + lget (G.map fun s => lget s M) i * z0 ^ i) 0) = 0) :
    nred μk ((List.range (G'.map fun s => lget s M).length).foldl
      (fun a i => a + lget (G'.map fun s => lget s M) i * rc q z0 ^ i) 0) = 0 := by
  rw [List.length_map] at h
  rw [List.length_map, ← hZ.1]
  have key := Risch.AlgC.M2.cbc_foldl_rel (fun (a : Poly K) (b : Poly Fk) => a ∈ PI q ∧ rq μk b = rq μk (rc q a))
    (fun a i => a + lget (G.map fun s => lget s M) i * z0 ^ i)
    (fun a i => a + lget (G'.map fun s => lget s M) i * rc q z0 ^ i) (fun a b i hab => by
      obtain ⟨hx, hx'⟩ := hZ_rel μk hZ M i
      have hpow := (PI q).pow_mem hz i
      refine ⟨(PI q).add_mem hab.1 ((PI q).mul_mem hx hpow), ?_⟩
      rw [Risch.GC.C6.rc_add q hab.1 ((PI q).mul_mem hx hpow), Risch.GC.C6.rc_mul q hx hpow,
        Risch.GC.C6.rc_pow q hz, map_add, map_add, map_mul, map_mul, map_pow, hab.2, hx'])
    (List.range G.length) (0 : Poly K) (0 : Poly Fk) ⟨(PI q).zero_mem, by rw [Risch.GC.C6.rc_zero]⟩
  exact nred_zero_red hm key.1 key.2 h

theorem hd_red {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (hkirr : Irreducible (tp μk)) {G : SZ K}
    {G' : SZ Fk} (hZ : ZRp q μk G G') (M : ℕ) {z0 dinv : Poly K} (hz : z0 ∈ PI q) (hdv : dinv ∈ PI q)
    (h : nred μ ((List.range (G.map fun s => lget s M).length).foldl
      (fun (a : Poly K) (i : ℕ) => a + pCK (i : K) * lget (G.map fun s => lget s M) i * z0 ^ (i - 1)) 0 * dinv)
      = 1) :
    nred μk ((List.range (G'.map fun s => lget s M).length).foldl
      (fun (a : Poly Fk) (i : ℕ) => a + pCK (i : Fk) * lget (G'.map fun s => lget s M) i * rc q z0 ^ (i - 1)) 0 *
        rc q dinv) = 1 := by
  rw [List.length_map] at h
  rw [List.length_map, ← hZ.1]
  have key := Risch.AlgC.M2.cbc_foldl_rel (fun (a : Poly K) (b : Poly Fk) => a ∈ PI q ∧ rq μk b = rq μk (rc q a))
    (fun (a : Poly K) (i : ℕ) => a + pCK (i : K) * lget (G.map fun s => lget s M) i * z0 ^ (i - 1))
    (fun (a : Poly Fk) (i : ℕ) => a + pCK (i : Fk) * lget (G'.map fun s => lget s M) i * rc q z0 ^ (i - 1))
    (fun a b i hab => by
      obtain ⟨hx, hx'⟩ := hZ_rel μk hZ M i
      have hpow := (PI q).pow_mem hz (i - 1)
      have hc : pCK (i : K) ∈ PI q := LayerA.pCK_mem (natCast_mem q.S i)
      have hcx := (PI q).mul_mem hc hx
      have hrc : rc q (pCK (i : K)) = pCK (i : Fk) := by rw [LayerA.rc_pCK, LayerA.rho_natCast]
      refine ⟨(PI q).add_mem hab.1 ((PI q).mul_mem hcx hpow), ?_⟩
      rw [Risch.GC.C6.rc_add q hab.1 ((PI q).mul_mem hcx hpow), Risch.GC.C6.rc_mul q hcx hpow,
        Risch.GC.C6.rc_mul q hc hx, Risch.GC.C6.rc_pow q hz, hrc, map_add, map_add, map_mul, map_mul, map_mul,
        map_mul, map_pow, hab.2, hx'])
    (List.range G.length) (0 : Poly K) (0 : Poly Fk) ⟨(PI q).zero_mem, by rw [Risch.GC.C6.rc_zero]⟩
  refine nred_one_red hm hkirr ((PI q).mul_mem key.1 hdv) ?_ h
  rw [Risch.GC.C6.rc_mul q key.1 hdv, map_mul, map_mul, key.2]

end Gen

end PlaceA

/-! ## L1, place level: a reduced place witness passes `checkPlaceK irrZp` (SIZING item 7) -/

section Place

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
variable (R : DegOnePrime K) [Fact R.p.Prime]

/-- **L1-D6 `BezR`.** `BezAt` at a prime, phrased with the gate's own integrality test (so that the per-prime
hypotheses `GateAt` need no `Realizes` witness). -/
def BezR (μ : Poly K) (T : ℕ) (u : List (Poly K)) : Prop :=
  sord μ T u < T → ∃ b, intP R b = true ∧ nred μ (b * lget u (sord μ T u)) = 1

/-- **L1-D7 `PlaceBez`.** The two exactness witnesses a place needs: the denominator series (shared by every
element: its order `o` is the uniformizer's, the residue generator's and every separator's at this place) and the
uniformizer's numerator. -/
def PlaceBez (C : Curve K) (B : OrderBasis K) (w : PlaceWK K W) : Prop :=
  BezR R w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).2 ∧
    BezR R w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).1

/-- The denominator series does not depend on the coordinates (proved: definitional). -/
theorem elemSeries_snd (C : Curve K) (B : OrderBasis K) (w : PlaceWK K W) (T : ℕ) (u u' : List (Poly K)) :
    (w.elemSeries C B T u).2 = (w.elemSeries C B T u').2 := rfl

variable {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

local notation "qq" => RedData.ofPrime R hR

namespace PlaceA

theorem intPlace_spec {w : PlaceWK K W} (hw : intPlace R w = true) :
    w.μ ∈ PI qq ∧ w.α ∈ PI qq ∧ w.c ∈ PI qq ∧ w.cinv ∈ PI qq ∧ w.z0 ∈ PI qq ∧ w.dinv ∈ PI qq ∧
      IL qq w.ys ∧ IL qq w.unif ∧ IL qq w.resgen := by
  have h := List.all_eq_true.1 hw
  have hi : ∀ x, x ∈ ([w.μ, w.α, w.c, w.cinv, w.z0, w.dinv] ++ w.ys ++ w.unif ++ w.resgen) → x ∈ PI qq :=
    fun x hx => (intP_iff R hR x).1 (h x hx)
  exact ⟨hi _ (by simp), hi _ (by simp), hi _ (by simp), hi _ (by simp), hi _ (by simp), hi _ (by simp),
    fun x hx => hi x (by simp [hx]), fun x hx => hi x (by simp [hx]), fun x hx => hi x (by simp [hx])⟩

theorem map_redP0 {u : List (Poly K)} (hu : IL qq u) : u.map (redP0 R) = rcL qq u :=
  List.map_congr_left fun x hx => redP0_eq R hR (hu x hx)

theorem lget_map_redP0 {u : List (Poly K)} (hu : IL qq u) (j : ℕ) :
    lget (u.map (redP0 R)) j = rc qq (lget u j) := by
  rw [map_redP0 R hR hu, Risch.GC.C6.lget_rcL]

theorem redCK_spec {C : Curve K} {C0 : Curve (ZMod R.p)} (hC0 : Risch.GC.C6.redCK R C = some C0) :
    IC qq C ∧ C0 = rcC qq C := by
  have he : Risch.GC.C6.redCK R C = Risch.GC.C6.redCG qq C := by
    simp only [Risch.GC.C6.redCK, Risch.GC.C6.redCG, Risch.GC.C6.redLK, Risch.GC.C6.redLG, LayerA.redPK_eq R hR]
  rw [he] at hC0
  have hI := Risch.GC.C6.IC_of_redCG qq (by rw [hC0]; rfl)
  rw [Risch.GC.C6.redC_eq qq hI] at hC0
  exact ⟨hI, (Option.some.inj hC0).symm⟩

theorem redBK_spec {B : OrderBasis K} {B0 : OrderBasis (ZMod R.p)} (hB0 : Risch.GC.C6.redBK R B = some B0) :
    IB qq B ∧ B0 = rcB qq B := by
  have hL : Risch.GC.C6.redLK R = Risch.GC.C6.redLG qq := by
    funext l; simp only [Risch.GC.C6.redLK, Risch.GC.C6.redLG, LayerA.redPK_eq R hR]
  have hM : Risch.GC.C6.redMK R = Risch.GC.C6.redMG qq := by
    funext l; simp only [Risch.GC.C6.redMK, Risch.GC.C6.redMG, hL]
  have he : Risch.GC.C6.redBK R B = Risch.GC.C6.redBG qq B := by
    simp only [Risch.GC.C6.redBK, Risch.GC.C6.redBG, hM, hL]
  rw [he] at hB0
  have hI := Risch.GC.C6.IB_of_redBG qq (by rw [hB0]; rfl)
  rw [Risch.GC.C6.redB_eq qq hI] at hB0
  exact ⟨hI, (Option.some.inj hB0).symm⟩

theorem xs_mem (w : PlaceWK K W) (hα : w.α ∈ PI qq) (hc : w.c ∈ PI qq) (T : ℕ) : IL qq (w.xs T) :=
  Risch.GC.C6.IL_map qq _ _ fun k _ => (PI qq).add_mem (by split_ifs; exacts [hα, (PI qq).zero_mem])
    (by split_ifs; exacts [hc, (PI qq).zero_mem])

theorem xs_red (w : PlaceWK K W) (μk πj : Poly (ZMod R.p)) (hα : w.α ∈ PI qq) (hc : w.c ∈ PI qq) (T : ℕ) :
    (redPlaceAt R w μk πj).xs T = rcL qq (w.xs T) := by
  unfold Risch.GC.K.PlaceWK.xs
  simp only [List.map_map]
  refine List.map_congr_left fun k _ => ?_
  have h1 : (if k = 0 then w.α else 0) ∈ PI qq := by split_ifs; exacts [hα, (PI qq).zero_mem]
  have h2 : (if k = w.e then w.c else 0) ∈ PI qq := by split_ifs; exacts [hc, (PI qq).zero_mem]
  simp only [Function.comp_apply, Risch.GC.C6.rc_add qq h1 h2]
  show (if k = 0 then redP0 R w.α else 0) + (if k = w.e then redP0 R w.c else 0) = _
  rw [redP0_eq R hR hα, redP0_eq R hR hc]
  congr 1 <;> split_ifs <;> simp [Risch.GC.C6.rc_zero]

end PlaceA

/-- **L1-15.** `BezR` is `BezAt` at `RedData.ofPrime`. -/
theorem bezR_iff (μ : Poly K) (T : ℕ) (u : List (Poly K)) : BezR R μ T u ↔ BezAt (RedData.ofPrime R hR) μ T u := by
  unfold BezR BezAt
  refine imp_congr_right fun _ => ?_
  exact ⟨fun ⟨b, hb, h⟩ => ⟨b, (intP_iff R hR b).1 hb, h⟩, fun ⟨b, hb, h⟩ => ⟨b, (intP_iff R hR b).2 hb, h⟩⟩

/-- **L1-16. `G` reduces**: the Hensel polynomial of the reduced place is related to the `K`-place's. -/
theorem ZRp_G (C : Curve K) {C0 : Curve (ZMod R.p)} (hC0 : Risch.GC.C6.redCK R C = some C0) (w : PlaceWK K W)
    (hw : intPlace R w = true) (μk πj : Poly (ZMod R.p)) (hm : ModRed (RedData.ofPrime R hR) w.μ μk) (T : ℕ) :
    ZRp (RedData.ofPrime R hR) μk (w.G C T) ((redPlaceAt R w μk πj).G C0 T) := by
  obtain ⟨hμ, hα, hc, -, -, -, hys, -, -⟩ := PlaceA.intPlace_spec R hR hw
  obtain ⟨hIC, rfl⟩ := PlaceA.redCK_spec R hR hC0
  unfold Risch.GC.K.PlaceWK.G
  rw [PlaceA.xs_red R hR w μk πj hα hc T, show (redPlaceAt R w μk πj).μ = μk from rfl,
    show (redPlaceAt R w μk πj).ys = rcL qq w.ys from PlaceA.map_redP0 R hR hys,
    show (rcC qq C).n = C.n from rfl, show (rcC qq C).low = rcL qq C.low from rfl, List.length_map]
  have hxs := SRp_rcL μk (PlaceA.xs_mem R hR w hα hc T)
  refine Risch.AlgC.M2.cbc_foldl_rel (ZRp qq μk) _ _ (fun acc acc' i hacc => ?_) _ _ _ (PlaceA.ZRp_nil μk)
  have hmem : (if i = C.n then (1 : Poly K) else C.low.getD i 0) ∈ PI qq := by
    split_ifs
    · exact (PI qq).one_mem
    · exact Risch.GC.C6.lget_mem qq hIC i
  have ha : (if i = C.n then (1 : Poly (ZMod R.p)) else (rcL qq C.low).getD i 0)
      = rc qq (if i = C.n then 1 else C.low.getD i 0) := by
    split_ifs
    · exact (Risch.GC.C6.rc_one qq).symm
    · exact Risch.GC.C6.getD_rcL0 qq C.low i
  simp only [ha]
  refine ZRp_zadd μk T hacc (PlaceA.ZRp_map_smul' hm T (SRp_sevalQ hm T hmem hxs) ?_)
  have h2 : SRp qq μk ((List.range T).map fun k => if k = w.ys.length then (1 : Poly K) else 0)
      ((List.range T).map fun k => if k = w.ys.length then (1 : Poly (ZMod R.p)) else 0) := fun k => by
    rw [Risch.AlgC.M2.cbc_lget_range_map, Risch.AlgC.M2.cbc_lget_range_map]
    split_ifs
    · exact ⟨(PI qq).one_mem, by rw [Risch.GC.C6.rc_one]⟩
    · exact ⟨(PI qq).zero_mem, by rw [Risch.GC.C6.rc_zero]⟩
    · exact ⟨(PI qq).zero_mem, by rw [Risch.GC.C6.rc_zero]⟩
  exact Risch.AlgC.M2.cbc_foldl_rel (ZRp qq μk) _ _
    (fun p p' x hp => ZRp_zmul hm T hp (PlaceA.ZRp_pair μk (PlaceA.SRp_range_lget μk T hys) h2)) _ _ _
    (PlaceA.ZRp_one μk)

/-- **L1-17. The element series reduce**, for any integral coordinates `u` and any `v` that is `u` reduced
pointwise (the reduced separators `polyAtCoords n mc0 μk …` are of this form by `polyAtCoords_red`). -/
theorem SRp_elemSeries (C : Curve K) (B : OrderBasis K) {C0 : Curve (ZMod R.p)} {B0 : OrderBasis (ZMod R.p)}
    (hC0 : Risch.GC.C6.redCK R C = some C0) (hB0 : Risch.GC.C6.redBK R B = some B0) (w : PlaceWK K W)
    (hw : intPlace R w = true) (μk πj : Poly (ZMod R.p)) (hm : ModRed (RedData.ofPrime R hR) w.μ μk) (T : ℕ)
    (u : List (Poly K)) (v : List (Poly (ZMod R.p))) (hu : IL (RedData.ofPrime R hR) u)
    (hv : ∀ j, lget v j = rc (RedData.ofPrime R hR) (lget u j)) :
    SRp (RedData.ofPrime R hR) μk (w.elemSeries C B T u).1 ((redPlaceAt R w μk πj).elemSeries C0 B0 T v).1 ∧
      SRp (RedData.ofPrime R hR) μk (w.elemSeries C B T u).2 ((redPlaceAt R w μk πj).elemSeries C0 B0 T v).2 := by
  obtain ⟨hμ, hα, hc, -, -, -, hys, -, -⟩ := PlaceA.intPlace_spec R hR hw
  obtain ⟨hIC, rfl⟩ := PlaceA.redCK_spec R hR hC0
  obtain ⟨hIB, rfl⟩ := PlaceA.redBK_spec R hR hB0
  unfold Risch.GC.K.PlaceWK.elemSeries
  rw [PlaceA.xs_red R hR w μk πj hα hc T, show (redPlaceAt R w μk πj).μ = μk from rfl,
    show (redPlaceAt R w μk πj).ys = rcL qq w.ys from PlaceA.map_redP0 R hR hys,
    show (rcC qq C).n = C.n from rfl]
  dsimp only
  have hf : ∀ j ∈ List.range C.n, IL qq (lscale (lget u j * denExcept B C.n j) (B.num.getD j [])) :=
    fun j _ => Risch.GC.C6.lscale_mem qq ((PI qq).mul_mem (Risch.GC.C6.lget_mem qq hu j)
      (Risch.GC.C6.denExcept_mem qq hIB C.n j)) (Risch.GC.C6.IL_getD qq hIB.1 j)
  have hfun : (fun acc j => ladd acc (lscale (lget v j * denExcept (rcB qq B) C.n j) ((rcB qq B).num.getD j [])))
      = (fun acc j => ladd acc (rcL qq (lscale (lget u j * denExcept B C.n j) (B.num.getD j [])))) := by
    funext acc j
    rw [hv, Risch.GC.C6.denExcept_rc qq hIB, show (rcB qq B).num = Risch.GC.C6.rcM qq B.num from rfl,
      Risch.GC.C6.getD_rcM,
      ← Risch.GC.C6.rc_mul qq (Risch.GC.C6.lget_mem qq hu j) (Risch.GC.C6.denExcept_mem qq hIB C.n j),
      Risch.GC.C6.lscale_rcL qq ((PI qq).mul_mem (Risch.GC.C6.lget_mem qq hu j)
        (Risch.GC.C6.denExcept_mem qq hIB C.n j)) (Risch.GC.C6.IL_getD qq hIB.1 j)]
  have hnil : IL qq ([] : List (Poly K)) := fun x hx => by simp at hx
  have hnum := Risch.GC.C6.foldl_ladd_rc qq (List.range C.n) _ hf [] hnil
  have hnumI := Risch.GC.C6.foldl_ladd_mem qq (List.range C.n) _ hf [] hnil
  rw [hfun, show ([] : List (Poly (ZMod R.p))) = rcL qq [] from rfl, hnum, Risch.GC.C6.denExcept_rc qq hIB]
  have hxs := SRp_rcL μk (PlaceA.xs_mem R hR w hα hc T)
  refine ⟨?_, SRp_sevalQ hm T (Risch.GC.C6.denExcept_mem qq hIB C.n C.n) hxs⟩
  have hy := PlaceA.SRp_range_lget μk T hys
  refine Risch.AlgC.M2.cbc_foldl_rel (SRp qq μk) _ _ (fun acc acc' i hacc => ?_) _ _ _ (SRp_nil μk)
  refine SRp_sadd μk T hacc (SRp_smul' hm T ?_ ?_)
  · rw [Risch.GC.C6.lget_rcL]
    exact SRp_sevalQ hm T (Risch.GC.C6.lget_mem qq hnumI i) hxs
  · exact Risch.AlgC.M2.cbc_foldl_rel (SRp qq μk) _ _ (fun p p' x hp => SRp_smul' hm T hp hy) _ _ _
      (PlaceA.SRp_one μk)

namespace PlaceA

include hR in
/-- `checkPlaceK_red` with the realization `hR` (the signed statement omits it: see the report). -/
theorem checkPlaceK_red_of (S : IrrCertSystem K W) (C : Curve K) (B : OrderBasis K) (π : Poly K) (w : PlaceWK K W)
    (h : checkPlaceK S C B π w = true) {C0 : Curve (ZMod R.p)} {B0 : OrderBasis (ZMod R.p)}
    (hC0 : Risch.GC.C6.redCK R C = some C0) (hB0 : Risch.GC.C6.redBK R B = some B0) (hw : intPlace R w = true)
    (μk πj : Poly (ZMod R.p)) (hμk : μk.leadingCoeff = 1) (hμkirr : Irreducible (tp μk))
    (hdvd : tp μk ∣ tp (redP0 R w.μ)) (hπj : πj.leadingCoeff = 1) (hπjirr : Irreducible (tp πj))
    (hroot : nred μk (sevalQ μk 1 πj [redP0 R w.α]).head! = 0) (hbez : PlaceBez R C B w) :
    checkPlaceK (irrZp R.p) C0 B0 πj (redPlaceAt R w μk πj) = true := by
  obtain ⟨hμ, hα, hc, hci, hz0, hdi, hys, hun, hrg⟩ := intPlace_spec R hR hw
  have hμlc : w.μ.leadingCoeff = 1 := by
    unfold checkPlaceK at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h
    exact h.2.1
  have hm : ModRed qq w.μ μk := by
    refine ⟨hμ, ?_, ?_, by rw [← redP0_eq R hR hμ]; exact hdvd⟩
    · rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hμlc]
    · rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hμk]
  have hk : 0 < (tp μk).natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hμkirr)
  obtain ⟨hIC, rfl⟩ := redCK_spec R hR hC0
  set T := max (w.M + 1) (w.ys.length + 1) with hT
  have hZ := ZRp_G R hR C hC0 w hw μk πj hm T
  have hU := SRp_elemSeries R hR C B hC0 hB0 w hw μk πj hm T w.unif (w.unif.map (redP0 R)) hun
    (lget_map_redP0 R hR hun)
  have hRg := SRp_elemSeries R hR C B hC0 hB0 w hw μk πj hm T w.resgen (w.resgen.map (redP0 R)) hrg
    (lget_map_redP0 R hR hrg)
  have hsD := sord_red_eq hm hk T hU.2 ((bezR_iff R hR _ _ _).1 hbez.1)
  have hsN := sord_red_eq hm hk T hU.1 ((bezR_iff R hR _ _ _).1 hbez.2)
  have hsR := sord_red_eq hm hk T hRg.2 ((bezR_iff R hR _ _ _).1 hbez.1)
  have hleR := sord_le_red hm T hRg.1
  unfold checkPlaceK at h ⊢
  rw [show (redPlaceAt R w μk πj).ys = w.ys.map (redP0 R) from rfl,
    show (redPlaceAt R w μk πj).μ = μk from rfl, show (redPlaceAt R w μk πj).M = w.M from rfl,
    show (redPlaceAt R w μk πj).e = w.e from rfl, show (redPlaceAt R w μk πj).α = redP0 R w.α from rfl,
    show (redPlaceAt R w μk πj).c = redP0 R w.c from rfl,
    show (redPlaceAt R w μk πj).cinv = redP0 R w.cinv from rfl,
    show (redPlaceAt R w μk πj).z0 = redP0 R w.z0 from rfl,
    show (redPlaceAt R w μk πj).dinv = redP0 R w.dinv from rfl,
    show (redPlaceAt R w μk πj).πIrr = (irrZp R.p).produce πj from rfl,
    show (redPlaceAt R w μk πj).μIrr = (irrZp R.p).produce μk from rfl,
    show (redPlaceAt R w μk πj).unif = w.unif.map (redP0 R) from rfl,
    show (redPlaceAt R w μk πj).resgen = w.resgen.map (redP0 R) from rfl, List.length_map]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h ⊢
  simp only [← hT] at h ⊢
  obtain ⟨-, -, -, -, he, -, hcc, hN, hGall, hv, hd, hu1, hu2, hr1, hr2, hr3⟩ := h
  rw [redP0_eq R hR hz0, redP0_eq R hR hdi] at *
  refine ⟨hπj, hμk, (irrZp R.p).complete _ hπj hπjirr, (irrZp R.p).complete _ hμk hμkirr, he, hroot, ?_, hN,
    Gall_red hm hZ w.M hGall, hv_red hm hZ w.M hz0 hv,
    hd_red hm hμkirr hZ w.M hz0 hdi hd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [redP0_eq R hR hc, redP0_eq R hR hci]
    refine nred_one_red hm hμkirr ((PI qq).mul_mem hc hci) ?_ hcc
    rw [Risch.GC.C6.rc_mul qq hc hci]
  · rw [hsD]; exact hu1
  · rw [hsD, hsN]; exact hu2
  · rw [hsR]; exact hr1
  · rw [hsR]; exact le_trans hr2 hleR
  · rw [hsR]
    have hX : (pXK : Poly K) ∈ PI qq := by simpa using Risch.GC.C6.X_mem qq 1
    have hXr : rc qq (pXK : Poly K) = pXK := by simpa using Risch.GC.C6.rc_X qq 1
    have hn := (hRg.1 (sord w.μ T (w.elemSeries C B T w.resgen).2))
    have hd' := (hRg.2 (sord w.μ T (w.elemSeries C B T w.resgen).2))
    refine nred_zero_red hm ((PI qq).sub_mem hn.1 ((PI qq).mul_mem hX hd'.1)) ?_ hr3
    rw [Risch.GC.C6.rc_sub qq hn.1 ((PI qq).mul_mem hX hd'.1), Risch.GC.C6.rc_mul qq hX hd'.1, hXr, map_sub,
      map_sub, map_mul, map_mul, hn.2, hd'.2]

end PlaceA

/-! **L1-18 `checkPlaceK_red`: not proved here; false as signed.** Its statement mentions neither `σ` nor `hR`, so
the section variable `hR : R.Realizes σ` is not included, and `R` is an arbitrary `DegOnePrime K`. At
`R₀ = ⟨3, fun _ => true, fun _ => 0⟩` every prime-dependent hypothesis holds (`μk = πj = X`; `redP0 R₀ = 0`), yet the
reduced place has `c̄ = c̄inv = 0`, so `nred μk (c̄·c̄inv) = 0 ≠ 1` and the check fails (fork A's scratch file
`~/scratch/adr65/c6c/b4b/A/CexCheckPlace.lean`). `PlaceA.checkPlaceK_red_of` above is the statement with `hR`
(`include hR in`), proved. -/

end Place

/-! ## L1, fibre level: the separator rows (SIZING items 10, 11) -/

section Rows

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

/-- **L1-D8 `sepRowK`.** One separator row of `checkFibreK` (its inner test, verbatim): order `≥ 1` at `wi`, order
`0` at `wj`. -/
def sepRowK (C : Curve K) (B : OrderBasis K) (wi wj : PlaceWK K W) (u : List (Poly K)) : Bool :=
  let Ti := max (wi.M + 1) (wi.ys.length + 1)
  let Tj := max (wj.M + 1) (wj.ys.length + 1)
  let (ni, di) := wi.elemSeries C B Ti u
  let (nj, dj) := wj.elemSeries C B Tj u
  let oi := sord wi.μ Ti di
  let oj := sord wj.μ Tj dj
  oi + 1 < wi.ys.length && sord wi.μ Ti ni > oi && oj < wj.ys.length && sord wj.μ Tj nj == oj

/-- `checkFibreK` through `sepRowK` (structural). -/
theorem checkFibreK_eq (S : IrrCertSystem K W) (C : Curve K) (B : OrderBasis K) (fw : FibreWK K W) :
    Risch.GC.K.checkFibreK S C B fw =
      (fw.places.all (fun w => checkPlaceK S C B fw.π w && w.μ.natDegree % fw.π.natDegree == 0) &&
        (fw.places.map fun w => w.e * (w.μ.natDegree / fw.π.natDegree)).sum == C.n &&
        (Risch.GC.K.fibrePairs fw.places.length).length == fw.sep.length &&
        ((Risch.GC.K.fibrePairs fw.places.length).zip fw.sep).all fun ab =>
          sepRowK C B (fw.places.getD ab.1.1 default) (fw.places.getD ab.1.2 default) ab.2) := by
  rfl

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

local notation "qq" => RedData.ofPrime R hR

/-- **L1-19 `sepRow_red_diff`** (item 10). Reduced places over **different** `K`-places: the `K`-separator, reduced,
passes, given its `K`-row and one exactness witness for the numerator at `wj` (the denominators' come from
`PlaceBez`). -/
theorem sepRow_red_diff (C : Curve K) (B : OrderBasis K) {C0 : Curve (ZMod R.p)} {B0 : OrderBasis (ZMod R.p)}
    (hC0 : Risch.GC.C6.redCK R C = some C0) (hB0 : Risch.GC.C6.redBK R B = some B0) (wi wj : PlaceWK K W)
    (hwi : intPlace R wi = true) (hwj : intPlace R wj = true) (u : List (Poly K)) (hu : ∀ x ∈ u, intP R x = true)
    (μa μb πj : Poly (ZMod R.p)) (ha : ModRed (RedData.ofPrime R hR) wi.μ μa)
    (hb : ModRed (RedData.ofPrime R hR) wj.μ μb) (hairr : Irreducible (tp μa)) (hbirr : Irreducible (tp μb))
    (hrow : sepRowK C B wi wj u = true) (hbi : PlaceBez R C B wi) (hbj : PlaceBez R C B wj)
    (hbn : BezR R wj.μ (max (wj.M + 1) (wj.ys.length + 1))
      (wj.elemSeries C B (max (wj.M + 1) (wj.ys.length + 1)) u).1) :
    sepRowK C0 B0 (redPlaceAt R wi μa πj) (redPlaceAt R wj μb πj) (u.map (redP0 R)) = true := by
  have huI : IL qq u := fun x hx => (intP_iff R hR x).1 (hu x hx)
  have hka : 0 < (tp μa).natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hairr)
  have hkb : 0 < (tp μb).natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hbirr)
  set Ti := max (wi.M + 1) (wi.ys.length + 1) with hTi
  set Tj := max (wj.M + 1) (wj.ys.length + 1) with hTj
  have hi := SRp_elemSeries R hR C B hC0 hB0 wi hwi μa πj ha Ti u (u.map (redP0 R)) huI
    (PlaceA.lget_map_redP0 R hR huI)
  have hj := SRp_elemSeries R hR C B hC0 hB0 wj hwj μb πj hb Tj u (u.map (redP0 R)) huI
    (PlaceA.lget_map_redP0 R hR huI)
  have hoi := sord_red_eq ha hka Ti hi.2 ((bezR_iff R hR _ _ _).1 hbi.1)
  have hoj := sord_red_eq hb hkb Tj hj.2 ((bezR_iff R hR _ _ _).1 hbj.1)
  have hnj := sord_red_eq hb hkb Tj hj.1 ((bezR_iff R hR _ _ _).1 hbn)
  have hni := sord_le_red ha Ti hi.1
  unfold sepRowK at hrow ⊢
  rw [show (redPlaceAt R wi μa πj).ys = wi.ys.map (redP0 R) from rfl,
    show (redPlaceAt R wj μb πj).ys = wj.ys.map (redP0 R) from rfl,
    show (redPlaceAt R wi μa πj).μ = μa from rfl, show (redPlaceAt R wj μb πj).μ = μb from rfl,
    show (redPlaceAt R wi μa πj).M = wi.M from rfl, show (redPlaceAt R wj μb πj).M = wj.M from rfl,
    List.length_map, List.length_map, ← hTi, ← hTj]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, gt_iff_lt] at hrow ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hrow
  rw [hoi, hoj, hnj]
  exact ⟨⟨⟨h1, lt_of_lt_of_le h2 hni⟩, h3⟩, h4⟩

end Rows

end Risch.GC.C6c.Gate
