import Risch.GC.ChainProd

/-!
# C1: the Round-2 producer (ADR 0065 §11.3, signed off 2026-12-13), executable part

Untrusted producer: every output is checked by `checkMaxAt`/`checkMax`. Totality (the output passes) is proved
separately (§11.4, T1–T6). Matrices are lists (`Mat K`) on executable paths (§11.11: function-valued matrices are
recomputed at every entry).

One round on an order `Λ` with basis `b_j = num_j / den_j`:
1. structure constants by solving against the numerator matrix `N` (`N·c = v`, through D1's `diag`);
2. the trace matrix `T`, `diagT`, `gᵢ = gcd(p, dᵢ)`, `hᵢ = p/gᵢ`, the generators `G_j = V_{·j} h_j`;
3. `Cw` and `Φ`, and the stacked `[Φ mod p ; p·I]` diagonalized (§11.10a finding 2);
4. the dichotomy: every `g′ᵢ = gcd(D′ᵢᵢ, p)` constant ⇒ `Ψ`, `R`, stop; otherwise `Λ′ = Λ + span{V′_{·i}/g′ᵢ}`.
-/

namespace Risch.GC.R2

open CompPoly Risch.Diag

variable {K : Type} [Field K] [DecidableEq K]

/-! ## Polynomial helpers -/

/-- Extended Euclid with unscaled remainders (a copy of `xgcdUFuel`, without its `Differential` context). -/
def xg : ℕ → Poly K → Poly K → Poly K → Poly K → Poly K → Poly K → Poly K × Poly K × Poly K
  | 0, r₀, _, s₀, _, t₀, _ => (r₀, s₀, t₀)
  | f + 1, r₀, r₁, s₀, s₁, t₀, t₁ =>
    if r₁ = 0 then (r₀, s₀, t₀) else
      let q := r₀ / r₁
      xg f r₁ (r₀ - q * r₁) s₁ (s₀ - q * s₁) t₁ (t₀ - q * t₁)

/-- `(g, s, t)` with `s·a + t·b = g`, `g` monic (or `0` if `a = b = 0`). -/
def gcdB (a b : Poly K) : Poly K × Poly K × Poly K :=
  let x := xg (a.natDegree + b.natDegree + 2) a b 1 0 0 1
  if x.1 = 0 then (0, 0, 0) else
    let c := CPolynomial.C (x.1.leadingCoeff)⁻¹
    (x.1 * c, x.2.1 * c, x.2.2 * c)

def monicP (a : Poly K) : Poly K := if a = 0 then 0 else CPolynomial.C (a.leadingCoeff)⁻¹ * a

/-- The squarefree part, monic. -/
def sqfree (a : Poly K) : Poly K := monicP (a / (gcdB a (CPolynomial.derivative a)).1)

/-! ## List-matrix helpers -/

def lsum (l : List (Poly K)) : Poly K := l.foldl (· + ·) 0

/-- `M·v` for an `r × c` list matrix. -/
def mvec (M : Mat K) (r c : ℕ) (v : List (Poly K)) : List (Poly K) :=
  (List.range r).map fun i => lsum ((List.range c).map fun j => mget M i j * lget v j)

def col (M : Mat K) (r j : ℕ) : List (Poly K) := (List.range r).map fun i => mget M i j

/-- An `r × c` list matrix from its columns. -/
def ofCols (cs : List (List (Poly K))) (r : ℕ) : Mat K :=
  (List.range r).map fun i => cs.map fun v => lget v i

/-! ## Solving against a basis through D1 -/

/-- The data to solve `N x = v` for an invertible `n × n` matrix `N`: `U N V = diag d`. -/
structure Solver (K : Type) [Field K] where
  n : ℕ
  U : Mat K
  V : Mat K
  d : List (Poly K)
  D : Poly K

def mkSolver (N : Mat K) (n : ℕ) : Solver K :=
  let s := diag eucPoly (ofL N n n)
  let d := List.ofFn fun i : Fin n => s.A i i
  ⟨n, toL s.U, toL s.V, d, d.foldl (· * ·) 1⟩

/-- `x` with `N x = v / dv` scaled by `scale`: `xₖ = scaleₖ·(N⁻¹v)ₖ / dv`, by exact division by `D·dv`. -/
def Solver.solve (S : Solver K) (scale : List (Poly K)) (v : List (Poly K)) (dv : Poly K) : List (Poly K) :=
  let Uv := mvec S.U S.n S.n v
  let w := (List.range S.n).map fun l => lget Uv l * (S.D / lget S.d l)
  let x := mvec S.V S.n S.n w
  (List.range S.n).map fun k => (lget scale k * lget x k) / (S.D * dv)

/-! ## One round -/

/-- The numerator matrix `N[r][k] = coef_r(num_k)` (the checker's `det` matrix). -/
def numMat (B : OrderBasis K) (n : ℕ) : Mat K :=
  (List.range n).map fun i => (List.range n).map fun j => lget (B.num.getD j []) i

/-- Structure constants and the coordinates of `1`. -/
def tables (C : Curve K) (B : OrderBasis K) : List (Poly K) × List (List (List (Poly K))) :=
  let n := C.n
  let S := mkSolver (numMat B n) n
  let num (j : ℕ) := B.num.getD j []
  let one := S.solve B.den [1] 1
  let m := (List.range n).map fun i => (List.range n).map fun j =>
    S.solve B.den (yreduce n C.low (lmul (num i) (num j))) (lget B.den i * lget B.den j)
  (one, m)

/-- The trace matrix, exactly as `checkMaxAt` (c2) computes it. -/
def traceT (m : List (List (List (Poly K)))) (n : ℕ) : Mat K :=
  let c : MaxCert K := { (default : MaxCert K) with m := m }
  let trb := (List.range n).map fun k => lsum ((List.range n).map fun j => m3 c k j j)
  (List.range n).map fun i => (List.range n).map fun j =>
    lsum ((List.range n).map fun k => m3 c i j k * lget trb k)

/-- `disc = a·w`: move the factors shared with `p` from `w` into `a` (fuel: `deg disc + 1`). -/
def splitAW (p : Poly K) : ℕ → Poly K → Poly K → Poly K × Poly K
  | 0, a, w => (a, w)
  | f + 1, a, w =>
    let q := (gcdB w p).1
    if q.natDegree == 0 then (a, w) else splitAW p f (a * q) (w / q)

/-- The least `e ≤ deg a` with `a ∣ pᵉ` (by exact division), else `deg a`. -/
def expOf (p a : Poly K) : ℕ :=
  ((List.range (a.natDegree + 1)).find? fun e => (p ^ e) - ((p ^ e) / a) * a == 0).getD a.natDegree

/-- The stacked diagonalization `U2·[Φ mod p ; p·I]·V2 = D2` (§11.10a finding 2), with `g2ᵢ = gcd(D2ᵢᵢ, p)`. -/
def stackDiag (Phi : Mat K) (p : Poly K) (n : ℕ) : Mat K × List (Poly K) :=
  let Phir : Mat K := Phi.map fun row => row.map fun x => x - (x / p) * p
  let Sst : Mat K := Phir ++ (List.range n).map fun i => (List.range n).map fun j => if i = j then p else 0
  let s2 := diag eucPoly (ofL Sst (n * n + n) n)
  let D2 := List.ofFn fun i : Fin n => s2.A ⟨i, by omega⟩ i
  (toL s2.V, D2.map fun x => (gcdB x p).1)

/-- The stop case of the dichotomy: if every `D2ᵢᵢ` is coprime to `p` (a diagonal form, not a Smith form, so
`D2ᵢᵢ` need not be constant), `Ψ = V2·diag(u)·(U2's top n rows, first n² columns)` with `uᵢ·D2ᵢᵢ ≡ 1 (mod p)`,
and `R = (ΨΦ − 1)/p` by exact division. `none` if some `gcd(D2ᵢᵢ, p)` is nonconstant (then enlarge). -/
def stopPR (Phi : Mat K) (p : Poly K) (n : ℕ) : Option (Mat K × Mat K) :=
  let Phir : Mat K := Phi.map fun row => row.map fun x => x - (x / p) * p
  let Sst : Mat K := Phir ++ (List.range n).map fun i => (List.range n).map fun j => if i = j then p else 0
  let s2 := diag eucPoly (ofL Sst (n * n + n) n)
  let U2 := toL s2.U
  let V2 := toL s2.V
  let D2 := List.ofFn fun i : Fin n => s2.A ⟨i, by omega⟩ i
  if (D2.map fun x => (gcdB x p).1).all (fun x => x.natDegree == 0) then
    let inv := D2.map fun x => (gcdB x p).2.1
    let Psi : Mat K := (List.range n).map fun i => (List.range (n * n)).map fun j =>
      lsum ((List.range n).map fun l => mget V2 i l * lget inv l * mget U2 l j)
    let PP := mmul Psi Phi n (n * n) n
    some (Psi, (List.range n).map fun i => (List.range n).map fun j => (mget PP i j - (if i = j then 1 else 0)) / p)
  else none

/-- The outcome of a round. -/
inductive Out (K : Type) [Field K]
  | stop (c : MaxCert K)
  | enlarge (B' : OrderBasis K)
  | stuck

/-- One Round-2 round at the squarefree `p`. -/
def round (C : Curve K) (B : OrderBasis K) (p : Poly K) : Out K :=
  let n := C.n
  let (one, m) := tables C B
  let c0 : MaxCert K := { (default : MaxCert K) with one := one, m := m, p := p }
  let T := traceT m n
  let (U, V, Vi, d) := diagT T n
  let g := d.map fun di => (gcdB p di).1
  let h := g.map fun gi => p / gi
  let G (j : ℕ) : List (Poly K) := (List.range n).map fun r => mget V r j * lget h j
  -- Cw[j][mm]: coordinates of b_mm · G_j over the G_l. `G = V·diag(h)`, so `G⁻¹ = diag(1/h)·Vi`: exact division
  -- by `h_l` (§11.11: solving through a fresh diagonalization took most of a round at `n = 5`).
  let Cw := (List.range n).map fun j => (List.range n).map fun mm =>
    let v := mvec Vi n n (cmul c0 n ((List.range n).map fun t => if t = mm then 1 else 0) (G j))
    (List.range n).map fun l => lget v l / lget h l
  let Phi : Mat K := (List.range (n * n)).map fun jl =>
    (List.range n).map fun mm => lget ((Cw.getD (jl / n) []).getD mm []) (jl % n)
  match stopPR Phi p n with
  | some (Psi, R) =>
    -- (c2): disc = a·w, a | p^e, w coprime to p
    let dT := mdet T n
    let (a, w) := splitAW p (dT.natDegree + 1) 1 dT
    let e := expOf p a
    let bw := gcdB w p
    let bp := gcdB p (CPolynomial.derivative p)
    let albe := (List.range n).map fun i => let x := gcdB p (lget d i); (x.2.1, x.2.2)
    .stop <| MaxCert.withChain
      { one := one, m := m, p := p, e := e, a := a, a₂ := (p ^ e) / a, w := w,
        al' := bw.2.1, be' := bw.2.2, s := bp.2.1, t := bp.2.2, U := U, V := V, Vi := Vi, d := d, g := g,
        h := h, al := albe.map (·.1), be := albe.map (·.2), k := n, Cw := Cw, Psi := Psi, R := R } n
  | none =>
    -- enlarge: Λ' = Λ + span{(V2_{·i} mod g2_i)/g2_i}; basis = first n columns of [Lc·I | gens]·V
    let (V2, g2) := stackDiag Phi p n
    let Lc := g2.foldl (· * ·) 1
    let gens : List (List (Poly K)) :=
      ((List.range n).map fun i => (List.range n).map fun r => if r = i then Lc else 0) ++
      (List.range n).map fun i =>
        let gi := lget g2 i
        (List.range n).map fun r => (mget V2 r i - (mget V2 r i / gi) * gi) * (Lc / gi)
    let Mg := ofCols gens n
    let s3 := diag eucPoly (ofL Mg n (n + n))
    let MV := mmul Mg (toL s3.V) n (n + n) (n + n)
    -- new basis element j = (Σ_r MV[r][j] · b_r) / Lc, over the common denominator Lc·Π den
    let dall := B.den.foldl (· * ·) 1
    let num (r : ℕ) := B.num.getD r []
    let newNum := (List.range n).map fun j =>
      (List.range n).foldl (fun acc r => ladd acc (lscale (mget MV r j * (dall / lget B.den r)) (num r))) []
    let newDen := (List.range n).map fun _ => Lc * dall
    -- normalize each column by the gcd of its numerator and denominator
    let norm := (List.range n).map fun j =>
      let nj := (newNum.getD j []).map id
      let gj := nj.foldl (fun acc x => (gcdB acc x).1) (lget newDen j)
      let gj := if gj = 0 then 1 else gj
      (nj.map (· / gj), lget newDen j / gj)
    .enlarge ⟨norm.map (·.1), norm.map (·.2)⟩

/-- The stop test and the enlargement's data from **one** stacked diagonalization (ADR 0065 amendment C, F5):
`stopPR` and `stackDiag` each diagonalize `[Φ mod p ; p·I]`, so an enlarging round did it twice. -/
def stepPR (Phi : Mat K) (p : Poly K) (n : ℕ) : (Mat K × Mat K) ⊕ (Mat K × List (Poly K)) :=
  let Phir : Mat K := Phi.map fun row => row.map fun x => x - (x / p) * p
  let Sst : Mat K := Phir ++ (List.range n).map fun i => (List.range n).map fun j => if i = j then p else 0
  let s2 := diag eucPoly (ofL Sst (n * n + n) n)
  let U2 := toL s2.U
  let V2 := toL s2.V
  let D2 := List.ofFn fun i : Fin n => s2.A ⟨i, by omega⟩ i
  if (D2.map fun x => (gcdB x p).1).all (fun x => x.natDegree == 0) then
    let inv := D2.map fun x => (gcdB x p).2.1
    let Psi : Mat K := (List.range n).map fun i => (List.range (n * n)).map fun j =>
      lsum ((List.range n).map fun l => mget V2 i l * lget inv l * mget U2 l j)
    let PP := mmul Psi Phi n (n * n) n
    .inl (Psi, (List.range n).map fun i => (List.range n).map fun j => (mget PP i j - (if i = j then 1 else 0)) / p)
  else .inr (V2, D2.map fun x => (gcdB x p).1)

theorem stepPR_eq (Phi : Mat K) (p : Poly K) (n : ℕ) :
    stepPR Phi p n = match stopPR Phi p n with
      | some x => .inl x
      | none => .inr (stackDiag Phi p n) := by
  unfold stepPR stopPR stackDiag
  dsimp only
  split_ifs <;> rfl

/-- `round` with one stacked diagonalization (F5); equal to `round` (`round_eq_roundF`). -/
def roundF (C : Curve K) (B : OrderBasis K) (p : Poly K) : Out K :=
  let n := C.n
  let (one, m) := tables C B
  let c0 : MaxCert K := { (default : MaxCert K) with one := one, m := m, p := p }
  let T := traceT m n
  let (U, V, Vi, d) := diagT T n
  let g := d.map fun di => (gcdB p di).1
  let h := g.map fun gi => p / gi
  let G (j : ℕ) : List (Poly K) := (List.range n).map fun r => mget V r j * lget h j
  -- Cw[j][mm]: coordinates of b_mm · G_j over the G_l. `G = V·diag(h)`, so `G⁻¹ = diag(1/h)·Vi`: exact division
  -- by `h_l` (§11.11: solving through a fresh diagonalization took most of a round at `n = 5`).
  let Cw := (List.range n).map fun j => (List.range n).map fun mm =>
    let v := mvec Vi n n (cmul c0 n ((List.range n).map fun t => if t = mm then 1 else 0) (G j))
    (List.range n).map fun l => lget v l / lget h l
  let Phi : Mat K := (List.range (n * n)).map fun jl =>
    (List.range n).map fun mm => lget ((Cw.getD (jl / n) []).getD mm []) (jl % n)
  match stepPR Phi p n with
  | .inl (Psi, R) =>
    -- (c2): disc = a·w, a | p^e, w coprime to p
    let dT := mdet T n
    let (a, w) := splitAW p (dT.natDegree + 1) 1 dT
    let e := expOf p a
    let bw := gcdB w p
    let bp := gcdB p (CPolynomial.derivative p)
    let albe := (List.range n).map fun i => let x := gcdB p (lget d i); (x.2.1, x.2.2)
    .stop <| MaxCert.withChain
      { one := one, m := m, p := p, e := e, a := a, a₂ := (p ^ e) / a, w := w,
        al' := bw.2.1, be' := bw.2.2, s := bp.2.1, t := bp.2.2, U := U, V := V, Vi := Vi, d := d, g := g,
        h := h, al := albe.map (·.1), be := albe.map (·.2), k := n, Cw := Cw, Psi := Psi, R := R } n
  | .inr (V2, g2) =>
    -- enlarge: Λ' = Λ + span{(V2_{·i} mod g2_i)/g2_i}; basis = first n columns of [Lc·I | gens]·V
    let Lc := g2.foldl (· * ·) 1
    let gens : List (List (Poly K)) :=
      ((List.range n).map fun i => (List.range n).map fun r => if r = i then Lc else 0) ++
      (List.range n).map fun i =>
        let gi := lget g2 i
        (List.range n).map fun r => (mget V2 r i - (mget V2 r i / gi) * gi) * (Lc / gi)
    let Mg := ofCols gens n
    let s3 := diag eucPoly (ofL Mg n (n + n))
    let MV := mmul Mg (toL s3.V) n (n + n) (n + n)
    -- new basis element j = (Σ_r MV[r][j] · b_r) / Lc, over the common denominator Lc·Π den
    let dall := B.den.foldl (· * ·) 1
    let num (r : ℕ) := B.num.getD r []
    let newNum := (List.range n).map fun j =>
      (List.range n).foldl (fun acc r => ladd acc (lscale (mget MV r j * (dall / lget B.den r)) (num r))) []
    let newDen := (List.range n).map fun _ => Lc * dall
    -- normalize each column by the gcd of its numerator and denominator
    let norm := (List.range n).map fun j =>
      let nj := (newNum.getD j []).map id
      let gj := nj.foldl (fun acc x => (gcdB acc x).1) (lget newDen j)
      let gj := if gj = 0 then 1 else gj
      (nj.map (· / gj), lget newDen j / gj)
    .enlarge ⟨norm.map (·.1), norm.map (·.2)⟩

/-- **F5.** Compiled code runs `roundF` for `round`; proofs keep `round`. -/
@[csimp] theorem round_eq_roundF : @round = @roundF := by
  funext K _ _ C B p
  simp only [round, roundF, stepPR_eq]
  split <;> rename_i h <;> simp only [h]

/-- `round` without the (c4′) chain at the stop (amendment C, F2): what Steps 1–2 of `absIrrDecide` need, since they
keep only the basis. One stacked diagonalization, as `roundF`. -/
def roundNC (C : Curve K) (B : OrderBasis K) (p : Poly K) : Out K :=
  let n := C.n
  let (one, m) := tables C B
  let c0 : MaxCert K := { (default : MaxCert K) with one := one, m := m, p := p }
  let T := traceT m n
  let (U, V, Vi, d) := diagT T n
  let g := d.map fun di => (gcdB p di).1
  let h := g.map fun gi => p / gi
  let G (j : ℕ) : List (Poly K) := (List.range n).map fun r => mget V r j * lget h j
  -- Cw[j][mm]: coordinates of b_mm · G_j over the G_l. `G = V·diag(h)`, so `G⁻¹ = diag(1/h)·Vi`: exact division
  -- by `h_l` (§11.11: solving through a fresh diagonalization took most of a round at `n = 5`).
  let Cw := (List.range n).map fun j => (List.range n).map fun mm =>
    let v := mvec Vi n n (cmul c0 n ((List.range n).map fun t => if t = mm then 1 else 0) (G j))
    (List.range n).map fun l => lget v l / lget h l
  let Phi : Mat K := (List.range (n * n)).map fun jl =>
    (List.range n).map fun mm => lget ((Cw.getD (jl / n) []).getD mm []) (jl % n)
  match stepPR Phi p n with
  | .inl (Psi, R) =>
    -- (c2): disc = a·w, a | p^e, w coprime to p
    let dT := mdet T n
    let (a, w) := splitAW p (dT.natDegree + 1) 1 dT
    let e := expOf p a
    let bw := gcdB w p
    let bp := gcdB p (CPolynomial.derivative p)
    let albe := (List.range n).map fun i => let x := gcdB p (lget d i); (x.2.1, x.2.2)
    .stop
      { one := one, m := m, p := p, e := e, a := a, a₂ := (p ^ e) / a, w := w,
        al' := bw.2.1, be' := bw.2.2, s := bp.2.1, t := bp.2.2, U := U, V := V, Vi := Vi, d := d, g := g,
        h := h, al := albe.map (·.1), be := albe.map (·.2), k := n, Cw := Cw, Psi := Psi, R := R }
  | .inr (V2, g2) =>
    -- enlarge: Λ' = Λ + span{(V2_{·i} mod g2_i)/g2_i}; basis = first n columns of [Lc·I | gens]·V
    let Lc := g2.foldl (· * ·) 1
    let gens : List (List (Poly K)) :=
      ((List.range n).map fun i => (List.range n).map fun r => if r = i then Lc else 0) ++
      (List.range n).map fun i =>
        let gi := lget g2 i
        (List.range n).map fun r => (mget V2 r i - (mget V2 r i / gi) * gi) * (Lc / gi)
    let Mg := ofCols gens n
    let s3 := diag eucPoly (ofL Mg n (n + n))
    let MV := mmul Mg (toL s3.V) n (n + n) (n + n)
    -- new basis element j = (Σ_r MV[r][j] · b_r) / Lc, over the common denominator Lc·Π den
    let dall := B.den.foldl (· * ·) 1
    let num (r : ℕ) := B.num.getD r []
    let newNum := (List.range n).map fun j =>
      (List.range n).foldl (fun acc r => ladd acc (lscale (mget MV r j * (dall / lget B.den r)) (num r))) []
    let newDen := (List.range n).map fun _ => Lc * dall
    -- normalize each column by the gcd of its numerator and denominator
    let norm := (List.range n).map fun j =>
      let nj := (newNum.getD j []).map id
      let gj := nj.foldl (fun acc x => (gcdB acc x).1) (lget newDen j)
      let gj := if gj = 0 then 1 else gj
      (nj.map (· / gj), lget newDen j / gj)
    .enlarge ⟨norm.map (·.1), norm.map (·.2)⟩

/-- `round`'s outcome with `f` applied to a stop's certificate. -/
def Out.mapStop (f : MaxCert K → MaxCert K) : Out K → Out K
  | .stop c => .stop (f c)
  | .enlarge B' => .enlarge B'
  | .stuck => .stuck

theorem round_eq_mapStop (C : Curve K) (B : OrderBasis K) (p : Poly K) :
    round C B p = (roundNC C B p).mapStop (·.withChain C.n) := by
  simp only [round, roundNC, stepPR_eq]
  split <;> rename_i h <;> simp only [h, Out.mapStop]

/-- Round 2 at `p` from `B₀`, with fuel. Returns the final basis and certificate, with its (c4′) chain
(`MaxCert.withChain`). -/
def round2 (C : Curve K) (p : Poly K) : ℕ → OrderBasis K → Option (OrderBasis K × MaxCert K)
  | 0, _ => none
  | f + 1, B =>
    match round C B p with
    | .stop c => some (B, c)
    | .enlarge B' => round2 C p f B'
    | .stuck => none

/-- `round2` without the chain (amendment C, F2): the same bases (`round2NC_fst`). -/
def round2NC (C : Curve K) (p : Poly K) : ℕ → OrderBasis K → Option (OrderBasis K × MaxCert K)
  | 0, _ => none
  | f + 1, B =>
    match roundNC C B p with
    | .stop c => some (B, c)
    | .enlarge B' => round2NC C p f B'
    | .stuck => none

theorem round2NC_fst (C : Curve K) (p : Poly K) :
    ∀ (f : ℕ) (B : OrderBasis K), (round2NC C p f B).map Prod.fst = (round2 C p f B).map Prod.fst
  | 0, _ => rfl
  | f + 1, B => by
    rw [round2NC, round2, round_eq_mapStop]
    cases roundNC C B p with
    | stop c => rfl
    | enlarge B' => exact round2NC_fst C p f B'
    | stuck => rfl

/-- The power basis `1, y, …, y^{n−1}`. -/
def powBasis (n : ℕ) : OrderBasis K :=
  ⟨(List.range n).map fun j => (List.range n).map fun i => if i = j then (1 : Poly K) else 0,
    (List.range n).map fun _ => 1⟩

/-- The finite part: `p` the squarefree part of `disc_y F` (computed as `det T` of the power basis). -/
def finite (C : Curve K) : Option (OrderBasis K × MaxCert K) :=
  let B₀ : OrderBasis K := powBasis C.n
  let Δ := mdet (traceT (tables C B₀).2 C.n) C.n
  round2 C (sqfree Δ) (Δ.natDegree / 2 + 2) B₀

/-- The run at infinity: Round 2 on `C.atInf` at `p = t` (a local check), from the power basis, with fuel from
`C.atInf`'s power-basis discriminant (§11.3 Step 2). -/
def atInfinity (C : Curve K) : Option (OrderBasis K × MaxCert K) :=
  let B₀ : OrderBasis K := powBasis C.n
  let Δ := mdet (traceT (tables C.atInf B₀).2 C.n) C.n
  round2 C.atInf pXK (Δ.natDegree / 2 + 2) B₀

end Risch.GC.R2
