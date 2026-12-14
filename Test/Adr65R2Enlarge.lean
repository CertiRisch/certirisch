import Risch.GC.R2EnlargeMain

/-! ADR 0065 C1, P5: one `.enlarge` step of the Round-2 producer lowers the discriminant's degree by at least 2
(T2), on the cusp `y² = x³` and `C_tri`; and the P5 lemmas' axioms. -/

open Risch.GC Risch.GC.R2 CompPoly

def Ccusp : Curve := ⟨2, [ofList [(0 : ℚ), 0, 0, -1], 0]⟩
def Ctri : Curve := ⟨3, [ofList [(0 : ℚ), 0, 0, 0, -6, 1, 10, 0, -4, -1], 0, 0]⟩

def dropOk (C : Curve) : Bool :=
  let B₀ : OrderBasis ℚ := powBasis C.n
  let p := sqfree (discOf C B₀)
  match round C B₀ p with
  | .enlarge B' => discDeg C B' + 2 ≤ discDeg C B₀
  | _ => false

#guard dropOk Ccusp
#guard dropOk Ctri
-- control: on the (already maximal) result of the finite part, a round stops (no enlarge)
#guard match finite Ccusp with
  | some (B, c) => match round Ccusp B c.p with | .stop _ => true | _ => false
  | none => false

#print axioms isIntegral_of_mul_mem_fg
#print axioms traceRad_coords_iff
#print axioms kernel_coords
#print axioms cofactor_dvd
#print axioms colspan_first
#print axioms natDegree_drop
#print axioms Risch.GC.R2.cw_coords

-- fork Y: the assembled enlarge lemma (bridge hypothesis `hbr` from fork X)
#print axioms Risch.GC.R2.enlarge_spec
#print axioms Risch.GC.R2.colon_sub
#print axioms Risch.GC.R2.elemR_new
#print axioms Risch.GC.R2.det_new
