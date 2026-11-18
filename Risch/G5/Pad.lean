import Risch.G5.Defs
import Risch.GC.Div.G4a

/-!
# ADR 0038: padding and scaling of witnessed divisors

`wdivFun` (ADR 0029's witnessed divisor) is unchanged by padding `D` with zeros on extra fibres
(`extS`, `extD`), when `D` has `s`'s shape, and is linear in the multiplicities (`scaleM`). Used by
G5-S3 and G5-S4 (the certificates read `m·D` on the extended support).
-/

namespace Risch.G5

open Risch.GC Risch.GCInt CompPoly

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

section Lists

variable {α : Type*} (P : α → Prop) [DecidablePred P]

private lemma sum_zip_scale (k : ℤ) :
    ∀ (ws : List α) (l : List ℤ),
      ((ws.zip (l.map (k * ·))).map fun wk => if P wk.1 then wk.2 else 0).sum =
        k * ((ws.zip l).map fun wk => if P wk.1 then wk.2 else 0).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | w :: ws, x :: l => by
    simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, sum_zip_scale k ws l]
    split_ifs <;> ring

private lemma sum_zip_zero :
    ∀ (ws : List α) (l : List ℤ), (∀ x ∈ l, x = 0) →
      ((ws.zip l).map fun wk => if P wk.1 then wk.2 else 0).sum = 0
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | w :: ws, x :: l, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.sum_cons]
    rw [sum_zip_zero ws l (fun y hy => h y (List.mem_cons_of_mem _ hy)), h x List.mem_cons_self]
    simp

end Lists

open Classical in
private lemma fin_scale (v : IsDedekindDomain.HeightOneSpectrum (OC C)) (k : ℤ) :
    ∀ (fs : List FibreW) (mf : List (List ℤ)),
      (((fs.zip (mf.map (·.map (k * ·)))).flatMap fun fm => fm.1.places.zip fm.2).map
          fun wk => if PlaceIs C wk.1 v.asIdeal then wk.2 else 0).sum =
        k * (((fs.zip mf).flatMap fun fm => fm.1.places.zip fm.2).map
          fun wk => if PlaceIs C wk.1 v.asIdeal then wk.2 else 0).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | fw :: fs, l :: mf => by
    simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.map_append,
      List.sum_append, fin_scale v k fs mf, mul_add]
    congr 1
    exact sum_zip_scale (fun w => PlaceIs C w v.asIdeal) k fw.places l

/-- `wdivFun` is linear in the multiplicities: `wdivFun s (k·m) = k·wdivFun s m`. -/
theorem wdivFun_scaleM (s : WSupp) (k : ℤ) (m : Mults) (P : Place C) :
    wdivFun C s (scaleM k m) P = k * wdivFun C s m P := by
  classical
  cases P with
  | inl v => exact fin_scale C v k s.fins m.fin
  | inr w => exact sum_zip_scale (fun x => PlaceIs C.atInf x w.1.asIdeal) k s.inf.places m.inf

open Classical in
private lemma fin_pad (v : IsDedekindDomain.HeightOneSpectrum (OC C)) (ext : List FibreW)
    (fs : List FibreW) (mf : List (List ℤ)) (hlen : mf.length = fs.length) :
    ((((fs ++ ext).zip (mf ++ ext.map fun fw => fw.places.map fun _ => (0 : ℤ))).flatMap
        fun fm => fm.1.places.zip fm.2).map
          fun wk => if PlaceIs C wk.1 v.asIdeal then wk.2 else 0).sum =
      (((fs.zip mf).flatMap fun fm => fm.1.places.zip fm.2).map
          fun wk => if PlaceIs C wk.1 v.asIdeal then wk.2 else 0).sum := by
  rw [List.zip_append hlen.symm, List.flatMap_append, List.map_append, List.sum_append]
  suffices h : (((ext.zip (ext.map fun fw => fw.places.map fun _ => (0 : ℤ))).flatMap
      fun fm => fm.1.places.zip fm.2).map
        fun wk => if PlaceIs C wk.1 v.asIdeal then wk.2 else 0).sum = 0 by rw [h, add_zero]
  rw [List.sum_eq_zero]
  intro x hx
  simp only [List.mem_map, List.mem_flatMap] at hx
  obtain ⟨wk, ⟨fm, hfm, hwk⟩, rfl⟩ := hx
  have h2 : wk.2 ∈ fm.2 := (List.of_mem_zip hwk).2
  rw [List.zip_map_right] at hfm
  obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.1 hfm
  have : wk.2 = 0 := by
    simp only [Prod.map_snd, List.mem_map] at h2
    obtain ⟨_, -, h⟩ := h2
    exact h.symm
  simp [this]

/-- Padding `D` with zeros on extra fibres does not change the witnessed divisor, when `D` has
`s`'s shape (`checkMults` gives the length). -/
theorem wdivFun_extD (s : WSupp) (ext : List FibreW) (D : Mults)
    (hlen : D.fin.length = s.fins.length) (P : Place C) :
    wdivFun C (extS s ext) (extD D ext) P = wdivFun C s D P := by
  classical
  cases P with
  | inl v => exact fin_pad C v ext s.fins D.fin hlen
  | inr w => rfl

end Risch.G5
