/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.Basic
public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
import TauCeti.LinearAlgebra.JordanChevalley.Commuting
import TauCeti.LinearAlgebra.JordanChevalley.Functoriality
import TauCeti.RepresentationTheory.WeilDeligne.Rescale.FiniteInertia
import TauCeti.RingTheory.Nilpotent.UnipotentRoot

/-!
# The unipotent factor of Weil–Deligne Frobenius

For finite inertia image in characteristic zero, the unipotent factor of a Frobenius lift
centralizes the Weil action. Thus one can remove this factor from the action by a twist
through the degree map, as required for Frobenius semisimplification. The factor also
commutes with the monodromy, so removing it preserves the arithmetic conjugation relation.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in
  *Modular functions of one variable II*, Lecture Notes in Math. 349 (1973), §§8.5–8.6.
-/

public section

namespace TauCeti.WeilDeligneParameter

open LinearMap.GeneralLinearGroup

variable {E W V : Type*} [Field E] [CharZero E] [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  {deg : W →* Multiplicative ℤ} {q : ℕ}

/-- If the Weil action has finite inertia image, the unipotent factor of the action of an
element whose degree generates the degree image commutes with the entire Weil action. -/
theorem commute_unipotentPart_r_of_range_eq_zpowers
    (D : WeilDeligneParameter E W V deg q)
    (hI : (D.r '' (deg.ker : Set W)).Finite) {Φ : W}
    (hΦ : deg.range = Subgroup.zpowers (deg Φ)) (w : W) :
    Commute (unipotentPart (D.r.toHomUnits Φ)) (D.r.toHomUnits w) := by
  obtain ⟨d, hd, hcentral⟩ := D.exists_zpow_commute_r_of_range_eq_zpowers hI hΦ
  have hcu : Commute (D.r.toHomUnits (Φ ^ d)) (D.r.toHomUnits w) :=
    Commute.units_of_val (hcentral w)
  rw [map_zpow] at hcu
  have h := commute_unipotentPart_left_of_commute hcu
  rw [unipotentPart_zpow] at h
  let : Algebra ℚ (Module.End E V) := Algebra.compHom (Module.End E V) (algebraMap ℚ E)
  exact (Units.commute_of_commute_zpow_of_isNilpotent_sub_one
    ((isUnipotent_def _).mp (isUnipotent_unipotentPart (D.r.toHomUnits Φ))) hd h.symm).symm

omit [CharZero E] in
/-- The unipotent factor of the action of any Weil element commutes with the monodromy. -/
theorem commute_unipotentPart_N [PerfectField E]
    (D : WeilDeligneParameter E W V deg q) (w : W) :
    Commute (unipotentPart (D.r.toHomUnits w) : Module.End E V) D.N := by
  let g := D.r.toHomUnits w
  let c : E := (q : E) ^ (deg w).toAdd
  have hrel : (g : Module.End E V) * D.N = c • (D.N * (g : Module.End E V)) :=
    D.r_mul_N w
  by_cases hc : c = 0
  · rw [hc, zero_smul] at hrel
    have hN : D.N = 0 := by
      calc D.N = (↑g⁻¹ : Module.End E V) * ((g : Module.End E V) * D.N) := by
             rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = 0 := by rw [hrel, mul_zero]
    rw [hN]
    exact Commute.zero_right _
  let s : LinearMap.GeneralLinearGroup E V :=
    Units.map (algebraMap E (Module.End E V)) (Units.mk0 c hc)
  have hs : (s : Module.End E V) = c • 1 := Algebra.algebraMap_eq_smul_one c
  have hsg : Commute s g := Commute.units_of_val (Algebra.commutes c (g : Module.End E V))
  have hss : IsSemisimple s := (isSemisimple_def s).mpr (hs ▸
    Module.End.IsSemisimple_smul c (Module.End.isSemisimple_id (R := E) (M := V)))
  have hN : D.N.comp (↑(s * g) : Module.End E V) = (g : Module.End E V).comp D.N := by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, Units.val_mul, hs, smul_mul_assoc,
      one_mul, mul_smul_comm, hrel]
  have h := comp_unipotentPart_eq_of_comp_eq D.N (s * g) g hN
  rw [unipotentPart_mul_of_commute hsg, unipotentPart_eq_one_of_isSemisimple hss, one_mul,
    ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp] at h
  exact (commute_iff_eq _ _).mpr h.symm

end TauCeti.WeilDeligneParameter
