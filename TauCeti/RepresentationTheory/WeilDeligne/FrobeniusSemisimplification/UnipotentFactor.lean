/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.Basic
public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
import TauCeti.Algebra.Group.Hom.Powers
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Range
import TauCeti.LinearAlgebra.JordanChevalley.Commuting
import TauCeti.LinearAlgebra.JordanChevalley.Functoriality
import TauCeti.RepresentationTheory.WeilDeligne.FiniteInertia
import TauCeti.RingTheory.Nilpotent.UnipotentRoot

/-!
# The unipotent factor of Weil–Deligne Frobenius

For finite inertia image in characteristic zero, the unipotent factor of a Frobenius lift
centralizes the Weil action. Thus one can remove this factor from the action by a twist
through the degree map, as required for Frobenius semisimplification. The factor also
commutes with the monodromy, so removing it preserves the arithmetic conjugation relation.

Let `Φ` be such a lift and `u` the unipotent factor of `r(Φ)`. The unipotent factor of `r(w)` is
`u ^ m` when `w` has the degree of `Φ ^ m`. So the inertia acts semisimply, and the unipotent
factors of the Weil action are multiplicative and centralize the whole action.

## Main results

* `TauCeti.WeilDeligneParameter.commute_unipotentPart_r`: the unipotent factor of the action of
  any element centralizes the Weil action.
* `TauCeti.WeilDeligneParameter.commute_unipotentPart_N`: it commutes with the monodromy, so the
  semisimple factor scales the monodromy as the action does
  (`TauCeti.WeilDeligneParameter.semisimplePart_r_conj_N`).
* `TauCeti.WeilDeligneParameter.unipotentPart_r_of_deg_eq_zpow`: the unipotent factor of `r(w)` is a
  power of that of a Frobenius lift.
* `TauCeti.WeilDeligneParameter.unipotentPart_r_mul`: the unipotent factors are multiplicative.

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

section FiniteInertia

variable (D : WeilDeligneParameter E W V deg q) (hI : (D.r '' (deg.ker : Set W)).Finite)

include hI

/-- **The unipotent factors of the Weil action.** Let the inertia image be finite, and let the
degree of `Φ` generate the degree image. If `w` has the degree of `Φ ^ m`, then the unipotent factor
of `r(w)` is the `m`-th power of the unipotent factor of `r(Φ)`. -/
theorem unipotentPart_r_of_deg_eq_zpow {Φ : W} (hΦ : deg.range = Subgroup.zpowers (deg Φ)) {w : W}
    {m : ℤ} (hw : deg w = deg Φ ^ m) :
    unipotentPart (D.r.toHomUnits w) = unipotentPart (D.r.toHomUnits Φ) ^ m := by
  set u := unipotentPart (D.r.toHomUnits Φ)
  set s := semisimplePart (D.r.toHomUnits Φ)
  have hsu : Commute s u := commute_semisimplePart_unipotentPart _
  have huw : Commute (u ^ m) (D.r.toHomUnits w) :=
    (D.commute_unipotentPart_r_of_range_eq_zpowers hI hΦ w).zpow_left m
  -- `r(w)` and `r(Φ) ^ m = s ^ m * u ^ m` have a common power, so a power of `r(w) * u ^ (-m)` is a
  -- power of `s`.
  obtain ⟨n, hn, hpow⟩ := D.r.exists_pow_eq_pow_of_finite_image_ker deg hI (y := Φ ^ m)
    (hw.trans (by simp))
  have hpow' : D.r.toHomUnits w ^ n = (s ^ m * u ^ m) ^ n := by
    rw [← hsu.mul_zpow, semisimplePart_mul_unipotentPart, ← map_zpow]
    exact Units.ext (by simpa only [Units.val_pow_eq_pow_val, MonoidHom.coe_toHomUnits] using hpow)
  have hss : IsSemisimple (D.r.toHomUnits w * (u ^ m)⁻¹) := by
    rw [← isSemisimple_pow_iff (Nat.cast_ne_zero.2 hn), huw.symm.inv_right.mul_pow, hpow',
      (hsu.zpow_zpow m m).mul_pow, inv_pow, mul_inv_cancel_right]
    exact ((isSemisimple_semisimplePart _).zpow m).pow n
  rw [unipotentPart_def]
  exact (congrArg Prod.snd ((eq_jordanDecomposition_iff (D.r.toHomUnits w) _ (u ^ m)).2
    ⟨hss, (isUnipotent_unipotentPart _).zpow m, huw.symm.mul_left (.inv_left (.refl _)),
      (inv_mul_cancel_right _ _).symm⟩)).symm

/-- An element of degree zero acts semisimply. -/
theorem unipotentPart_r_eq_one_of_mem_ker {w : W} (hw : w ∈ deg.ker) :
    unipotentPart (D.r.toHomUnits w) = 1 := by
  obtain ⟨Φ, hΦ⟩ := deg.exists_range_eq_zpowers
  rw [D.unipotentPart_r_of_deg_eq_zpow hI hΦ (m := 0) (by simpa using hw), zpow_zero]

/-- The unipotent factors of the Weil action are multiplicative. -/
theorem unipotentPart_r_mul (w w' : W) :
    unipotentPart (D.r.toHomUnits (w * w')) =
      unipotentPart (D.r.toHomUnits w) * unipotentPart (D.r.toHomUnits w') := by
  obtain ⟨Φ, hΦ⟩ := deg.exists_range_eq_zpowers
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hΦ ▸ ⟨w, rfl⟩ : deg w ∈ Subgroup.zpowers (deg Φ))
  obtain ⟨m', hm'⟩ :=
    Subgroup.mem_zpowers_iff.1 (hΦ ▸ ⟨w', rfl⟩ : deg w' ∈ Subgroup.zpowers (deg Φ))
  rw [D.unipotentPart_r_of_deg_eq_zpow hI hΦ hm.symm,
    D.unipotentPart_r_of_deg_eq_zpow hI hΦ hm'.symm,
    D.unipotentPart_r_of_deg_eq_zpow hI hΦ (m := m + m') (by rw [map_mul, zpow_add, hm, hm']),
    zpow_add]

/-- The unipotent factor of the action of one element centralizes the Weil action. -/
theorem commute_unipotentPart_r (w w' : W) :
    Commute (unipotentPart (D.r.toHomUnits w)) (D.r.toHomUnits w') := by
  obtain ⟨Φ, hΦ⟩ := deg.exists_range_eq_zpowers
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hΦ ▸ ⟨w, rfl⟩ : deg w ∈ Subgroup.zpowers (deg Φ))
  rw [D.unipotentPart_r_of_deg_eq_zpow hI hΦ hm.symm]
  exact (D.commute_unipotentPart_r_of_range_eq_zpowers hI hΦ w').zpow_left m

end FiniteInertia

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

omit [CharZero E] in
/-- The semisimple factor of the action of a Weil element scales the monodromy as the action
does. -/
theorem semisimplePart_r_conj_N [PerfectField E]
    (D : WeilDeligneParameter E W V deg q) (w : W) :
    (semisimplePart (D.r.toHomUnits w) : Module.End E V) * D.N *
        ((semisimplePart (D.r.toHomUnits w))⁻¹ : LinearMap.GeneralLinearGroup E V) =
      (q : E) ^ (deg w).toAdd • D.N := by
  set g := D.r.toHomUnits w with hg
  have hs : semisimplePart g = g * (unipotentPart g)⁻¹ :=
    eq_mul_inv_of_mul_eq (semisimplePart_mul_unipotentPart _)
  have hN : ((unipotentPart g)⁻¹ : LinearMap.GeneralLinearGroup E V) * D.N *
      (unipotentPart g : Module.End E V) = D.N := by
    rw [mul_assoc, ← (D.commute_unipotentPart_N w).eq, Units.inv_mul_cancel_left]
  have hr : (g : Module.End E V) * D.N * (g⁻¹ : LinearMap.GeneralLinearGroup E V) =
      (q : E) ^ (deg w).toAdd • D.N := by
    rw [← D.conj_N w, hg, ← map_inv, MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits]
  rw [hs, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, ← hr]
  conv_rhs => rw [← hN]
  simp only [mul_assoc]

end TauCeti.WeilDeligneParameter
