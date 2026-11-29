/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.BinaryDihedral
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary
import TauCeti.Analysis.Matrix.UnitaryGroup.TwistedCommutator
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Center

/-!
# Genus-one twisted `SU(r)` relation set and rank-two checks

Let `ζ : ℂ` be a primitive `r`-th root of unity. At genus one, the twisted relation
`⁅A, B⁆ = ζ • 1` in `SU(r)` is equivalent to the Weyl commutation relation `A * B = ζ • (B * A)`
(`Matrix.coe_commutatorElement_eq_smul_one_iff`). By
`TauCeti.Analysis.Matrix.UnitaryGroup.TwistedCommutator`, this relation admits a solution in
`SU(r)` (`Matrix.exists_coe_commutatorElement_eq_smul_one`), and any two solutions in `SU(r)` are
simultaneously `SU(r)`-conjugate (`Matrix.exists_conj_eq_of_coe_commutatorElement_eq_smul_one`).

Consequently, `TauCeti.relationSet r ζ 1` is nonempty (`TauCeti.nonempty_relationSet_genus_one`),
simultaneous conjugation by `SU(r)` and `PSU(r)` acts pretransitively on `relationSet r ζ 1`
(`TauCeti.isPretransitive_conjAct_relationSet_genus_one`,
`TauCeti.isPretransitive_psu_relationSet_genus_one`), and `TauCeti.relationSet r ζ g` is nonempty
for every positive genus `g ≥ 1` (`TauCeti.nonempty_relationSet_of_pos`). For the resulting
single-point moduli space and orbit homeomorphism `PSU(r) ≃ₜ relationSet r ζ 1`, see
`TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.GenusOne`.

This module also verifies concrete rank-two witnesses:
* at the coprime parameter `r = 2, ζ = -1`, the quaternion-group generators
  `(TauCeti.SU2.binaryDihedralRotation 2, TauCeti.SU2.weylElement⁻¹)` lie in
  `relationSet 2 (-1) 1` (`TauCeti.binaryDihedralRotation_two_weylElement_inv_mem_relationSet`);
* at the non-coprime parameter `r = 2, ζ = 1`, `SU(2)`-conjugation on `relationSet 2 1 g` admits
  non-central stabilizers (`TauCeti.exists_notMem_center_conjAct_smul_eq_self_relationSet_two_one`).

## Main results

* `TauCeti.nonempty_relationSet_genus_one`: nonemptiness of `relationSet r ζ 1` for primitive `ζ`.
* `TauCeti.isPretransitive_conjAct_relationSet_genus_one` and
  `TauCeti.isPretransitive_psu_relationSet_genus_one`: pretransitivity of the `SU(r)` and `PSU(r)`
  conjugation actions on `relationSet r ζ 1`.
* `TauCeti.nonempty_relationSet_of_pos`: nonemptiness of `relationSet r ζ g` for `g ≥ 1`.
* `TauCeti.binaryDihedralRotation_two_weylElement_inv_mem_relationSet` and
  `TauCeti.exists_notMem_center_conjAct_smul_eq_self_relationSet_two_one`: concrete rank-two
  witnesses at `ζ = -1` and `ζ = 1`.
-/

public section

open Matrix Matrix.specialUnitaryGroup
open scoped commutatorElement

namespace TauCeti

/-- For every primitive `r`-th root of unity `ζ`, the genus-one twisted relation set
`relationSet r ζ 1` is nonempty. -/
theorem nonempty_relationSet_genus_one (r : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r) :
    Nonempty (relationSet r ζ 1) := by
  obtain ⟨A, B, hAB⟩ :=
    Matrix.exists_coe_commutatorElement_eq_smul_one (n := Fin r) (by simpa using hζ)
  exact ⟨⟨fun _ => (A, B), by simpa [mem_relationSet_one_iff] using hAB⟩⟩

/-- At genus one, for a primitive `r`-th root of unity `ζ`, simultaneous conjugation by `SU(r)`
acts pretransitively on `relationSet r ζ 1`. -/
theorem isPretransitive_conjAct_relationSet_genus_one {r : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) :
    MulAction.IsPretransitive (ConjAct (Matrix.specialUnitaryGroup (Fin r) ℂ))
      (relationSet r ζ 1) := by
  refine ⟨fun y z => ?_⟩
  obtain ⟨g, hg₁, hg₂⟩ := Matrix.exists_conj_eq_of_coe_commutatorElement_eq_smul_one
    (by simpa using hζ) (mem_relationSet_one_iff.mp y.property)
    (mem_relationSet_one_iff.mp z.property)
  refine ⟨ConjAct.toConjAct g, Subtype.ext <| funext fun j => ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simpa [ConjAct.smul_def, mul_assoc] using Prod.ext hg₁ hg₂

/-- At genus one, for a primitive `r`-th root of unity `ζ`, the `PSU(r)` action on
`relationSet r ζ 1` is pretransitive. -/
theorem isPretransitive_psu_relationSet_genus_one {r : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) :
    MulAction.IsPretransitive (toPSL : Matrix.specialUnitaryGroup (Fin r) ℂ →*
      ProjectiveSpecialLinearGroup (Fin r) ℂ).range (relationSet r ζ 1) := by
  have := isPretransitive_conjAct_relationSet_genus_one hζ
  refine ⟨fun x y => ?_⟩
  obtain ⟨u, hu⟩ :=
    MulAction.exists_smul_eq (ConjAct (Matrix.specialUnitaryGroup (Fin r) ℂ)) x y
  exact ⟨toPSL.rangeRestrict (ConjAct.ofConjAct u), by
    simpa [toPSL_rangeRestrict_smul_relationSet] using hu⟩

/-- For every positive genus `g ≥ 1` and primitive `r`-th root of unity `ζ`, the twisted relation
set `relationSet r ζ g` is nonempty. -/
theorem nonempty_relationSet_of_pos (r : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r)
    (g : ℕ) (hg : 1 ≤ g) : Nonempty (relationSet r ζ g) := by
  obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le' hg
  obtain ⟨⟨x₁, hx₁⟩⟩ := nonempty_relationSet_genus_one r ζ hζ
  let tuple : Fin (g' + 1) →
      Matrix.specialUnitaryGroup (Fin r) ℂ × Matrix.specialUnitaryGroup (Fin r) ℂ :=
    Fin.cons (x₁ 0) (fun _ : Fin g' => (1, 1))
  refine ⟨⟨tuple, ?_⟩⟩
  rw [mem_relationSet, commutatorProduct_apply]
  have hprod : (List.ofFn fun j : Fin (g' + 1) => ⁅(tuple j).1, (tuple j).2⁆).prod =
      ⁅(x₁ 0).1, (x₁ 0).2⁆ := by
    rw [List.ofFn_succ, List.prod_cons]
    simp [tuple, List.ofFn_const]
  rw [hprod]
  exact mem_relationSet_one_iff.mp hx₁

/-- At the coprime rank-two parameter `r = 2`, `ζ = -1`, `g = 1`, the concrete quaternion-group
generators `(TauCeti.SU2.binaryDihedralRotation 2, TauCeti.SU2.weylElement⁻¹)` solve
`⁅A, B⁆ = (-1 : ℂ) • 1` and hence lie in `relationSet 2 (-1) 1`. -/
theorem binaryDihedralRotation_two_weylElement_inv_mem_relationSet :
    (fun _ : Fin 1 =>
        (TauCeti.SU2.binaryDihedralRotation 2, TauCeti.SU2.weylElement⁻¹)) ∈
      relationSet 2 (-1) 1 := by
  rw [mem_relationSet_one_iff]
  have hconj :
      TauCeti.SU2.weylElement⁻¹ * ((TauCeti.SU2.binaryDihedralRotation 2)⁻¹ *
          TauCeti.SU2.weylElement) =
        TauCeti.SU2.binaryDihedralRotation 2 := by
    simpa [mul_assoc] using
      congrArg Inv.inv (TauCeti.SU2.weylElement_inv_conj_binaryDihedralRotation 2)
  have hcomm :
      ⁅TauCeti.SU2.binaryDihedralRotation 2, TauCeti.SU2.weylElement⁻¹⁆ =
        TauCeti.SU2.binaryDihedralRotation 2 ^ 2 := by
    simp [commutatorElement_def, mul_assoc, hconj, sq]
  rw [hcomm, TauCeti.SU2.coe_binaryDihedralRotation_pow_self]
  simp

/-- At the non-coprime parameter `r = 2`, `ζ = 1`, the simultaneous `SU(2)`-conjugation action on
`relationSet 2 1 g` admits non-central stabilizers (for example
`TauCeti.SU2.binaryDihedralRotation 2` fixes the trivial tuple `1`). -/
theorem exists_notMem_center_conjAct_smul_eq_self_relationSet_two_one (g : ℕ) :
    ∃ (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) (x : relationSet 2 1 g),
      u ∉ Subgroup.center (Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ConjAct.toConjAct u • x = x := by
  refine ⟨TauCeti.SU2.binaryDihedralRotation 2, ⟨1, one_mem_relationSet 2 g⟩, ?_,
    Subtype.ext (smul_one _)⟩
  rw [Matrix.specialUnitaryGroup.mem_center_iff]
  rintro ⟨c, hc, hscal⟩
  refine TauCeti.SU2.binaryDihedralRotation_pow_self_ne_one 2 ?_
  apply Subtype.ext
  have hc2 : c * c = 1 := by simpa [sq] using hc
  simp [sq, Submonoid.coe_mul, ← hscal, hc2]

end TauCeti
