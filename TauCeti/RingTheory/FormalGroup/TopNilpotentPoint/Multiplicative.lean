/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.TopNilpotentPoint.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic

/-!
# Points of the multiplicative formal group

Using `FormalGroup.TopNilpotentPoint.val_add_eq_eval₂`, evaluation gives the law
`x + y + xy` on topologically nilpotent coordinates.
For the `I`-adic topology, `FormalGroup.TopNilpotentPoint.multiplicativeFormalGroupPointEquiv`
identifies this law with multiplication of the units congruent to `1` modulo `I.radical`,
using `IsAdic.isTopologicallyNilpotent_sub_one_iff`.
-/

public section

namespace FormalGroup.TopNilpotentPoint

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
  [IsTopologicalRing A] [IsLinearTopology A A]

/-- Evaluating the multiplicative formal group law gives `x + y + xy`. -/
@[simp]
theorem val_add_𝔾ₘ (x y : (𝔾ₘ (R := R)).TopNilpotentPoint A) :
    (x + y).val = x.val + y.val + x.val * y.val := by
  let _ : UniformSpace R := ⊥
  have ha : MvPowerSeries.HasEval (![x.val, y.val] : Fin 2 → A) :=
    MvPowerSeries.hasEval_finTwo x.hasEval y.hasEval
  rw [val_add_eq_eval₂, 𝔾ₘ_toPowerSeries,
    ← MvPowerSeries.coe_eval₂Hom continuous_of_discreteTopology ha]
  simp only [map_add, map_mul, MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- With the `I`-adic topology, translation by `1` identifies multiplicative formal group
points with the kernel of reduction on units modulo `I.radical`. -/
noncomputable def multiplicativeFormalGroupPointEquiv {I : Ideal A} (hI : IsAdic I) :
    Multiplicative ((𝔾ₘ (R := R)).TopNilpotentPoint A) ≃*
      (Units.map (Ideal.Quotient.mk I.radical : A →* A ⧸ I.radical)).ker :=
  let onePlus : Multiplicative ((𝔾ₘ (R := R)).TopNilpotentPoint A) →* A :=
    { toFun := fun x ↦ 1 + x.toAdd.val
      map_one' := by simp only [toAdd_one, val_zero, _root_.add_zero]
      map_mul' := fun x y ↦ calc
        1 + (x.toAdd + y.toAdd).val = 1 + (x.toAdd.val + y.toAdd.val + x.toAdd.val * y.toAdd.val) :=
          congrArg (1 + ·) (val_add_𝔾ₘ x.toAdd y.toAdd)
        _ = (1 + x.toAdd.val) * (1 + y.toAdd.val) := by ring }
  let f := onePlus.toHomUnits.codRestrict _ fun x ↦ by
      apply (hI.isTopologicallyNilpotent_sub_one_iff _).mp
      rw [MonoidHom.coe_toHomUnits]
      have hx : IsTopologicallyNilpotent ((1 + x.toAdd.val) - 1) := by
        simpa only [add_sub_cancel_left] using x.toAdd.hasEval
      exact hx
  have hf (x : Multiplicative ((𝔾ₘ (R := R)).TopNilpotentPoint A)) :
      ((f x).val : A) = 1 + x.toAdd.val := by
    have hx : (onePlus.toHomUnits x : A) = 1 + x.toAdd.val := onePlus.coe_toHomUnits x
    simpa only [f, MonoidHom.codRestrict_apply] using hx
  { toFun := f
    invFun := fun u ↦ Multiplicative.ofAdd
      ⟨(u.val : A) - 1, (hI.isTopologicallyNilpotent_sub_one_iff _).mpr u.property⟩
    left_inv := fun x ↦ Multiplicative.toAdd.injective (TopNilpotentPoint.ext
      ((congrArg (· - 1) (hf x)).trans (add_sub_cancel_left 1 x.toAdd.val)))
    right_inv := fun u ↦ Subtype.ext (Units.ext
      ((hf _).trans (add_sub_cancel 1 (u.val : A))))
    map_mul' := f.map_mul }

/-- The unit corresponding to a multiplicative formal group point `x` has value `1 + x`,
by definition of `multiplicativeFormalGroupPointEquiv`. -/
@[simp]
theorem multiplicativeFormalGroupPointEquiv_apply_coe {I : Ideal A} (hI : IsAdic I)
    (x : Multiplicative ((𝔾ₘ (R := R)).TopNilpotentPoint A)) :
    ((multiplicativeFormalGroupPointEquiv hI x).val : A) = 1 + x.toAdd.val := by rfl

/-- The point corresponding to a principal unit `u` has coordinate `u - 1`,
by definition of the inverse of `multiplicativeFormalGroupPointEquiv`. -/
@[simp]
theorem multiplicativeFormalGroupPointEquiv_symm_apply_val {I : Ideal A} (hI : IsAdic I)
    (u : (Units.map (Ideal.Quotient.mk I.radical : A →* A ⧸ I.radical)).ker) :
    ((multiplicativeFormalGroupPointEquiv (R := R) hI).symm u).toAdd.val = (u.val : A) - 1 := by rfl

end FormalGroup.TopNilpotentPoint
