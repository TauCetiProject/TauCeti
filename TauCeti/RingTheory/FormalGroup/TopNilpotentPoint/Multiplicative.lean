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
For the topology defined by a radical ideal `I`, `FormalGroup.TopNilpotentPoint.onePlusEquiv`
identifies this law with multiplication of the units congruent to `1` modulo `I`.
-/

public section

namespace FormalGroup.TopNilpotentPoint

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
  [IsTopologicalRing A] [IsLinearTopology A A]

/-- Evaluating the multiplicative formal group law gives `x + y + xy`. -/
@[simp]
theorem val_add_multiplicative (x y : (𝔾ₘ (R := R)).TopNilpotentPoint A) :
    (x + y).val = x.val + y.val + x.val * y.val := by
  let _ : UniformSpace R := ⊥
  have ha : MvPowerSeries.HasEval (![x.val, y.val] : Fin 2 → A) :=
    MvPowerSeries.hasEval_finTwo x.hasEval y.hasEval
  rw [val_add_eq_eval₂, 𝔾ₘ_toPowerSeries,
    ← MvPowerSeries.coe_eval₂Hom continuous_of_discreteTopology ha]
  simp only [map_add, map_mul, MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- For a radical ideal `I` defining the topology, translation by `1` identifies the
multiplicative formal group points with the kernel of reduction on units modulo `I`.
In particular, this applies to the maximal ideal of a complete local ring. -/
noncomputable def onePlusEquiv {I : Ideal A} (hI : IsAdic I) (hIrad : I.IsRadical) :
    Multiplicative ((𝔾ₘ (R := R)).TopNilpotentPoint A) ≃*
      (Units.map (Ideal.Quotient.mk I : A →* A ⧸ I)).ker :=
  let onePlus : Multiplicative ((𝔾ₘ (R := R)).TopNilpotentPoint A) →* A :=
    { toFun := fun x ↦ 1 + x.toAdd.val
      map_one' := _root_.add_zero 1
      map_mul' := fun x y ↦ calc
        1 + (x.toAdd + y.toAdd).val = 1 + (x.toAdd.val + y.toAdd.val + x.toAdd.val * y.toAdd.val) :=
          congrArg (1 + ·) (val_add_multiplicative x.toAdd y.toAdd)
        _ = (1 + x.toAdd.val) * (1 + y.toAdd.val) := by ring }
  let f := onePlus.toHomUnits.codRestrict (Units.map (Ideal.Quotient.mk I : A →* A ⧸ I)).ker
    fun x ↦ by
      apply MonoidHom.mem_ker.mpr
      apply Units.ext
      have hx : x.toAdd.val ∈ I.radical :=
        hI.isTopologicallyNilpotent_iff_mem_radical.mp x.toAdd.hasEval
      rw [hIrad.radical] at hx
      apply (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr
      rw [MonoidHom.coe_toHomUnits]
      exact (add_sub_cancel_left 1 x.toAdd.val).symm ▸ hx
  { toFun := f
    invFun := fun u ↦ Multiplicative.ofAdd ⟨(u.val : A) - 1, by
      have hu : Units.map (Ideal.Quotient.mk I : A →* A ⧸ I) u.val = 1 :=
        MonoidHom.mem_ker.mp u.property
      have hred : Ideal.Quotient.mk I (u.val : A) = 1 :=
        congrArg (fun v : (A ⧸ I)ˣ ↦ (v : A ⧸ I)) hu
      exact hI.isTopologicallyNilpotent_of_mem ((Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp hred)⟩
    left_inv := fun x ↦
      Multiplicative.toAdd.injective (TopNilpotentPoint.ext (add_sub_cancel_left 1 x.toAdd.val))
    right_inv := fun u ↦ Subtype.ext (Units.ext (calc
      1 + ((u.val : A) - 1) = ((u.val : A) - 1) + 1 := add_comm _ _
      _ = (u.val : A) := sub_add_cancel _ _))
    map_mul' := f.map_mul }

/-- The unit corresponding to a multiplicative formal group point `x` has value `1 + x`. -/
@[simp]
theorem onePlusEquiv_apply_coe {I : Ideal A} (hI : IsAdic I) (hIrad : I.IsRadical)
    (x : Multiplicative ((𝔾ₘ (R := R)).TopNilpotentPoint A)) :
    ((onePlusEquiv hI hIrad x).val : A) = 1 + x.toAdd.val := by rfl

/-- The point corresponding to a principal unit `u` has coordinate `u - 1`. -/
@[simp]
theorem onePlusEquiv_symm_apply_val {I : Ideal A} (hI : IsAdic I) (hIrad : I.IsRadical)
    (u : (Units.map (Ideal.Quotient.mk I : A →* A ⧸ I)).ker) :
    ((onePlusEquiv (R := R) hI hIrad).symm u).toAdd.val = (u.val : A) - 1 := by rfl

end FormalGroup.TopNilpotentPoint
