/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.StabilityFunction.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.DimensionVector

/-!
# Stability functions on finite-dimensional quiver representations

Let `Q` be a quiver with finitely many vertices and choose for every vertex `i` a complex number
`zᵢ` with `0 < arg zᵢ`. A finite-dimensional representation with dimension vector `d` has the charge
`∑ i, dᵢ zᵢ`, and this is a stability function: the representation is nonzero exactly when some `dᵢ`
is, and the complex numbers of positive argument are closed under addition.

## Main definitions

* `TauCeti.quiverRepStabilityFunction k Q z hz`: the stability function `M ↦ ∑ i, dᵢ zᵢ`.

## Main results

* `TauCeti.quiverRepStabilityFunction_centralCharge_of`: its value on a representation.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace TauCeti

universe u v w t

variable (k : Type u) (Q : Type v) [Field k] [Quiver.{w} Q] [Fintype Q]
  [EssentiallySmall.{t} (ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, t} k Q))]

/-- The charge `∑ i, dᵢ zᵢ` on `K₀`: the dimension vector (`TauCeti.quiverRepDimensionVectorK0`)
followed by the linear combination of the `zᵢ`. -/
private def quiverRepCharge (z : Q → ℂ) :
    AbelianK0.{t} (ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, t} k Q)) →+ ℂ :=
  (Fintype.linearCombination ℤ z).toAddMonoidHom.comp
    ((quiverRepDimensionVectorK0 k Q).comp ((ExactK0.ofLE.{t} fun S hS ↦
      (IsFinDim.exactStructure_conflation_iff.{u, v, w, t} k Q S).2
        ((ShortExact.shortExact_map_iff _).2 ((ExactStructure.abelian_conflation S).1 hS))).comp
      (AbelianK0.toExactK0.{t} _).toAddMonoidHom))

variable {k Q} in
private theorem quiverRepCharge_of (z : Q → ℂ)
    (M : ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, t} k Q)) :
    quiverRepCharge k Q z (AbelianK0.of M) = ∑ i, dimVector M.obj i * z i := by
  simp [quiverRepCharge, Fintype.linearCombination_apply]

/-- **The stability function `Z(M) = ∑ i, dᵢ zᵢ`** on the finite-dimensional representations `M` of
a quiver with finitely many vertices, where `d` is the dimension vector of `M` and every `zᵢ` has
positive argument. -/
def quiverRepStabilityFunction (z : Q → ℂ) (hz : ∀ i, 0 < (z i).arg) :
    StabilityFunction.{t} (ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, t} k Q)) where
  centralCharge := quiverRepCharge k Q z
  arg_pos M hM := by
    classical
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (mt IsFinDim.isZero_iff_dimVector_eq_zero.2 hM)
    -- only the vertices at which `M` does not vanish contribute, and there is one
    rw [quiverRepCharge_of, ← Finset.sum_filter_of_ne (p := fun i ↦ dimVector M.obj i ≠ 0)
      fun i _ h h0 ↦ h (by rw [h0, Nat.cast_zero, zero_mul])]
    refine Finset.sum_induction_nonempty _ (fun x : ℂ ↦ 0 < x.arg)
      (fun _ _ ↦ Complex.arg_add_pos) ⟨i, by simpa using hi⟩ fun j hj ↦ ?_
    rw [Complex.arg_natCast_mul (Finset.mem_filter.1 hj).2]
    exact hz j

variable {k Q}

/-- The charge of a representation with dimension vector `d` is `∑ i, dᵢ zᵢ`. -/
@[simp]
theorem quiverRepStabilityFunction_centralCharge_of (z : Q → ℂ) (hz : ∀ i, 0 < (z i).arg)
    (M : ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, t} k Q)) :
    (quiverRepStabilityFunction k Q z hz).centralCharge (AbelianK0.of M) =
      ∑ i, dimVector M.obj i * z i :=
  quiverRepCharge_of z M

end TauCeti
