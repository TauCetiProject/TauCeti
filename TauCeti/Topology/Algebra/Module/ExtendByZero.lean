/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import TauCeti.Topology.Constructions.Pi

/-!
# Continuous linear extension of coordinate functions by zero

Mathlib's `Function.ExtendByZero.linearMap` is continuous for the product topologies of
module-valued coordinates: each output coordinate is either a fixed input coordinate or zero.
No finiteness assumption on the coordinate types is needed. For an injective index map, Mathlib's
coordinate restriction `Pi.compRightL` recovers the original function, including when the target
has unused coordinates.

This construction lets affine coordinate formulas pass to enlarged vertex sets of
simplicial complexes. It uses Mathlib's existing extension by zero rather than choosing
a different extension on unused coordinates.

For dependent functions on finite sets, `Finset.extendByZero₂ t` extends a function on `s` by zero
to `t`; `Finset.extendByZero₂L` bundles it as a continuous linear map. The restriction
`Finset.restrict₂` along `s ⊆ t` is bundled as `Finset.restrict₂L`, Mathlib's `Pi.compRightL`
along the inclusion.
-/

public section

namespace Function.ExtendByZero

section Module

variable {ι κ : Type*} (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [TopologicalSpace M] (e : ι → κ)

/-- Mathlib's `Function.ExtendByZero.linearMap` is continuous for the product topologies. -/
@[fun_prop]
theorem continuous_linearMap : Continuous (linearMap R M e) := by
  classical
  refine continuous_pi fun j ↦ ?_
  by_cases hj : ∃ i, e i = j
  · simpa only [linearMap_apply, Function.extend_def, dite_eq_left hj] using continuous_apply _
  · simpa only [linearMap_apply, Function.extend_apply' _ _ _ hj] using continuous_const

end Module

variable {ι κ : Type*}

section Extension

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
  [TopologicalSpace M] (e : ι → κ)

/-- Extension by zero as a continuous linear map between product spaces of module-valued
coordinates. No compatibility of the topology with the module operations is required. -/
noncomputable def continuousLinearMap : (ι → M) →L[R] (κ → M) :=
  { linearMap R M e with
    cont := continuous_linearMap R e }

/-- The continuous linear extension uses `Function.extend` with zero outside the image. -/
@[simp]
theorem continuousLinearMap_apply (x : ι → M) :
    continuousLinearMap R M e x = Function.extend e x 0 := (rfl)

/-- The underlying linear map of the continuous extension by zero is Mathlib's
`Function.ExtendByZero.linearMap`. -/
@[simp, norm_cast]
theorem toLinearMap_continuousLinearMap :
    (continuousLinearMap R M e : (ι → M) →ₗ[R] (κ → M)) = linearMap R M e := (rfl)

/-- Mathlib's coordinate restriction `Pi.compRightL` recovers every function extended by zero
along an injective index map. -/
theorem leftInverse_compRightL_continuousLinearMap (he : Function.Injective e) :
    Function.LeftInverse (Pi.compRightL R (fun _ : κ ↦ M) e) (continuousLinearMap R M e) := by
  intro x
  ext i
  simp [he]

end Extension

end Function.ExtendByZero

namespace Finset

section Restrict

variable {ι : Type*} (R : Type*) {M : ι → Type*} [Semiring R] [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)] [∀ i, TopologicalSpace (M i)] {s t : Finset ι}

/-- `Finset.restrict₂ h`, the restriction of dependent functions on `t` to `s ⊆ t`, as a
continuous linear map between the product spaces: Mathlib's `Pi.compRightL` along the inclusion. -/
def restrict₂L (h : s ⊆ t) : (∀ i : t, M i) →L[R] (∀ i : s, M i) :=
  Pi.compRightL R (fun i : t ↦ M i) fun i : s ↦ ⟨i.val, h i.property⟩

/-- The continuous linear restriction is `Finset.restrict₂`. -/
@[simp]
theorem restrict₂L_apply (h : s ⊆ t) (f : ∀ i : t, M i) : restrict₂L R h f = restrict₂ h f :=
  (rfl)

end Restrict

variable {ι : Type*} [DecidableEq ι] (R : Type*) {M : ι → Type*} [Semiring R]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, TopologicalSpace (M i)]
  {s : Finset ι} (t : Finset ι)

/-- `Finset.extendByZero₂ t`, the extension by zero of dependent functions on `s` to `t`, as a
continuous linear map between the product spaces. -/
def extendByZero₂L : (∀ i : s, M i) →L[R] (∀ i : t, M i) where
  toFun := extendByZero₂ t
  map_add' f g := funext fun i ↦ by by_cases h : i.val ∈ s <;> simp [h]
  map_smul' c f := funext fun i ↦ by by_cases h : i.val ∈ s <;> simp [h]
  cont := continuous_extendByZero₂ t

/-- The continuous linear extension by zero is `Finset.extendByZero₂`. -/
@[simp]
theorem extendByZero₂L_apply (f : ∀ i : s, M i) : extendByZero₂L R t f = extendByZero₂ t f :=
  (rfl)

end Finset
