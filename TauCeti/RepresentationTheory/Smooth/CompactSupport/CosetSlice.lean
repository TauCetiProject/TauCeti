/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.ContinuousMap.CocompactMap
public import TauCeti.Topology.LocallyConstant.CompactSupport.Comap

/-!
# Restricting test functions to the cosets of a closed subgroup

Let `H` be a closed subgroup of a topological group `G` and let `f : G → M` be a locally constant
function with compact support. For `g : G` the function `h ↦ f(g h)` on `H`, the restriction of `f`
to the coset `g H`, is again locally constant with compact support. It depends locally constantly
on `g`, since left translation is a smooth representation on the test functions.

## Main definitions

* `LocallyConstant.compactlySupported.cosetSlice`: the linear map `f ↦ (h ↦ f(g h))` from test
  functions on `G` to test functions on `H`.

## Main results

* `LocallyConstant.compactlySupported.cosetSlice_mul_coe`,
  `LocallyConstant.compactlySupported.cosetSlice_compactlySupportedRep`: the compatibility with
  translation by `H` and by `G`.
* `LocallyConstant.compactlySupported.isLocallyConstant_cosetSlice`: the restriction of `f` to `g H`
  depends locally constantly on `g`.
* `LocallyConstant.compactlySupported.cosetSlice_eq_zero`: the restriction to a coset that does not
  meet the support is zero.
-/

public section

open Function Set TauCeti

namespace LocallyConstant.compactlySupported

variable {A G M : Type*} [Semiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid M] [Module A M] {H : Subgroup G} [hH : IsClosed (H : Set G)]

variable (A M H) in
/-- **Restriction of test functions to the coset** `g H` of a closed subgroup, read on `H`: the
linear map `f ↦ (h ↦ f(g h))`. -/
noncomputable def cosetSlice (g : G) : compactlySupported A G M →ₗ[A] compactlySupported A H M :=
  comapₗ A M (H.mulLeftCocompactMap hH g)

@[simp]
theorem cosetSlice_apply (g : G) (f : compactlySupported A G M) (h : H) :
    (cosetSlice A M H g f : LocallyConstant H M) h = (f : LocallyConstant G M) (g * h) := by
  rw [cosetSlice, comapₗ_apply, Subgroup.mulLeftCocompactMap_apply]

/-- Moving the base point of the coset `g H` to `g h` translates the slice by `h⁻¹`. -/
theorem cosetSlice_mul_coe (g : G) (h : H) (f : compactlySupported A G M) :
    cosetSlice A M H (g * h) f = compactlySupportedRep A H H M h⁻¹ (cosetSlice A M H g f) := by
  ext x
  simp [mul_assoc]

/-- The slices of a left translate are the slices along the translated cosets. -/
@[simp]
theorem cosetSlice_compactlySupportedRep (x g : G) (f : compactlySupported A G M) :
    cosetSlice A M H g (compactlySupportedRep A G G M x f) = cosetSlice A M H (x⁻¹ * g) f := by
  ext h
  simp [mul_assoc]

/-- The slice of a test function along `g H` depends locally constantly on `g`. -/
theorem isLocallyConstant_cosetSlice (f : compactlySupported A G M) :
    IsLocallyConstant fun g ↦ cosetSlice A M H g f := by
  simpa [Function.comp_def] using
    (((compactlySupportedRep A G G M).isLocallyConstant_orbit f).comp_continuous
      continuous_inv).comp (cosetSlice A M H 1)

/-- The slice of `f` along a coset that does not meet the support of `f` is zero. -/
theorem cosetSlice_eq_zero {g : G} {f : compactlySupported A G M}
    (hg : (g : G ⧸ H) ∉ ((↑) : G → G ⧸ H) '' support (f : LocallyConstant G M)) :
    cosetSlice A M H g f = 0 := by
  ext h
  rw [cosetSlice_apply]
  by_contra hne
  exact hg ⟨g * h, hne, QuotientGroup.mk_mul_of_mem g h.property⟩

end LocallyConstant.compactlySupported
