/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.BundleMap
public import TauCeti.Topology.VectorBundle.FiberCast

/-!
# Isometric bundle isomorphisms covering a homeomorphism

Let `E → M` and `E' → N` be vector bundles with normed fibres, `φ : M ≃ₜ N` a homeomorphism of the
bases and `A x : E x ≃ₗᵢ[𝕜] E' (φ x)` a family of linear isometric equivalences. To transport a
section `s` of `E` to the section `y ↦ A (φ⁻¹ y) (s (φ⁻¹ y))` of `E'`, the map `A (φ⁻¹ y)` has to be
read as a map to the fibre `E' y`, while its values lie in the fibre over `φ (φ⁻¹ y)`. This is
`TauCeti.bundleIsoFiber φ A y : E (φ⁻¹ y) ≃ₗᵢ[𝕜] E' y`. On sections, no identification of fibres is
left at the points `φ x`: the transported section has the value `A x (s x)` there
(`TauCeti.bundleIsoFiber_apply_section`).

The family `A` is a bundle isomorphism when it consists of the restrictions to the fibres of a
homeomorphism `Φ` of the total spaces. In that case both `TauCeti.bundleIsoFiber φ A`, covering
`φ⁻¹`, and the family of the inverses `(A x)⁻¹`, covering `φ`, are bundle maps continuous in charts.

## Main definitions

* `TauCeti.bundleIsoFiber`: the isometric equivalence `E (φ⁻¹ y) ≃ₗᵢ[𝕜] E' y` given by `A (φ⁻¹ y)`.

## Main results

* `TauCeti.bundleIsoFiber_apply`, `TauCeti.bundleIsoFiber_symm_apply`: the values of
  `TauCeti.bundleIsoFiber` and of its inverse.
* `TauCeti.isContinuousBundleMap_bundleIsoFiber`,
  `TauCeti.isContinuousBundleMap_linearIsometryEquiv_symm_of_homeomorph`: continuity in charts of
  the fibre maps of a bundle isomorphism and of their inverses.
-/

public section

noncomputable section

open Bundle

namespace TauCeti

variable {𝕜 M N F F' : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace M] [TopologicalSpace N]
  {E : M → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  {E' : N → Type*} [∀ y, NormedAddCommGroup (E' y)] [∀ y, NormedSpace 𝕜 (E' y)]
  (φ : M ≃ₜ N) (A : ∀ x, E x ≃ₗᵢ[𝕜] E' (φ x))

/-- The fibre map `A (φ⁻¹ y)` of a family of isometric equivalences `A x : E x ≃ₗᵢ[𝕜] E' (φ x)`
covering a homeomorphism `φ`, as an isometric equivalence onto the fibre over `y`. -/
def bundleIsoFiber (y : N) : E (φ.symm y) ≃ₗᵢ[𝕜] E' y :=
  (A (φ.symm y)).trans (fiberCastₗᵢ (φ.apply_symm_apply y))

/-- `TauCeti.bundleIsoFiber φ A y` is `A (φ⁻¹ y)`, followed by the identification of the fibre over
`φ (φ⁻¹ y)` with the fibre over `y`. -/
theorem bundleIsoFiber_apply (y : N) (v : E (φ.symm y)) :
    bundleIsoFiber φ A y v = fiberCast (R := 𝕜) (φ.apply_symm_apply y) (A (φ.symm y) v) := by
  rw [bundleIsoFiber, LinearIsometryEquiv.trans_apply, coe_fiberCastₗᵢ]

/-- Over the point `φ x`, the transport of a section `s` along `A` has the value `A x (s x)`. -/
theorem bundleIsoFiber_apply_section (s : ∀ x, E x) (x : M) :
    bundleIsoFiber φ A (φ x) (s (φ.symm (φ x))) = A x (s x) :=
  (bundleIsoFiber_apply φ A (φ x) _).trans
    (fiberCast_apply_section_comp (R := 𝕜) (E := E') (f := φ) (φ.symm_apply_apply x) _
      fun x ↦ A x (s x))

/-- Transporting a section of `E'` along the inverses of the maps `A x` and then along `A` gives it
back. -/
theorem bundleIsoFiber_apply_symm_section (t : ∀ y, E' y) (y : N) :
    bundleIsoFiber φ A y ((A (φ.symm y)).symm (t (φ (φ.symm y)))) = t y := by
  rw [bundleIsoFiber_apply, LinearIsometryEquiv.apply_symm_apply, fiberCast_apply_section]

/-- The inverse of `TauCeti.bundleIsoFiber φ A y` is the identification of the fibre over `y` with
the fibre over `φ (φ⁻¹ y)`, followed by the inverse of `A (φ⁻¹ y)`. -/
theorem bundleIsoFiber_symm_apply (y : N) (w : E' y) :
    (bundleIsoFiber φ A y).symm w =
      (A (φ.symm y)).symm (fiberCast (R := 𝕜) (φ.apply_symm_apply y).symm w) := by
  rw [bundleIsoFiber, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    fiberCastₗᵢ_symm, coe_fiberCastₗᵢ]

/-- The inverse of `TauCeti.bundleIsoFiber φ A y` sends the value at `y` of a section `t` of `E'` to
the value at `φ⁻¹ y` of the section `x ↦ (A x)⁻¹ (t (φ x))`. -/
theorem bundleIsoFiber_symm_apply_section (t : ∀ y, E' y) (y : N) :
    (bundleIsoFiber φ A y).symm (t y) = (A (φ.symm y)).symm (t (φ (φ.symm y))) := by
  rw [bundleIsoFiber_symm_apply, fiberCast_apply_section]

variable {φ A}

/-- If the maps `A x` are the restrictions to the fibres of a map `Φ` of total spaces, then so are
the maps `TauCeti.bundleIsoFiber φ A y`. -/
theorem apply_totalSpaceMk_eq_bundleIsoFiber {Φ : TotalSpace F E → TotalSpace F' E'}
    (hΦ : ∀ x v, Φ ⟨x, v⟩ = ⟨φ x, A x v⟩) (y : N) (v : E (φ.symm y)) :
    Φ ⟨φ.symm y, v⟩ = ⟨y, bundleIsoFiber φ A y v⟩ := by
  rw [hΦ, bundleIsoFiber_apply]
  exact (mk_fiberCast (R := 𝕜) (F := F') (φ.apply_symm_apply y) (A (φ.symm y) v)).symm

section Homeomorph

variable [TopologicalSpace (TotalSpace F E)] [TopologicalSpace (TotalSpace F' E')]
  {Φ : TotalSpace F E ≃ₜ TotalSpace F' E'} (hΦ : ∀ x v, Φ ⟨x, v⟩ = ⟨φ x, A x v⟩)

include hΦ

/-- If the maps `A x` are the restrictions to the fibres of a homeomorphism `Φ` of total spaces,
then their inverses are the restrictions of the inverse of `Φ`. -/
theorem symm_apply_totalSpaceMk_eq_linearIsometryEquiv_symm (x : M) (w : E' (φ x)) :
    Φ.symm ⟨φ x, w⟩ = ⟨x, (A x).symm w⟩ :=
  Φ.symm_apply_eq.2 <| by rw [hΦ, LinearIsometryEquiv.apply_symm_apply]

/-- If the maps `A x` are the restrictions to the fibres of a homeomorphism `Φ` of total spaces,
then the inverse of `Φ` restricts to the inverses of the maps `TauCeti.bundleIsoFiber φ A y`. -/
theorem symm_apply_totalSpaceMk_eq_bundleIsoFiber_symm (y : N) (w : E' y) :
    Φ.symm ⟨y, w⟩ = ⟨φ.symm y, (bundleIsoFiber φ A y).symm w⟩ :=
  Φ.symm_apply_eq.2 <| by
    rw [apply_totalSpaceMk_eq_bundleIsoFiber hΦ, LinearIsometryEquiv.apply_symm_apply]

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [FiberBundle F E] [VectorBundle 𝕜 F E] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']

/-- The fibre maps of an isometric bundle isomorphism covering `φ`, as a bundle map covering `φ⁻¹`,
are continuous in charts. -/
theorem isContinuousBundleMap_bundleIsoFiber :
    IsContinuousBundleMap 𝕜 F F' φ.symm
      fun y ↦ (bundleIsoFiber φ A y).toLinearIsometry.toContinuousLinearMap :=
  isContinuousBundleMap_of_continuous φ.symm.continuous Φ.continuous
    (apply_totalSpaceMk_eq_bundleIsoFiber hΦ)

/-- The inverses of the fibre maps of an isometric bundle isomorphism covering `φ` are a bundle map
covering `φ` which is continuous in charts. -/
theorem isContinuousBundleMap_linearIsometryEquiv_symm_of_homeomorph :
    IsContinuousBundleMap 𝕜 F' F φ
      fun x ↦ (A x).symm.toLinearIsometry.toContinuousLinearMap :=
  isContinuousBundleMap_of_continuous φ.continuous Φ.symm.continuous
    (symm_apply_totalSpaceMk_eq_linearIsometryEquiv_symm hΦ)

end Homeomorph

end TauCeti
