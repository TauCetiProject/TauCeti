/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Extending algebra maps along adic completion

For an ideal `I` of the coefficient ring `A`, an `A`-algebra map to an `I`-adically
complete algebra extends to the completion along the extended ideal. If `I` is finitely
generated, maps into a separated algebra are determined on the original algebra.
This also works for ring maps whose restrictions to the scalars preserve `I`.
-/

public section

namespace AdicCompletion

variable {A B D : Type*} [CommRing A] [CommRing B] [CommRing D] [Algebra A B] [Algebra A D]
  (I : Ideal A)

local notation "C" => AdicCompletion (I.map (algebraMap A B)) B

/-- Extension of an algebra map to the completion along the extended ideal. -/
noncomputable def liftAlgHomOfComplete [IsAdicComplete I D] (f : B →ₐ[A] D) : C →ₐ[A] D := by
  have := (IsAdicComplete.map_algebraMap_iff I D (S := D)).mpr inferInstance
  let g := liftOfComplete (I := I.map (algebraMap A B)) (J := I.map (algebraMap A D))
    (f : B →+* D) (by rw [Ideal.map_map, f.comp_algebraMap])
  refine { g with commutes' := fun a ↦ ?_ }
  change g (algebraMap A C a) = _
  rw [IsScalarTower.algebraMap_apply A B C]
  exact (liftOfComplete_algebraMap _ _ _).trans (f.commutes a)

/-- The extension agrees with the original map on the dense subalgebra. -/
@[simp]
theorem liftAlgHomOfComplete_algebraMap [IsAdicComplete I D] (f : B →ₐ[A] D) (b : B) :
    liftAlgHomOfComplete I f (algebraMap B C b) = f b := by
  have := (IsAdicComplete.map_algebraMap_iff I D (S := D)).mpr inferInstance
  exact liftOfComplete_algebraMap _ _ _

variable {I} [IsHausdorff I D]

/-- Two ring maps out of the completion agree if they agree on the original algebra and
both send the scalars in `I` into the extended ideal of the target. -/
theorem ringHom_ext_of_map_algebraMap (hfg : I.FG) {g h : C →+* D}
    (hg : ∀ a ∈ I, g (algebraMap A C a) ∈ I.map (algebraMap A D))
    (hh : ∀ a ∈ I, h (algebraMap A C a) ∈ I.map (algebraMap A D))
    (hcomp : g.comp (algebraMap B C) = h.comp (algebraMap B C)) : g = h := by
  have : IsHausdorff (I.map (algebraMap A D)) D :=
    IsHausdorff.map_algebraMap_iff.mpr inferInstance
  refine ringHom_ext (J := I.map (algebraMap A D)) (hfg.map _) ?_ ?_ hcomp
  · rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, Ideal.map_le_iff_le_comap]
    exact fun {a} ha ↦ hg a ha
  · rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, Ideal.map_le_iff_le_comap]
    exact fun {a} ha ↦ hh a ha

/-- Algebra maps out of the completion agree if they agree on the original algebra. -/
theorem algHom_ext (hfg : I.FG) {g h : C →ₐ[A] D}
    (he : ∀ b, g (algebraMap B C b) = h (algebraMap B C b)) : g = h := by
  have hle (f : C →ₐ[A] D) (a : A) (ha : a ∈ I) :
      f (algebraMap A C a) ∈ I.map (algebraMap A D) := by
    rw [f.commutes]
    exact Ideal.mem_map_of_mem _ ha
  exact AlgHom.toRingHom_injective
    (ringHom_ext_of_map_algebraMap hfg (g := g.toRingHom) (h := h.toRingHom)
      (hle g) (hle h) (RingHom.ext he))

end AdicCompletion
