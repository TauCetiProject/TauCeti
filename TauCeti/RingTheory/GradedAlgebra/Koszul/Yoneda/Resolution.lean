/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Tower
public import TauCeti.Algebra.Category.GradedModuleCat.Free

/-!
# The canonical minimal resolution of the right augmentation module

For a right Koszul algebra with semisimple degree zero, the generators of each
successive syzygy induce the projective in the corresponding homological degree.
The canonical covers thus give one explicit linear resolution, independent of the
choice of a resolution witnessing Koszulity. It makes the terms and differentials
available for taking homogeneous components and dualizing them.

Adapted from the unpublished KoszulInducedResolution by The Tau Ceti contributors.
For the Koszul complex see Beilinson, Ginzburg and Soergel,
*Koszul duality patterns in representation theory*, §2.6.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.InternalGrading.RightInduced

open GradedModuleCat

universe u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

open scoped DegreeZeroRight
attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower
local notation "H" => G.rightAugmentationModule

variable (h : G.IsRightKoszul)
    [IsSemisimpleRing (G.piece 0)]
local notation "T" => tower G h

/-- The cover of the next syzygy followed by its inclusion into the current projective. -/
abbrev differential (n : ℕ) : (T (n + 1)).induced G ⟶ (T n).induced G :=
  (T (n + 1)).cover G ≫ kernelι ((T n).cover G)

/-- The image of the `n`th differential is the kernel of the `n`th cover,
the `(n + 1)`st syzygy. -/
theorem exact_differential_cover (n : ℕ) :
    Function.Exact (differential G h n).hom ((T n).cover G).hom := by
  have hs := (GradedModuleCat.epi_iff_surjective _).1 ((T (n + 1)).cover_epi G)
  -- The next syzygy is the concrete kernel of this cover.
  exact (hs.comp_exact_iff_exact (f := (kernelι ((T n).cover G)).hom)
    (g := ((T n).cover G).hom)).mpr (GradedModuleCat.exact_iff.mp ((T n).shortExact G).exact)

/-- The projective resolution of the right augmentation module formed from the
canonical covers. The terms reduce to the induced modules of the syzygy tower. -/
@[expose] def resolution :
    GradedProjectiveResolution.{v, u, u, u} G.opposite.piece (H).grading :=
  -- The tower starts at the augmentation module and takes the concrete kernel at each step.
  GradedProjectiveResolution.ofSyzygies (fun n => (T n).obj) (fun n => (T n).induced G)
    (fun n => kernelι ((T n).cover G)) (fun n => (T n).cover G)
    (fun n => ModuleCat.projective_of_module_projective (toModuleCat.obj ((T n).induced G)))
    (fun n => (GradedModuleCat.mono_iff_injective _).1 ((T n).shortExact G).mono_f)
    (fun n => (GradedModuleCat.epi_iff_surjective _).1 ((T n).cover_epi G))
    (fun n => GradedModuleCat.exact_iff.mp ((T n).shortExact G).exact)

/-- The terms of the resolution are the projectives induced from the syzygy generators. -/
@[simp] theorem resolution_X (n : ℕ) : (resolution G h).X n = (T n).induced G := (rfl)

/-- The term in homological degree `n` carries the grading induced from the
degree-`n` component of the `n`th syzygy. -/
@[simp] theorem resolution_grading (n : ℕ) :
    (resolution G h).grading n = ((T n).induced G).grading := (rfl)

/-- The differential is the composite of the cover and the kernel inclusion. -/
@[simp] theorem resolution_d (n : ℕ) : (resolution G h).d n = (differential G h n).hom := (rfl)

/-- The augmentation is the initial induced cover. -/
@[simp] theorem resolution_π : (resolution G h).π = ((T 0).cover G).hom := (rfl)

/-- As a graded module, the term in degree `n` is induced from the syzygy generators. -/
@[simp] theorem resolution_termObj (n : ℕ) :
    (resolution G h).termObj n = (T n).induced G := (rfl)

/-- The graded differential is the next cover followed by the kernel inclusion. -/
@[simp] theorem resolution_differential (n : ℕ) :
    (resolution G h).differential n = differential G h n := (rfl)

/-- The graded augmentation is the initial cover of the right augmentation module. -/
@[simp] theorem resolution_augmentation :
    (resolution G h).augmentation = (T 0).cover G := (rfl)

/-- Each term is generated in its homological weight. -/
theorem isLinear_resolution : (resolution G h).IsLinear :=
  GradedProjectiveResolution.isLinear_iff.2 fun n =>
    isGeneratedInDegree_term G ((T n).generators G) n

/-- The explicit resolution is minimal. Right Koszulity supplies the nonnegative grading. -/
theorem isMinimal_resolution : (resolution G h).IsMinimal :=
  (isLinear_resolution G h).isMinimal (G.opposite_piece_eq_bot_of_neg h.piece_eq_bot_of_neg)

end TauCeti.InternalGrading.RightInduced
