/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers
public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis

/-!
# Simple classes indexed by labelled covers

For a left Artinian ring, the classes of the simple modules indexed by a family of
labelled projective covers form an integral basis of the Grothendieck group of finitely
generated left modules. The same labels index the Jordan–Hölder coordinates.
-/

public section

open CategoryTheory

namespace TauCeti.LabelledCovers

universe u w

variable {R : Type u} [Ring R] [IsArtinianRing R] {I : Type w} (D : LabelledCovers.{u, u} R I)

/-- For a left Artinian ring `R`, the basis of the Grothendieck group of finitely
generated left `R`-modules whose vector at `i` is the class of the simple module `D.L i`. -/
noncomputable def simpleClassBasis :
    Module.Basis I ℤ (ExactK0 (finiteModulesExactStructure R)) := by
  refine TauCeti.simpleClassBasis (fun i ↦ FGModuleCat.of R (D.L i)) ?_ ?_
  · exact fun i j hij ↦ ⟨fun e ↦ hij (D.distinct i j ⟨e.toModuleIso⟩)⟩
  · rw [isExhaustiveSimpleFamily_iff]
    intro M hM
    obtain ⟨i, ⟨e⟩⟩ := D.complete (ModuleCat.of R M)
    exact ⟨i, ⟨e.toLinearEquiv⟩⟩

/-- Each basis vector is the class of its labelled simple. -/
@[simp]
theorem simpleClassBasis_apply (i : I) :
    D.simpleClassBasis i = ExactK0.of (FGModuleCat.of R (D.L i)) := by
  rw [simpleClassBasis]
  exact TauCeti.simpleClassBasis_apply _ _ _ i

/-- The coordinate of `x` at `i` is the Jordan–Hölder coordinate for `D.L i`.
On the class of a module, this is the multiplicity of `D.L i` as a composition factor. -/
@[simp]
theorem simpleClassBasis_repr_apply (x : ExactK0 (finiteModulesExactStructure R)) (i : I) :
    D.simpleClassBasis.repr x i = jordanHolderCoordinate R (D.L i) x := by
  rw [simpleClassBasis]
  exact TauCeti.simpleClassBasis_repr_apply _ _ _ x i

end TauCeti.LabelledCovers
