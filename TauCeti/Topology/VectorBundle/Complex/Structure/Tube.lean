/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Structure

/-!
# Tubes on a real vector bundle with a complex structure

Let `V` be a real vector bundle over `B` with a continuous complex structure `J`, and let
`Φ : V → Y` be a map out of its total space, such as a tube around its zero section. Through the
homeomorphism `TauCeti.Bundle.ContinuousComplexStructure.totalSpaceHomeomorph`, `Φ` is a map out of
the total space of the complex vector bundle `J.Fiber`
(`TauCeti.Bundle.ContinuousComplexStructure.complexTube`), with the same values on the zero section
(`TauCeti.Bundle.ContinuousComplexStructure.complexTube_zeroSection`), and an open embedding when
`Φ` is one (`TauCeti.Bundle.ContinuousComplexStructure.isOpenEmbedding_complexTube`). This is how
the normal tube of an embedded pseudoholomorphic curve becomes a tube on a complex line bundle, in
which powers of the fibre coordinate are local equations of multiples of the curve.
-/

public section

noncomputable section

open Bundle Module Topology

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (J : ContinuousComplexStructure F V)
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)] {Y : Type*} [TopologicalSpace Y]

/-- A map `Φ` out of the total space of `V`, read on the total space of the complex vector bundle
`J.Fiber` through `TauCeti.Bundle.ContinuousComplexStructure.totalSpaceHomeomorph`. For a tube `Φ`
around the zero section of `V`, this is the same tube on `J.Fiber`. -/
def complexTube (Φ : C(TotalSpace F V, Y)) : C(TotalSpace G J.Fiber, Y) :=
  Φ.comp ⟨J.totalSpaceHomeomorph G, (J.totalSpaceHomeomorph G).continuous⟩

theorem complexTube_apply (Φ : C(TotalSpace F V, Y)) (v : TotalSpace G J.Fiber) :
    J.complexTube G Φ v = Φ ⟨v.proj, J.fiberEquiv v.proj v.snd⟩ :=
  congrArg Φ (J.totalSpaceHomeomorph_apply G v)

theorem isOpenEmbedding_complexTube {Φ : C(TotalSpace F V, Y)} (hΦ : IsOpenEmbedding Φ) :
    IsOpenEmbedding (J.complexTube G Φ) :=
  hΦ.comp (J.totalSpaceHomeomorph G).isOpenEmbedding

@[simp]
theorem complexTube_zeroSection (Φ : C(TotalSpace F V, Y)) (b : B) :
    J.complexTube G Φ (zeroSection G J.Fiber b) = Φ (zeroSection F V b) := by
  rw [complexTube_apply]
  exact congrArg (fun v ↦ Φ ⟨b, v⟩) (map_zero (J.fiberEquiv b))

end TauCeti.Bundle.ContinuousComplexStructure
