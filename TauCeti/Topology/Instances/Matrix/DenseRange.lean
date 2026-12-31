/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.UniformSpace.Matrix

/-!
# Dense families of matrices and vectors

If `g : E → A` has dense range in a topological semiring `A`, then the coordinate vectors `g ∘ γ`,
`γ : ι → E`, are dense in `ι → A`, and so are their images `P *ᵥ (g ∘ γ)` under any invertible
matrix `P`, since `v ↦ P *ᵥ v` is a continuous surjection.

Likewise the matrices with entries in the range of a map with dense range are dense among all
matrices (`DenseRange.matrix_map`). For a ring homomorphism `f : R →+* S` with dense range this
passes to the invertible matrices when the units of `S` are open with continuous inversion: `GL n S`
is then an open subset of the square matrices, and if `f` is a local homomorphism then a matrix over
`R` whose image is invertible is itself invertible. So `GL n R` has dense image in `GL n S`. This
applies to a field with dense image in a finite product of topological fields, and to a local ring
with dense image in its completion.

## Main results

* `DenseRange.mulVec_comp`: `γ ↦ P *ᵥ (g ∘ γ)` has dense range for `P : GL ι A`.
* `DenseRange.generalLinearGroup_map`: `GL n R → GL n S` has dense range when the local
  homomorphism `R → S` has.
* `DenseRange.generalLinearGroup_map_of_field`: the same for every ring homomorphism from a field.
-/

public section

open Matrix

/-- Applying an invertible matrix to a dense family of coordinate vectors keeps it dense. -/
theorem DenseRange.mulVec_comp {E A ι : Type*} [Fintype ι] [DecidableEq ι] [Semiring A]
    [TopologicalSpace A] [IsTopologicalSemiring A] {g : E → A} (hg : DenseRange g) (P : GL ι A) :
    DenseRange fun γ : ι → E ↦ (P : Matrix ι ι A) *ᵥ (g ∘ γ) := by
  have hsurj : Function.Surjective fun v : ι → A ↦ (P : Matrix ι ι A) *ᵥ v :=
    fun v ↦ ⟨(↑P⁻¹ : Matrix ι ι A) *ᵥ v, by simp [mulVec_mulVec]⟩
  exact hsurj.denseRange.comp (DenseRange.piMap fun _ ↦ hg) (by fun_prop)

section GeneralLinearGroup

variable {n S : Type*} [Fintype n] [DecidableEq n] [CommRing S] [TopologicalSpace S]
  [IsTopologicalRing S] [IsOpenUnits S]

/-- Let `f : R →+* S` be a local homomorphism with dense range into a topological ring with open
units. Then `GL n R` has dense image in `GL n S`. -/
theorem DenseRange.generalLinearGroup_map {R : Type*} [CommRing R] {f : R →+* S} [IsLocalHom f]
    (hf : DenseRange f) : DenseRange (GeneralLinearGroup.map (n := n) f) := by
  -- `GL n S` is open in the matrices, so the images of matrices over `R` that lie in it are dense.
  refine (hf.matrix_map.preimage IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap).mono ?_
  rintro g ⟨M, hM⟩
  have hu : IsUnit M := (isUnit_map_iff f M).1 ⟨g, hM.symm⟩
  exact ⟨hu.unit, Units.ext hM⟩

/-- Let `f : k →+* S` be a homomorphism with dense range from a field into a topological ring with
open units. Then `GL n k` has dense image in `GL n S`. -/
theorem DenseRange.generalLinearGroup_map_of_field {k : Type*} [Field k] {f : k →+* S}
    (hf : DenseRange f) : DenseRange (GeneralLinearGroup.map (n := n) f) := by
  cases subsingleton_or_nontrivial S with
  | inl _ => exact Function.Surjective.denseRange fun _ ↦ ⟨1, Subsingleton.elim _ _⟩
  | inr _ => exact hf.generalLinearGroup_map

end GeneralLinearGroup
