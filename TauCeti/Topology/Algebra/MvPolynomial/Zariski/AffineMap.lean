/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.MvPolynomial.Zariski.Module
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Range
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Constructions

/-!
# Affine subspaces and lines in the polynomial Zariski topology

An affine subspace over a field is closed, as a fibre of the quotient by its direction.
Consequently injective affine maps are closed embeddings. On an affine line the image of
any infinite set of parameters has closure the whole line, also for a constant map.
-/

public section

open Topology TauCeti Set

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Every affine subspace is closed for the polynomial Zariski topology over a field.
The ambient space may be infinite-dimensional. -/
theorem AffineSubspace.isClosed_modulePolynomialTopology (s : AffineSubspace K V) :
    IsClosed[modulePolynomialTopology K V] (s : Set V) := by
  let := modulePolynomialTopology K V
  let := modulePolynomialTopology K (V ⧸ s.direction)
  have := t1Space_modulePolynomialTopology (R := K) (M := V ⧸ s.direction)
  rcases (s : Set V).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]
    exact isClosed_empty
  have he : (s : Set V) = s.direction.mkQ ⁻¹' {s.direction.mkQ x} := by
    ext y
    exact (vsub_right_mem_direction_iff_mem hx y).symm.trans
      (Submodule.Quotient.eq s.direction).symm
  rw [he]
  exact isClosed_singleton.preimage s.direction.mkQ.continuous_modulePolynomialTopology

/-- Every infinite set of scalars is dense in the polynomial Zariski topology. -/
theorem Set.Infinite.dense_modulePolynomialTopology {R : Type*} [CommRing R] [NoZeroDivisors R]
    {s : Set R} (hs : s.Infinite) : @Dense R (modulePolynomialTopology R R) s := by
  rw [modulePolynomialTopology_self_eq_cofinite]
  let := (TopologicalSpace.cofinite : TopologicalSpace R)
  rw [dense_iff_closure_eq]
  have isClosed_cofinite_iff {t : Set R} :
      IsClosed[TopologicalSpace.cofinite] t ↔ t = univ ∨ t.Finite := by
    simp only [← isOpen_compl_iff, isOpen_mk, compl_compl, ← ne_empty_iff_nonempty,
      ne_eq, compl_empty_iff, or_iff_not_imp_left]
  exact (isClosed_cofinite_iff.mp isClosed_closure).resolve_right
    (fun hf ↦ hs (hf.subset subset_closure))

namespace AffineMap

/-- An injective affine map between vector spaces over a field is a closed embedding
for their polynomial Zariski topologies. -/
theorem isClosedEmbedding_modulePolynomialTopology {f : V →ᵃ[K] W} (hf : Function.Injective f) :
    @IsClosedEmbedding V W (modulePolynomialTopology K V) (modulePolynomialTopology K W) f := by
  let := modulePolynomialTopology K V
  let := modulePolynomialTopology K W
  refine ⟨?_, f.range.isClosed_modulePolynomialTopology⟩
  rw [f.decomp]
  exact (AffineEquiv.vaddConst K (f 0)).isHomeomorph_modulePolynomialTopology.isEmbedding.comp
    (isEmbedding_modulePolynomialTopology_of_injective_linearMap
      (f.linear_injective_iff.mpr hf))

/-- The Zariski closure of an affine image of an infinite set of scalars is the entire
range of the map. This includes the case of a constant map. -/
theorem closure_image_modulePolynomialTopology_of_infinite (f : K →ᵃ[K] W)
    {s : Set K} (hs : s.Infinite) :
    closure[modulePolynomialTopology K W] (f '' s) = Set.range f := by
  let := modulePolynomialTopology K W
  let := modulePolynomialTopology K K
  have hc : closure s = univ := hs.dense_modulePolynomialTopology.closure_eq
  refine Set.Subset.antisymm
    (closure_minimal (image_subset_range _ _) f.range.isClosed_modulePolynomialTopology) ?_
  simpa only [hc, image_univ] using
    image_closure_subset_closure_image (s := s) f.continuous_modulePolynomialTopology

end AffineMap
