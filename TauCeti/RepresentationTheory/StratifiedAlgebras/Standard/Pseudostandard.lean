/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Pseudostandard quotients

The pseudostandard at a label excludes only the labels strictly above it. Maps into
targets receiving no nonzero maps from those labels descend uniquely through the
projection. When the excluded modules are projective, the pseudostandard itself
has this vanishing property.

For a preorder the usual standard quotient also excludes incomparable labels, so
it receives a canonical epimorphism from the pseudostandard. For any family of modules
over a ring, this epimorphism is an isomorphism exactly when the two trace kernels coincide.

## References

* A. Rodriguez Rasmussen, [Quasi-hereditary skew group algebras](https://arxiv.org/abs/2305.06825),
  Definition 2.5 and Lemma 2.10. The comparison here works over arbitrary rings.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w}

section Strict

variable [LT I] (P : I → ModuleCat.{v} R) (i : I)

/-- At `i` the pseudostandard relation allows every label that is not strictly higher. -/
@[simp]
theorem pseudostandard_le_iff {j i : I} : (LE.ofLT I).le j i ↔ ¬ i < j :=
  Iff.rfl

/-- The pseudostandard kernel excludes exactly the strictly higher labels. -/
noncomputable abbrev pseudostandardKernel : Submodule R (P i) :=
  @standardKernel R _ I (LE.ofLT I) P i

/-- The pseudostandard kernel is the sum of traces from strictly higher labels. -/
theorem pseudostandardKernel_eq_traceFamily :
    pseudostandardKernel P i = Module.traceFamily R (fun j : {j // i < j} ↦ ↥(P j)) (P i) := by
  rw [pseudostandardKernel, @standardKernel_def R _ I (LE.ofLT I)]
  have h : (fun j ↦ ¬ (LE.ofLT I).le j i) = (fun j ↦ i < j) := by
    funext j
    simp only [pseudostandard_le_iff, not_not]
  rw [h]

/-- The pseudostandard quotient uses the relation `j ↦ ¬ i < j` at the label `i`. -/
noncomputable abbrev pseudostandardQuotient : ModuleCat.{v} R :=
  @standardQuotient R _ I (LE.ofLT I) P i

/-- Projection from the module at a label to its pseudostandard quotient. -/
noncomputable def pseudostandardQuotientπ : P i ⟶ pseudostandardQuotient P i :=
  @standardQuotientπ R _ I (LE.ofLT I) P i

/-- The underlying pseudostandard projection is the quotient map by the traces from
strictly higher labels. -/
@[simp]
theorem pseudostandardQuotientπ_hom :
    (pseudostandardQuotientπ P i).hom = (pseudostandardKernel P i).mkQ :=
  @standardQuotientπ_hom R _ I (LE.ofLT I) P i

/-- The kernel of the pseudostandard projection is the sum of traces from higher labels. -/
@[simp↓]
theorem ker_pseudostandardQuotientπ :
    LinearMap.ker (pseudostandardQuotientπ P i).hom = pseudostandardKernel P i := by
  rw [pseudostandardQuotientπ_hom, Submodule.ker_mkQ]

instance : Epi (pseudostandardQuotientπ P i) :=
  inferInstanceAs (Epi (@standardQuotientπ R _ I (LE.ofLT I) P i))

/-- A map to a module receiving no nonzero maps from strictly higher labels factors
uniquely through the pseudostandard projection. -/
theorem existsUnique_pseudostandardQuotientπ_comp_eq (N : ModuleCat.{v} R)
    (hN : ∀ j, i < j → ∀ f : P j ⟶ N, f = 0) (g : P i ⟶ N) :
    ∃! f : pseudostandardQuotient P i ⟶ N, pseudostandardQuotientπ P i ≫ f = g :=
  @existsUnique_standardQuotientπ_comp_eq R _ I (LE.ofLT I) P i N
    (fun j hj ↦ hN j (by simpa only [pseudostandard_le_iff, not_not] using hj)) g

/-- A projective at a strictly higher label has no nonzero map to the pseudostandard. -/
theorem hom_pseudostandardQuotient_eq_zero (j : I) (hij : i < j)
    [Projective (P j)] (f : P j ⟶ pseudostandardQuotient P i) : f = 0 :=
  @hom_standardQuotient_eq_zero R _ I (LE.ofLT I) P i j
    (by simpa only [pseudostandard_le_iff, not_not] using hij) _ f

end Strict

section Comparison

variable [Preorder I] (P : I → ModuleCat.{v} R) (i : I)

/-- Every strictly higher label is excluded in forming the standard quotient. -/
theorem pseudostandardKernel_le_standardKernel :
    pseudostandardKernel P i ≤ standardKernel P i :=
  standardKernel_le_of_le P (LE.ofLT I).le i fun _ h ↦
    pseudostandard_le_iff.mpr (not_lt_of_ge h)

/-- The canonical comparison from the pseudostandard to the standard quotient. -/
noncomputable def pseudostandardComparison : pseudostandardQuotient P i ⟶ standardQuotient P i :=
  ModuleCat.ofHom (Submodule.factor (pseudostandardKernel_le_standardKernel P i))

/-- The comparison is induced by the identity on the module at the chosen label. -/
@[simp]
theorem pseudostandardComparison_hom :
    (pseudostandardComparison P i).hom =
      Submodule.factor (pseudostandardKernel_le_standardKernel P i) := by
  rfl

/-- The comparison carries the pseudostandard projection to the standard projection. -/
@[reassoc (attr := simp)]
theorem pseudostandardQuotientπ_pseudostandardComparison :
    pseudostandardQuotientπ P i ≫ pseudostandardComparison P i = standardQuotientπ P i := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, pseudostandardComparison_hom, pseudostandardQuotientπ_hom,
    standardQuotientπ_hom, Submodule.factor_comp_mk]

instance : Epi (pseudostandardComparison P i) :=
  epi_of_epi_fac (pseudostandardQuotientπ_pseudostandardComparison P i)

/-- The comparison kernel is the image of the standard kernel under the
pseudostandard projection. -/
theorem ker_pseudostandardComparison :
    LinearMap.ker (pseudostandardComparison P i).hom =
      (standardKernel P i).map (pseudostandardQuotientπ P i).hom := by
  rw [← ker_standardQuotientπ, ← pseudostandardQuotientπ_pseudostandardComparison,
    ModuleCat.hom_comp, LinearMap.ker_comp, Submodule.map_comap_eq_of_surjective
      ((ModuleCat.epi_iff_surjective (pseudostandardQuotientπ P i)).mp inferInstance)]

/-- The comparison is invertible exactly when the two trace kernels coincide. -/
theorem isIso_pseudostandardComparison_iff :
    IsIso (pseudostandardComparison P i) ↔ pseudostandardKernel P i = standardKernel P i := by
  rw [isIso_iff_mono_and_epi, and_iff_left (by infer_instance), ModuleCat.mono_iff_ker_eq_bot,
    ker_pseudostandardComparison, ← LinearMap.le_ker_iff_map, ker_pseudostandardQuotientπ]
  exact ⟨le_antisymm (pseudostandardKernel_le_standardKernel P i), Eq.ge⟩

end Comparison

end TauCeti.StratifiedAlgebras
