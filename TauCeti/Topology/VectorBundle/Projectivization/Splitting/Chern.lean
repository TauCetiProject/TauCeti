/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.Chern.Subbundle
public import TauCeti.Topology.VectorBundle.Projectivization.Splitting

/-!
# Chern classes and the splitting principle

Let `E` be a complex vector bundle of rank `n` with fibre inner products over a compact base `B`.
This file specializes the splitting principle to integral cohomology and computes the Chern classes
of a split bundle.

The projection `P(E) → B` is injective on integral cohomology in positive rank, by the Leray–Hirsch
theorem for the line class (`TauCeti.ProjectiveBundle.singularCohomologyInjective_projHom_complex`),
so there are a compact space `X` and a map `f : X → B`, surjective and injective on `H*(-; ℤ)`, such
that `f^* E` is an orthogonal sum of `n` line subbundles
(`TauCeti.exists_isOrthogonalLineSplitting_complex`). An identity between integral classes that are
natural in `E` therefore only has to be checked for bundles that split into lines.

If `E` is the orthogonal sum of line subbundles `L 0, …, L (n - 1)`, then

`c(E) = (1 + c₁(L 0)) ⋯ (1 + c₁(L (n - 1)))`

in the even integral cohomology ring of `B`
(`TauCeti.IsOrthogonalLineSplitting.totalChernClass_eq_prod`): the classes `c₁(L i)` are the Chern
roots of `E`. This follows by induction from the Whitney sum formula for a subbundle and its
orthogonal complement, `c(E) = c(W) c(Wᗮ)`
(`TauCeti.HasLocalSubbundleFrames.totalChernClass_eq_mul_orthogonal`).

## Main results

* `TauCeti.exists_isOrthogonalLineSplitting_complex`: the splitting principle for integral
  cohomology.
* `TauCeti.IsOrthogonalLineSplitting.totalChernClass_eq_prod`: `c(E) = ∏ (1 + c₁(Lᵢ))` for a bundle
  split into lines.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module DirectSum Function
open scoped LinearAlgebra.Projectivization

namespace TauCeti

open ProjectiveBundle

-- Cohomology with unit coefficients `ℤ` is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear` of a category of modules, which the cohomology rings use.
attribute [local instance 1100] ModuleCat.instLinear

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [ContinuousFiberNorm F E]

/-! ### The splitting principle for integral cohomology -/

/-- The maps that are surjective and injective on integral cohomology in every degree. -/
private abbrev integralSplittingMaps : MorphismProperty TopCat.{0} :=
  MorphismProperty.surjective TopCat ⊓
    TopCat.singularCohomologyInjective (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ))

/-- The projection of the projectivization of a complex bundle of positive rank over a compact base
is surjective and injective on integral cohomology. -/
private theorem integralSplittingMaps_projHom {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
    [Fact (finrank ℂ V = finrank ℂ F)] (h : 0 < finrank ℂ F) :
    integralSplittingMaps (projHom ℂ F E V) := by
  have : Nontrivial V := finrank_pos_iff.1 (by rwa [(Fact.out : finrank ℂ V = finrank ℂ F)])
  exact ⟨FiberBundle.surjective_proj (ℙ ℂ V) (ProjectiveBundle ℂ F E V),
    singularCohomologyInjective_projHom_complex h⟩

variable (E) in
/-- **The splitting principle for integral cohomology.** For a complex vector bundle `E` of rank `n`
with fibre inner products over a compact base `B` there are a compact space `X` and a surjective map
`f : X → B`, injective on integral cohomology in every degree, such that the pullback of `E` along
`f` is the orthogonal sum of `n` line subbundles. -/
theorem exists_isOrthogonalLineSplitting_complex {n : ℕ} (hn : finrank ℂ F = n) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (f : C(X, B)),
      Surjective f ∧
      TopCat.singularCohomologyInjective (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ))
        (TopCat.ofHom f) ∧
      ∃ L : Fin n → Π x, Submodule ℂ (((f : X → B) *ᵖ E) x), IsOrthogonalLineSplitting F L := by
  obtain ⟨X, _, _, f, hf, L, hL⟩ :=
    exists_isOrthogonalLineSplitting (𝕜 := ℂ) integralSplittingMaps
      integralSplittingMaps_projHom E hn
  exact ⟨X, inferInstance, inferInstance, f, hf.1, hf.2, L, hL⟩

/-! ### The classes of a split bundle -/

/-- **The Chern classes of a split bundle.** If a complex vector bundle `E` over a compact base is
the orthogonal sum of line subbundles `L 0, …, L (n - 1)`, then
`c(E) = (1 + c₁(L 0)) ⋯ (1 + c₁(L (n - 1)))` in the even integral cohomology ring of the base, where
`c₁(L i)` is the component of degree `2` of the total Chern class of the line subbundle `L i`. -/
theorem IsOrthogonalLineSplitting.totalChernClass_eq_prod {n : ℕ}
    {L : Fin n → Π x, Submodule ℂ (E x)} (hL : IsOrthogonalLineSplitting F L)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)] :
    totalChernClass F E V =
      ∏ i, (1 + DirectSum.of _ 1 ((hL.hasLocalSubbundleFrames i).totalChernClass 1)) := by
  obtain hB | hB := isEmpty_or_nonempty B
  · have : IsEmpty (TopCat.of B) := hB
    have (i : ℕ) : Subsingleton ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) (2 * i)) :=
      ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty _ _ _ _ _)
    exact DFinsupp.ext fun i ↦ Subsingleton.elim _ _
  induction n generalizing F E V with
  | zero => simpa using totalChernClass_eq_one_of_finrank_eq_zero hL.eq_finrank.symm
  | succ n ih =>
    have h₀ := hL.hasLocalSubbundleFrames 0
    let m := finrank ℂ F - 1
    let := subbundleTopology F (F' := Fin m → ℂ) fun x ↦ (L 0 x)ᗮ
    let := h₀.orthogonal.fiberBundle
    have := h₀.orthogonal.vectorBundle
    have := continuousFiberNorm_subbundle F (Fin m → ℂ) fun x ↦ (L 0 x)ᗮ
    have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin m)) = finrank ℂ (Fin m → ℂ)) := ⟨by simp⟩
    have htail := ih (F := Fin m → ℂ) (V := EuclideanSpace ℂ (Fin m)) (hL.tail (Fin m → ℂ))
    rw [h₀.totalChernClass_eq_mul_orthogonal, Fin.prod_univ_succ,
      ← h₀.totalChernClass_eq_one_add, h₀.orthogonal.totalChernClass_def]
    refine congrArg _ (htail.trans (Finset.prod_congr rfl fun i _ ↦ ?_))
    rw [(hL.hasLocalSubbundleFrames i.succ).totalChernClass_comap_subtype h₀.orthogonal
      fun x ↦ (hL.pairwise_isOrtho x (Fin.succ_ne_zero i)).le]

end TauCeti
