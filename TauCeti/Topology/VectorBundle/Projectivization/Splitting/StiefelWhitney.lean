/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.InjectiveMap
public import TauCeti.Topology.VectorBundle.Projectivization.Splitting
public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney.Subbundle

/-!
# Stiefel–Whitney classes and the splitting principle

Let `E` be a real vector bundle of rank `n` with fibre inner products over a compact base `B`. This
file specializes the splitting principle to mod `2` cohomology and computes the Stiefel–Whitney
classes of a split bundle.

The projection `P(E) → B` is injective on mod `2` cohomology in positive rank, by the Leray–Hirsch
theorem for the line class (`TauCeti.ProjectiveBundle.singularCohomologyInjective_projHom`), so
there are a compact space `X` and a map `f : X → B`, surjective and injective on `H*(-; 𝔽₂)`, such
that `f^* E` is an orthogonal sum of `n` line subbundles
(`TauCeti.exists_isOrthogonalLineSplitting_modTwo`). An identity between mod `2` classes that are
natural in `E` therefore only has to be checked for bundles that split into lines.

If `E` is the orthogonal sum of line subbundles `L 0, …, L (n - 1)`, then

`w(E) = (1 + w₁(L 0)) ⋯ (1 + w₁(L (n - 1)))`

in the mod `2` cohomology ring of `B`
(`TauCeti.IsOrthogonalLineSplitting.totalStiefelWhitneyClass_eq_prod`): the classes `w₁(L i)` are
the Stiefel–Whitney roots of `E`. This follows by induction from the Whitney sum formula for a
subbundle and its orthogonal complement, `w(E) = w(W) w(Wᗮ)`
(`TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass_eq_mul_orthogonal`).

## Main results

* `TauCeti.ProjectiveBundle.singularCohomologyInjective_projHom`: the projection `P(E) → B` is
  injective on mod `2` cohomology in positive rank.
* `TauCeti.exists_isOrthogonalLineSplitting_modTwo`: the splitting principle for mod `2`
  cohomology.
* `TauCeti.IsOrthogonalLineSplitting.totalStiefelWhitneyClass_eq_prod`: `w(E) = ∏ (1 + w₁(Lᵢ))` for
  a bundle split into lines.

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

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]

/-! ### The splitting principle for mod `2` cohomology -/

/-- The maps that are surjective and injective on mod `2` cohomology in every degree. -/
private abbrev modTwoSplittingMaps : MorphismProperty TopCat.{0} :=
  MorphismProperty.surjective TopCat ⊓
    TopCat.singularCohomologyInjective (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2)))

/-- **The projection of a projectivization is injective on mod `2` cohomology.** For a real vector
bundle `E` of positive rank over a compact base `B`, the projection `P(E) → B` induces injective
maps `Hⁿ(B; 𝔽₂) → Hⁿ(P(E); 𝔽₂)` in every degree, by the Leray–Hirsch theorem for the line class. -/
theorem ProjectiveBundle.singularCohomologyInjective_projHom {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    [Fact (finrank ℝ V = finrank ℝ F)] (h : 0 < finrank ℝ F) :
    TopCat.singularCohomologyInjective (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (projHom ℝ F E V) :=
  (TopCat.singularCohomologyInjective_iff _).2 <|
    injective_singularCohomologyMap_projHom (Nat.succ_pred_eq_of_pos h).symm
      (modTwoLineClass F E V) span_singularCohomologyMap_fiberι_modTwoLineClass_eq_top

/-- The projection of the projectivization of a bundle of positive rank over a compact base is
surjective and injective on mod `2` cohomology. -/
private theorem modTwoSplittingMaps_projHom {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    [Fact (finrank ℝ V = finrank ℝ F)] (h : 0 < finrank ℝ F) :
    modTwoSplittingMaps (projHom ℝ F E V) := by
  have : Nontrivial V := finrank_pos_iff.1 (by rwa [(Fact.out : finrank ℝ V = finrank ℝ F)])
  exact ⟨FiberBundle.surjective_proj (ℙ ℝ V) (ProjectiveBundle ℝ F E V),
    singularCohomologyInjective_projHom h⟩

variable (E) in
/-- **The splitting principle for mod `2` cohomology.** For a real vector bundle `E` of rank `n`
with fibre inner products over a compact base `B` there are a compact space `X` and a surjective map
`f : X → B`, injective on mod `2` cohomology in every degree, such that the pullback of `E` along
`f` is the orthogonal sum of `n` line subbundles. -/
theorem exists_isOrthogonalLineSplitting_modTwo {n : ℕ} (hn : finrank ℝ F = n) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (f : C(X, B)),
      Surjective f ∧
      TopCat.singularCohomologyInjective (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
        (𝟙_ (ModuleCat.{0} (ZMod 2))) (TopCat.ofHom f) ∧
      ∃ L : Fin n → Π x, Submodule ℝ (((f : X → B) *ᵖ E) x), IsOrthogonalLineSplitting F L := by
  obtain ⟨X, _, _, f, hf, L, hL⟩ :=
    exists_isOrthogonalLineSplitting (𝕜 := ℝ) modTwoSplittingMaps modTwoSplittingMaps_projHom E hn
  exact ⟨X, inferInstance, inferInstance, f, hf.1, hf.2, L, hL⟩

/-! ### The classes of a split bundle -/

/-- **The Stiefel–Whitney classes of a split bundle.** If a real vector bundle `E` over a
compact base is the orthogonal sum of line subbundles `L 0, …, L (n - 1)`, then
`w(E) = (1 + w₁(L 0)) ⋯ (1 + w₁(L (n - 1)))` in the mod `2` cohomology ring of the base, where
`w₁(L i)` is the component of degree `1` of the total class of the line subbundle `L i`. -/
theorem IsOrthogonalLineSplitting.totalStiefelWhitneyClass_eq_prod {n : ℕ}
    {L : Fin n → Π x, Submodule ℝ (E x)} (hL : IsOrthogonalLineSplitting F L)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)] :
    totalStiefelWhitneyClass F E V =
      (List.ofFn fun i ↦ 1 + DirectSum.of _ 1
        ((hL.hasLocalSubbundleFrames i).totalStiefelWhitneyClass 1)).prod := by
  obtain hB | hB := isEmpty_or_nonempty B
  · have : IsEmpty (TopCat.of B) := hB
    exact Subsingleton.elim _ _
  induction n generalizing F E V with
  | zero => simpa using totalStiefelWhitneyClass_eq_one_of_finrank_eq_zero hL.eq_finrank.symm
  | succ n ih =>
    have h₀ := hL.hasLocalSubbundleFrames 0
    let m := finrank ℝ F - 1
    let := subbundleTopology F (F' := Fin m → ℝ) fun x ↦ (L 0 x)ᗮ
    let := h₀.orthogonal.fiberBundle
    have := h₀.orthogonal.vectorBundle
    have := continuousFiberNorm_subbundle F (Fin m → ℝ) fun x ↦ (L 0 x)ᗮ
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin m)) = finrank ℝ (Fin m → ℝ)) := ⟨by simp⟩
    have htail := ih (F := Fin m → ℝ) (V := EuclideanSpace ℝ (Fin m)) (hL.tail (Fin m → ℝ))
    rw [h₀.totalStiefelWhitneyClass_eq_mul_orthogonal, List.ofFn_succ, List.prod_cons,
      ← h₀.totalStiefelWhitneyClass_eq_one_add, h₀.orthogonal.totalStiefelWhitneyClass_def]
    refine congrArg _ (htail.trans (congrArg (fun a ↦ (List.ofFn a).prod) (funext fun i ↦ ?_)))
    rw [(hL.hasLocalSubbundleFrames i.succ).totalStiefelWhitneyClass_comap_subtype h₀.orthogonal
      fun x ↦ (hL.pairwise_isOrtho x (Fin.succ_ne_zero i)).le]

end TauCeti
