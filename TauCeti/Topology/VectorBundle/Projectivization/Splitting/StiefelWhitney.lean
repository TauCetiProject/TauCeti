/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.Splitting
public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney.Total
public import TauCeti.Topology.VectorBundle.Subbundle.Map
public import TauCeti.Topology.VectorBundle.Subbundle.Orthogonal
import TauCeti.Topology.VectorBundle.Section

/-!
# Stiefel–Whitney classes and the splitting principle

Let `E` be a real vector bundle of rank `n` with fibre inner products over a compact base `B`. This
file specializes the splitting principle to mod `2` cohomology and computes the Stiefel–Whitney
classes of a split bundle.

The projection `P(E) → B` is injective on mod `2` cohomology in positive rank, by the Leray–Hirsch
theorem for the line class, so there are a compact space `X` and a map `f : X → B`, surjective and
injective on `H*(-; 𝔽₂)`, such that `f^* E` is an orthogonal sum of `n` line subbundles
(`TauCeti.exists_isOrthogonalLineSplitting_modTwo`). An identity between mod `2` classes that are
natural in `E` therefore only has to be checked for bundles that split into lines.

If `E` is the orthogonal sum of line subbundles `L 0, …, L (n - 1)`, then

`w(E) = (1 + w₁(L 0)) ⋯ (1 + w₁(L (n - 1)))`

in the mod `2` cohomology ring of `B`
(`TauCeti.IsOrthogonalLineSplitting.totalStiefelWhitneyClass_eq_prod`): the classes `w₁(L i)` are
the Stiefel–Whitney roots of `E`. This follows by induction from the Whitney sum formula for a
subbundle and its orthogonal complement, `w(E) = w(W) w(Wᗮ)`
(`TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass_eq_mul_orthogonal`).

The Stiefel–Whitney class of a subbundle, given as a family of subspaces with continuous local
frames, is `TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass`: it is the class of the vector
bundle these subspaces form.

## Main definitions

* `TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass`: the total Stiefel–Whitney class of a
  subbundle.

## Main results

* `TauCeti.exists_isOrthogonalLineSplitting_modTwo`: the splitting principle for mod `2`
  cohomology.
* `TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass_eq_of_range_eq`: the class of a
  subbundle is that of any bundle embedded onto it.
* `TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass_comap_subtype`: the class of a
  subbundle of a subbundle can be computed in either ambient bundle.
* `TauCeti.HasLocalSubbundleFrames.totalStiefelWhitneyClass_eq_mul_orthogonal`:
  `w(E) = w(W) w(Wᗮ)`.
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
private def modTwoSplittingMaps : MorphismProperty TopCat.{0} := fun _ _ f ↦
  Surjective f ∧ ∀ n, Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2)))
    (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) f n)

private instance isMultiplicative_modTwoSplittingMaps : modTwoSplittingMaps.IsMultiplicative where
  id_mem X := ⟨surjective_id, fun n ↦ by
    rw [TopCat.singularCohomologyMap_id]
    exact injective_id⟩
  comp_mem f g hf hg := ⟨by simpa using hg.1.comp hf.1, fun n ↦ by
    rw [TopCat.singularCohomologyMap_comp]
    simpa using (hf.2 n).comp (hg.2 n)⟩

variable (E) in
/-- **The splitting principle for mod `2` cohomology.** For a real vector bundle `E` of rank `n`
with fibre inner products over a compact base `B` there are a compact space `X` and a surjective map
`f : X → B`, injective on mod `2` cohomology in every degree, such that the pullback of `E` along
`f` is the orthogonal sum of `n` line subbundles. -/
theorem exists_isOrthogonalLineSplitting_modTwo {n : ℕ} (hn : finrank ℝ F = n) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (f : C(X, B)),
      Surjective f ∧
      (∀ i, Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2)))
        (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (TopCat.ofHom f) i)) ∧
      ∃ L : Fin n → Π x, Submodule ℝ (((f : X → B) *ᵖ E) x), IsOrthogonalLineSplitting F L := by
  obtain ⟨X, _, _, f, hf, L, hL⟩ :=
    exists_isOrthogonalLineSplitting (𝕜 := ℝ) modTwoSplittingMaps (fun {B _ _ F _ _ E _ _ _ _ _ _ _
      V _ _ _ _ _} h ↦ by
      have : Nontrivial V := finrank_pos_iff.1 (by rwa [(Fact.out : finrank ℝ V = finrank ℝ F)])
      exact ⟨FiberBundle.surjective_proj (ℙ ℝ V) (ProjectiveBundle ℝ F E V),
        injective_singularCohomologyMap_projHom (Nat.succ_pred_eq_of_pos h).symm
          (modTwoLineClass F E V) span_singularCohomologyMap_fiberι_modTwoLineClass_eq_top⟩) E hn
  exact ⟨X, inferInstance, inferInstance, f, hf.1, hf.2, L, hL⟩

/-! ### The class of a subbundle -/

namespace HasLocalSubbundleFrames

variable {n : ℕ} {W : Π x, Submodule ℝ (E x)}

/-- The **total Stiefel–Whitney class of a subbundle** `W` of `E` of rank `n`: the total class of
the vector bundle with fibres `W x`, the topology of a subspace of the total space of `E` and the
fibre inner products of `E`. -/
def totalStiefelWhitneyClass (hW : HasLocalSubbundleFrames F (Fin n) W) :
    ⨁ n, ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type) :=
  letI := subbundleTopology F (F' := Fin n → ℝ) W
  letI := hW.fiberBundle
  haveI := hW.vectorBundle
  haveI := continuousFiberNorm_subbundle F (Fin n → ℝ) W
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ (Fin n → ℝ)) := ⟨by simp⟩
  TauCeti.totalStiefelWhitneyClass (Fin n → ℝ) (fun x ↦ W x) (EuclideanSpace ℝ (Fin n))

omit [FiniteDimensional ℝ F] in
/-- **The class of a subbundle is that of any bundle embedded onto it.** If `φ` is a continuous
fibrewise injective linear map from a bundle `E'` to `E` with range `W`, then the total
Stiefel–Whitney class of `W` is that of `E'`. -/
theorem totalStiefelWhitneyClass_eq_of_range_eq (hW : HasLocalSubbundleFrames F (Fin n) W)
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {E' : B → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    [ContinuousFiberNorm F' E'] [Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ F')]
    {φ : Π x, E' x →ₗ[ℝ] E x} (hinj : ∀ x, Injective (φ x)) (hrange : ∀ x, (φ x).range = W x)
    (hφ : Continuous fun p : TotalSpace F' E' ↦ TotalSpace.mk' F p.proj (φ p.proj p.snd)) :
    hW.totalStiefelWhitneyClass =
      TauCeti.totalStiefelWhitneyClass F' E' (EuclideanSpace ℝ (Fin n)) := by
  let := subbundleTopology F (F' := Fin n → ℝ) W
  let := hW.fiberBundle
  have := hW.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin n → ℝ) W
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ (Fin n → ℝ)) := ⟨by simp⟩
  have (x : B) : FiniteDimensional ℝ (E' x) := VectorBundle.finiteDimensional ℝ F' E' x
  let Φ (x : B) : E' x ≃L[ℝ] W x := ((LinearEquiv.ofInjective (φ x) (hinj x)).trans
    (LinearEquiv.ofEq _ _ (hrange x))).toContinuousLinearEquiv
  exact (totalStiefelWhitneyClass_eq_of_continuousLinearEquiv (Φ := Φ)
    ((isEmbedding_totalSpace_subbundle F (Fin n → ℝ) W).continuous_iff.2 hφ)).symm

/-- **The Whitney sum formula for a subbundle and its orthogonal complement**:
`w(E) = w(W) w(Wᗮ)`. -/
theorem totalStiefelWhitneyClass_eq_mul_orthogonal (hW : HasLocalSubbundleFrames F (Fin n) W)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)] :
    TauCeti.totalStiefelWhitneyClass F E V =
      hW.totalStiefelWhitneyClass * hW.orthogonal.totalStiefelWhitneyClass := by
  obtain hB | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty B
  · have : IsEmpty (TopCat.of B) := hB
    exact Subsingleton.elim _ _
  have (x : B) : FiniteDimensional ℝ (E x) := VectorBundle.finiteDimensional ℝ F E x
  have hn : n ≤ finrank ℝ F := by
    rw [← (VectorBundle.continuousLinearEquivAt ℝ F E x₀).finrank_eq]
    simpa [hW.finrank_eq x₀] using (W x₀).finrank_le
  let m := finrank ℝ F - n
  let := subbundleTopology F (F' := Fin n → ℝ) W
  let := hW.fiberBundle
  have := hW.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin n → ℝ) W
  let := subbundleTopology F (F' := Fin m → ℝ) fun x ↦ (W x)ᗮ
  let := hW.orthogonal.fiberBundle
  have := hW.orthogonal.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin m → ℝ) fun x ↦ (W x)ᗮ
  have (k : ℕ) : Fact (finrank ℝ (EuclideanSpace ℝ (Fin k)) = finrank ℝ (Fin k → ℝ)) := ⟨by simp⟩
  have : Fact (finrank ℝ V = finrank ℝ ((Fin n → ℝ) × (Fin m → ℝ))) :=
    ⟨by simp [(Fact.out : finrank ℝ V = finrank ℝ F), m, hn]⟩
  -- The bundle `E` is isomorphic to the direct sum by `(v, w) ↦ v + w`.
  let D := HermitianSum ℝ (fun x ↦ W x) fun x ↦ (W x)ᗮ
  have (x : B) : FiniteDimensional ℝ (D x) :=
    VectorBundle.finiteDimensional ℝ ((Fin n → ℝ) × (Fin m → ℝ)) D x
  let Φ (x : B) : D x ≃L[ℝ] E x := ((HermitianSum.toProd x).trans
    ((W x).prodEquivOfIsCompl _ (W x).isCompl_orthogonal)).toContinuousLinearEquiv
  have hdiag := (FiberBundle.Prod.isInducing_diag (Fin n → ℝ) (fun x ↦ W x) (Fin m → ℝ)
    fun x ↦ (W x)ᗮ).continuous
  have hΦ : Continuous fun v : TotalSpace ((Fin n → ℝ) × (Fin m → ℝ)) D ↦
      TotalSpace.mk' F v.proj (Φ v.proj v.snd) :=
    (((isEmbedding_totalSpace_subbundle F _ W).continuous.comp
      (continuous_fst.comp hdiag)).add_totalSpace ℝ
      ((isEmbedding_totalSpace_subbundle F _ fun x ↦ (W x)ᗮ).continuous.comp
        (continuous_snd.comp hdiag))).congr fun v ↦ by simp [Φ]; rfl
  rw [← totalStiefelWhitneyClass_eq_of_continuousLinearEquiv hΦ]
  exact totalStiefelWhitneyClass_hermitianSum

omit [FiniteDimensional ℝ F] in
/-- The total Stiefel–Whitney class of a line subbundle is `1 + w₁`. -/
theorem totalStiefelWhitneyClass_eq_one_add (hW : HasLocalSubbundleFrames F (Fin 1) W) :
    hW.totalStiefelWhitneyClass = 1 + DirectSum.of _ 1 (hW.totalStiefelWhitneyClass 1) := by
  let := subbundleTopology F (F' := Fin 1 → ℝ) W
  let := hW.fiberBundle
  have := hW.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin 1 → ℝ) W
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 1)) = finrank ℝ (Fin 1 → ℝ)) := ⟨by simp⟩
  have h := totalStiefelWhitneyClass_eq_one_add_of_finrank_eq_one (F := Fin 1 → ℝ)
    (E := fun x ↦ W x) (V := EuclideanSpace ℝ (Fin 1)) (by simp)
  rw [← totalStiefelWhitneyClass_apply] at h
  exact h

omit [FiniteDimensional ℝ F] in
/-- The class of a subbundle `V` contained in a subbundle `W` of `E` does not depend on whether `V`
is regarded as a subbundle of `W` or of `E`. -/
theorem totalStiefelWhitneyClass_comap_subtype {k : ℕ} {V : Π x, Submodule ℝ (E x)}
    (hV : HasLocalSubbundleFrames F (Fin k) V) (hW : HasLocalSubbundleFrames F (Fin n) W)
    (hVW : ∀ x, V x ≤ W x) :
    letI := subbundleTopology F (F' := Fin n → ℝ) W
    letI := hW.fiberBundle
    haveI := hW.vectorBundle
    haveI := continuousFiberNorm_subbundle F (Fin n → ℝ) W
    (hV.comap_subtype (F' := Fin n → ℝ) hVW).totalStiefelWhitneyClass =
      hV.totalStiefelWhitneyClass := by
  let := subbundleTopology F (F' := Fin n → ℝ) W
  let := hW.fiberBundle
  have := hW.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin n → ℝ) W
  have hV' := hV.comap_subtype (F' := Fin n → ℝ) hVW
  let U (x : B) : Submodule ℝ (W x) := (V x).comap (W x).subtype
  let := subbundleTopology (Fin n → ℝ) (F' := Fin k → ℝ) U
  let := hV'.fiberBundle
  have := hV'.vectorBundle
  have := continuousFiberNorm_subbundle (Fin n → ℝ) (Fin k → ℝ) U
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin k)) = finrank ℝ (Fin k → ℝ)) := ⟨by simp⟩
  refine (hV.totalStiefelWhitneyClass_eq_of_range_eq (F' := Fin k → ℝ) (E' := fun x ↦ U x)
    (φ := fun x ↦ (W x).subtype ∘ₗ (U x).subtype)
    (fun x ↦ (W x).subtype_injective.comp (U x).subtype_injective) (fun x ↦ ?_) ?_).symm
  · rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_comap_subtype,
      inf_eq_right.2 (hVW x)]
  · exact (isEmbedding_totalSpace_subbundle F _ W).continuous.comp
      (isEmbedding_totalSpace_subbundle (Fin n → ℝ) _ U).continuous

end HasLocalSubbundleFrames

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
      ← h₀.totalStiefelWhitneyClass_eq_one_add]
    refine congrArg _ (htail.trans (congrArg (fun a ↦ (List.ofFn a).prod) (funext fun i ↦ ?_)))
    rw [(hL.hasLocalSubbundleFrames i.succ).totalStiefelWhitneyClass_comap_subtype h₀.orthogonal
      fun x ↦ hL.pairwise_isOrtho x (Fin.succ_ne_zero i)]

end TauCeti
