/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive
public import TauCeti.Topology.VectorBundle.Projectivization.Splitting.Chern

/-!
# The first Chern class of the projective relation

Let `E` be a complex vector bundle of rank `n` with fibre inner products over a compact base `B`.
Two first Chern classes are attached to `E`. The class `c₁(E) = TauCeti.chernClass F E V 1` is the
coefficient of degree `2` of the projective relation

`aⁿ - π^* c₁(E) aⁿ⁻¹ + ⋯ + (-1)ⁿ π^* cₙ(E) = 0`

of the line class `a` of `P(E)`, while `TauCeti.firstChernClass F E` is the Euler class of the
underlying oriented real plane bundle of the determinant line `det E = ⋀ⁿ E`. This file proves that
they agree in every rank (`TauCeti.chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass`):

`c₁(E) = c₁(det E)`,

the second class being read with coefficients in `𝟙_ (ModuleCat ℤ)` through
`TopCat.uliftIntegralCohomologyEquiv`. So the projectively defined Chern classes extend the first
Chern class of the determinant line, and the identities proved for either class hold for both.

Both classes are additive on orthogonal direct sums: in degree `2` the Whitney sum formula reads
`c₁(E₁ ⊕ E₂) = c₁(E₁) + c₁(E₂)` (`TauCeti.chernClass_one_hermitianSum`), and
`c₁(det (E₁ ⊕ E₂)) = c₁(det E₁) + c₁(det E₂)` (`TauCeti.firstChernClass_hermitianSum`), since
`det (E₁ ⊕ E₂) ≃ det E₁ ⊗ det E₂` and the first Chern class of a tensor product of lines is
additive.
For a line `E` the projective relation reads `a - π^* c₁(E) = 0`, and the line class `a` is the
pullback of `c₁(det E)` along `π`, so the two classes agree; in rank `0` both vanish. In rank at
least `2`, by the splitting principle (`TauCeti.exists_isOrthogonalLineSplitting_complex`) there is
a map `f : X → B` of compact spaces, injective on integral cohomology, such that `f^* E` has a line
subbundle `L`. Then `f^* E ≃ L ⊕ Lᗮ`, the rank of `Lᗮ` is smaller than that of `E`, and both classes
of `f^* E` are the sums of those of `L` and `Lᗮ`, so by naturality and induction on the rank the two
classes of `f^* E`, hence of `E`, agree.

## Main results

* `TauCeti.firstChernClass_hermitianSum`: `c₁(det (E₁ ⊕ E₂)) = c₁(det E₁) + c₁(det E₂)` for the
  orthogonal direct sum.
* `TauCeti.chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass`: the first Chern class
  of the projective relation is the first Chern class of the determinant line, in every rank.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (the Chern classes from the projective relation and the splitting principle).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (the first Chern class of a line as an Euler class).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module DirectSum
open scoped LinearAlgebra.Projectivization

namespace TauCeti

open ProjectiveBundle

-- Cohomology with unit coefficients `ℤ` is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear` of a category of modules, which the cohomology rings use.
attribute [local instance 1100] ModuleCat.instLinear

/-- The even integral cohomology `i ↦ H²ⁱ(X; ℤ)`, graded by `i`. -/
local macro "evenH(" X:term ")" : term => `(fun i : ℕ ↦
  (TopCat.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) $X (2 * i) : Type))

/-! ### Additivity on orthogonal direct sums -/

section HermitianSum

variable {B : Type} [TopologicalSpace B]
  {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {E₁ : B → Type} [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℂ (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁]
  {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  {E₂ : B → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℂ (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂]

/-- **The first Chern class of an orthogonal direct sum.** For complex vector bundles `E₁` and `E₂`
with fibre inner products over any topological space, the first Chern class of the determinant line
of their orthogonal direct sum is `c₁(E₁ ⊕ E₂) = c₁(E₁) + c₁(E₂)`. -/
theorem firstChernClass_hermitianSum :
    firstChernClass (F₁ × F₂) (HermitianSum ℂ E₁ E₂) =
      firstChernClass F₁ E₁ + firstChernClass F₂ E₂ := by
  -- `HermitianSum ℂ E₁ E₂` is a copy of `E₁ ×ᵇ E₂`, with the same fibre and total-space topologies.
  let φ (x : B) : HermitianSum ℂ E₁ E₂ x ≃L[ℂ] (E₁ ×ᵇ E₂) x :=
    { HermitianSum.toProd x with
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  rw [← firstChernClass_prod_eq_add]
  exact firstChernClass_eq_of_fiberwise (φ := φ) continuous_id

end HermitianSum

/-! ### The two first Chern classes agree -/

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [ContinuousFiberNorm F E]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)]

/-- For a line bundle the class `c₁(E)` of the projective relation is the first Chern class of
the determinant line: the projection `π : P(E) → B` pulls `c₁(det E)` back to the line class
(`TauCeti.ProjectiveBundle.complexLineClass_eq_singularCohomologyMap_projHom`), so the projective
relation reads `a - π^* c₁(det E) = 0`. -/
private theorem chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass_of_finrank_eq_one
    (h : finrank ℂ F = 1) :
    chernClass F E V 1 = (TopCat.of B).uliftIntegralCohomologyEquiv 2 (firstChernClass F E) := by
  let d : ∀ k, evenH(TopCat.of B) k
    | 0 => (TopCat.of B).singularCohomologyZeroOne
    | 1 => (TopCat.of B).uliftIntegralCohomologyEquiv 2 (firstChernClass F E)
    | _ + 2 => 0
  refine (eq_chernClass_of_sum_eq_zero (F := F) (E := E) (V := V) d rfl ?_ h.ge).symm
  have h0 : of evenH(TopCat.of B) 0 (d 0) = 1 := (TopCat.of B).one_evenSingularCohomology.symm
  have h1 : TopCat.evenSingularCohomologyAlgHom (projHom ℂ F E V) (of evenH(TopCat.of B) 1 (d 1)) =
      of evenH(TopCat.of _) 1 (complexLineClass F E V) := by
    rw [complexLineClass_eq_singularCohomologyMap_projHom h]
    exact TopCat.evenSingularCohomologyAlgHom_of _ _
  simp only [h, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, map_one]
  ring

omit [CompactSpace B] in
/-- The two first Chern classes agree after pulling back along a map that splits off a line
subbundle `L` of the pullback, provided they agree on bundles of rank smaller than that of `E`:
`f^* E ≃ L ⊕ Lᗮ`, and both classes are additive on orthogonal direct sums. -/
private theorem chernClass_one_pullback_eq_of_hasLocalSubbundleFrames {X : Type}
    [TopologicalSpace X] [CompactSpace X] (f : C(X, B)) {m : ℕ} (hm : finrank ℂ F = m + 1)
    {L : Π x, Submodule ℂ (((f : X → B) *ᵖ E) x)} (hL : HasLocalSubbundleFrames F (Fin 1) L)
    (ih : ∀ {B : Type} [TopologicalSpace B] [CompactSpace B] {F : Type} [NormedAddCommGroup F]
      [NormedSpace ℂ F] [FiniteDimensional ℂ F] {E : B → Type} [∀ x, NormedAddCommGroup (E x)]
      [∀ x, InnerProductSpace ℂ (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
      [VectorBundle ℂ F E] [ContinuousFiberNorm F E] {V : Type} [NormedAddCommGroup V]
      [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
      [Fact (finrank ℂ V = finrank ℂ F)], finrank ℂ F = m →
        chernClass F E V 1 = (TopCat.of B).uliftIntegralCohomologyEquiv 2 (firstChernClass F E)) :
    chernClass F ((f : X → B) *ᵖ E) V 1 =
      (TopCat.of X).uliftIntegralCohomologyEquiv 2 (firstChernClass F ((f : X → B) *ᵖ E)) := by
  -- The line `L` and its orthogonal complement, of rank `m`, as vector bundles.
  let := subbundleTopology F (F' := Fin 1 → ℂ) L
  let := hL.fiberBundle
  have := hL.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin 1 → ℂ) L
  have hLc : HasLocalSubbundleFrames F (Fin m) fun x ↦ (L x)ᗮ := by
    simpa [hm] using hL.orthogonal
  let := subbundleTopology F (F' := Fin m → ℂ) fun x ↦ (L x)ᗮ
  let := hLc.fiberBundle
  have := hLc.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin m → ℂ) fun x ↦ (L x)ᗮ
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin 1)) = finrank ℂ (Fin 1 → ℂ)) := ⟨by simp⟩
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin m)) = finrank ℂ (Fin m → ℂ)) := ⟨by simp⟩
  have : Fact (finrank ℂ V = finrank ℂ ((Fin 1 → ℂ) × (Fin m → ℂ))) :=
    ⟨by simp [(Fact.out : finrank ℂ V = finrank ℂ F), hm, add_comm]⟩
  -- `f^* E` is isomorphic to `L ⊕ Lᗮ`, on which both classes are additive.
  have (x : X) : FiniteDimensional ℂ (((f : X → B) *ᵖ E) x) :=
    VectorBundle.finiteDimensional ℂ F E (f x)
  obtain ⟨Φ, -, hΦ⟩ := exists_continuousLinearEquiv_hermitianSum_of_isCompl
    (fun x ↦ (L x).isCompl_orthogonal)
    (isEmbedding_totalSpace_subbundle F (Fin 1 → ℂ) L).continuous
    (isEmbedding_totalSpace_subbundle F (Fin m → ℂ) fun x ↦ (L x)ᗮ).continuous
  rw [← chernClass_eq_of_continuousLinearEquiv (V' := V) hΦ, ← firstChernClass_eq_of_fiberwise hΦ,
    chernClass_one_hermitianSum (V₁ := EuclideanSpace ℂ (Fin 1)) (V₂ := EuclideanSpace ℂ (Fin m)),
    firstChernClass_hermitianSum, map_add,
    chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass_of_finrank_eq_one (by simp),
    ih (by simp)]

/-- **The first Chern class of the projective relation is that of the determinant line.** For a
complex vector bundle `E` of any rank with fibre inner products over a compact base, the class
`c₁(E)` of the projective relation is `TauCeti.firstChernClass F E = c₁(det E)`, the Euler class of
the underlying oriented real plane bundle of the determinant line, transported to coefficients in
`𝟙_ (ModuleCat ℤ)`. -/
theorem chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass :
    chernClass F E V 1 = (TopCat.of B).uliftIntegralCohomologyEquiv 2 (firstChernClass F E) := by
  induction hn : finrank ℂ F using Nat.strong_induction_on generalizing B F E V with
  | _ n ih =>
  rcases n with _ | _ | m
  · rw [chernClass_eq_zero_of_finrank_lt (by omega), firstChernClass_eq_zero_of_finrank_eq_zero hn,
      map_zero]
  · exact chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass_of_finrank_eq_one hn
  -- Pull back along a map `f`, injective on integral cohomology, after which `E` splits off a
  -- line; the classes of `f^* E` agree by induction on the rank.
  obtain ⟨X, _, _, f, -, hf, L, hL⟩ := exists_isOrthogonalLineSplitting_complex E hn
  refine (TopCat.singularCohomologyInjective_iff _).1 hf (2 * 1) ?_
  rw [← chernClass_pullback, ← TopCat.uliftIntegralCohomologyEquiv_naturality,
    ← firstChernClass_pullback]
  exact chernClass_one_pullback_eq_of_hasLocalSubbundleFrames f hn (hL.hasLocalSubbundleFrames 0)
    fun h ↦ ih _ (by omega) h

end TauCeti
