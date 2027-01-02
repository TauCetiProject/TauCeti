/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Realification.Whitney
public import TauCeti.Topology.VectorBundle.Complex.Realification.Coordinates
public import TauCeti.Topology.VectorBundle.Projectivization.Chern.Conjugate
public import TauCeti.Topology.VectorBundle.RestrictScalars

/-!
# The first Pontryagin class of a realification

The first Pontryagin class is the negative second Chern class of the actual tensor
complexification of the underlying real bundle. The tensor metric below induces precisely
its original topology. The native Hermitian Whitney equivalence computes its total Chern class.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Princeton (1974),
  §15, pp. 174 and 176–177, Lemma 15.4 and Corollary 15.5.
-/

public section

noncomputable section

open Bundle Module CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti

attribute [local instance 1100] ModuleCat.instLinear

-- As in Chern.Basic, each component is fixed to universe zero before dependent
-- direct-sum elaboration; the native even cohomology ring names the whole sum.
local macro "evenH(" X:term ")" : term => `(fun i : ℕ ↦
  (TopCat.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) $X (2 * i) : Type))

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [Module ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  (E : B → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℂ F E] [ContinuousFiberNorm F E]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]

attribute [local instance] realificationRealNormedSpace

-- Restriction of scalars keeps the original total space and atlas.
/-- The realification of `E` as a real vector bundle, by restriction of scalars. -/
local instance realVectorBundle : VectorBundle ℝ F E :=
  VectorBundle.restrictScalars ℝ ℂ F E

-- These local instances retain the native tensor carrier and topology.
/-- The Hermitian norm on the complexified fibre `ℂ ⊗[ℝ] E x` induced by the Hermitian
structure of `E x`. -/
local instance tensorHermitianNorm (x : B) : NormedAddCommGroup (ℂ ⊗[ℝ] E x) :=
  realificationHermitianNormedAddCommGroup (E x)

/-- The Hermitian inner product on the complexified fibre `ℂ ⊗[ℝ] E x`. -/
local instance tensorHermitianInner (x : B) : InnerProductSpace ℂ (ℂ ⊗[ℝ] E x) :=
  realificationHermitianInnerProductSpace (E x)

/-- The Hermitian norm of the complexified bundle is continuous on its total space. -/
local instance tensorContinuousNorm :
    ContinuousFiberNorm (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) :=
  realificationContinuousFiberNorm F E

/-- The complexification of the finite-dimensional model fibre `F` is finite-dimensional. -/
local instance finiteDimensionalComplexification : FiniteDimensional ℂ (Complexification F) :=
  FiniteDimensional.of_injective (complexificationRealificationModelEquiv F).toLinearMap
    (complexificationRealificationModelEquiv F).injective

variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Fact
  (finrank ℂ V = finrank ℂ F)]
  (V' : Type) [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V'] [Fact
    (finrank ℂ V' = finrank ℂ (Conjugate F))]
  (Vt : Type) [NormedAddCommGroup Vt] [InnerProductSpace ℂ Vt] [FiniteDimensional ℂ Vt] [Fact
    (finrank ℂ Vt = finrank ℂ (Complexification F))]

/-- The total Chern class of the actual complexification is the product for `E` and its
conjugate, computed using the native Hermitian Whitney equivalence. -/
theorem totalChernClass_complexification_realification :
    totalChernClass (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) Vt =
      totalChernClass F E V * totalChernClass (Conjugate F) (ConjugateBundle E) V' := by
  let : Fact (finrank ℂ Vt = finrank ℂ (F × Conjugate F)) :=
    ⟨(Fact.out : finrank ℂ Vt = finrank ℂ (Complexification F)).trans
      (complexificationRealificationModelEquiv F).toLinearEquiv.finrank_eq⟩
  calc
    _ = totalChernClass (F × Conjugate F) (HermitianSum ℂ E (ConjugateBundle E)) Vt :=
      (totalChernClass_eq_of_continuousLinearEquiv (V := Vt) (V' := Vt)
        (Φ := fun x ↦ (realificationHermitianWhitneyEquiv (E := E) x).symm)
        continuous_realificationHermitianWhitneyEquiv_symm).symm
    _ = _ := totalChernClass_hermitianSum (V₁ := V) (V₂ := V')

omit V V' in
/-- The first Pontryagin class of the underlying real bundle, defined on its actual tensor
complexification with the compatible Hermitian data. -/
def firstPontryaginClassRealification :
    (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 4 :=
  -chernClass (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) Vt 2

/-- The degree-four identity for the first Pontryagin class of the actual tensor
complexification, in the native even integral cohomology ring. -/
theorem of_firstPontryaginClassRealification :
    _root_.DirectSum.of evenH(TopCat.of B) 2 (firstPontryaginClassRealification F E Vt) =
      _root_.DirectSum.of evenH(TopCat.of B) 1 (chernClass F E V 1) ^ 2 -
        2 * _root_.DirectSum.of evenH(TopCat.of B) 2 (chernClass F E V 2) := by
  let : Fact (finrank ℂ Vt = finrank ℂ (F × Conjugate F)) :=
    ⟨(Fact.out : finrank ℂ Vt = finrank ℂ (Complexification F)).trans
      (complexificationRealificationModelEquiv F).toLinearEquiv.finrank_eq⟩
  let : Fact (finrank ℂ V = finrank ℂ (Conjugate F)) :=
    ⟨(Fact.out : finrank ℂ V = finrank ℂ F).trans Conjugate.finrank_complex.symm⟩
  have hiso := chernClass_eq_of_continuousLinearEquiv
    (F := Complexification F) (F' := F × Conjugate F)
    (E := fun x ↦ ℂ ⊗[ℝ] E x) (E' := HermitianSum ℂ E (ConjugateBundle E))
    (V := Vt) (V' := Vt)
    (Φ := fun x ↦ (realificationHermitianWhitneyEquiv (E := E) x).symm)
    (continuous_realificationHermitianWhitneyEquiv_symm (F := F) (E := E)) 2
  have h := of_chernClass_hermitianSum (F₁ := F) (F₂ := Conjugate F)
    (E₁ := E) (E₂ := ConjugateBundle E) (V₁ := V) (V₂ := V) (V := Vt) 2
  have h₂ : chernClass (Conjugate F) (ConjugateBundle E) V 2 = chernClass F E V 2 := by
    simpa using (chernClass_conjugateBundle (V := V) (V' := V) 2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    chernClass_zero, ← (TopCat.of B).one_evenSingularCohomology,
    chernClass_one_conjugateBundle (V := V), h₂, map_neg, one_mul, mul_one] at h
  rw [firstPontryaginClassRealification, _root_.map_neg, ← hiso, h]
  ring

/-- Compact-base naturality of the actual realification Pontryagin class. -/
theorem singularCohomologyMap_firstPontryaginClassRealification {X : Type}
    [TopologicalSpace X] [CompactSpace X] (f : C(X, B)) :
    letI : ∀ x, TopologicalSpace (ℂ ⊗[ℝ] ((f : X → B) *ᵖ E) x) :=
      fun x ↦ inferInstanceAs (TopologicalSpace (ℂ ⊗[ℝ] E (f x)))
    letI : ∀ x, IsComplexificationTopology (((f : X → B) *ᵖ E) x) :=
      fun x ↦ inferInstanceAs (IsComplexificationTopology (E (f x)))
    TopCat.singularCohomologyMap (TopCat.ofHom f) 4
        (firstPontryaginClassRealification F E Vt) =
      firstPontryaginClassRealification F ((f : X → B) *ᵖ E) Vt := by
  let : ∀ x, TopologicalSpace (ℂ ⊗[ℝ] ((f : X → B) *ᵖ E) x) :=
    fun x ↦ inferInstanceAs (TopologicalSpace (ℂ ⊗[ℝ] E (f x)))
  let : ∀ x, IsComplexificationTopology (((f : X → B) *ᵖ E) x) :=
    fun x ↦ inferInstanceAs (IsComplexificationTopology (E (f x)))
  let W := EuclideanSpace ℂ (Fin (finrank ℂ F))
  have : Fact (finrank ℂ W = finrank ℂ F) := ⟨by simp [W]⟩
  apply _root_.DirectSum.of_injective (β := evenH(TopCat.of X)) 2
  rw [← TopCat.evenSingularCohomologyAlgHom_of,
    of_firstPontryaginClassRealification F E W Vt]
  simp only [map_sub, map_pow, map_mul, map_ofNat,
    TopCat.evenSingularCohomologyAlgHom_of, ← chernClass_pullback]
  convert (of_firstPontryaginClassRealification F ((f : X → B) *ᵖ E) W Vt).symm using 1
  rfl

end TauCeti
