/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.VertexReflection
public import TauCeti.RepresentationTheory.Species.Cartan
public import TauCeti.RepresentationTheory.Species.VertexReflection.Basic
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.RepresentationTheory.Species.Adjunction

/-!
# Reflection functors of a species at a sink and at a source

Let `k` be a sink of a species `S` with finitely many vertices. Reflection at `k` sends a
representation `X` of `S` to a representation of `S.reflectAt k`. It replaces `X k` by the kernel
of the total map `⨁ i, M i k ⊗ X i ⟶ X k`. The map from this kernel to `M i k ⊗ X i` corresponds to
a map from the tensor product of the kernel with the right dual of `M i k` to `X i`, which is the
new structure map on the reversed arrow. Dually, reflection at a source replaces `X k` by the
cokernel of the total map from `X k` to the sum of the tensor products of `X i` with the left
duals of `M k i`.

The functors lose only the one-dimensional representation concentrated at `k`. On the
representations without this summand they are equivalences, and they act on dimension vectors by
the simple reflection `x ↦ x - (C x)_k e_k`. Here `C` is the Cartan matrix of the species for which
`k` is a sink, since for a source the relevant ranks are those of the left duals.

## Main definitions

* `TauCeti.Species.vertexSimple`: the one-dimensional representation at a vertex.
* `TauCeti.Species.withoutVertexSimple`: the representations without this direct summand.
* `TauCeti.Species.sinkReflection` and `TauCeti.Species.sourceReflection`: the reflection functors.
* `TauCeti.Species.sinkReflectionEquivalence` and `TauCeti.Species.sourceReflectionEquivalence`:
  their restrictions to equivalences.

## Main results

* `TauCeti.Species.isZero_sinkReflection_vertexSimple` and
  `TauCeti.Species.isZero_sourceReflection_vertexSimple`: reflection kills the vertex simple.
* `TauCeti.Species.dimensionVector_sinkReflection` and
  `TauCeti.Species.dimensionVector_sourceReflection`: the action on dimension vectors.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite representation
  type*, LNM 832 (1980), §1, pp. 233–234 and §3, p. 236.
* S. Oppermann, *Auslander–Reiten theory of representation-directed Artinian rings*,
  Construction 5.6.
-/

public section

open CategoryTheory Limits Inserter Matrix

universe u v

attribute [local instance] Abelian.hasFiniteBiproducts

namespace TauCeti.Species

variable {ι : Type v} (S : Species.{u} ι) {k : ι}

private theorem isZero_tensor {i j : ι} [Subsingleton (S.M i j)] (X : FGModuleCat.{u} (S.D i)) :
    IsZero ((S.tensor i j).obj X) := by
  have h := S.finrank_tensor_obj i j X
  rw [Module.finrank_zero_of_subsingleton (M := S.M i j), zero_mul] at h
  exact FGModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp h)

-- Instance search does not see through the endpoint projections of `arrowAt`.
private instance instAdditiveTensor (i j : ι) : (S.tensor i j).Additive :=
  have (M : Arrow.{u}) (h : M.FiniteLeft) : (M.tensorFunctor h).Additive := inferInstance
  this (S.arrowAt i j) (S.finiteLeft_arrowAt i j)

variable [DecidableEq ι]

/-- The representation with the one-dimensional space `S.D k` at the vertex `k` and zero
elsewhere. -/
noncomputable abbrev vertexSimple (k : ι) : S.Rep := FamilyRep.vertexSimple S.tensor k

/-- The representations of which the vertex simple at `k` is not a direct summand. -/
abbrev withoutVertexSimple (k : ι) : ObjectProperty S.Rep :=
  FamilyRep.withoutVertexSimple S.tensor k

/-- The dimension vector of the vertex simple at `k` is the `k`-th unit vector. -/
@[simp]
theorem dimensionVector_vertexSimple (k : ι) :
    S.dimensionVector (S.vertexSimple k) = Pi.single k 1 := by
  funext i
  rw [dimensionVector_apply, FamilyRep.finrank_vertexSimple_obj, Pi.single_apply]
  split_ifs <;> rfl

variable (h : S.IsReflectableAt k)

/-- At a sink of `S`, tensoring with the right dual of `M i k` is left adjoint to tensoring with
`M i k`. So reflection relates `S` to `S.reflectAt k`, where `k` is a source. -/
noncomputable def sinkDuality (hk : ∀ j, Subsingleton (S.M k j)) :
    FamilyRep.VertexDuality S.tensor (S.reflectAt k h).tensor k where
  isZero_sink j X := S.isZero_tensor X
  isZero_source i X := by
    have := subsingleton_reflectAt_M_of_sink h hk i
    exact (S.reflectAt k h).isZero_tensor X
  iso i j := reflectAtTensorIsoOfNe h i.property j.property
  adj i := ((S.arrowAt i k).tensorAdjunction (S.finiteLeft_arrowAt i k)
    (S.finiteRight_arrowAt i k)).ofNatIsoLeft (reflectAtTensorIsoRightDual h i).symm

/-- At a source of `S`, tensoring with `M k i` is left adjoint to tensoring with its left dual. So
reflection relates `S.reflectAt k`, where `k` is a sink, to `S`. -/
noncomputable def sourceDuality (hk : ∀ i, Subsingleton (S.M i k)) :
    FamilyRep.VertexDuality (S.reflectAt k h).tensor S.tensor k where
  isZero_sink j X := by
    have := subsingleton_reflectAt_M_of_source h hk j
    exact (S.reflectAt k h).isZero_tensor X
  isZero_source i X := S.isZero_tensor X
  iso i j := (reflectAtTensorIsoOfNe h i.property j.property).symm
  adj i := (((S.arrowAt k i).leftDual.tensorAdjunction (h.finiteLeft_leftDual i)
    ((S.arrowAt k i).finiteRight_leftDual_iff.mpr (S.finiteLeft_arrowAt k i))).ofNatIsoLeft
      (Arrow.leftRightTensorIso (S.finiteLeft_arrowAt k i)).symm).ofNatIsoRight
        (reflectAtTensorIsoLeftDual h i.property).symm

section Functor

variable [Finite ι]

/-- Reflection at a sink `k`, which replaces the space at `k` by the kernel of the total map into
it. The comparisons with the kernel and with the old spaces at the other vertices are those of
`CategoryTheory.Inserter.FamilyRep.VertexDuality.sinkReflection`. -/
noncomputable abbrev sinkReflection (hk : ∀ j, Subsingleton (S.M k j)) :
    S.Rep ⥤ (S.reflectAt k h).Rep :=
  (S.sinkDuality h hk).sinkReflection

/-- Reflection at a source `k`, which replaces the space at `k` by the cokernel of the total map out
of it. The comparisons with the cokernel and with the old spaces at the other vertices are those of
`CategoryTheory.Inserter.FamilyRep.VertexDuality.sourceReflection`. -/
noncomputable abbrev sourceReflection (hk : ∀ i, Subsingleton (S.M i k)) :
    S.Rep ⥤ (S.reflectAt k h).Rep :=
  (S.sourceDuality h hk).sourceReflection

/-- Reflection at a sink `k` kills the vertex simple at `k`. -/
theorem isZero_sinkReflection_vertexSimple (hk : ∀ j, Subsingleton (S.M k j)) :
    IsZero ((S.sinkReflection h hk).obj (S.vertexSimple k)) :=
  (S.sinkDuality h hk).isZero_sinkReflection_obj fun _ hi ↦
    FamilyRep.isZero_single_obj S.tensor k _ hi

/-- Reflection at a source `k` kills the vertex simple at `k`. -/
theorem isZero_sourceReflection_vertexSimple (hk : ∀ i, Subsingleton (S.M i k)) :
    IsZero ((S.sourceReflection h hk).obj (S.vertexSimple k)) :=
  (S.sourceDuality h hk).isZero_sourceReflection_obj fun _ hi ↦
    FamilyRep.isZero_single_obj S.tensor k _ hi

/-- Reflection at a sink `k` is an equivalence between the representations of `S` and of
`S.reflectAt k` without the vertex simple at `k` as a direct summand. Its inverse takes
cokernels. -/
noncomputable def sinkReflectionEquivalence (hk : ∀ j, Subsingleton (S.M k j)) :
    (S.withoutVertexSimple k).FullSubcategory ≌
      ((S.reflectAt k h).withoutVertexSimple k).FullSubcategory :=
  (S.sinkDuality h hk).withoutVertexSimpleEquivalence

/-- On underlying representations, the equivalence is the reflection functor at the sink. -/
theorem sinkReflectionEquivalence_functor_comp_ι (hk : ∀ j, Subsingleton (S.M k j)) :
    (S.sinkReflectionEquivalence h hk).functor ⋙
        ((S.reflectAt k h).withoutVertexSimple k).ι =
      (S.withoutVertexSimple k).ι ⋙ S.sinkReflection h hk :=
  (S.sinkDuality h hk).withoutVertexSimpleEquivalence_functor_comp_ι

/-- On underlying representations, the inverse is the cokernel reflection at the source `k` of
`S.reflectAt k`. -/
theorem sinkReflectionEquivalence_inverse_comp_ι (hk : ∀ j, Subsingleton (S.M k j)) :
    (S.sinkReflectionEquivalence h hk).inverse ⋙ (S.withoutVertexSimple k).ι =
      ((S.reflectAt k h).withoutVertexSimple k).ι ⋙ (S.sinkDuality h hk).sourceReflection :=
  (S.sinkDuality h hk).withoutVertexSimpleEquivalence_inverse_comp_ι

/-- Reflection at a source `k` is an equivalence between the representations of `S` and of
`S.reflectAt k` without the vertex simple at `k` as a direct summand. Its inverse takes kernels. -/
noncomputable def sourceReflectionEquivalence (hk : ∀ i, Subsingleton (S.M i k)) :
    (S.withoutVertexSimple k).FullSubcategory ≌
      ((S.reflectAt k h).withoutVertexSimple k).FullSubcategory :=
  (S.sourceDuality h hk).withoutVertexSimpleEquivalence.symm

/-- On underlying representations, the equivalence is the reflection functor at the source. -/
theorem sourceReflectionEquivalence_functor_comp_ι (hk : ∀ i, Subsingleton (S.M i k)) :
    (S.sourceReflectionEquivalence h hk).functor ⋙
        ((S.reflectAt k h).withoutVertexSimple k).ι =
      (S.withoutVertexSimple k).ι ⋙ S.sourceReflection h hk :=
  (S.sourceDuality h hk).withoutVertexSimpleEquivalence_inverse_comp_ι

/-- On underlying representations, the inverse is the kernel reflection at the sink `k` of
`S.reflectAt k`. -/
theorem sourceReflectionEquivalence_inverse_comp_ι (hk : ∀ i, Subsingleton (S.M i k)) :
    (S.sourceReflectionEquivalence h hk).inverse ⋙ (S.withoutVertexSimple k).ι =
      ((S.reflectAt k h).withoutVertexSimple k).ι ⋙ (S.sourceDuality h hk).sinkReflection :=
  (S.sourceDuality h hk).withoutVertexSimpleEquivalence_functor_comp_ι

end Functor

section Dimension

variable [Fintype ι]

/-- At a sink `k`, the `k`-th coordinate of `C x` only involves the ranks of the arrows into `k`. -/
theorem cartanMatrix_mulVec_apply_of_sink (S : Species.{u} ι)
    (hk : ∀ j, Subsingleton (S.M k j)) (x : ι → ℤ) :
    (S.cartanMatrix *ᵥ x) k = 2 * x k - ∑ i, Module.finrank (S.D k) (S.M i k) * x i := by
  have h0 (j : ι) : Module.finrank (S.D k)ᵐᵒᵖ (S.M k j) = 0 :=
    Module.finrank_zero_of_subsingleton
  simp [mulVec, dotProduct, cartanMatrix_apply, h0, sub_mul, Finset.sum_sub_distrib]

/-- Reflection at a sink `k` acts on dimension vectors by the simple reflection at `k` for the
Cartan matrix of `S`, if the vertex simple at `k` is not a direct summand. -/
theorem dimensionVector_sinkReflection (hk : ∀ j, Subsingleton (S.M k j)) {X : S.Rep}
    (hX : S.withoutVertexSimple k X) :
    (S.reflectAt k h).dimensionVector ((S.sinkReflection h hk).obj X) =
      S.dimensionVector X - Pi.single k ((S.cartanMatrix *ᵥ S.dimensionVector X) k) := by
  funext i
  by_cases hi : i = k
  · subst i
    have hd := (S.sinkDuality h hk).finrank_sinkReflection_obj_self hX
    simp only [finrank_tensor_obj] at hd
    have hz : (S.reflectAt k h).dimensionVector ((S.sinkReflection h hk).obj X) k +
        S.dimensionVector X k =
          ∑ i, Module.finrank (S.D k) (S.M i k) * S.dimensionVector X i := by
      simp only [dimensionVector_apply]
      exact_mod_cast hd
    rw [Pi.sub_apply, Pi.single_eq_same, S.cartanMatrix_mulVec_apply_of_sink hk, ← hz]
    ring
  · rw [Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero, dimensionVector_apply, dimensionVector_apply]
    exact congrArg Nat.cast ((S.sinkDuality h hk).finrank_sinkReflection_obj_of_ne X hi)

/-- Reflection at a source `k` acts on dimension vectors by the simple reflection at `k` for the
Cartan matrix of `S.reflectAt k`, if the vertex simple at `k` is not a direct summand. -/
theorem dimensionVector_sourceReflection (hk : ∀ i, Subsingleton (S.M i k)) {X : S.Rep}
    (hX : S.withoutVertexSimple k X) :
    (S.reflectAt k h).dimensionVector ((S.sourceReflection h hk).obj X) =
      S.dimensionVector X -
        Pi.single k (((S.reflectAt k h).cartanMatrix *ᵥ S.dimensionVector X) k) := by
  funext i
  by_cases hi : i = k
  · subst i
    have hd := (S.sourceDuality h hk).finrank_sourceReflection_obj_self hX
    simp only [finrank_tensor_obj] at hd
    have hz : (S.reflectAt k h).dimensionVector ((S.sourceReflection h hk).obj X) k +
        S.dimensionVector X k =
          ∑ i, Module.finrank ((S.reflectAt k h).D k) ((S.reflectAt k h).M i k) *
            S.dimensionVector X i := by
      simp only [dimensionVector_apply]
      exact_mod_cast hd
    rw [Pi.sub_apply, Pi.single_eq_same, cartanMatrix_mulVec_apply_of_sink _
      (subsingleton_reflectAt_M_of_source h hk), ← hz]
    ring
  · rw [Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero, dimensionVector_apply, dimensionVector_apply]
    exact congrArg Nat.cast ((S.sourceDuality h hk).finrank_sourceReflection_obj_of_ne X hi)

end Dimension

end TauCeti.Species
