/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
public import TauCeti.RepresentationTheory.RestrictScalars
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Dual
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.TensorGenerator
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
import TauCeti.Algebra.Coalgebra.Comodule.Transport
import TauCeti.CategoryTheory.ObjectProperty.Biproducts
import TauCeti.RepresentationTheory.PeriodRing.RestrictScalars
import TauCeti.RepresentationTheory.PeriodRing.Subrepresentation

/-!
# Admissibility of homomorphisms into an affine group

Let `B` be a regular period ring over a field `F` with an action of a group `Γ`, let `K` be an
extension field of `F`, and let `φ : Γ → G(K)` be a homomorphism into the `K`-points of an affine
group `G` over `K`. Every algebraic representation of `G` gives a `K`-linear representation of `Γ`,
and one can ask whether it is `B`-admissible as a representation over `F`.

This file proves that the answer for one faithful representation of `G` decides the question for all
of them. So `B`-admissibility is a property of `φ`, and may be tested on any closed immersion of `G`
into a general linear group. The degree of `K` over `F` may be infinite, so an algebraic closure of
`ℚ_p` is allowed. For `F = ℚ_p` and `B = B_dR` this is the independence of the faithful
representation in the definition of a de Rham homomorphism from a Galois group to `G(K)`.

The proof uses that a faithful representation tensor-generates
(`TauCeti.FGComoduleCat.isTensorGenerator_iff_isFaithful`), and that admissible representations are
stable under tensor products and duals over `K`, direct sums, subrepresentations and quotients.
Continuity of `φ` plays no role.

Regularity of `B` is essential. Let `Γ` be the group of rational points of the Borel subgroup `G` of
`SL₂` over an infinite field `K = F`, acting on `B = O(SL₂)` by translations. Its invariants are the
constants. The standard representation of `G` on `K²` is faithful and has a bijective comparison
map, given by the universal matrix. One of its two characters does not, because its period
invariants are the two-dimensional space of sections of `𝒪(1)` on `ℙ¹`.

## Main results

* `TauCeti.Comodule.periodComparison_bijective_of_isFaithful`: if a faithful representation is
  admissible, then every representation is.
* `TauCeti.Comodule.periodComparison_bijective_iff_of_isFaithful`: two faithful representations are
  admissible simultaneously.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994), Exp. III.
* P. Deligne and J. S. Milne, *Tannakian categories*, Proposition 2.20.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.4.
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

namespace TauCeti.Comodule

universe u

variable {F E B Γ : Type*} {K H : Type u} [Field F] [Field K] [Algebra F K] [CommRing H]
  [HopfAlgebra K H] [Group Γ] [CommRing B] [Algebra F B] [MulSemiringAction Γ B]
  [SMulCommClass Γ F B] [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass Γ E B]

variable (F) in
/-- The representation of `Γ` over `F` on a comodule `M`, through `φ : Γ → G(K)`. -/
private noncomputable abbrev pullback (φ : Γ →* WithConv (H →ₐ[K] K)) (M : Type*)
    [AddCommGroup M] [Module K M] [Comodule K H M] [Module F M] [IsScalarTower F K M] :
    Representation F Γ M :=
  Representation.restrictScalars F ((basePointsRepresentation (H := H) M).comp φ)

section Closure

variable {φ : Γ →* WithConv (H →ₐ[K] K)} {M N : Type*} [AddCommGroup M] [Module K M]
  [Comodule K H M] [Module F M] [IsScalarTower F K M] [AddCommGroup N] [Module K N]
  [Comodule K H N] [Module F N] [IsScalarTower F K N]

/-- A morphism of comodules intertwines the actions of `Γ` through `φ`. -/
private theorem map_pullback (f : Comodule.Hom K H M N) (γ : Γ) (m : M) :
    f.toLinearMap.restrictScalars F (pullback F φ M γ m) =
      pullback F φ N γ (f.toLinearMap.restrictScalars F m) := by
  simp

/-- Quotients of admissible representations are admissible. -/
private theorem bijective_of_surjective (h : IsRegularPeriodRing F E Γ B)
    (f : Comodule.Hom K H M N) (hf : Function.Surjective f)
    (hM : Function.Bijective ((pullback F φ M).periodComparison B E)) :
    Function.Bijective ((pullback F φ N).periodComparison B E) :=
  ⟨Representation.periodComparison_injective _ h,
    Representation.periodComparison_surjective_of_surjective B E (f.toLinearMap.restrictScalars F)
      (map_pullback f) hf hM.2⟩

/-- Subrepresentations of admissible representations are admissible. -/
private theorem bijective_of_injective (h : IsRegularPeriodRing F E Γ B)
    (f : Comodule.Hom K H M N) (hf : Function.Injective f)
    (hN : Function.Bijective ((pullback F φ N).periodComparison B E)) :
    Function.Bijective ((pullback F φ M).periodComparison B E) :=
  Representation.periodComparison_bijective_of_injective h hN
    (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (f.toLinearMap.restrictScalars F)
      (map_pullback f)) hf

end Closure

section Property

variable (F E B) in
/-- The finite-dimensional representations of an affine group over `K` whose pullback along
`φ : Γ → G(K)` is `B`-admissible over `F`. The `F`-vector space structure is determined by the
`K`-vector space structure, so quantifying over it is harmless. -/
private def admissible (φ : Γ →* WithConv (H →ₐ[K] K)) :
    ObjectProperty (FGComoduleCat.{u, u, u} K H) := fun X ↦
  ∀ (_ : Module F X) (_ : IsScalarTower F K X),
    Function.Bijective ((pullback F φ X).periodComparison B E)

variable {φ : Γ →* WithConv (H →ₐ[K] K)}

/-- A quotient of an admissible representation is admissible. The source need not be bundled, and
its `F`-vector space structure is unrelated to that of `X`. -/
private theorem admissible_of_surjective (h : IsRegularPeriodRing F E Γ B) {M : Type*}
    [AddCommGroup M] [Module K M] [Comodule K H M] [Module F M] [IsScalarTower F K M]
    {X : FGComoduleCat.{u, u, u} K H} (f : Comodule.Hom K H M X) (hf : Function.Surjective f)
    (hM : Function.Bijective ((pullback F φ M).periodComparison B E)) : admissible F E B φ X := by
  intro _ _
  exact bijective_of_surjective h f hf hM

/-- Admissibility passes to subobjects. -/
private theorem admissible_isClosedUnderSubobjects (h : IsRegularPeriodRing F E Γ B) :
    (admissible F E B φ).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY := by
    intro _ _
    let _ : Module F Y := Module.compHom Y (algebraMap F K)
    have : IsScalarTower F K Y := .of_algebraMap_smul fun _ _ ↦ rfl
    exact bijective_of_injective h f.hom (FGComoduleCat.injective_of_mono f) (hY _ this)

/-- Admissibility passes to quotient objects. -/
private theorem admissible_isClosedUnderQuotients (h : IsRegularPeriodRing F E Γ B) :
    (admissible F E B φ).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX := by
    let _ : Module F X := Module.compHom X (algebraMap F K)
    have : IsScalarTower F K X := .of_algebraMap_smul fun _ _ ↦ rfl
    exact admissible_of_surjective h f.hom (FGComoduleCat.surjective_of_epi f) (hX _ this)

/-- Admissibility passes to finite direct sums. -/
private theorem admissible_isClosedUnderFiniteProducts (h : IsRegularPeriodRing F E Γ B) :
    (admissible F E B φ).IsClosedUnderFiniteProducts := by
  have := admissible_isClosedUnderSubobjects (φ := φ) h
  refine ObjectProperty.isClosedUnderFiniteProducts_of_prop_biproduct _ fun J _ X hX ↦ ?_
  intro _ _
  have := Fintype.ofFinite J
  let _ (j : J) : Module F (X j) := Module.compHom (X j) (algebraMap F K)
  have (j : J) : IsScalarTower F K (X j) := .of_algebraMap_smul fun _ _ ↦ rfl
  refine ⟨Representation.periodComparison_injective _ h,
    Representation.periodComparison_surjective_of_span_eq_top B E
      (fun j ↦ (biproduct.ι X j).hom.toLinearMap.restrictScalars F)
      (fun j ↦ map_pullback (biproduct.ι X j).hom) (Submodule.eq_top_iff'.2 fun x ↦ ?_)
      fun j ↦ (hX j _ inferInstance).2⟩
  -- Every vector is the sum of its components.
  have hx : ∑ j, (biproduct.ι X j).hom ((biproduct.π X j).hom x) = x :=
    (FGComoduleCat.sum_apply _ _ _).symm.trans
      (ConcreteCategory.congr_hom (biproduct.total (f := X)) x)
  rw [← hx]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span (Set.mem_iUnion.2 ⟨j, _, rfl⟩)

/-- The unit is admissible, and tensor products of admissible representations are. -/
private theorem admissible_isMonoidal (h : IsRegularPeriodRing F E Γ B) :
    (admissible F E B φ).IsMonoidal where
  prop_unit := by
    intro _ _
    refine ⟨Representation.periodComparison_injective _ h, ?_⟩
    -- The coaction of the unit object is the trivial one, by definition.
    have htriv : pullback F φ (𝟙_ (FGComoduleCat.{u, u, u} K H) :) =
        Representation.trivial F Γ (𝟙_ (FGComoduleCat.{u, u, u} K H) :) := by
      ext γ x
      rw [Representation.restrictScalars_apply, Representation.trivial_apply]
      exact basePointsRepresentation_eq_of_coact_eq_tmul_one x
        (Comodule.trivial_coact_apply (R := K) (C := H) (M := K) x) _
    rw [htriv]
    exact Representation.periodComparison_surjective_trivial B E
  prop_tensor X Y hX hY := by
    let _ : Module F X := Module.compHom X (algebraMap F K)
    have : IsScalarTower F K X := .of_algebraMap_smul fun _ _ ↦ rfl
    let _ : Module F Y := Module.compHom Y (algebraMap F K)
    have : IsScalarTower F K Y := .of_algebraMap_smul fun _ _ ↦ rfl
    -- The object `X ⊗ Y` is `X ⊗[K] Y` with the coaction `Comodule.tensor`, by definition.
    let _ : Comodule K H (X ⊗[K] Y) := Comodule.tensor _ _ _ _
    have htensor : ((basePointsRepresentation (H := H) (X ⊗[K] Y)).comp φ) =
        Representation.tprod ((basePointsRepresentation (H := H) X).comp φ)
          ((basePointsRepresentation (H := H) Y).comp φ) := by
      ext γ x y
      exact basePointsRepresentation_tensor_tmul (φ γ) x y
    refine admissible_of_surjective h (Comodule.Hom.id (R := K) (C := H) (M := X ⊗[K] Y))
      Function.surjective_id ⟨Representation.periodComparison_injective _ h, ?_⟩
    rw [pullback, htensor]
    exact Representation.periodComparison_surjective_restrictScalars_tprod B E
      (hX _ inferInstance).2 (hY _ inferInstance).2

/-- The dual of an admissible representation is admissible. -/
private theorem admissible_dual (h : IsRegularPeriodRing F E Γ B)
    {X : FGComoduleCat.{u, u, u} K H} (hX : admissible F E B φ X) : admissible F E B φ Xᘁ := by
  let _ : Module F X := Module.compHom X (algebraMap F K)
  have : IsScalarTower F K X := .of_algebraMap_smul fun _ _ ↦ rfl
  -- The object `Xᘁ` is `Module.Dual K X` with the coaction `Comodule.dual`, by definition.
  let _ : Comodule K H (Module.Dual K X) := Comodule.dual _ _ _
  have hdual : ((basePointsRepresentation (H := H) (Module.Dual K X)).comp φ) =
      Representation.dual ((basePointsRepresentation (H := H) X).comp φ) := by
    ext γ f x
    simp [basePointsRepresentation_dual_apply, Module.Dual.transpose_apply]
  refine admissible_of_surjective h (Comodule.Hom.id (R := K) (C := H) (M := Module.Dual K X))
    Function.surjective_id ?_
  rw [pullback, hdual]
  exact Representation.periodComparison_bijective_restrictScalars_dual h (hX _ inferInstance)

end Property

/-- If the pullback of a faithful representation is admissible, so is that of every
finite-dimensional representation, on a space in any universe. -/
private theorem bijective_of_isFaithful_of_finite (h : IsRegularPeriodRing F E Γ B)
    (φ : Γ →* WithConv (H →ₐ[K] K)) {V : Type u} [AddCommGroup V] [Module K V] [Comodule K H V]
    [Module F V] [IsScalarTower F K V] (hV : IsFaithful (k := K) (H := H) (V := V))
    (hbij : Function.Bijective ((pullback F φ V).periodComparison B E)) (M : Type*)
    [AddCommGroup M] [Module K M] [Comodule K H M] [FiniteDimensional K M] [Module F M]
    [IsScalarTower F K M] : Function.Bijective ((pullback F φ M).periodComparison B E) := by
  have := hV.finite
  have := admissible_isClosedUnderSubobjects (φ := φ) h
  have := admissible_isClosedUnderQuotients (φ := φ) h
  have := admissible_isClosedUnderFiniteProducts (φ := φ) h
  have := admissible_isMonoidal (φ := φ) h
  -- The object `.of V` is `V` with its coaction, by definition (`FGComoduleCat.of_coact`).
  have hX : admissible F E B φ (.of (R := K) (C := H) V) :=
    admissible_of_surjective h (Comodule.Hom.id (R := K) (C := H) (M := V))
      Function.surjective_id hbij
  have htop := ((FGComoduleCat.isTensorGenerator_iff_isFaithful
    (X := .of (R := K) (C := H) V)).2 hV).eq_top hX (admissible_dual h hX)
  -- Move `M` to the universe of `K`.
  let e := (Module.finBasis K M).equivFun
  let _ : Comodule K H (Fin (Module.finrank K M) → K) := Transport e
  have hM : admissible F E B φ (.of (R := K) (C := H) (Fin (Module.finrank K M) → K)) := by
    rw [htop]
    trivial
  exact bijective_of_injective h (transportToHom e)
    (by simpa only [funext (transportToHom_apply e)] using e.injective) (hM _ inferInstance)

/-- **Admissibility is tested on one faithful representation.** Let `B` be a regular period ring
over `F`, let `K` be an extension of `F`, and let `φ : Γ → G(K)` be a homomorphism to the points of
an affine group. If the pullback of one faithful finite-dimensional algebraic representation `V` of
`G` is `B`-admissible over `F`, then so is the pullback of every algebraic representation `M`. -/
theorem periodComparison_bijective_of_isFaithful (h : IsRegularPeriodRing F E Γ B)
    (φ : Γ →* WithConv (H →ₐ[K] K)) {V : Type u} [AddCommGroup V] [Module K V] [Comodule K H V]
    [Module F V] [IsScalarTower F K V] (hV : IsFaithful (k := K) (H := H) (V := V))
    (hbij : Function.Bijective ((Representation.restrictScalars F
      ((basePointsRepresentation (H := H) V).comp φ)).periodComparison B E))
    (M : Type*) [AddCommGroup M] [Module K M] [Comodule K H M] [Module F M] [IsScalarTower F K M] :
    Function.Bijective ((Representation.restrictScalars F
      ((basePointsRepresentation (H := H) M).comp φ)).periodComparison B E) := by
  -- The representation `M` is the union of its finite-dimensional subrepresentations.
  choose N hN hmem using Subcomodule.exists_finite_subcomodule_mem (R := K) (C := H) (M := M)
  refine ⟨Representation.periodComparison_injective _ h,
    Representation.periodComparison_surjective_of_span_eq_top B E
      (fun m ↦ (N m).subtype.toLinearMap.restrictScalars F) (fun m ↦ map_pullback (N m).subtype)
      (Submodule.eq_top_iff'.2 fun m ↦ Submodule.subset_span
        (Set.mem_iUnion.2 ⟨m, ⟨m, hmem m⟩, by simp⟩)) fun m ↦ ?_⟩
  have : FiniteDimensional K (N m) := hN m
  exact (bijective_of_isFaithful_of_finite h φ hV hbij (N m)).2

/-- **Admissibility does not depend on the faithful representation.** Let `B` be a regular period
ring over `F`, let `K` be an extension of `F`, and let `φ : Γ → G(K)` be a homomorphism to the
points of an affine group. The pullbacks of two faithful finite-dimensional algebraic
representations of `G` are `B`-admissible over `F` simultaneously. -/
theorem periodComparison_bijective_iff_of_isFaithful (h : IsRegularPeriodRing F E Γ B)
    (φ : Γ →* WithConv (H →ₐ[K] K)) {V W : Type u} [AddCommGroup V] [Module K V] [Comodule K H V]
    [Module F V] [IsScalarTower F K V] [AddCommGroup W] [Module K W] [Comodule K H W] [Module F W]
    [IsScalarTower F K W] (hV : IsFaithful (k := K) (H := H) (V := V))
    (hW : IsFaithful (k := K) (H := H) (V := W)) :
    Function.Bijective ((Representation.restrictScalars F
        ((basePointsRepresentation (H := H) V).comp φ)).periodComparison B E) ↔
      Function.Bijective ((Representation.restrictScalars F
        ((basePointsRepresentation (H := H) W).comp φ)).periodComparison B E) :=
  ⟨fun hbij ↦ periodComparison_bijective_of_isFaithful h φ hV hbij W,
    fun hbij ↦ periodComparison_bijective_of_isFaithful h φ hW hbij V⟩

end TauCeti.Comodule
