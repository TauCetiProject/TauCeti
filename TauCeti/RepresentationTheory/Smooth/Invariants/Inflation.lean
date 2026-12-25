/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Inflation
public import TauCeti.RepresentationTheory.Smooth.Invariants
public import TauCeti.RepresentationTheory.Smooth.Res
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.CategoryTheory.Linear.LinearFunctor
import TauCeti.RepresentationTheory.Smooth.Invariants.Exact

/-!
# Inflation of smooth representations and invariants under the kernel

Let `φ : G → Q` be a continuous homomorphism of topological groups that is an open quotient map,
for instance the projection onto the quotient by a normal subgroup. Restriction along `φ` is
*inflation*: it regards a smooth representation of `Q` as a smooth representation of `G` with
trivial action of the kernel. For a smooth representation `V` of `G`, the invariants `V^{ker φ}`
are a smooth representation of `Q`, and the functor `V ↦ V^{ker φ}` is right adjoint to inflation.
Inflation is fully faithful, so the unit of the adjunction is an isomorphism.

If the kernel is compact and has invertible pro-order in the coefficient ring, then this functor is
exact, since surjections are surjective on the invariants.

This is the smooth version of the adjunction `Rep.resKerInvariantsAdjunction` for abstract
representations. The left adjoint of inflation along the projection `G → G ⧸ N` is the functor of
coinvariants `TauCeti.SmoothRep.quotientToCoinvariantsFunctor`.

## Main definitions

* `TauCeti.SmoothRep.kerInvariantsFunctor`: the functor `V ↦ V^{ker φ}` from smooth representations
  of `G` to smooth representations of `Q`.
* `TauCeti.SmoothRep.resKerInvariantsAdjunction`: inflation is left adjoint to it.

## Main results

* `TauCeti.SmoothRep.isIso_resKerInvariantsAdjunction_unit`: the unit is an isomorphism.
* `TauCeti.SmoothRep.preservesFiniteColimits_kerInvariantsFunctor`: exactness for a compact kernel
  of invertible pro-order.
-/

public section

open CategoryTheory CategoryTheory.Limits Representation

namespace TauCeti.SmoothRep

universe w u v v'

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  {Q : Type v'} [Group Q] [TopologicalSpace Q] (φ : G →ₜ* Q) (hφ : IsOpenQuotientMap φ)

/-- The invariants of a smooth representation of `G` under the kernel of an open quotient map
`φ : G → Q` are a smooth representation of `Q`. -/
theorem isSmooth_kerInvariants (V : SmoothRep.{w} A G) :
    IsSmooth (Rep.kerInvariants (φ : G →* Q) hφ.surjective V.obj).ρ where
  isOpen_stabilizer v := by
    -- The preimage in `G` of the stabilizer of `v` is the stabilizer in `G` of the vector `v`.
    rw [← hφ.isQuotientMap.isOpen_preimage]
    convert IsSmooth.isOpen_stabilizer (ρ := V.obj.ρ) (v : V.obj) using 1
    ext g
    simp only [Set.mem_preimage, SetLike.mem_coe, mem_stabilizer]
    rw [Subtype.ext_iff]
    exact Eq.congr_left (Rep.coe_kerInvariants_ρ_apply (φ : G →* Q) hφ.surjective V.obj g v)

/-- **Invariants under the kernel as a functor of smooth representations.** For an open quotient map
`φ : G → Q`, the functor sends a smooth representation `V` of `G` to the smooth representation
`V^{ker φ}` of `Q`, on which `φ g` acts as `g`. It lifts `Rep.kerInvariantsFunctor`. -/
-- The definition is exposed because a vector of `(kerInvariantsFunctor A φ hφ).obj V` has the type
-- of an invariant vector of `V` only after unfolding.
@[expose] noncomputable def kerInvariantsFunctor : SmoothRep.{w} A G ⥤ SmoothRep.{w} A Q :=
  ObjectProperty.lift _ (ι A G ⋙ Rep.kerInvariantsFunctor A (φ : G →* Q) hφ.surjective)
    (isSmooth_kerInvariants A φ hφ)

/-- The representation underlying the invariants of `V` is `Rep.kerInvariants`. -/
@[simp]
theorem kerInvariantsFunctor_obj_obj (V : SmoothRep.{w} A G) :
    ((kerInvariantsFunctor A φ hφ).obj V).obj =
      Rep.kerInvariants (φ : G →* Q) hφ.surjective V.obj :=
  (rfl)

/-- Taking invariants of smooth representations and then forgetting smoothness is taking invariants
in `Rep`. -/
theorem kerInvariantsFunctor_comp_ι :
    kerInvariantsFunctor.{w} A φ hφ ⋙ ι A Q =
      ι A G ⋙ Rep.kerInvariantsFunctor A (φ : G →* Q) hφ.surjective :=
  (rfl)

/-- On invariant vectors, the functor of invariants applies the underlying map of `f`. -/
@[simp]
theorem coe_kerInvariantsFunctor_map_hom_hom_apply {V W : SmoothRep.{w} A G} (f : V ⟶ W)
    (v : invariants (V.obj.ρ.comp (φ : G →* Q).ker.subtype)) :
    Subtype.val (((kerInvariantsFunctor A φ hφ).map f).hom.hom v) = f.hom.hom v :=
  (rfl)

/-- Taking invariants of smooth representations is additive. -/
instance additive_kerInvariantsFunctor : (kerInvariantsFunctor.{w} A φ hφ).Additive :=
  have : (kerInvariantsFunctor.{w} A φ hφ ⋙ ι A Q).Additive := by
    rw [kerInvariantsFunctor_comp_ι]
    infer_instance
  Functor.additive_of_comp_faithful _ (ι A Q)

/-- Taking invariants of smooth representations is `A`-linear. -/
instance linear_kerInvariantsFunctor : (kerInvariantsFunctor.{w} A φ hφ).Linear A :=
  have : (kerInvariantsFunctor.{w} A φ hφ ⋙ ι A Q).Linear A := by
    rw [kerInvariantsFunctor_comp_ι]
    infer_instance
  Functor.linear_of_comp_faithful A _ (ι A Q)

/-- **Inflation of smooth representations is left adjoint to invariants under the kernel.** This is
the adjunction `Rep.resKerInvariantsAdjunction` for all representations, restricted to the smooth
ones. -/
noncomputable def resKerInvariantsAdjunction :
    resFunctor.{w} A φ ⊣ kerInvariantsFunctor A φ hφ :=
  -- Both functors commute with the inclusion into all representations by definition.
  (Rep.resKerInvariantsAdjunction A (φ : G →* Q) hφ.surjective).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _)

/-- The unit of the adjunction views `m : M` as an invariant vector of the inflation of `M`. -/
theorem coe_resKerInvariantsAdjunction_unit_app_hom_hom_apply (M : SmoothRep.{w} A Q) (m : M.obj) :
    Subtype.val (((resKerInvariantsAdjunction A φ hφ).unit.app M).hom.hom m) = m := by
  have h := Adjunction.map_restrictFullyFaithful_unit_app (L := resFunctor.{w} A φ)
    (R := kerInvariantsFunctor A φ hφ)
    (Rep.resKerInvariantsAdjunction A (φ : G →* Q) hφ.surjective) (ObjectProperty.fullyFaithfulι _)
    (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _) M
  -- The comparison isomorphisms of the restricted adjunction are identities.
  exact (congrArg (fun f ↦ Subtype.val (f.hom m)) h).trans
    (Rep.coe_resKerInvariantsAdjunction_unit_app_hom_apply (φ : G →* Q) hφ.surjective M.obj m)

/-- Under the adjunction, a `G`-map `f : M → V` from an inflated representation corresponds to the
map `M → V^{ker φ}` with the same values. -/
@[simp]
theorem coe_resKerInvariantsAdjunction_homEquiv_apply_hom_hom_apply {M : SmoothRep.{w} A Q}
    {V : SmoothRep.{w} A G} (f : (resFunctor A φ).obj M ⟶ V) (m : M.obj) :
    Subtype.val (((resKerInvariantsAdjunction A φ hφ).homEquiv M V f).hom.hom m) = f.hom.hom m := by
  rw [Adjunction.homEquiv_unit]
  exact (coe_kerInvariantsFunctor_map_hom_hom_apply A φ hφ f _).trans
    (congrArg f.hom.hom (coe_resKerInvariantsAdjunction_unit_app_hom_hom_apply A φ hφ M m))

/-- The counit of the adjunction is the inclusion `V^{ker φ} → V`. -/
theorem resKerInvariantsAdjunction_counit_app_hom_hom_apply (V : SmoothRep.{w} A G)
    (v : invariants (V.obj.ρ.comp (φ : G →* Q).ker.subtype)) :
    ((resKerInvariantsAdjunction A φ hφ).counit.app V).hom.hom v = (v : V.obj) := by
  have h := Adjunction.map_restrictFullyFaithful_counit_app (L := resFunctor.{w} A φ)
    (R := kerInvariantsFunctor A φ hφ)
    (Rep.resKerInvariantsAdjunction A (φ : G →* Q) hφ.surjective) (ObjectProperty.fullyFaithfulι _)
    (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _) V
  -- The comparison isomorphisms of the restricted adjunction are identities.
  exact (congrArg (fun f ↦ f.hom v) h).trans
    (Rep.resKerInvariantsAdjunction_counit_app_hom_apply (φ : G →* Q) hφ.surjective V.obj v)

/-- The unit of the adjunction is an isomorphism, since the kernel acts trivially on an inflated
representation. -/
instance isIso_resKerInvariantsAdjunction_unit :
    IsIso (resKerInvariantsAdjunction.{w} A φ hφ).unit :=
  have := full_resFunctor.{w} (A := A) φ hφ.surjective
  inferInstance

/-- Taking invariants of smooth representations under the kernel of `φ` preserves limits. -/
instance preservesLimits_kerInvariantsFunctor :
    PreservesLimits (kerInvariantsFunctor.{w} A φ hφ) :=
  (resKerInvariantsAdjunction A φ hφ).rightAdjoint_preservesLimits

variable {A φ}

/-- **Invariants under the kernel are exact** if the kernel of `φ` is compact and has invertible
pro-order in `A`: the functor `V ↦ V^{ker φ}` preserves finite colimits. It preserves finite limits
without a condition on the kernel. -/
theorem preservesFiniteColimits_kerInvariantsFunctor [SeparatelyContinuousMul G]
    [SeparatelyContinuousMul Q] [CompactSpace (φ : G →* Q).ker]
    (hU : HasUnitProOrder A (φ : G →* Q).ker) :
    PreservesFiniteColimits (kerInvariantsFunctor.{w} A φ hφ) := by
  have : (kerInvariantsFunctor.{w} A φ hφ).PreservesEpimorphisms :=
    ⟨fun f _ ↦ (epi_iff_surjective _).2
      (invariantsFunctor_map_surjective (φ : G →* Q).ker hU f ((epi_iff_surjective f).1 ‹_›))⟩
  have := Functor.preservesHomology_of_preservesEpis_and_kernels (kerInvariantsFunctor.{w} A φ hφ)
  exact Functor.preservesFiniteColimits_of_preservesHomology _

end TauCeti.SmoothRep
