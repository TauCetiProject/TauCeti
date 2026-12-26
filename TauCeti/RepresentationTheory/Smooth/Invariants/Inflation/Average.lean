/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.Invariants.Inflation
public import TauCeti.RepresentationTheory.Smooth.Res.Exact
import TauCeti.Algebra.Homology.DerivedCategory.Adjunction

/-!
# Invariants under a compact kernel are left adjoint to inflation

Let `φ : G → Q` be a continuous homomorphism of topological groups that is an open quotient map.
For each kernel, the invariants `V ↦ V^{ker φ}` of smooth representations are right adjoint to
inflation. Let the kernel be compact of invertible pro-order in the coefficient ring. Then averaging
over the kernel is a `G`-equivariant projection of `V` onto `V^{ker φ}`, and the invariants are also
left adjoint to inflation, with this projection as the unit.

Both functors are then exact, and inflation is fully faithful. So the derived functor of inflation
is fully faithful: a complex of smooth representations of `Q` has the same morphisms in the derived
category of `Q` as in the derived category of `G`.

This is the smooth version of `Rep.kerInvariantsResAdjunction`, which treats a finite kernel.

## Main definitions

* `TauCeti.SmoothRep.kerAverage`: the averaging projection of `V` onto the inflation of `V^{ker φ}`.
* `TauCeti.SmoothRep.kerInvariantsResAdjunction`: the invariants are left adjoint to inflation.
* `TauCeti.SmoothRep.fullyFaithfulMapDerivedCategoryResFunctor`: inflation is fully faithful on
  derived categories.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, p. 11, and §3.3, Proposition 10(2), p. 17, for averaging and
  the exactness of invariants.
-/

public section

open CategoryTheory CategoryTheory.Limits Representation

namespace TauCeti.SmoothRep

universe w u v v' w₁ w₂

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {Q : Type v'} [Group Q] [TopologicalSpace Q] {φ : G →ₜ* Q}
  (hφ : IsOpenQuotientMap φ) [CompactSpace (φ : G →* Q).ker]
  (hU : HasUnitProOrder A (φ : G →* Q).ker)

omit [SeparatelyContinuousMul G] [CompactSpace (φ : G →* Q).ker] in
/-- A smooth representation of `G` is smooth as a representation of the kernel of `φ`. -/
instance isSmooth_ρ_comp_ker_subtype (V : SmoothRep.{w} A G) :
    IsSmooth (V.obj.ρ.comp (φ : G →* Q).ker.subtype) :=
  have : IsSmooth V.obj.ρ := inferInstance
  IsSmooth.comp (ρ := V.obj.ρ) continuous_subtypeVal

/-- **The averaging projection onto the invariants of the kernel**, as a morphism from a smooth
representation `V` of `G` to the inflation of `V^{ker φ}`. -/
noncomputable def kerAverage (V : SmoothRep.{w} A G) :
    V ⟶ (resFunctor A φ).obj ((kerInvariantsFunctor A φ hφ).obj V) :=
  ObjectProperty.homMk <| Rep.ofHom
    ⟨(smoothAverage (V.obj.ρ.comp (φ : G →* Q).ker.subtype) hU).codRestrict _
      (smoothAverage_apply_mem_invariants (V.obj.ρ.comp (φ : G →* Q).ker.subtype) hU), fun g ↦ by
        refine LinearMap.ext fun v ↦ Subtype.ext ?_
        exact (smoothAverage_apply_comm_of_normal V.obj.ρ _ hU g v).trans
          (Rep.coe_kerInvariants_ρ_apply (φ : G →* Q) hφ.surjective V.obj g
            ⟨_, smoothAverage_apply_mem_invariants
              (V.obj.ρ.comp (φ : G →* Q).ker.subtype) hU v⟩).symm⟩

/-- The averaging projection applies the averaging operator of the kernel. It is not a `simp` lemma,
since `simp` rewrites the functor objects in the type of its left-hand side. -/
theorem coe_kerAverage_hom_hom_apply (V : SmoothRep.{w} A G) (v : V.obj) :
    Subtype.val (p := (· ∈ invariants (V.obj.ρ.comp (φ : G →* Q).ker.subtype)))
        ((kerAverage hφ hU V).hom.hom v) =
      smoothAverage (V.obj.ρ.comp (φ : G →* Q).ker.subtype) hU v :=
  (rfl)

/-- The averaging projection fixes the invariant vectors. It is not a `simp` lemma, for the same
reason as `coe_kerAverage_hom_hom_apply`. -/
theorem kerAverage_hom_hom_apply_coe (V : SmoothRep.{w} A G)
    (v : invariants (V.obj.ρ.comp (φ : G →* Q).ker.subtype)) :
    (kerAverage hφ hU V).hom.hom (v : V.obj) = v :=
  Subtype.ext (smoothAverage_apply_of_mem_invariants
    (V.obj.ρ.comp (φ : G →* Q).ker.subtype) hU v.property)

/-- **Invariants under a compact kernel of invertible pro-order are left adjoint to inflation.** The
unit is the averaging projection `kerAverage`. For an arbitrary kernel the invariants are right
adjoint to inflation, by `resKerInvariantsAdjunction`. -/
noncomputable def kerInvariantsResAdjunction :
    kerInvariantsFunctor.{w} A φ hφ ⊣ resFunctor A φ :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := kerAverage hφ hU
          naturality V W f := by
            ext v
            have h := (f.hom.hom.res (φ : G →* Q).ker.subtype).map_smoothAverage _ hU v
            rw [IntertwiningMap.coe_res] at h
            exact Subtype.ext h.symm }
      counit := inv (resKerInvariantsAdjunction A φ hφ).unit
      left_triangle := by
        ext1; ext1 V
        have h : (kerInvariantsFunctor A φ hφ).map (kerAverage hφ hU V) =
            (resKerInvariantsAdjunction A φ hφ).unit.app ((kerInvariantsFunctor A φ hφ).obj V) := by
          ext v
          exact Subtype.ext <|
            (coe_kerInvariantsFunctor_map_hom_hom_apply A φ hφ (kerAverage hφ hU V) v).trans <|
              (kerAverage_hom_hom_apply_coe hφ hU V v).trans
                (coe_resKerInvariantsAdjunction_unit_app_hom_hom_apply A φ hφ _ v).symm
        simp [h]
      right_triangle := by
        ext1; ext1 M
        have h : kerAverage hφ hU ((resFunctor A φ).obj M) =
            (resFunctor A φ).map ((resKerInvariantsAdjunction A φ hφ).unit.app M) := by
          ext m
          have hm := coe_resKerInvariantsAdjunction_unit_app_hom_hom_apply A φ hφ M m
          have := kerAverage_hom_hom_apply_coe hφ hU ((resFunctor A φ).obj M)
            (((resKerInvariantsAdjunction A φ hφ).unit.app M).hom.hom m)
          rw [hm] at this
          exact this
        simp [h] }

/-- The unit of the adjunction is the averaging projection. -/
@[simp]
theorem kerInvariantsResAdjunction_unit_app (V : SmoothRep.{w} A G) :
    (kerInvariantsResAdjunction hφ hU).unit.app V = kerAverage hφ hU V :=
  (rfl)

/-- The counit of the adjunction is the inverse of the unit of the adjunction between inflation and
invariants. -/
theorem kerInvariantsResAdjunction_counit :
    (kerInvariantsResAdjunction.{w} hφ hU).counit =
      inv (resKerInvariantsAdjunction A φ hφ).unit :=
  (rfl)

/-- **Inflation is fully faithful on derived categories** if the kernel is compact of invertible
pro-order in `A`. -/
noncomputable def fullyFaithfulMapDerivedCategoryResFunctor [SeparatelyContinuousMul Q]
    [HasDerivedCategory.{w₁} (SmoothRep.{w} A G)] [HasDerivedCategory.{w₂} (SmoothRep.{w} A Q)] :
    (resFunctor.{w} A φ).mapDerivedCategory.FullyFaithful :=
  haveI := preservesFiniteColimits_kerInvariantsFunctor.{w} hφ hU
  haveI := full_resFunctor.{w} (A := A) φ hφ.surjective
  (kerInvariantsResAdjunction hφ hU).fullyFaithfulMapDerivedCategory

end TauCeti.SmoothRep
