/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.RepresentationTheory.Smooth.Res

/-!
# Coinvariants of smooth representations

Let `G` be a topological group with separately continuous multiplication and `N` a normal
subgroup. The `N`-coinvariants `V_N` of a smooth representation `V` of `G` form a smooth
representation of the quotient group `G ⧸ N` in the quotient topology: the stabilizer of a class
`mk v` contains the image of the stabilizer of `v`. This gives a functor from smooth
representations of `G` to smooth representations of `G ⧸ N`. Restricting along a continuous
homomorphism `M →ₜ* G ⧸ N` (`TauCeti.SmoothRep.resFunctor`) gives the Jacquet functor for a
Levi factor `M` of a parabolic subgroup `P = M ⋉ N`, taking `G = P`.

## Main definitions

* `TauCeti.SmoothRep.quotientToCoinvariantsFunctor`: the functor
  `SmoothRep A G ⥤ SmoothRep A (G ⧸ N)` sending `V` to `V_N`.
* `TauCeti.SmoothRep.quotientToCoinvariantsMkQ`: the projection `V ⟶ V_N`, as a morphism of
  smooth representations of `G`.

## Main results

* `Representation.instIsSmoothToCoinvariants`, `Representation.instIsSmoothQuotientToCoinvariants`:
  coinvariants of a smooth representation are smooth.
* `TauCeti.SmoothRep.quotientToCoinvariantsFunctor_obj_obj`,
  `TauCeti.SmoothRep.quotientToCoinvariantsFunctor_comp_ι`,
  `TauCeti.SmoothRep.quotientToCoinvariantsFunctor_map_hom_hom_apply_mk`: the functor agrees with
  Mathlib's `Rep.quotientToCoinvariantsFunctor`.
* `TauCeti.SmoothRep.quotientToCoinvariantsMkQ_hom_hom_apply`,
  `TauCeti.SmoothRep.quotientToCoinvariantsMkQ_naturality`: the projection sends `v` to its class
  and is natural in `V`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.1.
* C. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften **335**, Springer (2006), §2.4.
-/

public section

open CategoryTheory Representation

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module k V] (ρ : Representation k G V) (S : Subgroup G) [S.Normal]

/-- The `S`-coinvariants of a smooth representation of `G`, as a representation of `G`, are
smooth: the quotient map onto them is a surjective intertwining map. -/
instance instIsSmoothToCoinvariants [IsSmooth ρ] : IsSmooth (ρ.toCoinvariants S) :=
  IsSmooth.of_surjective (ρ := ρ) (ρ.toCoinvariantsMkQ S) (Coinvariants.mk_surjective _)

/-- The `S`-coinvariants of a smooth representation of `G`, as a representation of `G ⧸ S` in the
quotient topology, are smooth. -/
instance instIsSmoothQuotientToCoinvariants [IsSmooth ρ] :
    IsSmooth (ρ.quotientToCoinvariants S) :=
  instIsSmoothOfQuotient (ρ := ρ.toCoinvariants S) S

end Representation

namespace TauCeti

namespace SmoothRep

universe w u v

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] (N : Subgroup G) [N.Normal]

/-- **Coinvariants as a functor of smooth representations.** For a normal subgroup `N`, the functor
sending a smooth representation `V` of `G` to its `N`-coinvariants `V_N`, a smooth representation
of `G ⧸ N`. It lifts Mathlib's `Rep.quotientToCoinvariantsFunctor`. -/
@[expose] noncomputable def quotientToCoinvariantsFunctor :
    SmoothRep.{w} A G ⥤ SmoothRep.{w} A (G ⧸ N) :=
  ObjectProperty.lift _ (ι A G ⋙ Rep.quotientToCoinvariantsFunctor A N)
    fun V ↦ inferInstanceAs (IsSmooth (V.obj.ρ.quotientToCoinvariants N))

/-- The representation underlying the coinvariants of `V` is Mathlib's
`Rep.quotientToCoinvariants`. -/
@[simp]
theorem quotientToCoinvariantsFunctor_obj_obj (V : SmoothRep.{w} A G) :
    ((quotientToCoinvariantsFunctor A N).obj V).obj = V.obj.quotientToCoinvariants N :=
  (rfl)

/-- Taking coinvariants of smooth representations and then forgetting smoothness is taking
coinvariants in `Rep`. -/
theorem quotientToCoinvariantsFunctor_comp_ι :
    quotientToCoinvariantsFunctor.{w} A N ⋙ ι A (G ⧸ N) =
      ι A G ⋙ Rep.quotientToCoinvariantsFunctor A N :=
  (rfl)

/-- On the class of `v`, the functor of coinvariants applies the underlying map of `f` to `v`. -/
@[simp]
theorem quotientToCoinvariantsFunctor_map_hom_hom_apply_mk {V W : SmoothRep.{w} A G} (f : V ⟶ W)
    (v : V.obj) :
    ((quotientToCoinvariantsFunctor A N).map f).hom.hom
        (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) =
      Coinvariants.mk (W.obj.ρ.comp N.subtype) (f.hom.hom v) :=
  (rfl)

/-- **The projection `V ⟶ V_N`.** It is a morphism of smooth representations of `G`, where the
target is the coinvariants restricted along the quotient map `G → G ⧸ N`. -/
noncomputable def quotientToCoinvariantsMkQ (V : SmoothRep.{w} A G) :
    V ⟶ (resFunctor.{w} A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj
      ((quotientToCoinvariantsFunctor A N).obj V) :=
  -- The restriction of the coinvariants along `mk'` is the `G`-representation `toCoinvariants`.
  ObjectProperty.homMk (Rep.toCoinvariantsMkQ V.obj N)

/-- The projection sends `v` to its class in the coinvariants. -/
@[simp]
theorem quotientToCoinvariantsMkQ_hom_hom_apply (V : SmoothRep.{w} A G) (v : V.obj) :
    (quotientToCoinvariantsMkQ A N V).hom.hom v = Coinvariants.mk (V.obj.ρ.comp N.subtype) v :=
  (rfl)

/-- The projection `V ⟶ V_N` is natural in `V`. -/
@[reassoc]
theorem quotientToCoinvariantsMkQ_naturality {V W : SmoothRep.{w} A G} (f : V ⟶ W) :
    f ≫ quotientToCoinvariantsMkQ A N W =
      quotientToCoinvariantsMkQ A N V ≫
        (resFunctor.{w} A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).map
          ((quotientToCoinvariantsFunctor A N).map f) :=
  ObjectProperty.hom_ext _ <| Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl

end SmoothRep

end TauCeti
