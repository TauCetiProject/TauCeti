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
* `TauCeti.SmoothRep.quotientToCoinvariantsDesc`: the universal property of the projection. A
  morphism from `V` to the restriction of a representation of `G ⧸ N` factors through `V_N`.
* `TauCeti.SmoothRep.quotientToCoinvariantsFunctor_hom_ext`: the factorization is unique.
* `TauCeti.SmoothRep.quotientToCoinvariantsAdjunction`: the functor of coinvariants is left adjoint
  to restriction along `G → G ⧸ N`.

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
-- The definition is exposed because the statements below need it: the class `Coinvariants.mk _ v`
-- has the type of a vector of `(quotientToCoinvariantsFunctor A N).obj V` only after unfolding.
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
    V ⟶ (resFunctor.{w} A ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩).obj
      ((quotientToCoinvariantsFunctor A N).obj V) :=
  -- The restriction of the coinvariants along `mk'` is the `G`-representation `toCoinvariants`.
  ObjectProperty.homMk (Rep.toCoinvariantsMkQ V.obj N)

/-- The projection sends `v` to its class in the coinvariants. This is not a `simp` lemma, because
`simp` first rewrites the restricted representation in the type of its left side. -/
theorem quotientToCoinvariantsMkQ_hom_hom_apply (V : SmoothRep.{w} A G) (v : V.obj) :
    (quotientToCoinvariantsMkQ A N V).hom.hom v = Coinvariants.mk (V.obj.ρ.comp N.subtype) v :=
  (rfl)

/-- The projection `V ⟶ V_N` is natural in `V`. -/
@[reassoc]
theorem quotientToCoinvariantsMkQ_naturality {V W : SmoothRep.{w} A G} (f : V ⟶ W) :
    f ≫ quotientToCoinvariantsMkQ A N W =
      quotientToCoinvariantsMkQ A N V ≫
        (resFunctor.{w} A ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩).map
          ((quotientToCoinvariantsFunctor A N).map f) :=
  ObjectProperty.hom_ext _ <| Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl

variable {A N}

/-- Two morphisms out of the coinvariants `V_N` are equal if they agree after the projection
`V ⟶ V_N`. -/
@[ext]
theorem quotientToCoinvariantsFunctor_hom_ext {V : SmoothRep.{w} A G}
    {W : SmoothRep.{w} A (G ⧸ N)} {f g : (quotientToCoinvariantsFunctor A N).obj V ⟶ W}
    (h : quotientToCoinvariantsMkQ A N V ≫
        (resFunctor.{w} A ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩).map f =
      quotientToCoinvariantsMkQ A N V ≫
        (resFunctor.{w} A ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩).map g) : f = g :=
  ObjectProperty.hom_ext _ <| Rep.hom_ext <| IntertwiningMap.ext <| Coinvariants.hom_ext <|
    LinearMap.ext fun v ↦ congrArg (fun φ ↦ φ.hom.hom v) h

omit [SeparatelyContinuousMul G] in
/-- A morphism from `V` to the restriction of a representation `W` of `G ⧸ N` is constant on the
orbits of `N`. -/
private theorem hom_hom_ρ_apply_of_mem {V : SmoothRep.{w} A G} {W : SmoothRep.{w} A (G ⧸ N)}
    (f : V ⟶ (resFunctor.{w} A ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩).obj W) (n : N)
    (v : V.obj) : f.hom.hom (V.obj.ρ n v) = f.hom.hom v := by
  have h : W.obj.ρ (QuotientGroup.mk' N n) (f.hom.hom v) = f.hom.hom v := by
    have h1 : QuotientGroup.mk' N (n : G) = 1 := (QuotientGroup.eq_one_iff (n : G)).2 n.property
    exact (DFunLike.congr_fun ((congrArg W.obj.ρ h1).trans (map_one W.obj.ρ)) _).trans
      (one_apply_eq_self _)
  exact (Rep.hom_comm_apply f.hom (n : G) v).trans h

/-- **The universal property of the coinvariants.** A morphism from `V` to the restriction of a
smooth representation `W` of `G ⧸ N` factors through the projection `V ⟶ V_N`. -/
noncomputable def quotientToCoinvariantsDesc {V : SmoothRep.{w} A G} {W : SmoothRep.{w} A (G ⧸ N)}
    (f : V ⟶ (resFunctor.{w} A ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩).obj W) :
    (quotientToCoinvariantsFunctor A N).obj V ⟶ W :=
  ObjectProperty.homMk <| Rep.ofHom
    { Coinvariants.lift (V.obj.ρ.comp N.subtype) f.hom.hom.toLinearMap
        fun n ↦ LinearMap.ext fun v ↦ hom_hom_ρ_apply_of_mem f n v with
      isIntertwining' := fun q ↦ QuotientGroup.induction_on q fun g ↦
        Coinvariants.hom_ext <| LinearMap.ext fun v ↦ Rep.hom_comm_apply f.hom g v }

/-- The morphism out of the coinvariants induced by `f` sends the class of `v` to `f v`. -/
@[simp]
theorem quotientToCoinvariantsDesc_hom_hom_apply_mk {V : SmoothRep.{w} A G}
    {W : SmoothRep.{w} A (G ⧸ N)}
    (f : V ⟶ (resFunctor.{w} A ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩).obj W)
    (v : V.obj) :
    (quotientToCoinvariantsDesc f).hom.hom (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) =
      f.hom.hom v :=
  (rfl)

/-- The projection `V ⟶ V_N` followed by the morphism induced by `f` is `f`. Together with
`quotientToCoinvariantsFunctor_hom_ext`, this characterizes the induced morphism. -/
@[reassoc (attr := simp)]
theorem quotientToCoinvariantsMkQ_desc {V : SmoothRep.{w} A G} {W : SmoothRep.{w} A (G ⧸ N)}
    (f : V ⟶ (resFunctor.{w} A ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩).obj W) :
    quotientToCoinvariantsMkQ A N V ≫
      (resFunctor.{w} A ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩).map
        (quotientToCoinvariantsDesc f) = f :=
  ObjectProperty.hom_ext _ <| Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun v ↦
    quotientToCoinvariantsDesc_hom_hom_apply_mk f v

variable (A N)

/-- **Coinvariants are left adjoint to restriction** along the quotient map `G → G ⧸ N`. The unit is
the projection `V ⟶ V_N`, and the counit is the morphism induced by the identity. -/
noncomputable def quotientToCoinvariantsAdjunction :
    quotientToCoinvariantsFunctor.{w} A N ⊣
      resFunctor.{w} A ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩ :=
  Adjunction.mkOfHomEquiv
    { homEquiv V W :=
        { toFun f := quotientToCoinvariantsMkQ A N V ≫
            (resFunctor.{w} A ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩).map f
          invFun := quotientToCoinvariantsDesc
          left_inv _ := quotientToCoinvariantsFunctor_hom_ext (quotientToCoinvariantsMkQ_desc _)
          right_inv := quotientToCoinvariantsMkQ_desc }
      homEquiv_naturality_left_symm f g := quotientToCoinvariantsFunctor_hom_ext <| by
        simp only [Equiv.coe_fn_symm_mk]
        rw [quotientToCoinvariantsMkQ_desc, Functor.map_comp,
          ← quotientToCoinvariantsMkQ_naturality_assoc, quotientToCoinvariantsMkQ_desc]
      homEquiv_naturality_right f g := by
        simp only [Equiv.coe_fn_mk]
        rw [Functor.map_comp, Category.assoc] }

variable {A N}

/-- The adjunction sends a morphism out of `V_N` to its composite with the projection `V ⟶ V_N`. -/
@[simp]
theorem quotientToCoinvariantsAdjunction_homEquiv_apply {V : SmoothRep.{w} A G}
    {W : SmoothRep.{w} A (G ⧸ N)} (f : (quotientToCoinvariantsFunctor A N).obj V ⟶ W) :
    (quotientToCoinvariantsAdjunction A N).homEquiv V W f =
      quotientToCoinvariantsMkQ A N V ≫
        (resFunctor.{w} A ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩).map f := by
  rw [quotientToCoinvariantsAdjunction, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]

/-- The inverse of the adjunction is the morphism given by the universal property. -/
@[simp]
theorem quotientToCoinvariantsAdjunction_homEquiv_symm_apply {V : SmoothRep.{w} A G}
    {W : SmoothRep.{w} A (G ⧸ N)}
    (f : V ⟶ (resFunctor.{w} A ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩).obj W) :
    ((quotientToCoinvariantsAdjunction A N).homEquiv V W).symm f =
      quotientToCoinvariantsDesc f := by
  rw [Equiv.symm_apply_eq, quotientToCoinvariantsAdjunction_homEquiv_apply,
    quotientToCoinvariantsMkQ_desc]

/-- The unit of the adjunction is the projection `V ⟶ V_N`. -/
@[simp]
theorem quotientToCoinvariantsAdjunction_unit_app (V : SmoothRep.{w} A G) :
    (quotientToCoinvariantsAdjunction A N).unit.app V = quotientToCoinvariantsMkQ A N V := by
  rw [← Adjunction.homEquiv_id, quotientToCoinvariantsAdjunction_homEquiv_apply,
    CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The counit of the adjunction is the morphism induced by the identity. -/
@[simp]
theorem quotientToCoinvariantsAdjunction_counit_app (W : SmoothRep.{w} A (G ⧸ N)) :
    (quotientToCoinvariantsAdjunction A N).counit.app W =
      quotientToCoinvariantsDesc
        (𝟙 ((resFunctor.{w} A ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩).obj W)) := by
  rw [← Adjunction.homEquiv_symm_id, quotientToCoinvariantsAdjunction_homEquiv_symm_apply]

instance : (quotientToCoinvariantsFunctor.{w} A N).IsLeftAdjoint :=
  (quotientToCoinvariantsAdjunction A N).isLeftAdjoint

end SmoothRep

end TauCeti
