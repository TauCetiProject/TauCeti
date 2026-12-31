/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Basic
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
public import TauCeti.RepresentationTheory.Smooth.Grothendieck
public import TauCeti.RepresentationTheory.Smooth.Invariants.Level
import TauCeti.RepresentationTheory.Smooth.Induction.Exact

/-!
# Invariants in two steps

Let `U` be a subgroup of a topological group `G`, let `φ : U → Q` be an open quotient map, and let
`V` be a smooth representation of `G` over a commutative ring `A`. The invariants `V^{ker φ}` are a
smooth representation of `Q` (`TauCeti.SmoothRep.smoothLevelInvariantsFunctor`). Let `S` be a
subgroup of `Q` with preimage `U'` in `U`, and let `ψ : S → R` be another open quotient map. Then
the invariants of `V^{ker φ}` under the kernel of `ψ` are the invariants of `V` under the kernel of
the composite `χ : U' → S → R`, as representations of `R`.

If `U` is open in `G`, the same holds for the derived functors, for complexes of smooth
representations without a bound: the functor `V ↦ V^{ker φ}` then has an exact left adjoint, so it
preserves K-injective complexes. For a normal subgroup `N` of `U`, the quotient map `φ : U → U ⧸ N`
`S = Q` and `R` the trivial group, this is the isomorphism `RΓ(U, L) ≅ RΓ(U ⧸ N, RΓ(N, L))` behind
the Hochschild–Serre spectral sequence.

## Main definitions

* `TauCeti.SmoothRep.smoothLevelInvariantsFunctorCompIso`: invariants in two steps.
* `TauCeti.SmoothRep.smoothLevelInvariantsRightDerivedFunctorCompIso`: derived invariants in two
  steps.

## Main results

* `TauCeti.SmoothRep.isKInjective_smoothLevelInvariantsFunctor`: for open `U`, taking invariants
  under `ker φ` preserves K-injective complexes.

## References

* J.-P. Serre, *Galois cohomology*, Chapter I, §2.6.
-/

public section

open CategoryTheory CategoryTheory.Limits Representation

namespace TauCeti.SmoothRep

universe w w₁ w₂ w₃ u v v₁ v₂

section Functor

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  {Q : Type v₁} [Group Q] [TopologicalSpace Q] {R : Type v₂} [Group R] [TopologicalSpace R]
  {U U' : Subgroup G} {φ : U →ₜ* Q} (hφ : IsOpenQuotientMap φ)
  {S : Subgroup Q} {ψ : S →ₜ* R} (hψ : IsOpenQuotientMap ψ)
  {χ : U' →ₜ* R} (hχ : IsOpenQuotientMap χ) (hU : U' ≤ U) (hS : ∀ x : U, φ x ∈ S → (x : G) ∈ U')
  (h : ∀ x : U', ∃ hx : φ (Subgroup.inclusion hU x) ∈ S, χ x = ψ ⟨_, hx⟩)

/-- The composite of the inclusions of the invariants in two steps does not change the vector
of `V`. -/
private theorem levelInvariantsSubtype_comp_apply (V : SmoothRep.{w} A G)
    (v : ((smoothLevelInvariantsFunctor A ψ hψ).obj
      ((smoothLevelInvariantsFunctor A φ hφ).obj V)).obj) :
    (levelInvariantsSubtype A φ hφ V ∘ₗ levelInvariantsSubtype A ψ hψ _) v =
      Subtype.val (Subtype.val v) :=
  (LinearMap.comp_apply _ _ v).trans <| (levelInvariantsSubtype_apply A φ hφ V _).trans <|
    congrArg Subtype.val (levelInvariantsSubtype_apply A ψ hψ _ v)

include h in
/-- A vector of `V^{ker φ}` that is fixed by the kernel of `ψ`, seen as a vector of `V`, is acted on
by `x ∈ U'` as by `χ x`. -/
private theorem levelInvariantsSubtype_comp_ρ_apply (V : SmoothRep.{w} A G) (x : U')
    (v : ((smoothLevelInvariantsFunctor A ψ hψ).obj
      ((smoothLevelInvariantsFunctor A φ hφ).obj V)).obj) :
    (levelInvariantsSubtype A φ hφ V ∘ₗ levelInvariantsSubtype A ψ hψ _)
        (((smoothLevelInvariantsFunctor A ψ hψ).obj
          ((smoothLevelInvariantsFunctor A φ hφ).obj V)).obj.ρ (χ x) v) =
      V.obj.ρ x ((levelInvariantsSubtype A φ hφ V ∘ₗ levelInvariantsSubtype A ψ hψ _) v) := by
  obtain ⟨hx, hχx⟩ := h x
  rw [hχx]
  -- `rw` cannot use the lemmas on values: the composites of functors in the types block it.
  refine (levelInvariantsSubtype_comp_apply hφ hψ V _).trans (Eq.trans ?_
    (congrArg (V.obj.ρ (x : G)) (levelInvariantsSubtype_comp_apply hφ hψ V v)).symm)
  exact (congrArg Subtype.val (coe_smoothLevelInvariantsFunctor_obj_ρ_apply A ψ hψ _
    ⟨_, hx⟩ v)).trans (coe_smoothLevelInvariantsFunctor_obj_ρ_apply A φ hφ V _ v.val)

/-- The map from the invariants in two steps to the invariants under the kernel of `χ`. -/
private noncomputable def smoothLevelInvariantsCompMap (V : SmoothRep.{w} A G) :
    (smoothLevelInvariantsFunctor A ψ hψ).obj ((smoothLevelInvariantsFunctor A φ hφ).obj V) ⟶
      (smoothLevelInvariantsFunctor A χ hχ).obj V :=
  smoothLevelInvariantsLift A χ hχ
    (levelInvariantsSubtype A φ hφ V ∘ₗ levelInvariantsSubtype A ψ hψ _)
      (levelInvariantsSubtype_comp_ρ_apply hφ hψ hU h V)

/-- The map `smoothLevelInvariantsCompMap` does not change vectors of `V`. -/
private theorem coe_smoothLevelInvariantsCompMap_hom_hom_apply (V : SmoothRep.{w} A G)
    (v : ((smoothLevelInvariantsFunctor A ψ hψ).obj
      ((smoothLevelInvariantsFunctor A φ hφ).obj V)).obj) :
    Subtype.val ((smoothLevelInvariantsCompMap hφ hψ hχ hU h V).hom.hom v) =
      (Subtype.val (Subtype.val v) : V.obj) :=
  (coe_smoothLevelInvariantsLift_hom_hom_apply A χ hχ _
    (levelInvariantsSubtype_comp_ρ_apply hφ hψ hU h V) v).trans
      (levelInvariantsSubtype_comp_apply hφ hψ V v)

include hS in
/-- The map `smoothLevelInvariantsCompMap` is an isomorphism if `U'` contains the preimage of `S`
in `U`. -/
private theorem isIso_smoothLevelInvariantsCompMap (V : SmoothRep.{w} A G) :
    IsIso (smoothLevelInvariantsCompMap hφ hψ hχ hU h V) := by
  have key := coe_smoothLevelInvariantsCompMap_hom_hom_apply hφ hψ hχ hU h V
  refine (isIso_iff_of_reflects_iso _ (ι A R)).1 <| (ConcreteCategory.isIso_iff_bijective _).2
    ⟨fun v v' hv ↦ ?_, fun x ↦ ?_⟩
  · exact Subtype.ext <| Subtype.ext <|
      (key v).symm.trans ((congrArg Subtype.val hv).trans (key v'))
  · -- The vector `x` of `V` is fixed by every element of `U` that `φ` sends into the kernel of `ψ`,
    -- so by the kernel of `φ`, and then as a vector of `V^{ker φ}` by the kernel of `ψ`. A vector of
    -- a value of `smoothLevelInvariantsFunctor` is by definition a vector of `invariants _`, that is
    -- a vector with a proof that every element of the kernel fixes it. The proofs `x.property` and
    -- `fun y ↦ _`, `fun s ↦ _` below are used in this form.
    have hx (y : U) (hy : φ y ∈ S) (hy' : ψ ⟨φ y, hy⟩ = 1) :
        V.obj.ρ (y : G) x.val = x.val := by
      obtain ⟨_, hz⟩ := h ⟨y, hS y hy⟩
      exact x.property ⟨⟨y, hS y hy⟩, MonoidHom.mem_ker.2 (hz.trans hy')⟩
    let w : ((smoothLevelInvariantsFunctor A φ hφ).obj V).obj := ⟨x.val, fun y ↦ by
      have hy : φ (y : U) = 1 := MonoidHom.mem_ker.1 y.property
      exact hx y (hy ▸ S.one_mem) ((congrArg ψ (Subtype.ext hy)).trans (map_one ψ))⟩
    refine ⟨⟨w, fun s ↦ ?_⟩, Subtype.ext (key _)⟩
    obtain ⟨y, hy⟩ := hφ.surjective (s : S)
    have hyS : φ y ∈ S := hy ▸ s.val.property
    refine Subtype.ext ((congrArg (fun q ↦ Subtype.val
      (((smoothLevelInvariantsFunctor A φ hφ).obj V).obj.ρ q w)) hy.symm).trans ?_)
    exact (coe_smoothLevelInvariantsFunctor_obj_ρ_apply A φ hφ V y w).trans
      (hx y hyS ((congrArg ψ (Subtype.ext hy)).trans (MonoidHom.mem_ker.1 s.property)))

/-- **Invariants in two steps.** Let `φ : U → Q` be an open quotient map on a subgroup `U` of `G`,
let `U'` be the preimage in `U` of a subgroup `S` of `Q`, and let `ψ : S → R` be an open quotient
map. Then the invariants under the kernel of `ψ` of the representation `V^{ker φ}` of `Q` are the
invariants of `V` under the kernel of the composite `χ : U' → S → R`, as smooth representations
of `R`. -/
noncomputable def smoothLevelInvariantsFunctorCompIso :
    smoothLevelInvariantsFunctor.{w} A φ hφ ⋙ smoothLevelInvariantsFunctor A ψ hψ ≅
      smoothLevelInvariantsFunctor A χ hχ :=
  have := isIso_smoothLevelInvariantsCompMap.{w} (A := A) hφ hψ hχ hU hS h
  NatIso.ofComponents (fun V ↦ asIso (smoothLevelInvariantsCompMap hφ hψ hχ hU h V))
    fun {V W} f ↦ smoothLevelInvariantsFunctor_hom_ext fun v ↦ by
      rw [comp_hom_hom_apply, comp_hom_hom_apply]
      -- Both sides are `f v`, for the vector of `V` given by `v`. The value lemmas are composed as
      -- terms because `rw` does not see through `smoothLevelInvariantsFunctor` in the types.
      exact (coe_smoothLevelInvariantsCompMap_hom_hom_apply hφ hψ hχ hU h W _).trans <|
        ((congrArg Subtype.val
          (coe_smoothLevelInvariantsFunctor_map_hom_hom_apply A ψ hψ _ v)).trans
          (coe_smoothLevelInvariantsFunctor_map_hom_hom_apply A φ hφ f v.val)).trans
            ((coe_smoothLevelInvariantsFunctor_map_hom_hom_apply A χ hχ f _).trans
              (congrArg f.hom.hom
                (coe_smoothLevelInvariantsCompMap_hom_hom_apply hφ hψ hχ hU h V v))).symm

/-- The isomorphism `smoothLevelInvariantsFunctorCompIso` does not change the vector of `V`. -/
@[simp↓]
theorem coe_smoothLevelInvariantsFunctorCompIso_hom_app_hom_hom_apply (V : SmoothRep.{w} A G)
    (v : ((smoothLevelInvariantsFunctor A ψ hψ).obj
      ((smoothLevelInvariantsFunctor A φ hφ).obj V)).obj) :
    Subtype.val (((smoothLevelInvariantsFunctorCompIso hφ hψ hχ hU hS h).hom.app V).hom.hom v) =
      (Subtype.val (Subtype.val v) : V.obj) :=
  coe_smoothLevelInvariantsCompMap_hom_hom_apply hφ hψ hχ hU h V v

/-- The inverse of `smoothLevelInvariantsFunctorCompIso` does not change the vector of `V`. -/
@[simp↓]
theorem coe_smoothLevelInvariantsFunctorCompIso_inv_app_hom_hom_apply (V : SmoothRep.{w} A G)
    (v : ((smoothLevelInvariantsFunctor A χ hχ).obj V).obj) :
    (Subtype.val (Subtype.val (p := (· ∈ invariants
        (((smoothLevelInvariantsFunctor A φ hφ).obj V).obj.ρ.comp S.subtype |>.comp
          (ψ : S →* R).ker.subtype)))
      (((smoothLevelInvariantsFunctorCompIso hφ hψ hχ hU hS h).inv.app V).hom.hom v)) : V.obj) =
        Subtype.val v := by
  have hv := congr(($((smoothLevelInvariantsFunctorCompIso (A := A)
    hφ hψ hχ hU hS h).inv_hom_id_app V)).hom.hom v)
  rw [comp_hom_hom_apply, id_hom_hom_apply] at hv
  exact (coe_smoothLevelInvariantsFunctorCompIso_hom_app_hom_hom_apply
    hφ hψ hχ hU hS h V _).symm.trans (congrArg Subtype.val hv)

end Functor

section Derived

variable {A : Type u} [CommRing A] {G Q R : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [Group Q] [TopologicalSpace Q] [SeparatelyContinuousMul Q]
  [Group R] [TopologicalSpace R]
  {U U' : Subgroup G} {φ : U →ₜ* Q} (hφ : IsOpenQuotientMap φ)

/-- For `U` open in `G`, the functor `V ↦ V^{ker φ}` sends K-injective complexes of smooth
representations of `G` to K-injective complexes of smooth representations of `Q`. -/
theorem isKInjective_smoothLevelInvariantsFunctor (hUo : IsOpen (U : Set G))
    (I : CochainComplex (SmoothRep.{max u v} A G) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((smoothLevelInvariantsFunctor A φ hφ).mapHomologicalComplex (.up ℤ)).obj I) :=
  -- The functor is right adjoint to inflation followed by compact induction, which is exact.
  have := OpenSubgroup.preservesFiniteLimits_cIndFunctor_openSubgroup.{u, v, u} (A := A) ⟨U, hUo⟩
  CochainComplex.isKInjective_map_of_adjunction
    (smoothLevelInvariantsAdjunction.{u, u, v, v} hφ hUo) I

variable [SeparatelyContinuousMul R] [HasDerivedCategory.{w₁} (SmoothRep.{max u v} A G)]
  [HasDerivedCategory.{w₂} (SmoothRep.{max u v} A Q)]
  [HasDerivedCategory.{w₃} (SmoothRep.{max u v} A R)]
  {S : Subgroup Q} {ψ : S →ₜ* R} (hψ : IsOpenQuotientMap ψ)
  {χ : U' →ₜ* R} (hχ : IsOpenQuotientMap χ) (hU : U' ≤ U) (hS : ∀ x : U, φ x ∈ S → (x : G) ∈ U')
  (h : ∀ x : U', ∃ hx : φ (Subgroup.inclusion hU x) ∈ S, χ x = ψ ⟨_, hx⟩)
  (hUo : IsOpen (U : Set G))

/-- **Derived invariants in two steps.** Let `φ : U → Q` be an open quotient map on an open subgroup
`U` of `G`, let `U'` be the preimage in `U` of a subgroup `S` of `Q`, let `ψ : S → R` be an open
quotient map, and let `χ : U' → S → R` be the composite. Then `RΓ(ker χ, L)` is
`RΓ(ker ψ, RΓ(ker φ, L))`, naturally in the complex `L` of smooth representations of `G`, where
`RΓ(ker φ, L)` has the action of `Q`. -/
noncomputable def smoothLevelInvariantsRightDerivedFunctorCompIso :
    (smoothLevelInvariantsFunctor.{max u v} A χ hχ).rightDerivedFunctor ≅
      (smoothLevelInvariantsFunctor A φ hφ).rightDerivedFunctor ⋙
        (smoothLevelInvariantsFunctor A ψ hψ).rightDerivedFunctor :=
  NatIso.rightDerivedFunctor (smoothLevelInvariantsFunctorCompIso hφ hψ hχ hU hS h).symm ≪≫
    (smoothLevelInvariantsFunctor A φ hφ).rightDerivedFunctorCompIso
      (smoothLevelInvariantsFunctor A ψ hψ)
        fun I _ ↦ isKInjective_smoothLevelInvariantsFunctor hφ hUo I

/-- The isomorphism of the derived invariants in two steps is induced by the isomorphism
`smoothLevelInvariantsFunctorCompIso` of functors, followed by the general isomorphism for the right
derived functor of a composite. So `CategoryTheory.NatIso.comp_rightDerivedFunctor_hom_app` and
`CategoryTheory.Functor.comp_rightDerivedFunctorCompIso_hom_app` compute it on complexes. -/
theorem smoothLevelInvariantsRightDerivedFunctorCompIso_eq :
    smoothLevelInvariantsRightDerivedFunctorCompIso hφ hψ hχ hU hS h hUo =
      NatIso.rightDerivedFunctor (smoothLevelInvariantsFunctorCompIso hφ hψ hχ hU hS h).symm ≪≫
        (smoothLevelInvariantsFunctor A φ hφ).rightDerivedFunctorCompIso
          (smoothLevelInvariantsFunctor A ψ hψ)
            fun I _ ↦ isKInjective_smoothLevelInvariantsFunctor hφ hUo I :=
  (rfl)

end Derived

end TauCeti.SmoothRep
