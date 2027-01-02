/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Dual.Functor
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized
public import TauCeti.RepresentationTheory.Smooth.Jacquet.CasselmanPairing.Basic
import TauCeti.RepresentationTheory.Intertwining.Restriction
import TauCeti.RepresentationTheory.Smooth.Dual.Twist

/-!
# The Jacquet functor and the smooth dual

Let `P` and `P'` be subgroups of a topological group `G`, with subgroups `N ≤ P` and `N' ≤ P'` that
are normal in them, and let `M` be a closed subgroup of `G` contained in both, given by continuous
homomorphisms `ι : M → P` and `ι' : M → P'` with the same composite to `G`. In the main example `P`
and `P'` are opposite parabolic subgroups with unipotent radicals `N` and `N'` and common Levi
subgroup `M`.

Let `V` be an admissible representation of `G` over a commutative artinian ring `A`. Assume that `N`
and `N'` have cofinally many contracting levels for a central element `a` of `M`, and that the
powers of `a⁻¹` contract `N'` to the identity. Casselman's map, which sends a smooth linear form `f`
on `V` to the smooth linear form on `V_N` that agrees with `f` at `aᵏ v` for all large `k`, then
induces an isomorphism of smooth representations of `M`

`(V^∨)_{N'} ≅ (V_N)^∨`,

natural in `V`. This file states it as an isomorphism between values of the Jacquet functors and of
the smooth dual.

The normalized Jacquet functors `r_P` and `r_{P'}` twist these by the inverses of the square roots
`δ_P^{1/2}` and `δ_{P'}^{1/2}` of the modulus characters. The smooth dual turns the twist by a
character into the twist by its inverse. So if `δ_P^{1/2}` and `δ_{P'}^{1/2}` are inverse to each
other on `M`, the same map is an isomorphism `r_{P'}(V^∨) ≅ (r_P V)^∨`.

## Main definitions

* `TauCeti.SmoothRep.jacquetSmoothDualIso`: the isomorphism `(V^∨)_{N'} ≅ (V_N)^∨`.
* `TauCeti.SmoothRep.normalizedJacquetSmoothDualIso`: the isomorphism `r_{P'}(V^∨) ≅ (r_P V)^∨`.

## Main results

* `TauCeti.SmoothRep.jacquetSmoothDualIso_hom_hom_hom_apply_mk_val`: the isomorphism sends the class
  of `f` to its image under Casselman's map.
* `TauCeti.SmoothRep.eventually_jacquetSmoothDualIso_hom_hom_hom_apply_mk_val_apply_mk`,
  `TauCeti.SmoothRep.eventually_normalizedJacquetSmoothDualIso_hom_hom_hom_apply_mk_val_apply_mk`:
  the image of the class of `f` takes the value `f (aᵏ v)` at the class of `aᵏ v` for large `k`.
* `TauCeti.SmoothRep.jacquetSmoothDualIso_hom_naturality`,
  `TauCeti.SmoothRep.normalizedJacquetSmoothDualIso_hom_naturality`: naturality in `V`.
* `TauCeti.SmoothRep.normalizedJacquetSmoothDualIso_hom_hom_hom_apply_val`: the two isomorphisms are
  given by the same linear forms.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.2.
-/

public section

open CategoryTheory Filter Representation Topology Module

universe w u v v'

namespace TauCeti.SmoothRep

variable {A : Type u} [CommRing A] [IsArtinianRing A] {G : Type v} [Group G] [TopologicalSpace G]
  {P P' N N' : Subgroup G} [(N.subgroupOf P).Normal] [(N'.subgroupOf P').Normal] {M : Type v'}
  [Group M] [TopologicalSpace M] [SeparatelyContinuousMul M] {ι : M →ₜ* P} {ι' : M →ₜ* P'}

section Projection

variable {W : Type*} [AddCommGroup W] [Module A W] (σ : Representation A G W)
  (hιι' : ∀ m, (ι' m : G) = ι m)

/-- The projection of `σ` onto its Jacquet module along `N'`, as a map that intertwines the
restriction of `σ` along `ι`, which is the same as that along `ι'`. -/
private noncomputable def jacquetMkCongr : IntertwiningMap (σ.comp (P.subtype.comp (ι : M →* P)))
    ((Representation.toCoinvariants (σ.comp P'.subtype) (N'.subgroupOf P')).comp
      (ι' : M →* P')) where
  toLinearMap := (σ.jacquetMk (N'.subgroupOf P') (ι' : M →* P')).toLinearMap
  isIntertwining' m := by
    have h := (σ.jacquetMk (N'.subgroupOf P') (ι' : M →* P')).isIntertwining' m
    have hm : P'.subtype.comp (ι' : M →* P') m = P.subtype.comp (ι : M →* P) m := hιι' m
    rwa [MonoidHom.comp_apply, hm] at h

omit [IsArtinianRing A] [SeparatelyContinuousMul M] in
private theorem jacquetMkCongr_apply (w : W) : jacquetMkCongr (N' := N') σ hιι' w =
    Coinvariants.mk ((σ.comp P'.subtype).comp (N'.subgroupOf P').subtype) w :=
  σ.jacquetMk_apply _ (ι' : M →* P') w

omit [IsArtinianRing A] [SeparatelyContinuousMul M] in
private theorem jacquetMkCongr_surjective :
    Function.Surjective (jacquetMkCongr (N' := N') σ hιι') :=
  σ.jacquetMk_surjective _ (ι' : M →* P')

omit [IsArtinianRing A] [SeparatelyContinuousMul M] in
private theorem ker_jacquetMkCongr (hNP' : N' ≤ P') :
    LinearMap.ker (jacquetMkCongr (N' := N') σ hιι').toLinearMap =
      Coinvariants.ker (σ.comp N'.subtype) :=
  σ.ker_jacquetMk_subgroupOf (ι' : M →* P') hNP'

end Projection

section Unnormalized

variable [SeparatelyContinuousMul G]

variable (hNP : N ≤ P) (hNP' : N' ≤ P') (hι : IsClosedEmbedding fun m ↦ (ι m : G))
  (hιι' : ∀ m, (ι' m : G) = ι m) {a : M} (ha : a ∈ Subgroup.center M)
  (hl : HasCofinalContractingLevels A N N' (P.subtype.comp (ι : M →* P)) a)
  (hN' : ∀ n ∈ N', Tendsto (fun k : ℕ ↦ ((ι a : G) ^ k)⁻¹ * n * (ι a : G) ^ k) atTop (𝓝 1))
  (V : SmoothRep.{max u w} A G)

variable (A P) in
/-- The restriction of a smooth representation of `G` to the subgroup `P`. -/
private noncomputable abbrev resSub : SmoothRep.{max u w} A G ⥤ SmoothRep.{max u w} A P :=
  resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)

omit [IsArtinianRing A] [SeparatelyContinuousMul M] in
/-- The Jacquet functor sends a morphism to the map that it induces on classes. -/
private theorem jacquetFunctor_map_jacquetMkCongr (hιι' : ∀ m, (ι' m : G) = ι m)
    {X Y : SmoothRep.{max u w} A G} (s : X ⟶ Y) (x : X.obj) :
    ((jacquetFunctor A (N'.subgroupOf P') ι').map ((resFunctor A
      (⟨P'.subtype, continuous_subtypeVal⟩ : P' →ₜ* G)).map s)).hom.hom
        (jacquetMkCongr (N' := N') X.obj.ρ hιι' x) =
      jacquetMkCongr (N' := N') Y.obj.ρ hιι' (s.hom.hom x) :=
  ((congrArg _ (jacquetMkCongr_apply X.obj.ρ hιι' x)).trans
    (jacquetFunctor_map_hom_hom_apply_mk (N'.subgroupOf P') ι' ((resSub.{w} A P').map s) x)).trans
      (jacquetMkCongr_apply Y.obj.ρ hιι' _).symm

section Admissible

variable [IsAdmissible V.obj.ρ]

/-- Casselman's equivalence `(V^∨)_{N'} ≃ (V_N)^∨` for the projections onto the two Jacquet
modules. -/
private noncomputable def jacquetSmoothDualEquiv :=
  (V.obj.ρ.jacquetMk (N.subgroupOf P) (ι : M →* P)).casselmanEquiv
    (V.obj.ρ.jacquetMk_surjective _ _) (V.obj.ρ.ker_jacquetMk_subgroupOf _ hNP) hι ha hl hN'
    (jacquetMkCongr (N' := N') (W := V.obj.ρ.dual.smoothVectors.toSubmodule)
      V.obj.ρ.smoothDual hιι')
    (ker_jacquetMkCongr (N' := N') (W := V.obj.ρ.dual.smoothVectors.toSubmodule)
      V.obj.ρ.smoothDual hιι' hNP')
    (jacquetMkCongr_surjective (N' := N') (W := V.obj.ρ.dual.smoothVectors.toSubmodule)
      V.obj.ρ.smoothDual hιι')

/-- **The Jacquet module of the smooth dual along `N'` is the smooth dual of the Jacquet module
along `N`.** Let `N ≤ P` and `N' ≤ P'` be subgroups of `G`, normal in `P` and `P'`, let `M` be a
closed subgroup of both `P` and `P'`, and let `a` be a central element of `M` for which `N` and `N'`
have cofinally many contracting levels and whose inverse powers contract `N'` to the identity. This
is the isomorphism `(V^∨)_{N'} ≅ (V_N)^∨` of smooth representations of `M` induced by Casselman's
map, for an admissible representation `V` of `G` over a commutative artinian ring. It is
characterized by
`TauCeti.SmoothRep.eventually_jacquetSmoothDualIso_hom_hom_hom_apply_mk_val_apply_mk`. -/
noncomputable def jacquetSmoothDualIso :
    (jacquetFunctor A (N'.subgroupOf P') ι').obj
        ((resFunctor A (⟨P'.subtype, continuous_subtypeVal⟩ : P' →ₜ* G)).obj
          (smoothDualObj.{w} V)) ≅
      smoothDualObj.{w} ((jacquetFunctor A (N.subgroupOf P) ι).obj
        ((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V)) :=
  -- The Jacquet functors take coinvariants, with the action in `jacquetFunctor_obj_obj_ρ`.
  mkIso (jacquetSmoothDualEquiv.{w} hNP hNP' hι hιι' ha hl hN' V).toLinearEquiv
    (jacquetSmoothDualEquiv.{w} hNP hNP' hι hιι' ha hl hN' V).isIntertwining'

/-- The isomorphism `(V^∨)_{N'} ≅ (V_N)^∨` sends the class of a smooth linear form `f` to its image
under Casselman's map `Representation.IntertwiningMap.casselmanMap`. -/
theorem jacquetSmoothDualIso_hom_hom_hom_apply_mk_val (f : (smoothDualObj.{w} V).obj) :
    ((jacquetSmoothDualIso.{w} hNP hNP' hι hιι' ha hl hN' V).hom.hom.hom
        (Coinvariants.mk (((resFunctor A (⟨P'.subtype, continuous_subtypeVal⟩ : P' →ₜ* G)).obj
          (smoothDualObj.{w} V)).obj.ρ.comp (N'.subgroupOf P').subtype) f)).val =
      ((V.obj.ρ.jacquetMk (N.subgroupOf P) (ι : M →* P)).casselmanMap
        (V.obj.ρ.jacquetMk_surjective _ _) (V.obj.ρ.ker_jacquetMk_subgroupOf _ hNP) hι ha hl
          f).val := by
  have h := IntertwiningMap.casselmanEquiv_apply _ (V.obj.ρ.jacquetMk_surjective _ _)
    (V.obj.ρ.ker_jacquetMk_subgroupOf (ι : M →* P) hNP) hι ha hl hN'
    (jacquetMkCongr (N' := N') (W := V.obj.ρ.dual.smoothVectors.toSubmodule)
      V.obj.ρ.smoothDual hιι')
    (ker_jacquetMkCongr (N' := N') (W := V.obj.ρ.dual.smoothVectors.toSubmodule)
      V.obj.ρ.smoothDual hιι' hNP')
    (jacquetMkCongr_surjective (N' := N') (W := V.obj.ρ.dual.smoothVectors.toSubmodule)
      V.obj.ρ.smoothDual hιι') f
  rw [jacquetMkCongr_apply] at h
  exact congrArg Subtype.val ((mkIso_hom_hom_hom_apply _ _ _).trans h)

/-- **Casselman's formula for the smooth dual of a Jacquet module.** Let `f` be a smooth linear form
on `V` and `v ∈ V`. The linear form on `V_N` that `(V^∨)_{N'} ≅ (V_N)^∨` assigns to the class of `f`
takes the value `f (aᵏ v)` at the class of `aᵏ v`, for all large `k`. -/
theorem eventually_jacquetSmoothDualIso_hom_hom_hom_apply_mk_val_apply_mk
    (f : (smoothDualObj.{w} V).obj) (v : V.obj) :
    ∀ᶠ k : ℕ in atTop,
      ((jacquetSmoothDualIso.{w} hNP hNP' hι hιι' ha hl hN' V).hom.hom.hom
        (Coinvariants.mk (((resFunctor A (⟨P'.subtype, continuous_subtypeVal⟩ : P' →ₜ* G)).obj
          (smoothDualObj.{w} V)).obj.ρ.comp (N'.subgroupOf P').subtype) f)).val
        (Coinvariants.mk (((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj
          V).obj.ρ.comp (N.subgroupOf P).subtype) (V.obj.ρ (ι (a ^ k) : G) v)) =
        f.val (V.obj.ρ (ι (a ^ k) : G) v) := by
  filter_upwards [(V.obj.ρ.jacquetMk (N.subgroupOf P) (ι : M →* P)).eventually_casselmanMap_apply_eq
    (V.obj.ρ.jacquetMk_surjective _ _) (V.obj.ρ.ker_jacquetMk_subgroupOf _ hNP) hι ha hl f v]
    with k hk
  rw [jacquetSmoothDualIso_hom_hom_hom_apply_mk_val]
  have hv :=
    ((V.obj.ρ.jacquetMk (N.subgroupOf P) (ι : M →* P)).apply_map_apply (a ^ k) v).symm.trans
      (V.obj.ρ.jacquetMk_apply _ (ι : M →* P) _)
  exact (congrArg _ hv.symm).trans hk

/-- The isomorphism `(V^∨)_{N'} ≅ (V_N)^∨` is natural in the admissible representation `V`. -/
theorem jacquetSmoothDualIso_hom_naturality {V W : SmoothRep.{max u w} A G}
    [IsAdmissible V.obj.ρ] [IsAdmissible W.obj.ρ] (t : V ⟶ W) :
    (jacquetFunctor A (N'.subgroupOf P') ι').map
        ((resFunctor A (⟨P'.subtype, continuous_subtypeVal⟩ : P' →ₜ* G)).map
          (smoothDualObjMap.{w} t)) ≫
        (jacquetSmoothDualIso.{w} hNP hNP' hι hιι' ha hl hN' V).hom =
      (jacquetSmoothDualIso.{w} hNP hNP' hι hιι' ha hl hN' W).hom ≫
        smoothDualObjMap.{w} ((jacquetFunctor A (N.subgroupOf P) ι).map
          ((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).map t)) := by
  refine hom_ext_apply fun x ↦ ?_
  rw [comp_hom_hom_apply, comp_hom_hom_apply]
  refine ((mkIso_hom_hom_hom_apply _ _ _).trans ?_).trans
    (congrArg _ (mkIso_hom_hom_hom_apply _ _ _)).symm
  refine IntertwiningMap.casselmanEquiv_naturality _ _ _ hι ha hl hN' _ _ _ _ _ _ _ _ _ t.hom.hom
    ((jacquetFunctor A (N.subgroupOf P) ι).map ((resSub.{w} A P).map t)).hom.hom (fun v ↦ ?_)
    ((jacquetFunctor A (N'.subgroupOf P') ι').map
      ((resSub.{w} A P').map (smoothDualObjMap.{w} t))).hom.hom (fun f ↦ ?_) x
  · exact ((congrArg _ (V.obj.ρ.jacquetMk_apply _ (ι : M →* P) v)).trans
      (jacquetFunctor_map_hom_hom_apply_mk (N.subgroupOf P) ι ((resSub.{w} A P).map t) v)).trans
        (W.obj.ρ.jacquetMk_apply _ (ι : M →* P) _).symm
  · exact jacquetFunctor_map_jacquetMkCongr hιι' (smoothDualObjMap.{w} t) f

end Admissible

end Unnormalized

section Normalized

variable [IsTopologicalGroup G] [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]
  [NonarchimedeanGroup N'] [WeaklyLocallyCompactSpace N']

variable (hNP : N ≤ P) (hNP' : N' ≤ P') (hι : IsClosedEmbedding fun m ↦ (ι m : G))
  (hιι' : ∀ m, (ι' m : G) = ι m) {a : M} (ha : a ∈ Subgroup.center M)
  (hl : HasCofinalContractingLevels A N N' (P.subtype.comp (ι : M →* P)) a)
  (hN' : ∀ n ∈ N', Tendsto (fun k : ℕ ↦ ((ι a : G) ^ k)⁻¹ * n * (ι a : G) ^ k) atTop (𝓝 1))
  (hP : P ≤ Subgroup.normalizer (N : Set G)) (hP' : P' ≤ Subgroup.normalizer (N' : Set G))
  {q : ℕ} (hq : 1 < q)
  (h : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hP p) = (q : ℚ≥0) ^ k)
  (h' : ∀ p : P', ∃ k : ℤ, N'.conjModulus (Subgroup.inclusion hP' p) = (q : ℚ≥0) ^ k) {r : Aˣ}
  (hδ : (N'.modulusChar hP' hq h' r).comp (ι' : M →* P') =
    ((N.modulusChar hP hq h r).comp (ι : M →* P))⁻¹)
  (V : SmoothRep.{max u w} A G) [IsAdmissible V.obj.ρ]

/-- **The normalized Jacquet functors and the smooth dual.** In the situation of
`TauCeti.SmoothRep.jacquetSmoothDualIso`, let `δ_P^{1/2}` and `δ_{P'}^{1/2}` be the square roots of
the modulus characters given by a unit `r` of `A`, and assume that they are inverse to each other on
`M` (the hypothesis `hδ`). This is the isomorphism `r_{P'}(V^∨) ≅ (r_P V)^∨` between the normalized
Jacquet module of the smooth dual and the smooth dual of the normalized Jacquet module, for an
admissible representation `V` of `G`. Like the normalized Jacquet functor it is defined for any unit
`r`, which for the usual normalization is a square root of `q`. -/
noncomputable def normalizedJacquetSmoothDualIso :
    (normalizedJacquetFunctor A ι' hP' hq h' r).obj
        ((resFunctor A (⟨P'.subtype, continuous_subtypeVal⟩ : P' →ₜ* G)).obj
          (smoothDualObj.{w} V)) ≅
      smoothDualObj.{w} ((normalizedJacquetFunctor A ι hP hq h r).obj
        ((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V)) :=
  have hχ := ((Subgroup.isSmoothCharacter_modulusChar hP hq h r).comp ι.continuous).inv
  (twist _ ((Subgroup.isSmoothCharacter_modulusChar hP' hq h' r).comp ι'.continuous).inv).mapIso
      (jacquetSmoothDualIso.{w} hNP hNP' hι hιι' ha hl hN' V) ≪≫
    (twistCongr (hψ := hχ.inv) (congrArg _ hδ)).app _ ≪≫ (smoothDualTwistIso.{w} hχ _).symm

/-- The isomorphism `r_{P'}(V^∨) ≅ (r_P V)^∨` is given by the same linear forms as the isomorphism
`(V^∨)_{N'} ≅ (V_N)^∨`: the twists do not change the underlying modules. -/
theorem normalizedJacquetSmoothDualIso_hom_hom_hom_apply_val
    (x : ((jacquetFunctor A (N'.subgroupOf P') ι').obj
      ((resFunctor A (⟨P'.subtype, continuous_subtypeVal⟩ : P' →ₜ* G)).obj
        (smoothDualObj.{w} V))).obj) :
    ((normalizedJacquetSmoothDualIso.{w} hNP hNP' hι hιι' ha hl hN' hP hP' hq h h' hδ
        V).hom.hom.hom x).val =
      ((jacquetSmoothDualIso.{w} hNP hNP' hι hιι' ha hl hN' V).hom.hom.hom x).val := by
  rw [normalizedJacquetSmoothDualIso, Iso.trans_hom, Iso.trans_hom, comp_hom_hom_apply,
    comp_hom_hom_apply]
  refine (smoothDualTwistIso_inv_hom_hom_apply_val.{w} _ _ _).trans ?_
  exact congrArg Subtype.val ((twistCongr_hom_app_hom_hom_apply _ _ _ _
    (congrArg _ hδ)).trans
    (twist_map_hom_hom_apply _ _ _ _))

/-- **Casselman's formula for the smooth dual of a normalized Jacquet module.** Let `f` be a smooth
linear form on `V` and `v ∈ V`. The linear form that `r_{P'}(V^∨) ≅ (r_P V)^∨` assigns to the class
of `f` takes the value `f (aᵏ v)` at the class of `aᵏ v`, for all large `k`. Here `aᵏ` acts on `V`;
its action on `r_P V` differs from this by the normalizing character. -/
theorem eventually_normalizedJacquetSmoothDualIso_hom_hom_hom_apply_mk_val_apply_mk
    (f : (smoothDualObj.{w} V).obj) (v : V.obj) :
    ∀ᶠ k : ℕ in atTop,
      ((normalizedJacquetSmoothDualIso.{w} hNP hNP' hι hιι' ha hl hN' hP hP' hq h h' hδ
        V).hom.hom.hom
        (Coinvariants.mk (((resFunctor A (⟨P'.subtype, continuous_subtypeVal⟩ : P' →ₜ* G)).obj
          (smoothDualObj.{w} V)).obj.ρ.comp (N'.subgroupOf P').subtype) f)).val
        (Coinvariants.mk (((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj
          V).obj.ρ.comp (N.subgroupOf P).subtype) (V.obj.ρ (ι (a ^ k) : G) v)) =
        f.val (V.obj.ρ (ι (a ^ k) : G) v) :=
  (eventually_jacquetSmoothDualIso_hom_hom_hom_apply_mk_val_apply_mk.{w} hNP hNP' hι hιι' ha hl hN'
    V f v).mono fun _ hk ↦ (LinearMap.congr_fun
      (normalizedJacquetSmoothDualIso_hom_hom_hom_apply_val.{w} hNP hNP' hι hιι' ha hl hN' hP hP'
        hq h h' hδ V _) _).trans hk

/-- The isomorphism `r_{P'}(V^∨) ≅ (r_P V)^∨` is natural in the admissible representation `V`. -/
theorem normalizedJacquetSmoothDualIso_hom_naturality {V W : SmoothRep.{max u w} A G}
    [IsAdmissible V.obj.ρ] [IsAdmissible W.obj.ρ] (t : V ⟶ W) :
    (normalizedJacquetFunctor A ι' hP' hq h' r).map
        ((resFunctor A (⟨P'.subtype, continuous_subtypeVal⟩ : P' →ₜ* G)).map
          (smoothDualObjMap.{w} t)) ≫
        (normalizedJacquetSmoothDualIso.{w} hNP hNP' hι hιι' ha hl hN' hP hP' hq h h' hδ V).hom =
      (normalizedJacquetSmoothDualIso.{w} hNP hNP' hι hιι' ha hl hN' hP hP' hq h h' hδ W).hom ≫
        smoothDualObjMap.{w} ((normalizedJacquetFunctor A ι hP hq h r).map
          ((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).map t)) := by
  have hχ := ((Subgroup.isSmoothCharacter_modulusChar hP hq h r).comp ι.continuous).inv
  have hχ' := ((Subgroup.isSmoothCharacter_modulusChar hP' hq h' r).comp ι'.continuous).inv
  -- Each of the three factors of the isomorphism is natural.
  have h₁ := (twist _ hχ').map_commSq
    ⟨jacquetSmoothDualIso_hom_naturality.{w} hNP hNP' hι hιι' ha hl hN' t⟩
  have h₂ := CommSq.mk <| (twistCongr (hχ := hχ') (hψ := hχ.inv) (congrArg _ hδ)).hom.naturality
    (smoothDualObjMap.{w} ((jacquetFunctor A (N.subgroupOf P) ι).map ((resSub.{w} A P).map t)))
  have h₃ := CommSq.vert_inv (g := smoothDualTwistIso.{w} hχ _) (h := smoothDualTwistIso.{w} hχ _)
    ⟨smoothDualObjMap_twist_comp_smoothDualTwistIso_hom.{w} hχ
      ((jacquetFunctor A (N.subgroupOf P) ι).map ((resSub.{w} A P).map t))⟩
  rw [normalizedJacquetSmoothDualIso, normalizedJacquetSmoothDualIso]
  exact (h₁.vert_comp (h₂.vert_comp h₃)).w

end Normalized

end TauCeti.SmoothRep
