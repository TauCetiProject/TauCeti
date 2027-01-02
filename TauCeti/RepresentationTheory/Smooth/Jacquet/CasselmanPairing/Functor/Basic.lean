/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Dual.Functor
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized
public import TauCeti.RepresentationTheory.Smooth.Jacquet.CasselmanPairing.Basic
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

variable (N ι) in
/-- The projection of `V` onto its Jacquet module, as a map that intertwines the actions of `M`. -/
private noncomputable def jacquetProj : IntertwiningMap (V.obj.ρ.comp (P.subtype.comp (ι : M →* P)))
    ((jacquetFunctor A (N.subgroupOf P) ι).obj ((resSub.{w} A P).obj V)).obj.ρ :=
  (jacquetMk A (N.subgroupOf P) ι ((resSub.{w} A P).obj V)).hom.hom

omit [IsArtinianRing A] [SeparatelyContinuousMul M] in
private theorem jacquetProj_apply (v : V.obj) : jacquetProj.{w} N ι V v =
    Coinvariants.mk (((resSub.{w} A P).obj V).obj.ρ.comp (N.subgroupOf P).subtype) v :=
  jacquetMk_hom_hom_apply (N.subgroupOf P) ι ((resSub.{w} A P).obj V) v

omit [IsArtinianRing A] [SeparatelyContinuousMul M] in
private theorem jacquetProj_surjective : Function.Surjective (jacquetProj.{w} N ι V) :=
  jacquetMk_surjective (N.subgroupOf P) ι ((resSub.{w} A P).obj V)

omit [IsArtinianRing A] [SeparatelyContinuousMul M] in
include hNP in
private theorem ker_jacquetProj : LinearMap.ker (jacquetProj.{w} N ι V).toLinearMap =
    Coinvariants.ker (V.obj.ρ.comp N.subtype) := by
  rw [← V.obj.ρ.ker_jacquetMk_subgroupOf (ι : M →* P) hNP]
  exact congrArg LinearMap.ker (LinearMap.ext fun v ↦ (jacquetProj_apply V v).trans
    (V.obj.ρ.jacquetMk_apply _ (ι : M →* P) v).symm)

section Admissible

variable [IsAdmissible V.obj.ρ]

/-- Casselman's map `V^∨ → (V_N)^∨` for the Jacquet module given by the Jacquet functor. -/
private noncomputable def jacquetSmoothDualMap :=
  (jacquetProj.{w} N ι V).casselmanMap (jacquetProj_surjective.{w} V) (ker_jacquetProj.{w} hNP V)
    hι ha hl

include hNP' hιι' hN' in
private theorem ker_jacquetSmoothDualMap :
    LinearMap.ker (jacquetSmoothDualMap.{w} hNP hι ha hl V).toLinearMap =
      Coinvariants.ker ((smoothDualObj.{w} V).obj.ρ.comp N'.subtype) := by
  -- The projection of `V^∨` onto its Jacquet module intertwines the restrictions along `ι` as well.
  let pr' : IntertwiningMap (V.obj.ρ.smoothDual.comp (P.subtype.comp (ι : M →* P)))
      ((jacquetFunctor A (N'.subgroupOf P') ι').obj
        ((resSub.{w} A P').obj (smoothDualObj.{w} V))).obj.ρ :=
    { toLinearMap := (jacquetProj.{w} N' ι' (smoothDualObj.{w} V)).toLinearMap
      isIntertwining' m := by
        have h := (jacquetProj.{w} N' ι' (smoothDualObj.{w} V)).isIntertwining' m
        have hm : P'.subtype.comp (ι' : M →* P') m = P.subtype.comp (ι : M →* P) m := hιι' m
        rwa [MonoidHom.comp_apply, hm] at h }
  have h : LinearMap.ker pr'.toLinearMap = _ :=
    ker_jacquetProj.{w} (ι := ι') hNP' (smoothDualObj.{w} V)
  exact ((jacquetProj.{w} N ι V).ker_casselmanMap (jacquetProj_surjective.{w} V)
    (ker_jacquetProj.{w} hNP V) hι ha hl hN' pr' h).trans h

include hNP' hιι' hN' in
private theorem jacquetSmoothDualMap_apply_of_mem {n : G} (hn : n ∈ N')
    (f : (smoothDualObj.{w} V).obj) :
    jacquetSmoothDualMap.{w} hNP hι ha hl V ((smoothDualObj.{w} V).obj.ρ n f) =
      jacquetSmoothDualMap.{w} hNP hι ha hl V f := by
  have h : (smoothDualObj.{w} V).obj.ρ n f - f ∈
      LinearMap.ker (jacquetSmoothDualMap.{w} hNP hι ha hl V).toLinearMap := by
    rw [ker_jacquetSmoothDualMap.{w} hNP hNP' hι hιι' ha hl hN' V]
    exact Coinvariants.sub_mem_ker (ρ := (smoothDualObj.{w} V).obj.ρ.comp N'.subtype) ⟨n, hn⟩ f
  exact sub_eq_zero.1 ((map_sub (jacquetSmoothDualMap.{w} hNP hι ha hl V) _ _).symm.trans h)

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
  (N'.subgroupOf P').jacquetObjIso ι' (V := (resSub.{w} A P').obj (smoothDualObj.{w} V))
    (W := smoothDualObj.{w} ((jacquetFunctor A (N.subgroupOf P) ι).obj ((resSub.{w} A P).obj V)))
    (jacquetSmoothDualMap.{w} hNP hι ha hl V).toLinearMap
    (fun n f ↦ jacquetSmoothDualMap_apply_of_mem.{w} hNP hNP' hι hιι' ha hl hN' V
      (Subgroup.mem_subgroupOf.1 n.property) f)
    (fun f hf ↦ by
      have h : f ∈ LinearMap.ker (jacquetProj.{w} N' ι' (smoothDualObj.{w} V)).toLinearMap := by
        rw [ker_jacquetProj.{w} hNP', ← ker_jacquetSmoothDualMap.{w} hNP hNP' hι hιι' ha hl hN' V]
        exact hf
      exact (jacquetMk_eq_zero_iff _ ι' _ f).1 h)
    ((jacquetProj.{w} N ι V).casselmanMap_surjective _ _ hι ha hl)
    (fun m f ↦ by
      have h := (jacquetSmoothDualMap.{w} hNP hι ha hl V).isIntertwining _ _ m f
      have hm : P.subtype.comp (ι : M →* P) m = ι' m := (hιι' m).symm
      rwa [MonoidHom.comp_apply, hm] at h)

include hNP' hιι' hN' in
private theorem jacquetSmoothDualIso_hom_apply_mk (f : (smoothDualObj.{w} V).obj) :
    (jacquetSmoothDualIso.{w} hNP hNP' hι hιι' ha hl hN' V).hom.hom.hom
        (Coinvariants.mk (((resFunctor A (⟨P'.subtype, continuous_subtypeVal⟩ : P' →ₜ* G)).obj
          (smoothDualObj.{w} V)).obj.ρ.comp (N'.subgroupOf P').subtype) f) =
      jacquetSmoothDualMap.{w} hNP hι ha hl V f :=
  Subgroup.jacquetObjIso_hom_hom_hom_apply_mk (N'.subgroupOf P') ι'
    (V := (resSub.{w} A P').obj (smoothDualObj.{w} V))
    (W := smoothDualObj.{w} ((jacquetFunctor A (N.subgroupOf P) ι).obj ((resSub.{w} A P).obj V)))
    (jacquetSmoothDualMap.{w} hNP hι ha hl V).toLinearMap _ _ _ _ f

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
  filter_upwards [(jacquetProj.{w} N ι V).eventually_casselmanMap_apply_eq
    (jacquetProj_surjective.{w} V) (ker_jacquetProj.{w} hNP V) hι ha hl f v] with k hk
  rw [jacquetSmoothDualIso_hom_apply_mk]
  have hv : ((jacquetFunctor A (N.subgroupOf P) ι).obj ((resSub.{w} A P).obj V)).obj.ρ (a ^ k)
      (jacquetProj.{w} N ι V v) = jacquetProj.{w} N ι V (V.obj.ρ (ι (a ^ k) : G) v) := by
    exact ((jacquetProj.{w} N ι V).isIntertwining _ _ (a ^ k) v).symm
  rw [hv, jacquetProj_apply] at hk
  exact hk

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
  obtain ⟨f, rfl⟩ := Coinvariants.mk_surjective (((resSub.{w} A P').obj
    (smoothDualObj.{w} W)).obj.ρ.comp (N'.subgroupOf P').subtype) x
  have h₁ := jacquetFunctor_map_hom_hom_apply_mk (N'.subgroupOf P') ι'
    ((resSub.{w} A P').map (smoothDualObjMap.{w} t)) f
  have h₂ := jacquetSmoothDualIso_hom_apply_mk.{w} hNP hNP' hι hιι' ha hl hN' V
    ((smoothDualObjMap.{w} t).hom.hom f)
  have h₃ := jacquetSmoothDualIso_hom_apply_mk.{w} hNP hNP' hι hιι' ha hl hN' W f
  refine ((comp_hom_hom_apply _ _ _).trans ((congrArg _ h₁).trans h₂)).trans
    (Eq.trans ?_ ((comp_hom_hom_apply _ _ _).trans (congrArg _ h₃)).symm)
  refine (jacquetProj.{w} N ι V).casselmanMap_naturality (jacquetProj_surjective.{w} V)
    (ker_jacquetProj.{w} hNP V) hι ha hl (jacquetProj.{w} N ι W) (jacquetProj_surjective.{w} W)
    (ker_jacquetProj.{w} hNP W) t.hom.hom
    ((jacquetFunctor A (N.subgroupOf P) ι).map ((resSub.{w} A P).map t)).hom.hom (fun v ↦ ?_) f
  rw [jacquetProj_apply, jacquetProj_apply]
  exact jacquetFunctor_map_hom_hom_apply_mk (N.subgroupOf P) ι ((resSub.{w} A P).map t) v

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
  refine hom_ext_apply fun x ↦ Subtype.ext (LinearMap.ext fun y ↦ ?_)
  have hx := congrArg (fun g ↦ (g.hom.hom x).val y)
    (jacquetSmoothDualIso_hom_naturality.{w} hNP hNP' hι hιι' ha hl hN' t)
  rw [comp_hom_hom_apply, comp_hom_hom_apply] at hx ⊢
  rw [smoothDualObjMap_hom_hom_apply_val_apply.{w}] at hx ⊢
  -- The twists change neither the modules nor the maps, so this is the unnormalised statement.
  have hx' := twist_map_hom_hom_apply _
    ((Subgroup.isSmoothCharacter_modulusChar hP' hq h' r).comp ι'.continuous).inv
    ((jacquetFunctor A (N'.subgroupOf P') ι').map ((resSub.{w} A P').map (smoothDualObjMap.{w} t)))
    x
  have hy := twist_map_hom_hom_apply _
    ((Subgroup.isSmoothCharacter_modulusChar hP hq h r).comp ι.continuous).inv
    ((jacquetFunctor A (N.subgroupOf P) ι).map ((resSub.{w} A P).map t)) y
  refine (LinearMap.congr_fun (normalizedJacquetSmoothDualIso_hom_hom_hom_apply_val.{w} hNP hNP'
    hι hιι' ha hl hN' hP hP' hq h h' hδ V _) y).trans (.trans ?_ (hx.trans (.trans ?_
      (LinearMap.congr_fun (normalizedJacquetSmoothDualIso_hom_hom_hom_apply_val.{w} hNP hNP'
        hι hιι' ha hl hN' hP hP' hq h h' hδ W x) _).symm)))
  · exact congrArg (fun z ↦ ((jacquetSmoothDualIso.{w} hNP hNP' hι hιι' ha hl hN'
      V).hom.hom.hom z).val y) hx'
  · exact congrArg _ hy.symm

end Normalized

end TauCeti.SmoothRep
