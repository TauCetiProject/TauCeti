/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ParameterScheme.BaseChange
public import TauCeti.RepresentationTheory.Langlands.LParameter.Functor
public import TauCeti.RepresentationTheory.Langlands.LParameter.Weil.Discretization
import TauCeti.Topology.Algebra.Ring.Compact

/-!
# The parameter scheme represents the L-parameters of the Weil group

Let `K` be a nonarchimedean local field with Weil group `W_K` and residue characteristic `p`. Let
`R` be a noetherian profinite ring in which `p` is invertible, for instance `ℤ_ℓ` with `ℓ ≠ p`, and
let `W_K` act through a continuous homomorphism `η : W_K → Q` on a closed subgroup `G = Spec H` of
`GLₙ` over `R`, with open kernel and such that a Frobenius lift acts by an automorphism of finite
order. An L-parameter of `W_K` with values in `G(A)` is a crossed cocycle with a topological
condition, which depends on the topology of `R`. The parameter scheme is defined without this
topology: its points are the locally constant crossed cocycles of the discretized Weil group
`W_K⁰`. This file proves that the parameter scheme represents the L-parameters of `W_K`: its points
with values in an `R`-algebra `A` are the L-parameters with values in `G(A)`, naturally in `A`.

There are two steps. Restriction from `W_K` to `W_K⁰` is a bijection on L-parameters, and
L-parameters of `W_K⁰` are locally constant, both by
`TauCeti.RepresentationTheory.Langlands.LParameter.Weil.Discretization`.

It follows that the parameter scheme over `R` does not depend on the generators `φ` and `τ` that
define `W_K⁰`, up to an isomorphism that is determined by its effect on L-parameters. If `G` is
defined over a ring `k` without a topology, for instance over `ℤ[1/p]`, then the parameter scheme is
defined over `k`, and its base change to `R` represents the L-parameters. So one scheme over
`ℤ[1/p]` gives the L-parameters over `ℤ_ℓ` for all `ℓ ≠ p`.

## Main definitions

* `TauCeti.LParameter.weilFunctorIso`: the L-parameters of `W_K` are the locally constant crossed
  cocycles of `W_K⁰`.
* `TauCeti.LParameter.weilParameterSchemePointsIso`: the parameter scheme represents the
  L-parameters of `W_K`.
* `TauCeti.LParameter.parameterSchemeIsoOfGenerators`: the parameter schemes for two choices of
  generators are isomorphic.
* `TauCeti.LParameter.weilPullbackParameterSchemePointsIso`: the base change of a parameter scheme
  over `k` represents the L-parameters of `W_K`.

## Main results

* `TauCeti.LParameter.weilFunctorIso_hom_app_smul`: the comparison is equivariant for gauge.
* `TauCeti.LParameter.exists_comp_ι_eq_weilParameterSchemePointsIso_hom_app_iff`: the finite-wild
  piece of `N` represents the L-parameters that are trivial on `N`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.1.3.
* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §1.2, §2.1 and
  Theorem 4.1.
-/

public section

open CategoryTheory AlgebraicGeometry ValuativeRel WithConv
open TauCeti.CommAlgCat TauCeti.CommHopfAlgCat
open TauCeti.ClassFieldTheory TauCeti.ClassFieldTheory.WeilDiscretization

universe u

namespace TauCeti.LParameter

section Points

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Δ : Subgroup (tameQuotient K)}
  {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [T2Space R] [IsNoetherianRing R] {H : _root_.CommHopfAlgCat.{u} R}
  {Q : Type*} [Group Q] [TopologicalSpace Q]
  {ρ : Q →* Aut H} {η : WeilGroup K →ₜ* Q} {ρ' : WeilDiscretization Δ →* Aut H}
  (hρ : ∀ x, ρ' x = ρ (η.comp (continuousToWeil Δ) x)) {n : ℕ}
  {f : GeneralLinear.coordinateHopfAlgebra R n →ₐc[R] H}
  (hf : Function.Surjective f) (hp : IsUnit (ringChar 𝓀[K] : R))
  (hη : IsOpen ((ρ.comp (η : WeilGroup K →* Q)).ker : Set (WeilGroup K))) {φ : WeilGroup K}
  (hφ : IsArithFrobeniusLift K (weilToAbsolute K φ)) (hηφ : IsOfFinOrder (ρ (η φ)))
  {τ : inertiaSubgroup K}
  (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
  (hΔ : Δ = Subgroup.closure {toTameQuotient K τ, toTameQuotient K (weilToAbsolute K φ)})

omit [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R] [IsNoetherianRing R] in
include hρ hη in
/-- The action of `W_K⁰` through `W_K` has open kernel if the action of `W_K` has open kernel. -/
theorem isOpen_ker_of_eq_comp_continuousToWeil :
    IsOpen (ρ'.ker : Set (WeilDiscretization Δ)) := by
  have h : (ρ'.ker : Set (WeilDiscretization Δ)) =
      continuousToWeil Δ ⁻¹' ((ρ.comp (η : WeilGroup K →* Q)).ker : Set (WeilGroup K)) := by
    ext x
    simp [hρ]
  exact h ▸ hη.preimage (continuousToWeil Δ).continuous

/-- **The L-parameters of `W_K` as locally constant crossed cocycles of `W_K⁰`**, naturally in the
algebra of values. The comparison is restriction to `W_K⁰`. The hypotheses are those of
`TauCeti.LParameter.exists_forall_apply_toWeil_eq`, and the action `ρ'` of `W_K⁰` is the action
through `W_K`. -/
noncomputable def weilFunctorIso :
    functor ρ η ≅ (locallyConstantCocycles.{u, u, u, u} ρ').toFunctor :=
  have : IsIso (comapNatTrans.{u, u, u, u} ρ η (continuousToWeil Δ)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun A ↦ (ConcreteCategory.isIso_iff_bijective _).2 <|
      funext (comapNatTrans_app_apply ρ η (continuousToWeil Δ) (A := A)) ▸
        comap_continuousToWeil_bijective hf hp hη hφ hηφ hτ hΔ
  have : Algebra.FiniteType R H := .of_surjective
    (f : GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] H) hf
  asIso (comapNatTrans ρ η (continuousToWeil Δ)) ≪≫
    functorIsoLocallyConstantCocycles hρ fun _ ψ ↦
      isLocallyConstant_weilDiscretization (IsNoetherianRing.isAdic_jacobson R) le_rfl hp
        (isOpen_ker_of_eq_comp_continuousToWeil (fun _ ↦ rfl) hη) ψ

/-- The crossed cocycle of an L-parameter of `W_K` is its restriction to `W_K⁰`. Not a `simp` lemma,
since `simp` rewrites the type of the crossed cocycle through
`CategoryTheory.Subfunctor.toFunctor_obj`. -/
theorem weilFunctorIso_hom_app_apply {A : CommAlgCat.{u} R} (ψ : LParameter ρ η A)
    (x : WeilDiscretization Δ) :
    DFunLike.coe (F := CrossedCocycle (pointsAction ρ' A))
      ((weilFunctorIso hρ hf hp hη hφ hηφ hτ hΔ).hom.app A ψ).val x = ψ (toWeil Δ x) :=
  (functorIsoLocallyConstantCocycles_hom_app_apply hρ _
    ((comapNatTrans ρ η (continuousToWeil Δ)).app A ψ) x).trans <|
      (DFunLike.congr_fun (F := LParameter ρ (η.comp (continuousToWeil Δ)) A)
        (comapNatTrans_app_apply ρ η (continuousToWeil Δ) ψ) x).trans <|
        (ψ.comap_apply (continuousToWeil Δ) x).trans (congrArg ψ (continuousToWeil_apply Δ x))

/-- The L-parameter of `W_K` given by a crossed cocycle of `W_K⁰` extends this crossed cocycle.
Not a `simp` lemma, for the same reason as `weilFunctorIso_hom_app_apply`. -/
theorem weilFunctorIso_inv_app_apply_toWeil {A : CommAlgCat.{u} R}
    (c : (locallyConstantCocycles ρ').toFunctor.obj A) (x : WeilDiscretization Δ) :
    DFunLike.coe (F := LParameter ρ η A)
        ((weilFunctorIso hρ hf hp hη hφ hηφ hτ hΔ).inv.app A c) (toWeil Δ x) =
      DFunLike.coe (F := CrossedCocycle (pointsAction ρ' A)) c.val x := by
  refine (weilFunctorIso_hom_app_apply hρ hf hp hη hφ hηφ hτ hΔ _ x).symm.trans ?_
  exact congrArg (fun c ↦ DFunLike.coe (F := CrossedCocycle (pointsAction ρ' A)) c.val x)
    (ConcreteCategory.congr_hom ((weilFunctorIso hρ hf hp hη hφ hηφ hτ hΔ).inv_hom_id_app A) c)

/-- The comparison with crossed cocycles of `W_K⁰` is equivariant for gauge if `Q` is discrete: if
`ψ` corresponds to `c`, then `g • ψ` corresponds to `g • c`. -/
theorem weilFunctorIso_hom_app_smul [DiscreteTopology Q] {A : CommAlgCat.{u} R}
    (g : WithConv (H →ₐ[R] A)) {ψ : LParameter ρ η A} {c : CrossedCocycle (pointsAction ρ' A)}
    (hc : ((weilFunctorIso hρ hf hp hη hφ hηφ hτ hΔ).hom.app A ψ).val = c) :
    ((weilFunctorIso hρ hf hp hη hφ hηφ hτ hΔ).hom.app A (g • ψ)).val = g • c := by
  have hc' (x) : c x = ψ (toWeil Δ x) :=
    hc ▸ weilFunctorIso_hom_app_apply hρ hf hp hη hφ hηφ hτ hΔ ψ x
  refine CrossedCocycle.ext (α := pointsAction ρ' A) fun x ↦
    (weilFunctorIso_hom_app_apply hρ hf hp hη hφ hηφ hτ hΔ (g • ψ) x).trans ?_
  have key : (g • ψ) (toWeil Δ x) = (g • c) x := by
    rw [smul_apply, CrossedCocycle.smul_apply, hc', pointsAction_congr (hρ x)]
    simp
  exact key

variable [Algebra.FiniteType R H]

/-- **The parameter scheme represents the L-parameters of the Weil group.** The points of the
parameter scheme of `W_K⁰` with values in an `R`-algebra `A` are the L-parameters of `W_K` with
values in `G(A)`, naturally in `A`. The hypothesis that `H` is of finite type follows from `hf`. It
is an instance argument, because it occurs in the definition of the parameter scheme. -/
noncomputable def weilParameterSchemePointsIso :
    functor ρ η ≅ (algebraPointsFunctor R).obj (parameterScheme ρ' hp) :=
  weilFunctorIso hρ hf hp hη hφ hηφ hτ hΔ ≪≫
    parameterSchemePointsIso hp (isOpen_ker_of_eq_comp_continuousToWeil hρ hη)

/-- The point of the parameter scheme given by an L-parameter of `W_K` is the point given by its
restriction to `W_K⁰`. -/
theorem weilParameterSchemePointsIso_hom_app_apply {A : CommAlgCat.{u} R} (ψ : LParameter ρ η A) :
    (weilParameterSchemePointsIso hρ hf hp hη hφ hηφ hτ hΔ).hom.app A ψ =
      (parameterSchemePointsIso hp (isOpen_ker_of_eq_comp_continuousToWeil hρ hη)).hom.app A
        ((weilFunctorIso hρ hf hp hη hφ hηφ hτ hΔ).hom.app A ψ) :=
  (rfl)

/-- **The finite-wild pieces in terms of L-parameters.** The point of the parameter scheme given by
an L-parameter `ψ` lies in the piece of `N` exactly when `ψ` is trivial on `N`. -/
theorem exists_comp_ι_eq_weilParameterSchemePointsIso_hom_app_iff {A : CommAlgCat.{u} R}
    (ψ : LParameter ρ η A) (N : ((wildKer ρ').relOpenNormal)ᵒᵈ) :
    (∃ g, g ≫ (parameterFiltration ρ' hp).ι N =
        (weilParameterSchemePointsIso hρ hf hp hη hφ hηφ hτ hΔ).hom.app A ψ) ↔
      ∀ x ∈ (N.ofDual : Subgroup (WeilDiscretization Δ)), ψ (toWeil Δ x) = 1 := by
  refine (exists_comp_ι_eq_parameterSchemePointsIso_hom_app_iff hp
    (isOpen_ker_of_eq_comp_continuousToWeil hρ hη) _ N).trans ?_
  exact forall₂_congr fun x _ ↦ CrossedCocycle.mem_ker.trans <|
    (weilFunctorIso_hom_app_apply hρ hf hp hη hφ hηφ hτ hΔ ψ x).congr_left

/-- **The parameter scheme does not depend on the discretization.** The parameter schemes for two
subgroups `Δ` and `Δ'` of the tame quotient, generated by the classes of `φ, τ` and of `φ', τ'`,
both represent the L-parameters of `W_K`. This is the isomorphism that sends the point of an
L-parameter to the point of the same L-parameter
(`TauCeti.CommAlgCat.hom_app_comp_isoOfPointsIso_hom`). So these isomorphisms are compatible with
each other for three choices (`TauCeti.CommAlgCat.isoOfPointsIso_trans`). -/
noncomputable abbrev parameterSchemeIsoOfGenerators {Δ' : Subgroup (tameQuotient K)}
    {σ : WeilDiscretization Δ' →* Aut H} (hσ : ∀ x, σ x = ρ (η.comp (continuousToWeil Δ') x))
    {φ' : WeilGroup K} (hφ' : IsArithFrobeniusLift K (weilToAbsolute K φ'))
    (hηφ' : IsOfFinOrder (ρ (η φ'))) {τ' : inertiaSubgroup K}
    (hτ' : (Subgroup.zpowers (inertiaTameCharacter K τ')).topologicalClosure = ⊤)
    (hΔ' : Δ' = Subgroup.closure
      {toTameQuotient K τ', toTameQuotient K (weilToAbsolute K φ')}) :
    parameterScheme ρ' hp ≅ parameterScheme σ hp :=
  isoOfPointsIso (weilParameterSchemePointsIso hρ hf hp hη hφ hηφ hτ hΔ)
    (weilParameterSchemePointsIso hσ hf hp hη hφ' hηφ' hτ' hΔ')

end Points

section BaseChange

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Δ : Subgroup (tameQuotient K)} {k : Type u} [CommRing k]
  {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [T2Space R] [IsNoetherianRing R] [Algebra k R] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {Q : Type*} [Group Q] [TopologicalSpace Q]
  {ρ : Q →* Aut H} {η : WeilGroup K →ₜ* Q} {ρ' : WeilDiscretization Δ →* Aut H}
  (hρ : ∀ x, ρ' x = ρ (η.comp (continuousToWeil Δ) x)) {n : ℕ}
  {f : GeneralLinear.coordinateHopfAlgebra R n →ₐc[R] baseChange (K := R) H}
  (hf : Function.Surjective f) (hp : IsUnit (ringChar 𝓀[K] : k))
  (hη : IsOpen ((ρ.comp (η : WeilGroup K →* Q)).ker : Set (WeilGroup K))) {φ : WeilGroup K}
  (hφ : IsArithFrobeniusLift K (weilToAbsolute K φ)) (hηφ : IsOfFinOrder (ρ (η φ)))
  {τ : inertiaSubgroup K}
  (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
  (hΔ : Δ = Subgroup.closure {toTameQuotient K τ, toTameQuotient K (weilToAbsolute K φ)})

/-- The L-parameters of `W_K` with values in the base change of `Spec H` to `R`, as locally constant
crossed cocycles of `W_K⁰`. This is `TauCeti.LParameter.weilFunctorIso`, with the conditions on the
action and on `p` imposed over `k`. -/
noncomputable abbrev weilFunctorBaseChangeIso :
    functor (baseChangeAction R ρ) η ≅
      (locallyConstantCocycles.{u, u, u, u} (baseChangeAction R ρ')).toFunctor :=
  weilFunctorIso
    (fun x ↦ by rw [← baseChangeAction_id_apply, hρ, baseChangeAction_id_apply]) hf
    (by simpa using hp.map (algebraMap k R))
    (Subgroup.isOpen_mono (fun _ hw ↦ ker_le_ker_baseChangeAction R ρ hw) hη)
    hφ (baseChangeAction_id_apply R ρ (η φ) ▸ (baseChangeAction R (.id (Aut H))).isOfFinOrder hηφ)
    hτ hΔ

/-- **The base change of the parameter scheme represents the L-parameters of the Weil group.** Let
`W_K` act on an affine group `Spec H` over a ring `k` without a topology, and let the profinite ring
`R` be a `k`-algebra, for instance `k = ℤ[1/p]` and `R = ℤ_ℓ` with `ℓ ≠ p`. The points of the base
change to `R` of the parameter scheme over `k`, with values in an `R`-algebra `A`, are the
L-parameters of `W_K` with values in the `A`-points of `Spec H`, naturally in `A`. -/
noncomputable def weilPullbackParameterSchemePointsIso :
    functor (baseChangeAction R ρ) η ≅
      (algebraPointsFunctor R).obj
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k R)))).obj
          (parameterScheme ρ' hp)) :=
  weilFunctorBaseChangeIso hρ hf hp hη hφ hηφ hτ hΔ ≪≫
    pullbackParameterSchemePointsIso R hp (isOpen_ker_of_eq_comp_continuousToWeil hρ hη)

/-- The point of the base change of the parameter scheme given by an L-parameter of `W_K` is the
point given by its restriction to `W_K⁰`. -/
theorem weilPullbackParameterSchemePointsIso_hom_app_apply {A : CommAlgCat.{u} R}
    (ψ : LParameter (baseChangeAction R ρ) η A) :
    (weilPullbackParameterSchemePointsIso hρ hf hp hη hφ hηφ hτ hΔ).hom.app A ψ =
      (pullbackParameterSchemePointsIso R hp
        (isOpen_ker_of_eq_comp_continuousToWeil hρ hη)).hom.app A
          ((weilFunctorBaseChangeIso hρ hf hp hη hφ hηφ hτ hΔ).hom.app A ψ) :=
  (rfl)

end BaseChange

end TauCeti.LParameter
