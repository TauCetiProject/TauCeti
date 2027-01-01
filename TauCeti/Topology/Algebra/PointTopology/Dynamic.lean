/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# The point topology on dynamic subgroups

Let `λ` be a cocharacter of an affine group `G = Spec H` over a commutative semiring `R`, and let
`A` be a commutative `R`-algebra with a topology. A point of `G(A)` lies in the dynamic unipotent
subgroup `U(λ)` if its values at the coefficients of universal conjugation of negative degree are
zero, and those at the constant coefficients are given by the counit. Evaluation of points is
continuous, so `U(λ)(A)` is closed in `G(A)` if `A` is T1. Over rings, `U(λ)` is a closed subgroup
scheme, and `U(λ)(A)` is locally compact if the space of `A`-points of this scheme is.

The limit homomorphism `P(λ)(A) → Z(λ)(A)` evaluates points at the constant coefficients of
universal conjugation, so it is continuous, and the inclusion of `Z(λ)(A)` is a continuous section.
It is also a limit for the topology of `A`: if `t` is a unit that tends to `0` in `A`, then
`λ(t) g λ(t)⁻¹` tends to the limit of `g`. So a smooth character of `G(A)` has the same value at a
point of `P(λ)(A)` and at its limit, and it is trivial on `U(λ)(A)`.

## Main definitions

* `TauCeti.Cocharacter.continuousLimitToLevi`: the limit as a continuous homomorphism
  `P(λ)(A) → Z(λ)(A)`.

## Main results

* `BialgHom.isClosed_unipotent`: `U(λ)(A)` is closed in `G(A)`.
* `BialgHom.locallyCompactSpace_unipotent`: `U(λ)(A)` is locally compact if the points of the
  coordinate ring of `U(λ)` are.
* `TauCeti.Cocharacter.isOpenQuotientMap_continuousLimitToLevi`: the limit homomorphism is an open
  quotient map.
* `TauCeti.Cocharacter.tendsto_pointsHom_mul_mul_inv_nhds_limit`: `λ(t) g λ(t)⁻¹` tends to the limit
  of `g` if `t` tends to `0`.
* `TauCeti.IsSmoothCharacter.apply_eq_one_of_mem_unipotent`: a smooth character of `G(A)` is trivial
  on `U(λ)(A)` if `0` is a limit of units of `A`.
-/

public section

open Filter Topology TauCeti TauCeti.Cocharacter TauCeti.PointTopology

namespace BialgHom

/-- The points of the dynamic unipotent subgroup with values in a T1 algebra are closed in the
points of the ambient group. -/
theorem isClosed_unipotent {R H A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
    [CommSemiring A] [Algebra R A] [TopologicalSpace A] [T1Space A]
    (l : H →ₐc[R] LaurentPolynomial R) :
    IsClosed (unipotent A l : Set (WithConv (H →ₐ[R] A))) := by
  have h_eq : (unipotent A l : Set (WithConv (H →ₐ[R] A))) =
      {g | (∀ h : H, ∀ n < 0, g.ofConv ((conjugationAlgHom l h).coeff n) = 0) ∧
        ∀ h : H, g.ofConv ((conjugationAlgHom l h).coeff 0) =
          algebraMap R A (Coalgebra.counit h)} := by
    ext g
    simp only [SetLike.mem_coe, mem_unipotent_iff, limit_eq_one_iff_coeff_conjugate,
      mem_parabolic_iff_forall_coeff_conjugate_eq_zero, coeff_conjugate, exists_prop,
      Set.mem_ofPred_eq]
  have h_fiber (a : H) (b : A) : IsClosed {g : WithConv (H →ₐ[R] A) | g.ofConv a = b} :=
    isClosed_singleton.preimage (continuous_eval_ofConv a)
  simp only [h_eq, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    h_fiber _ _).inter (isClosed_iInter fun _ ↦ h_fiber _ _)

/-- The points of a dynamic unipotent subgroup are a locally compact subgroup of the ambient points
if the points of its coordinate ring are a locally compact space. This holds, for example, over a
locally compact T1 topological ring if the dynamic unipotent subgroup is of finite type. The ambient
group need not be of finite type. -/
instance locallyCompactSpace_unipotent {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [CommRing A] [Algebra R A] [TopologicalSpace A] (l : H →ₐc[R] LaurentPolynomial R)
    [LocallyCompactSpace (WithConv ((H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) →ₐ[R] A))] :
    LocallyCompactSpace (unipotent A l) := by
  rw [← quotientPointsSubgroup_unipotentDefiningHopfIdeal]
  exact locallyCompactSpace_quotientPointsSubgroup A (.of R H) l.unipotentDefiningHopfIdeal

end BialgHom

namespace TauCeti

section Limit

variable {R H A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] [CommSemiring A]
  [Algebra R A] [TopologicalSpace A] (l : H →ₐc[R] LaurentPolynomial R)

namespace Cocharacter

/-- The limit homomorphism `P(λ)(A) → G(A)` is continuous. -/
theorem continuous_limit : Continuous (limit A l) := by
  refine continuous_withConv_iff.2 fun h ↦ ?_
  simp only [limit_apply_eq_coeff_conjugate, coeff_conjugate]
  exact (continuous_eval_ofConv _).comp continuous_subtypeVal

variable (A) in
/-- **The limit homomorphism** `P(λ)(A) → Z(λ)(A)`, `g ↦ lim_{t → 0} λ(t) g λ(t)⁻¹`, as a continuous
homomorphism. It is the projection of the Levi decomposition `P(λ) = Z(λ) ⋉ U(λ)`. -/
noncomputable def continuousLimitToLevi : parabolic A l →ₜ* levi A l where
  toMonoidHom := limitToLevi A l
  continuous_toFun := continuous_induced_rng.2 <|
    (continuous_limit l).congr fun g ↦ (coe_limitToLevi_apply A l g).symm

/-- The function underlying `continuousLimitToLevi` is `limitToLevi`. -/
@[simp]
theorem coe_continuousLimitToLevi : ⇑(continuousLimitToLevi A l) = limitToLevi A l := by
  rfl

/-- The homomorphism underlying `continuousLimitToLevi` is `limitToLevi`. -/
@[simp]
theorem toMonoidHom_continuousLimitToLevi :
    (continuousLimitToLevi A l : parabolic A l →* levi A l) = limitToLevi A l := by
  rfl

variable {l} in
/-- The kernel of the limit homomorphism consists of the points of `U(λ)`. -/
theorem continuousLimitToLevi_eq_one_iff {g : parabolic A l} :
    continuousLimitToLevi A l g = 1 ↔ (g : WithConv (H →ₐ[R] A)) ∈ unipotent A l := by
  rw [coe_continuousLimitToLevi, Subtype.ext_iff, coe_limitToLevi_apply, mem_unipotent_iff]
  exact ⟨fun h ↦ ⟨g.property, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- The limit homomorphism is the identity on `Z(λ)(A)`. -/
theorem continuousLimitToLevi_inclusion (z : levi A l) :
    continuousLimitToLevi A l (Subgroup.inclusion levi_le_parabolic z) = z :=
  Subtype.ext <| (coe_limitToLevi_apply A l _).trans (limit_of_mem_levi z.property)

/-- **The limit homomorphism `P(λ)(A) → Z(λ)(A)` is an open quotient map**: the inclusion of
`Z(λ)(A)` is a continuous section. -/
theorem isOpenQuotientMap_continuousLimitToLevi [IsTopologicalSemiring A] :
    IsOpenQuotientMap (continuousLimitToLevi A l) :=
  MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    IsQuotientMap.of_inverse (continuous_inclusion levi_le_parabolic)
      (continuousLimitToLevi A l).continuous (continuousLimitToLevi_inclusion l)

variable {l} in
/-- **The limit homomorphism is a limit in the topology of `G(A)`**: if the unit `t` of `A` tends to
`0`, then `λ(t) g λ(t)⁻¹` tends to the limit of the point `g` of `P(λ)(A)`. -/
theorem tendsto_pointsHom_mul_mul_inv_nhds_limit [IsTopologicalSemiring A] (g : parabolic A l) :
    Tendsto (fun t : Aˣ ↦ pointsHom A l t * g * (pointsHom A l t)⁻¹)
      (comap ((↑) : Aˣ → A) (𝓝 0)) (𝓝 (limit A l g)) := by
  -- The family `t ↦ λ(t) g λ(t)⁻¹` extends to a continuous function on `A`.
  let F : A → WithConv (H →ₐ[R] A) := fun a ↦
    .toConv (((Polynomial.aeval a).restrictScalars R).comp (extend A l g).ofConv)
  have hF : Continuous F := continuous_withConv_iff.2 fun h ↦ by
    simpa [F] using ((extend A l g).ofConv h).continuous
  have h₀ : F 0 = limit A l g := by rw [limit_apply, evalZeroPoint_apply]
  simp only [← toConv_aeval_unit_comp_extend]
  exact (hF.tendsto' 0 _ h₀).comp tendsto_comap

end Cocharacter

namespace IsSmoothCharacter

variable {l} [IsTopologicalSemiring A] {B : Type*} [CommMonoid B]
  {χ : WithConv (H →ₐ[R] A) →* Bˣ}

/-- A smooth character of `G(A)` takes the same value at a point of `P(λ)(A)` and at its limit in
`Z(λ)(A)`, if `0` is a limit of units of `A`. -/
theorem apply_limit (hχ : IsSmoothCharacter χ) (h₀ : (0 : A) ∈ closure (Set.range ((↑) : Aˣ → A)))
    (g : parabolic A l) : χ (limit A l g) = χ g := by
  have := comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 h₀)
  have h := (tendsto_pointsHom_mul_mul_inv_nhds_limit g).eventually
    ((isSmoothCharacter_iff_isLocallyConstant.1 hχ).eventually_eq (limit A l g))
  obtain ⟨t, ht⟩ := h.exists
  rw [← ht, map_mul, map_mul, map_inv, mul_inv_cancel_comm]

/-- **Smooth characters are trivial on dynamic unipotent subgroups**: a smooth character of `G(A)`
is trivial on `U(λ)(A)` if `0` is a limit of units of `A`, for instance if `A` is a nontrivially
normed field. -/
theorem apply_eq_one_of_mem_unipotent (hχ : IsSmoothCharacter χ)
    (h₀ : (0 : A) ∈ closure (Set.range ((↑) : Aˣ → A))) {g : WithConv (H →ₐ[R] A)}
    (hg : g ∈ unipotent A l) : χ g = 1 := by
  obtain ⟨hgP, hg₁⟩ := mem_unipotent_iff.1 hg
  rw [← hχ.apply_limit h₀ ⟨g, hgP⟩, hg₁, map_one]

end IsSmoothCharacter

end Limit

end TauCeti
