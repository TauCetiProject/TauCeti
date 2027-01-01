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
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology
import TauCeti.Algebra.Coalgebra.Convolution.Points
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Topology.Algebra.Group.Basic
import TauCeti.Topology.Algebra.Group.OpenQuotient
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# The point topology, cocharacters and dynamic subgroups

Let `λ` be a cocharacter of an affine group `G = Spec H` over a commutative semiring `R`, and let
`A` be a commutative `R`-algebra with a topology. If `A` is a topological semiring, the homomorphism
`Aˣ → G(A)` given by `λ` is continuous.

A point of `G(A)` lies in the dynamic parabolic subgroup `P(λ)` if its values at the coefficients of
universal conjugation of negative degree are zero, and in the dynamic unipotent subgroup `U(λ)` if
moreover those at the constant coefficients are given by the counit. These values depend
continuously on the point, so `P(λ)(A)` and `U(λ)(A)` are closed in `G(A)` if `A` is T1. Over rings,
`U(λ)` is a closed subgroup scheme, and `U(λ)(A)` is locally compact if the space of `A`-points of
this scheme is.

The limit homomorphism `P(λ)(A) → Z(λ)(A)` evaluates points at the constant coefficients of
universal conjugation, so it is continuous, and the inclusion of `Z(λ)(A)` is a continuous section.
If the multiplication of `G(A)` is separately continuous, this homomorphism is an open quotient map.
This is the case if `A` is a topological semiring, and then the homomorphism is also a limit for the
topology of `A`: if `t` is a unit that tends to `0` in `A`, then `λ(t) g λ(t)⁻¹` tends to the limit
of `g`. If moreover `0` is a limit of units of `A`, a smooth character of `G(A)` has the same value
at a point of `P(λ)(A)` and at its limit, and it is trivial on `U(λ)(A)`.

The results on the limit as a continuous open homomorphism are modelled on those of
`TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.LeviProjection` for the standard parabolic
subgroups of `GL m R`.

## Main definitions

* `TauCeti.Cocharacter.continuousLimitToLevi`: the limit as a continuous homomorphism
  `P(λ)(A) → Z(λ)(A)`.

## Main results

* `BialgHom.continuous_coeff_conjugate`: the coefficients of the universal conjugate `λ(T) g λ(T)⁻¹`
  depend continuously on `g`.
* `BialgHom.continuous_pointsHom`: a cocharacter is continuous on points.
* `BialgHom.isClosed_parabolic`, `BialgHom.isClosed_unipotent`: `P(λ)(A)` and `U(λ)(A)` are closed
  in `G(A)` if `A` is T1.
* `BialgHom.locallyCompactSpace_unipotent`: `U(λ)(A)` is locally compact if the points of the
  coordinate ring of `U(λ)` are.
* `BialgHom.isOpenQuotientMap_continuousLimitToLevi`: the limit homomorphism is an open quotient map
  if the multiplication of `G(A)` is separately continuous.
* `TauCeti.Cocharacter.tendsto_pointsHom_mul_mul_inv_nhds_limit`: `λ(t) g λ(t)⁻¹` tends to the limit
  of `g` if `t` tends to `0` in the topological semiring `A`.
* `TauCeti.IsSmoothCharacter.apply_eq_one_of_mem_unipotent`: a smooth character of `G(A)` is trivial
  on `U(λ)(A)` if `A` is a topological semiring and `0` is a limit of units of `A`.
-/

public section

open Coalgebra Filter Topology TauCeti TauCeti.Cocharacter TauCeti.PointTopology

/-- The coefficients of the universal conjugate `λ(T) g λ(T)⁻¹` depend continuously on the point
`g`, for every topology on `A`: each of them is the value of `g` at an element of `H`. -/
theorem BialgHom.continuous_coeff_conjugate {R H A : Type*} [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] [CommSemiring A] [Algebra R A] [TopologicalSpace A]
    (l : H →ₐc[R] LaurentPolynomial R) (h : H) (n : ℤ) :
    Continuous fun g : WithConv (H →ₐ[R] A) ↦ ((conjugate A l g).ofConv h).coeff n := by
  have key (p q : LaurentPolynomial R) (a : A) :
      (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R A) p * LaurentPolynomial.C a *
        AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R A) q).coeff n = (p * q).coeff n • a := by
    rw [mul_right_comm, ← map_mul, mul_comm]
    simp only [LaurentPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_mapAlgHom, Algebra.ofId_apply,
      Algebra.smul_def, mul_comm]
  -- The value of `λ(T) g λ(T)⁻¹` at `h` is the sum of the `l(h₁) g(h₂) l(S h₃)`.
  let s := ℛ R h
  let t := fun i ↦ ℛ R (s.left i)
  refine (continuous_eval_ofConv (∑ i ∈ s.index, ∑ j ∈ (t i).index,
    (l ((t i).left j) * l (HopfAlgebra.antipode R (s.right i))).coeff n • (t i).right j)).congr
      fun g ↦ ?_
  simp [AlgHom.convMul_apply_eq_sum _ _ s, AlgHom.convMul_apply_eq_sum _ _ (t _), Finset.sum_mul,
    genericPoint_ofConv, constPoint_ofConv_apply, key]

namespace BialgHom

/-- A cocharacter is continuous on points, for the units topology on `Aˣ` and the point topology. -/
@[fun_prop]
theorem continuous_pointsHom {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
    [CommSemiring A] [Algebra R A] [TopologicalSpace A] [IsTopologicalSemiring A]
    (l : H →ₐc[R] LaurentPolynomial R) : Continuous (pointsHom A l) :=
  ((continuous_mapDomain l).comp
    (map_continuous (MultiplicativeGroup.pointsContinuousMulEquiv R A).symm)).congr fun u ↦ by
      rw [pointsHom_apply, Function.comp_apply,
        MultiplicativeGroup.pointsContinuousMulEquiv_symm_apply,
        MultiplicativeGroup.pointsMulEquiv_symm_apply]

/-- The points of the dynamic parabolic subgroup with values in a T1 algebra are closed in the
points of the ambient group. -/
theorem isClosed_parabolic {R H A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    [CommSemiring A] [Algebra R A] [TopologicalSpace A] [T1Space A]
    (l : H →ₐc[R] LaurentPolynomial R) :
    IsClosed (parabolic A l : Set (WithConv (H →ₐ[R] A))) := by
  have h_eq : (parabolic A l : Set (WithConv (H →ₐ[R] A))) =
      ⋂ h : H, ⋂ n < 0, {g | ((conjugate A l g).ofConv h).coeff n = 0} := by
    ext g
    simp only [SetLike.mem_coe, mem_parabolic_iff_forall_coeff_conjugate_eq_zero,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h_eq]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (l.continuous_coeff_conjugate _ _)

/-- The points of the dynamic unipotent subgroup with values in a T1 algebra are closed in the
points of the ambient group. -/
theorem isClosed_unipotent {R H A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    [CommSemiring A] [Algebra R A] [TopologicalSpace A] [T1Space A]
    (l : H →ₐc[R] LaurentPolynomial R) :
    IsClosed (unipotent A l : Set (WithConv (H →ₐ[R] A))) := by
  have h_eq : (unipotent A l : Set (WithConv (H →ₐ[R] A))) =
      (parabolic A l : Set (WithConv (H →ₐ[R] A))) ∩ ⋂ h : H,
        {g | ((conjugate A l g).ofConv h).coeff 0 = algebraMap R A (counit h)} := by
    ext g
    simp only [SetLike.mem_coe, mem_unipotent_iff, limit_eq_one_iff_coeff_conjugate,
      exists_prop, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h_eq]
  exact l.isClosed_parabolic.inter <| isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (l.continuous_coeff_conjugate _ _)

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

variable {R H A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [CommSemiring A]
  [Algebra R A] [TopologicalSpace A] (l : H →ₐc[R] LaurentPolynomial R)

namespace Cocharacter

/-- The limit homomorphism `P(λ)(A) → G(A)` is continuous. -/
theorem _root_.BialgHom.continuous_limit : Continuous (limit A l) := by
  refine continuous_withConv_iff.2 fun h ↦ ?_
  simp only [limit_apply_eq_coeff_conjugate]
  exact (l.continuous_coeff_conjugate h 0).comp continuous_subtypeVal

variable (A) in
/-- **The limit homomorphism** `P(λ)(A) → Z(λ)(A)`, `g ↦ lim_{t → 0} λ(t) g λ(t)⁻¹`, as a continuous
homomorphism. It is the projection of the Levi decomposition `P(λ) = Z(λ) ⋉ U(λ)`. -/
noncomputable def continuousLimitToLevi : parabolic A l →ₜ* levi A l where
  toMonoidHom := limitToLevi A l
  continuous_toFun := continuous_induced_rng.2 <|
    l.continuous_limit.congr fun g ↦ (coe_limitToLevi_apply A l g).symm

/-- The function underlying `continuousLimitToLevi` is `limitToLevi`. -/
@[simp]
theorem _root_.BialgHom.coe_continuousLimitToLevi :
    ⇑(continuousLimitToLevi A l) = limitToLevi A l := by
  rfl

/-- The homomorphism underlying `continuousLimitToLevi` is `limitToLevi`. -/
@[simp]
theorem _root_.BialgHom.toMonoidHom_continuousLimitToLevi :
    (continuousLimitToLevi A l : parabolic A l →* levi A l) = limitToLevi A l := by
  rfl

/-- The inclusion `Z(λ)(A) → P(λ)(A)` is continuous. -/
theorem _root_.BialgHom.continuous_leviToParabolic : Continuous (leviToParabolic A l) :=
  continuous_induced_rng.2 <| continuous_subtypeVal.congr fun z ↦
    (coe_leviToParabolic_apply A l z).symm

/-- **The limit homomorphism `P(λ)(A) → Z(λ)(A)` is an open quotient map** if the multiplication of
`G(A)` is separately continuous, for instance if `A` is a topological semiring. The inclusion of
`Z(λ)(A)` is a continuous section. -/
theorem _root_.BialgHom.isOpenQuotientMap_continuousLimitToLevi
    [SeparatelyContinuousMul (WithConv (H →ₐ[R] A))] :
    IsOpenQuotientMap (continuousLimitToLevi A l) :=
  have h : IsQuotientMap (continuousLimitToLevi A l : parabolic A l →* levi A l) :=
    IsQuotientMap.of_inverse l.continuous_leviToParabolic (continuousLimitToLevi A l).continuous
      fun z ↦ by rw [l.toMonoidHom_continuousLimitToLevi, limitToLevi_leviToParabolic]
  ⟨h.surjective, h.continuous, MonoidHom.isOpenMap_of_isQuotientMap h⟩

variable {l} in
/-- **The limit homomorphism is a limit in the topology of `G(A)`**: if the unit `t` of the
topological semiring `A` tends to `0`, then `λ(t) g λ(t)⁻¹` tends to the limit of the point `g` of
`P(λ)(A)`. -/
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

variable {l} [IsTopologicalSemiring A] {B : Type*} [Monoid B]
  {χ : WithConv (H →ₐ[R] A) →* Bˣ}

/-- **Smooth characters are trivial on dynamic unipotent subgroups**: a smooth character of `G(A)`
is trivial on `U(λ)(A)` if `A` is a topological semiring and `0` is a limit of units of `A`, for
instance if `A` is a nontrivially normed field, by `Units.zero_mem_closure_range_val`. -/
theorem apply_eq_one_of_mem_unipotent (hχ : IsSmoothCharacter χ)
    (h₀ : (0 : A) ∈ closure (Set.range ((↑) : Aˣ → A))) {g : WithConv (H →ₐ[R] A)}
    (hg : g ∈ unipotent A l) : χ g = 1 := by
  obtain ⟨hgP, hg₁⟩ := mem_unipotent_iff.1 hg
  have := comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 h₀)
  -- Some conjugate `λ(t) g λ(t)⁻¹` has the same value as the limit `1` of these conjugates.
  obtain ⟨t, ht⟩ := ((tendsto_pointsHom_mul_mul_inv_nhds_limit ⟨g, hgP⟩).eventually
    ((isSmoothCharacter_iff_isLocallyConstant.1 hχ).eventually_eq _)).exists
  rwa [hg₁, map_one, map_mul, map_mul, map_inv, conj_eq_one_iff] at ht

/-- A smooth character of `G(A)` takes the same value at a point of `P(λ)(A)` and at its limit in
`Z(λ)(A)`, if `A` is a topological semiring and `0` is a limit of units of `A`. In a group with zero
whose topology does not isolate `0`, the latter is `Units.zero_mem_closure_range_val`. -/
theorem apply_limit (hχ : IsSmoothCharacter χ) (h₀ : (0 : A) ∈ closure (Set.range ((↑) : Aˣ → A)))
    (g : parabolic A l) : χ (limit A l g) = χ g := by
  have h := hχ.apply_eq_one_of_mem_unipotent h₀ (mul_limit_inv_mem_unipotent g.property)
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  exact h.symm

end IsSmoothCharacter

end Limit

end TauCeti
