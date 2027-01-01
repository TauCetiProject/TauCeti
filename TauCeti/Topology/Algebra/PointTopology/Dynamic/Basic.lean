/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology
import TauCeti.Algebra.Coalgebra.Convolution.Points
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Topology.Algebra.Group.Basic
import TauCeti.Topology.Algebra.Group.OpenQuotient
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Topology.Algebra.Polynomial.Basic

/-!
# The point topology, cocharacters and dynamic subgroups

Let `λ` be a cocharacter of an affine group `G = Spec H` over a commutative semiring `R`, and let
`A` be a commutative `R`-algebra with a topology. If `A` is a topological semiring, the homomorphism
`Aˣ → G(A)` given by `λ` is continuous.

A point of `G(A)` lies in the dynamic parabolic subgroup `P(λ)` if its values at the coefficients of
universal conjugation of negative degree are zero, and in the dynamic unipotent subgroup `U(λ)` if
moreover those at the constant coefficients are given by the counit. These values depend
continuously on the point, so `P(λ)(A)` and `U(λ)(A)` are closed in `G(A)` if `A` is T1, and so is
the dynamic Levi subgroup `Z(λ)(A)`, the intersection of `P(λ)(A)` and `P(-λ)(A)`. Over rings,
`P(λ)`, `U(λ)` and `Z(λ)` are closed subgroup schemes, and `P(λ)(A)`, `U(λ)(A)` and `Z(λ)(A)` are
locally compact if the spaces of `A`-points of these schemes are.

The limit homomorphism `P(λ)(A) → Z(λ)(A)` evaluates points at the constant coefficients of
universal conjugation, so it is continuous, and the inclusion of `Z(λ)(A)` is a continuous section.
If the multiplication of `G(A)` is separately continuous, this homomorphism is an open quotient map.
This is the case if `A` is a topological semiring, and then the homomorphism is also a limit for the
topology of `A`: if `t` is a unit that tends to `0` in `A`, then `λ(t) g λ(t)⁻¹` tends to the limit
of `g`. If moreover `0` is a limit of units of `A`, a smooth character of `G(A)` has the same value
at a point of `P(λ)(A)` and at its limit, and it is trivial on `U(λ)(A)`.

For a point `g` of `P(λ)(A)` the conjugates `λ(s) g λ(s)⁻¹` are polynomial in `s`. So over a
topological semiring they extend to a family parametrized by all `s` in `A`, and if `H` is
commutative this family is continuous in `s` and `g` together. At `s = 0` it is trivial on
`U(λ)(A)`, which gives the contraction of `U(λ)(A)` by `λ(t)` for `t → 0`; at `g = 1` it is trivial
for all `s`. So for every neighbourhood `W` of `1` and every compact set `C` of parameters, all the
conjugates `λ(t) g λ(t)⁻¹` with `t` a unit in `C` lie in `W` once the point `g` of `P(λ)(A)` is
close enough to `1`. No integral model of `G` is needed.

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
* `BialgHom.isClosed_parabolic`, `BialgHom.isClosed_levi`, `BialgHom.isClosed_unipotent`:
  `P(λ)(A)`, `Z(λ)(A)` and `U(λ)(A)` are closed in `G(A)` if `A` is T1.
* `BialgHom.locallyCompactSpace_unipotent`: `U(λ)(A)` is locally compact if the points of the
  coordinate ring of `U(λ)` are.
* `BialgHom.locallyCompactSpace_parabolic`, `BialgHom.locallyCompactSpace_levi`: the same for the
  dynamic parabolic `P(λ)` and the dynamic Levi subgroup `Z(λ)`.
* `BialgHom.isOpenQuotientMap_continuousLimitToLevi`: the limit homomorphism is an open quotient map
  if the multiplication of `G(A)` is separately continuous.
* `TauCeti.Cocharacter.tendsto_pointsHom_mul_mul_inv_nhds_limit`: `λ(t) g λ(t)⁻¹` tends to the limit
  of `g` if `t` tends to `0` in the topological semiring `A`.
* `TauCeti.Cocharacter.tendsto_pointsHom_conj_nhds_one`: `λ(t) u λ(t)⁻¹ → 1` for `u` in
  `U(λ)(A)`, as `t → 0`.
* `BialgHom.continuous_aeval_comp_extend`: the family `λ(s) g λ(s)⁻¹` for `g` in `P(λ)(A)`, extended
  to all `s` in `A`, is continuous in `s` and `g`.
* `BialgHom.eventually_forall_pointsHom_conj_mem`: the conjugates by `λ(t)`, for `t` in a
  compact set, of a point of `P(λ)(A)` close to `1` are uniformly close to `1`.
* `TauCeti.IsSmoothCharacter.apply_eq_one_of_mem_unipotent`: a smooth character of `G(A)` is trivial
  on `U(λ)(A)` if `A` is a topological semiring and `0` is a limit of units of `A`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §2.1.
-/

public section

open Coalgebra Filter Topology TauCeti TauCeti.Cocharacter TauCeti.PointTopology WithConv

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

/-- The points of the dynamic Levi subgroup with values in a T1 algebra are closed in the points of
the ambient group. -/
theorem isClosed_levi {R H A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    [CommSemiring A] [Algebra R A] [TopologicalSpace A] [T1Space A]
    (l : H →ₐc[R] LaurentPolynomial R) :
    IsClosed (levi A l : Set (WithConv (H →ₐ[R] A))) := by
  rw [← parabolic_inf_oppositeCocharacter, Subgroup.coe_inf]
  exact l.isClosed_parabolic.inter l.oppositeCocharacter.isClosed_parabolic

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

/-- The points of a dynamic parabolic subgroup are a locally compact subgroup of the ambient points
if the points of its coordinate ring are a locally compact space. -/
instance locallyCompactSpace_parabolic {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [CommRing A] [Algebra R A] [TopologicalSpace A] (l : H →ₐc[R] LaurentPolynomial R)
    [LocallyCompactSpace (WithConv ((H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) →ₐ[R] A))] :
    LocallyCompactSpace (parabolic A l) := by
  rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal]
  exact locallyCompactSpace_quotientPointsSubgroup A (.of R H) (parabolicDefiningHopfIdeal l)

/-- The points of a dynamic Levi subgroup are a locally compact subgroup of the ambient points if
the points of its coordinate ring are a locally compact space. The ambient group need not be of
finite type. -/
instance locallyCompactSpace_levi {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [CommRing A] [Algebra R A] [TopologicalSpace A] (l : H →ₐc[R] LaurentPolynomial R)
    [LocallyCompactSpace (WithConv ((H ⧸ (leviDefiningHopfIdeal l).toIdeal) →ₐ[R] A))] :
    LocallyCompactSpace (levi A l) := by
  rw [← quotientPointsSubgroup_leviDefiningHopfIdeal l (.of R A)]
  exact locallyCompactSpace_quotientPointsSubgroup A (.of R H) (leviDefiningHopfIdeal l)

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
  have h₀ : F 0 = limit A l g := toConv_aeval_zero_comp_extend g
  simp only [← toConv_aeval_unit_comp_extend]
  exact (hF.tendsto' 0 _ h₀).comp tendsto_comap

variable {l} in
/-- **Conjugation by `λ(t)` contracts `U(λ)(A)` to the identity as `t` tends to `0`**, for any
topological semiring `A`. For example `t i` can be the powers of a topologically nilpotent unit. -/
theorem tendsto_pointsHom_conj_nhds_one [IsTopologicalSemiring A] {ι : Type*} {f : Filter ι}
    {t : ι → Aˣ} (ht : Tendsto (fun i ↦ (t i : A)) f (𝓝 0)) {u : WithConv (H →ₐ[R] A)}
    (hu : u ∈ unipotent A l) :
    Tendsto (fun i ↦ pointsHom A l (t i) * u * (pointsHom A l (t i))⁻¹) f (𝓝 1) := by
  obtain ⟨hp, hlim⟩ := mem_unipotent_iff.1 hu
  simpa only [Function.comp_def, hlim] using
    (tendsto_pointsHom_mul_mul_inv_nhds_limit ⟨u, hp⟩).comp (tendsto_comap_iff.2 ht)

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

namespace BialgHom

section Contraction

variable {R H A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] [CommSemiring A]
  [Algebra R A] [TopologicalSpace A] [IsTopologicalSemiring A] (l : H →ₐc[R] LaurentPolynomial R)

/-- **Conjugation by `λ(s)` extends continuously to `s = 0` on `P(λ)`.** For a point `g` of
`P(λ)(A)` the family `λ(s) g λ(s)⁻¹` is polynomial in `s`, so it has a value at every `s` in `A`,
and this value is jointly continuous in `s` and `g`. -/
theorem continuous_aeval_comp_extend :
    Continuous fun x : A × parabolic A l ↦
      toConv (((Polynomial.aeval x.1).restrictScalars R).comp (extend A l x.2).ofConv) := by
  refine continuous_withConv_iff.2 fun h ↦ ?_
  -- The degree of `h(l(T) g l(T)⁻¹)` in `T` is bounded independently of `g`.
  obtain ⟨N, hN⟩ := ((conjugationAlgHom l h).coeff.support.image Int.toNat).bddAbove
  have hdeg (g : parabolic A l) : ((extend A l g).ofConv h).natDegree ≤ N := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_
    rw [coeff_extend, conjugationCoeff_apply]
    by_contra h0
    refine hn.not_ge (hN (Finset.mem_coe.2 (Finset.mem_image.2 ⟨n, ?_, Int.toNat_natCast n⟩)))
    exact Finsupp.mem_support_iff.2 fun h1 ↦ h0 (by rw [h1, map_zero])
  have hcont := Polynomial.continuous_eval_of_continuous_coeff
    (f := fun g : parabolic A l ↦ (extend A l g).ofConv h) (fun n _ ↦ by
      simpa only [coeff_extend, Function.comp_def] using
        (continuous_eval_ofConv _).comp continuous_subtypeVal) hdeg
  simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval,
    Function.comp_def, Prod.fst_swap, Prod.snd_swap] using hcont.comp continuous_swap

/-- **Conjugation by `λ(t)` is equicontinuous at the identity of `P(λ)(A)` for `t` in a compact
set.** The compact set `C` may contain `0`, so this applies to all the powers of a topologically
nilpotent unit at once: for every neighbourhood `W` of `1`, the conjugates by `λ(t)` with `t ∈ C` of
each point of `P(λ)(A)` close to `1` lie in `W`. -/
theorem eventually_forall_pointsHom_conj_mem {C : Set A} (hC : IsCompact C)
    {W : Set (WithConv (H →ₐ[R] A))} (hW : W ∈ 𝓝 1) :
    ∀ᶠ g in 𝓝 (1 : WithConv (H →ₐ[R] A)), g ∈ parabolic A l → ∀ t : Aˣ, (t : A) ∈ C →
      pointsHom A l t * g * (pointsHom A l t)⁻¹ ∈ W := by
  have h : ∀ᶠ g in 𝓝 (1 : parabolic A l), ∀ s ∈ C,
      toConv (((Polynomial.aeval s).restrictScalars R).comp (extend A l g).ofConv) ∈ W := by
    refine hC.eventually_forall_of_forall_eventually fun s _ ↦ ?_
    have h := (continuous_aeval_comp_extend l).tendsto (s, 1)
    -- Evaluation at `s` is a homomorphism on points, so it takes the identity to the identity.
    rw [map_one, ← AlgHom.mapValue_apply, map_one] at h
    exact (continuous_swap.tendsto (1, s)).eventually (h.eventually hW)
  rw [nhds_subtype_eq_comap, eventually_comap] at h
  filter_upwards [h] with g hg hgp t ht
  rw [← toConv_aeval_unit_comp_extend ⟨g, hgp⟩]
  exact hg ⟨g, hgp⟩ rfl t ht

end Contraction

end BialgHom
