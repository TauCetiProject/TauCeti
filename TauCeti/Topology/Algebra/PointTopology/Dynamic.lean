/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# The point topology, cocharacters and dynamic subgroups

Let `λ` be a cocharacter of an affine group `G = Spec H` over a commutative semiring `R`, and let
`A` be a commutative `R`-algebra with a topology. If `A` is a topological semiring, the homomorphism
`Aˣ → G(A)` given by `λ` is continuous.

A point of `G(A)` lies in the dynamic unipotent subgroup `U(λ)` if its values at the coefficients of
universal conjugation of negative degree are zero, and those at the constant coefficients are given
by the counit. It lies in the dynamic parabolic `P(λ)` if the first condition holds, and the dynamic
Levi subgroup `Z(λ)` is the intersection of `P(λ)` and `P(-λ)`. Evaluation of points is continuous,
so `P(λ)(A)`, `Z(λ)(A)` and `U(λ)(A)` are closed in `G(A)` if `A` is T1. Over rings, `U(λ)` is a
closed subgroup scheme, and `U(λ)(A)` is locally compact if the space of `A`-points of this scheme
is.

For `p` in the dynamic parabolic subgroup `P(λ)(A)`, the conjugates `λ(t) p λ(t)⁻¹` are the values
at `t` of a point with polynomial coordinates, so they converge as `t` tends to `0`. In particular
`U(λ)(A)` is contracted to the identity by the powers of `λ(t)` if `t` is topologically nilpotent.

## Main results

* `BialgHom.continuous_pointsHom`: a cocharacter is continuous on points.
* `BialgHom.isClosed_parabolic`, `BialgHom.isClosed_levi`, `BialgHom.isClosed_unipotent`:
  `P(λ)(A)`, `Z(λ)(A)` and `U(λ)(A)` are closed in `G(A)`.
* `BialgHom.locallyCompactSpace_unipotent`: `U(λ)(A)` is locally compact if the points of the
  coordinate ring of `U(λ)` are.
* `BialgHom.locallyCompactSpace_parabolic`: the same for the dynamic parabolic `P(λ)`.
* `BialgHom.secondCountableTopology_unipotent`: `U(λ)(A)` is second countable if the
  points of the coordinate ring of `U(λ)` are.
* `BialgHom.tendsto_pointsHom_mul_mul_inv`: for `p ∈ P(λ)(A)`, the limit of `λ(t) p λ(t)⁻¹` as `t`
  tends to `0` is the algebraic limit.
* `BialgHom.tendsto_pointsHom_pow_mul_mul_inv`: powers of `λ(t)` contract `U(λ)(A)` to the identity
  if `t` is topologically nilpotent.
-/

public section

open Filter Polynomial TauCeti TauCeti.Cocharacter TauCeti.PointTopology Topology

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

/-- **Limits along a cocharacter are limits in the point topology.** For a point `p` of the dynamic
parabolic subgroup `P(λ)` with values in a topological semiring, `λ(t) p λ(t)⁻¹` tends to the
algebraic limit `TauCeti.Cocharacter.limit A l p` as the unit `t` tends to `0`. -/
theorem tendsto_pointsHom_mul_mul_inv {R H A : Type*} [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] [CommSemiring A] [Algebra R A] [TopologicalSpace A] [IsTopologicalSemiring A]
    {l : H →ₐc[R] LaurentPolynomial R} (p : parabolic A l) :
    Tendsto (fun t : Aˣ ↦ pointsHom A l t * p * (pointsHom A l t)⁻¹) (comap Units.val (𝓝 0))
      (𝓝 (limit A l p)) := by
  refine ((isHomeomorph_ofConv.isEmbedding.isInducing.tendsto_nhds_iff).trans
    (isEmbedding_coeFn.isInducing.tendsto_nhds_iff.trans tendsto_pi_nhds)).2 fun h ↦ ?_
  have hc := ((extend A l p).ofConv h).continuous_aeval.tendsto (0 : A)
  have h₀ : aeval (0 : A) ((extend A l p).ofConv h) = (limit A l p).ofConv h := by
    simp [limit_apply, evalZeroPoint_apply]
  rw [h₀] at hc
  refine (hc.comp tendsto_comap).congr fun t ↦ ?_
  simp [← toConv_aeval_unit_comp_extend p t]

/-- **Powers of `λ(t)` contract `U(λ)(A)` to the identity**, for a topologically nilpotent unit `t`
of a topological semiring `A`. -/
theorem tendsto_pointsHom_pow_mul_mul_inv {R H A : Type*} [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] [CommSemiring A] [Algebra R A] [TopologicalSpace A] [IsTopologicalSemiring A]
    {l : H →ₐc[R] LaurentPolynomial R} {t : Aˣ} (ht : IsTopologicallyNilpotent (t : A))
    {n : WithConv (H →ₐ[R] A)} (hn : n ∈ unipotent A l) :
    Tendsto (fun k : ℕ ↦ pointsHom A l t ^ k * n * (pointsHom A l t ^ k)⁻¹) atTop (𝓝 1) := by
  obtain ⟨hnP, hn⟩ := mem_unipotent_iff.1 hn
  have h := (tendsto_pointsHom_mul_mul_inv ⟨n, hnP⟩).comp
    (f := fun k : ℕ ↦ t ^ k) (tendsto_comap_iff.2 (ht.congr fun k ↦ (t.val_pow_eq_pow_val k).symm))
  simpa only [hn, Function.comp_def, map_pow] using h

/-- The points of the dynamic parabolic with values in a T1 algebra are closed in the points of the
ambient group. -/
theorem isClosed_parabolic {R H A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
    [CommSemiring A] [Algebra R A] [TopologicalSpace A] [T1Space A]
    (l : H →ₐc[R] LaurentPolynomial R) :
    IsClosed (parabolic A l : Set (WithConv (H →ₐ[R] A))) := by
  have h_eq : (parabolic A l : Set (WithConv (H →ₐ[R] A))) =
      {g | ∀ h : H, ∀ n < 0, g.ofConv ((conjugationAlgHom l h).coeff n) = 0} := by
    ext g
    simp only [SetLike.mem_coe, mem_parabolic_iff_forall_coeff_conjugate_eq_zero, coeff_conjugate,
      Set.mem_ofPred_eq]
  simp only [h_eq, Set.ofPred_forall]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_eval_ofConv _)

/-- The points of the dynamic Levi subgroup with values in a T1 algebra are closed in the points of
the ambient group. -/
theorem isClosed_levi {R H A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
    [CommSemiring A] [Algebra R A] [TopologicalSpace A] [T1Space A]
    (l : H →ₐc[R] LaurentPolynomial R) :
    IsClosed (levi A l : Set (WithConv (H →ₐ[R] A))) := by
  rw [← parabolic_inf_oppositeCocharacter, Subgroup.coe_inf]
  exact l.isClosed_parabolic.inter l.oppositeCocharacter.isClosed_parabolic

/-- The points of the dynamic unipotent subgroup with values in a T1 algebra are closed in the
points of the ambient group. -/
theorem isClosed_unipotent {R H A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
    [CommSemiring A] [Algebra R A] [TopologicalSpace A] [T1Space A]
    (l : H →ₐc[R] LaurentPolynomial R) :
    IsClosed (unipotent A l : Set (WithConv (H →ₐ[R] A))) := by
  have h_eq : (unipotent A l : Set (WithConv (H →ₐ[R] A))) =
      (parabolic A l : Set (WithConv (H →ₐ[R] A))) ∩ {g | ∀ h : H,
        g.ofConv ((conjugationAlgHom l h).coeff 0) = algebraMap R A (Coalgebra.counit h)} := by
    ext g
    simp only [SetLike.mem_coe, mem_unipotent_iff, limit_eq_one_iff_coeff_conjugate,
      coeff_conjugate, exists_prop, Set.mem_inter_iff, Set.mem_ofPred_eq]
  simp only [h_eq, Set.ofPred_forall]
  exact l.isClosed_parabolic.inter <| isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_eval_ofConv _)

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

/-- The points of a dynamic unipotent subgroup are a second countable space if the points of its
coordinate ring are. This holds, for example, over a second countable topological ring if the
dynamic unipotent subgroup is of finite type. The ambient group need not be of finite type. -/
instance secondCountableTopology_unipotent {R H A : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [CommRing A] [Algebra R A] [TopologicalSpace A]
    (l : H →ₐc[R] LaurentPolynomial R)
    [SecondCountableTopology (WithConv ((H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) →ₐ[R] A))] :
    SecondCountableTopology (unipotent A l) := by
  rw [← quotientPointsSubgroup_unipotentDefiningHopfIdeal]
  exact secondCountableTopology_quotientPointsSubgroup A (.of R H) l.unipotentDefiningHopfIdeal

/-- The points of a dynamic parabolic subgroup are a locally compact subgroup of the ambient points
if the points of its coordinate ring are a locally compact space. -/
instance locallyCompactSpace_parabolic {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [CommRing A] [Algebra R A] [TopologicalSpace A] (l : H →ₐc[R] LaurentPolynomial R)
    [LocallyCompactSpace (WithConv ((H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) →ₐ[R] A))] :
    LocallyCompactSpace (parabolic A l) := by
  rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal]
  exact locallyCompactSpace_quotientPointsSubgroup A (.of R H) (parabolicDefiningHopfIdeal l)

end BialgHom
