/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# The point topology, cocharacters and dynamic subgroups

Let `λ` be a cocharacter of an affine group `G = Spec H` over a commutative semiring `R`, and let
`A` be a commutative `R`-algebra with a topology. If `A` is a topological semiring, the homomorphism
`Aˣ → G(A)` given by `λ` is continuous.

A point of `G(A)` lies in the dynamic unipotent subgroup `U(λ)` if its values at the coefficients of
universal conjugation of negative degree are zero, and those at the constant coefficients are given
by the counit. Evaluation of points is continuous, so `U(λ)(A)` is closed in `G(A)` if `A` is T1.
Over rings, `U(λ)` is a closed subgroup scheme, and `U(λ)(A)` is locally compact if the space of
`A`-points of this scheme is.

## Main results

* `BialgHom.continuous_pointsHom`: a cocharacter is continuous on points.
* `BialgHom.isClosed_unipotent`: `U(λ)(A)` is closed in `G(A)`.
* `BialgHom.locallyCompactSpace_unipotent`: `U(λ)(A)` is locally compact if the points of the
  coordinate ring of `U(λ)` are.
* `BialgHom.isClosed_levi`, `BialgHom.locallyCompactSpace_levi`: the same for the dynamic Levi
  subgroup `Z(λ)`, over rings.
-/

public section

open TauCeti TauCeti.Cocharacter TauCeti.PointTopology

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

/-- The points of the dynamic Levi subgroup with values in a T1 algebra are closed in the points of
the ambient group. -/
theorem isClosed_levi {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [CommRing A] [Algebra R A] [TopologicalSpace A] [T1Space A] (l : H →ₐc[R] LaurentPolynomial R) :
    IsClosed (levi A l : Set (WithConv (H →ₐ[R] A))) := by
  rw [← quotientPointsSubgroup_leviDefiningHopfIdeal l (.of R A)]
  exact isClosed_quotientPointsSubgroup A (.of R H) (leviDefiningHopfIdeal l)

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
