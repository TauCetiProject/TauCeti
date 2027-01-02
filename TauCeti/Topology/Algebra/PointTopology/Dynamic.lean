/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Topology.Algebra.Group.Conjugacy
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Topology.Algebra.Polynomial.Basic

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

For a point `g` of the dynamic parabolic subgroup `P(λ)(A)` the conjugates `λ(s) g λ(s)⁻¹` are
polynomial in `s`. So over a topological semiring they extend to a family parametrized by all `s` in
`A`, continuous in `s` and `g` together. At `s = 0` it is trivial on `U(λ)(A)`, which gives the
contraction of `U(λ)(A)` by `λ(t)` for `t → 0`; at `g = 1` it is trivial for all `s`. So for every
neighbourhood `W` of `1` and every compact set `C` of parameters, all the conjugates `λ(t) g λ(t)⁻¹`
with `t` a unit in `C` lie in `W` once the point `g` of `P(λ)(A)` is close enough to `1`. No
integral model of `G` is needed.

## Main results

* `BialgHom.continuous_pointsHom`: a cocharacter is continuous on points.
* `BialgHom.isClosed_parabolic`, `BialgHom.isClosed_levi`, `BialgHom.isClosed_unipotent`:
  `P(λ)(A)`, `Z(λ)(A)` and `U(λ)(A)` are closed in `G(A)`.
* `BialgHom.locallyCompactSpace_unipotent`: `U(λ)(A)` is locally compact if the points of the
  coordinate ring of `U(λ)` are.
* `BialgHom.locallyCompactSpace_parabolic`: the same for the dynamic parabolic `P(λ)`.
* `BialgHom.secondCountableTopology_unipotent`: `U(λ)(A)` is second countable if the points of the
  coordinate ring of `U(λ)` are.
* `BialgHom.continuous_aeval_comp_extend`: the family `λ(s) g λ(s)⁻¹` for `g` in `P(λ)(A)`, extended
  to all `s` in `A`, is continuous in `s` and `g`.
* `TauCeti.Cocharacter.tendsto_pointsHom_conj_nhds_one`: `λ(t) u λ(t)⁻¹ → 1` for `u` in
  `U(λ)(A)`, as `t → 0`.
* `TauCeti.Cocharacter.tendsto_iterate_normalizerConj_pointsHom`: for a topologically nilpotent
  unit `t`, the iterates of the automorphism `u ↦ λ(t) u λ(t)⁻¹` of `U(λ)(A)` contract it to `1`.
* `BialgHom.eventually_forall_pointsHom_conj_mem`: the conjugates by `λ(t)`, for `t` in a
  compact set, of a point of `P(λ)(A)` close to `1` are uniformly close to `1`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §2.1.
-/

public section

open Filter TauCeti TauCeti.Cocharacter TauCeti.PointTopology Topology WithConv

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

variable {l}

/-- **Conjugation by `λ(t)` contracts `U(λ)(A)` to the identity as `t` tends to `0`**, for any
topological semiring `A`. For example `t i` can be the powers of a topologically nilpotent unit. -/
theorem _root_.TauCeti.Cocharacter.tendsto_pointsHom_conj_nhds_one {ι : Type*} {f : Filter ι}
    {t : ι → Aˣ} (ht : Tendsto (fun i ↦ (t i : A)) f (𝓝 0)) {u : WithConv (H →ₐ[R] A)}
    (hu : u ∈ unipotent A l) :
    Tendsto (fun i ↦ pointsHom A l (t i) * u * (pointsHom A l (t i))⁻¹) f (𝓝 1) := by
  obtain ⟨hp, hlim⟩ := mem_unipotent_iff.1 hu
  have h := ((continuous_aeval_comp_extend l).comp (.prodMk_left (⟨u, hp⟩ : parabolic A l))).tendsto
    (0 : A) |>.comp ht
  simpa only [Function.comp_def, toConv_aeval_zero_comp_extend, hlim,
    toConv_aeval_unit_comp_extend] using h

/-- **The iterates of conjugation by `λ(t)` contract `U(λ)(A)` to the identity**, for a
topologically nilpotent unit `t` of a topological semiring `A`. This is
`TauCeti.Cocharacter.tendsto_pointsHom_conj_nhds_one` for the powers of `t`, in terms of the
automorphism of `U(λ)(A)` given by `λ(t)`. -/
theorem _root_.TauCeti.Cocharacter.tendsto_iterate_normalizerConj_pointsHom {t : Aˣ}
    (ht : IsTopologicallyNilpotent (t : A)) (u : unipotent A l) :
    Tendsto (fun k : ℕ ↦ ((unipotent A l).normalizerConj
      (Subgroup.inclusion parabolic_le_normalizer_unipotent
        ⟨pointsHom A l t, levi_le_parabolic (pointsHom_mem_levi t)⟩))^[k] u) atTop (𝓝 1) := by
  have ht' : Tendsto (fun k : ℕ ↦ ((t ^ k : Aˣ) : A)) atTop (𝓝 0) := by
    simpa only [Units.val_pow_eq_pow_val, IsTopologicallyNilpotent] using ht
  refine tendsto_subtype_rng.2
    ((tendsto_pointsHom_conj_nhds_one ht' u.property).congr fun k ↦ ?_)
  rw [map_pow, Subgroup.coe_iterate_normalizerConj_apply, ContinuousAut.iterate_conj,
    Subgroup.coe_inclusion]

variable (l) in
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
