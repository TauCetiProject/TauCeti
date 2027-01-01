/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.Dynamic.LeviModulus
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.Cocharacter.Basic

/-!
# Transitivity of normalized parabolic induction for dynamic parabolic subgroups

Let `G` be an affine group over a nonarchimedean local field `K` with residue field of order `q`,
and let `λ` and `μ` be cocharacters of `G` with `P(μ)(K) ≤ P(λ)(K)` and `U(λ)(K) ≤ U(μ)(K)`.
Suppose that `U(λ)` and `U(μ)` are smooth, which holds if `G` is smooth. For a reductive group `G`
this is the case of two nested parabolic subgroups, since the unipotent radical of the larger one is
contained in that of the smaller one, and then `P(μ) ∩ Z(λ)` is a parabolic subgroup of the Levi
subgroup `Z(λ)` of `P(λ)`, with unipotent radical `U(μ) ∩ Z(λ)`. In general `P(μ) ∩ Z(λ)` is a
subgroup of `Z(λ)` that normalizes `U(μ) ∩ Z(λ)`, and the limit for `μ` maps its points onto
`Z(μ)(K)` (`TauCeti.Cocharacter.leviLimitToLevi_surjective`).
Normalized parabolic induction from `Z(μ)(K)` to `Z(λ)(K)` through this subgroup, followed by
normalized parabolic induction to `G(K)`, is normalized parabolic induction from `Z(μ)(K)` to
`G(K)`.

The cocharacter `μ` is not assumed to factor through `Z(λ)`. So the intermediate functor is defined
with the subgroups of `Z(λ)(K)` above, and not with a cocharacter of `Z(λ)`.

## Main definitions

* `TauCeti.SmoothRep.normalizedParabolicIndCocharacterLevi`: normalized parabolic induction from
  `Z(μ)(K)` to `Z(λ)(K)`.
* `TauCeti.SmoothRep.normalizedParabolicIndCocharacterCompIso`: transitivity.

## Main results

* `TauCeti.SmoothRep.normalizedParabolicIndCocharacterCompIso_hom_app_hom_hom_apply_val_val`,
  `TauCeti.SmoothRep.normalizedParabolicIndCocharacterCompIso_inv_app_hom_hom_apply_val_val_val_val`:
  formulas for the transitivity isomorphism.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.1.
-/

public section

open CategoryTheory TauCeti.Cocharacter TauCeti.PointTopology ValuativeRel

namespace TauCeti.SmoothRep

universe a u w

variable (A : Type a) [CommRing A] {K H : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing H] [HopfAlgebra K H] {l m : H →ₐc[K] LaurentPolynomial K}
  [Algebra.Smooth K (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)]
  [Algebra.Smooth K (H ⧸ m.unipotentDefiningHopfIdeal.toIdeal)]
  (hP : parabolic K m ≤ parabolic K l) (hU : unipotent K l ≤ unipotent K m) (r : Aˣ)

/-- **Normalized parabolic induction between the Levi subgroups of nested dynamic subgroups**
`P(μ) ≤ P(λ)` with `U(λ) ≤ U(μ)`, for smooth `U(λ)` and `U(μ)`: the functor from representations of
`Z(μ)(K)` to representations of `Z(λ)(K)` given by the subgroup `P(μ) ∩ Z(λ)` of `Z(λ)`, the modulus
of its conjugation action on `U(μ) ∩ Z(λ)`, and the limit for `μ`. For a reductive group
`P(μ) ∩ Z(λ)` is a parabolic subgroup of `Z(λ)` with unipotent radical `U(μ) ∩ Z(λ)`. -/
noncomputable abbrev normalizedParabolicIndCocharacterLevi :
    SmoothRep.{max u w} A (levi K m) ⥤ SmoothRep.{max u w} A (levi K l) :=
  normalizedParabolicInd.{a, u, u, w} A (leviLimitToLevi K l m)
    (parabolic_subgroupOf_levi_le_normalizer l m)
    (one_lt_natCard_residueField (K := K) (R := ℕ))
    (exists_conjModulus_unipotent_subgroupOf_levi_eq_zpow hP hU) r

/-- **Transitivity of normalized parabolic induction for dynamic parabolic subgroups.** Let `λ` and
`μ` be cocharacters with `P(μ) ≤ P(λ)` and `U(λ) ≤ U(μ)`, for smooth `U(λ)` and `U(μ)`. Normalized
parabolic induction from `Z(μ)(K)` to `Z(λ)(K)`, followed by normalized parabolic induction to
`G(K)`, is normalized parabolic induction from `Z(μ)(K)` to `G(K)`. The three functors use the same
square root `r` of `q`. -/
noncomputable def normalizedParabolicIndCocharacterCompIso :
    normalizedParabolicIndCocharacterLevi.{a, u, w} A hP hU r ⋙
        normalizedParabolicIndCocharacter.{a, u, w} l A r ≅
      normalizedParabolicIndCocharacter.{a, u, w} m A r :=
  normalizedParabolicIndCompIso.{a, u, u, w} A hP unipotent_le_parabolic
    (unipotent_le_parabolic.trans hP) (continuousLimitToLevi K l)
    (isOpenQuotientMap_continuousLimitToLevi l)
    (fun _ ↦ by rw [coe_continuousLimitToLevi, limitToLevi_eq_one_iff])
    (fun p ↦ by rw [coe_continuousLimitToLevi, Subgroup.mem_subgroupOf, coe_limitToLevi_apply,
      limit_mem_iff_of_unipotent_le hU])
    (limitRestrict hP (hU.trans unipotent_le_parabolic))
    (fun p ↦ by rw [coe_limitRestrict, coe_continuousLimitToLevi])
    (fun p hp ↦ by
      rwa [coe_continuousLimitToLevi, limitToLevi_mem_parabolic_subgroupOf_iff
        (hU.trans unipotent_le_parabolic)] at hp)
    (leviLimitToLevi K l m)
    (fun p ↦ by rw [coe_continuousLimitToLevi, leviLimitToLevi_limitRestrict hP hU])
    _ _ _ _ _ _ _ r

variable {A}

/-- The transitivity isomorphism sends `f` to `g ↦ f(g)(1)`. -/
theorem normalizedParabolicIndCocharacterCompIso_hom_app_hom_hom_apply_val_val
    (W : SmoothRep.{max u w} A (levi K m))
    (f : ((normalizedParabolicIndCocharacter.{a, u, w} l A r).obj
      ((normalizedParabolicIndCocharacterLevi.{a, u, w} A hP hU r).obj W)).obj)
    (g : WithConv (H →ₐ[K] K)) :
    (((normalizedParabolicIndCocharacterCompIso.{a, u, w} A hP hU r).hom.app W).hom.hom f).val.val
      g = (f.val.val g).val.val 1 :=
  normalizedParabolicIndCompIso_hom_app_hom_hom_apply_val_val.{a, u, u, w} _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ r W f g

/-- The inverse of the transitivity isomorphism sends `f` to the function whose value at `g` is
`lim p ↦ δ_{P(λ)}^{-1/2}(p) f (p * g)`, where `lim p` is the limit of `p ∈ P(λ)(K)` for `λ`. -/
theorem normalizedParabolicIndCocharacterCompIso_inv_app_hom_hom_apply_val_val_val_val
    (W : SmoothRep.{max u w} A (levi K m))
    (f : ((normalizedParabolicIndCocharacter.{a, u, w} m A r).obj W).obj)
    (g : WithConv (H →ₐ[K] K)) (p : parabolic K l) :
    ((((normalizedParabolicIndCocharacterCompIso.{a, u, w} A hP hU r).inv.app W).hom.hom f).val.val
      g).val.val (limitToLevi K l p) = (l.parabolicModulusChar r p)⁻¹ • f.val.val (p * g) := by
  rw [l.parabolicModulusChar_def, ← coe_continuousLimitToLevi]
  exact normalizedParabolicIndCompIso_inv_app_hom_hom_apply_val_val_val_val.{a, u, u, w} _ _ _
    (continuousLimitToLevi K l) _ _ _ (limitRestrict hP (hU.trans unipotent_le_parabolic)) _ _
    (leviLimitToLevi K l m) _ _ _
    (parabolic_subgroupOf_levi_le_normalizer l m) _ _ _
    (exists_conjModulus_unipotent_subgroupOf_levi_eq_zpow hP hU) r W f g p

end TauCeti.SmoothRep
