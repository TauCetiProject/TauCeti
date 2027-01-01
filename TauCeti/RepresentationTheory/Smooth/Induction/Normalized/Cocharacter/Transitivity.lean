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
Suppose that `U(λ)` and `U(μ)` are smooth, which holds if `G` is smooth. Then `P(μ) ∩ Z(λ)` is a
subgroup of `Z(λ)` that normalizes `U(μ) ∩ Z(λ)`, and the limit for `μ` maps its points onto
`Z(μ)(K)` (`TauCeti.Cocharacter.leviLimitToLevi_surjective`). Normalized parabolic induction from
`Z(μ)(K)` to `Z(λ)(K)` through this subgroup, followed by normalized parabolic induction to `G(K)`,
is normalized parabolic induction from `Z(μ)(K)` to `G(K)`.

The assumptions hold if `G` is reductive, `P(λ)` and `P(μ)` are parabolic subgroups, and
`P(μ) ≤ P(λ)` as subgroup schemes, since the unipotent radical of the larger one is contained in
that of the smaller one. Then `P(μ) ∩ Z(λ)` is a parabolic subgroup of the Levi subgroup `Z(λ)` of
`P(λ)`, with unipotent radical `U(μ) ∩ Z(λ)`.

The cocharacter `μ` is not assumed to factor through `Z(λ)`. So the intermediate functor is defined
with the subgroups of `Z(λ)(K)` above, and not with a cocharacter of `Z(λ)`.

The definitions and the formulas are modelled on those for the standard parabolic subgroups of
`GL m F` in `TauCeti.RepresentationTheory.Smooth.Induction.Normalized.GeneralLinear`.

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

/-- **Normalized parabolic induction between the Levi subgroups of dynamic subgroups** with
`U(λ) ≤ U(μ) ≤ P(λ)` on `K`-points, for smooth `U(λ)` and `U(μ)`: the functor from representations
of `Z(μ)(K)` to representations of `Z(λ)(K)` given by the subgroup `P(μ) ∩ Z(λ)` of `Z(λ)`, the
modulus of its conjugation action on `U(μ) ∩ Z(λ)`, and the limit for `μ`. For nested parabolic
subgroups `P(μ) ≤ P(λ)` of a reductive group, `P(μ) ∩ Z(λ)` is a parabolic subgroup of `Z(λ)` with
unipotent radical `U(μ) ∩ Z(λ)`. -/
noncomputable abbrev normalizedParabolicIndCocharacterLevi (hP : unipotent K m ≤ parabolic K l)
    (hU : unipotent K l ≤ unipotent K m) (r : Aˣ) :
    SmoothRep.{max u w} A (levi K m) ⥤ SmoothRep.{max u w} A (levi K l) :=
  normalizedParabolicInd.{a, u, u, w} A (leviLimitToLevi K l m)
    (l.parabolic_subgroupOf_levi_le_normalizer m)
    (one_lt_natCard_residueField (K := K) (R := ℕ))
    (exists_conjModulus_unipotent_subgroupOf_levi_eq_zpow hP hU) r

variable (hP : parabolic K m ≤ parabolic K l) (hU : unipotent K l ≤ unipotent K m) (r : Aˣ)

/-- **Transitivity of normalized parabolic induction for dynamic parabolic subgroups.** Let `λ` and
`μ` be cocharacters with `P(μ) ≤ P(λ)` and `U(λ) ≤ U(μ)`, for smooth `U(λ)` and `U(μ)`. Normalized
parabolic induction from `Z(μ)(K)` to `Z(λ)(K)`, followed by normalized parabolic induction to
`G(K)`, is normalized parabolic induction from `Z(μ)(K)` to `G(K)`. The three functors use the same
square root `r` of `q`. -/
noncomputable def normalizedParabolicIndCocharacterCompIso :
    normalizedParabolicIndCocharacterLevi.{a, u, w} A (unipotent_le_parabolic.trans hP) hU r ⋙
        normalizedParabolicIndCocharacter.{a, u, w} A l r ≅
      normalizedParabolicIndCocharacter.{a, u, w} A m r :=
  normalizedParabolicIndCompIso.{a, u, u, w} A hP unipotent_le_parabolic
    (unipotent_le_parabolic.trans hP) (continuousLimitToLevi K l)
    l.isOpenQuotientMap_continuousLimitToLevi
    (fun _ ↦ by rw [l.coe_continuousLimitToLevi, limitToLevi_eq_one_iff])
    (fun p ↦ by rw [l.coe_continuousLimitToLevi, limitToLevi_mem_subgroupOf_iff hU])
    (limitRestrict hP (hU.trans unipotent_le_parabolic))
    (fun p ↦ by rw [coe_limitRestrict, l.coe_continuousLimitToLevi])
    (fun p hp ↦ by
      rwa [l.coe_continuousLimitToLevi, limitToLevi_mem_subgroupOf_iff
        (hU.trans unipotent_le_parabolic)] at hp)
    (leviLimitToLevi K l m)
    (fun p ↦ by rw [m.coe_continuousLimitToLevi, leviLimitToLevi_limitRestrict hP hU])
    _ _ _ _ _ _ _ r

variable {A}

/-- The transitivity isomorphism sends `f` to `g ↦ f(g)(1)`. -/
theorem normalizedParabolicIndCocharacterCompIso_hom_app_hom_hom_apply_val_val
    (W : SmoothRep.{max u w} A (levi K m))
    (f : ((normalizedParabolicIndCocharacter.{a, u, w} A l r).obj
      ((normalizedParabolicIndCocharacterLevi.{a, u, w} A
        (unipotent_le_parabolic.trans hP) hU r).obj W)).obj)
    (g : WithConv (H →ₐ[K] K)) :
    (((normalizedParabolicIndCocharacterCompIso.{a, u, w} A hP hU r).hom.app W).hom.hom f).val.val
      g = (f.val.val g).val.val 1 :=
  normalizedParabolicIndCompIso_hom_app_hom_hom_apply_val_val.{a, u, u, w} _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ r W f g

/-- The inverse of the transitivity isomorphism sends `f` to the function whose value at `g` is
`lim p ↦ δ_{P(λ)}^{-1/2}(p) f (p * g)`, where `lim p` is the limit of `p ∈ P(λ)(K)` for `λ`. -/
theorem normalizedParabolicIndCocharacterCompIso_inv_app_hom_hom_apply_val_val_val_val
    (W : SmoothRep.{max u w} A (levi K m))
    (f : ((normalizedParabolicIndCocharacter.{a, u, w} A m r).obj W).obj)
    (g : WithConv (H →ₐ[K] K)) (p : parabolic K l) :
    ((((normalizedParabolicIndCocharacterCompIso.{a, u, w} A hP hU r).inv.app W).hom.hom f).val.val
      g).val.val (limitToLevi K l p) = (l.parabolicModulusChar r p)⁻¹ • f.val.val (p * g) := by
  rw [l.parabolicModulusChar_def, ← l.coe_continuousLimitToLevi]
  exact normalizedParabolicIndCompIso_inv_app_hom_hom_apply_val_val_val_val.{a, u, u, w} _ _ _
    (continuousLimitToLevi K l) _ _ _ (limitRestrict hP (hU.trans unipotent_le_parabolic)) _ _
    (leviLimitToLevi K l m) _ _ _
    (l.parabolic_subgroupOf_levi_le_normalizer m) _ _ _
    (exists_conjModulus_unipotent_subgroupOf_levi_eq_zpow
      (unipotent_le_parabolic.trans hP) hU) r W f g p

end TauCeti.SmoothRep
