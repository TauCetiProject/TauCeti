/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.NumberTheory.LocalField.Haar.Dynamic.ParabolicModulus
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Algebra.AlgebraicGroup.Parabolic.CompactQuotient
import TauCeti.RepresentationTheory.Smooth.Induction.Admissible
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# Normalized parabolic induction for dynamic parabolic subgroups

Let `G` be an affine group over a nonarchimedean local field `K` with residue field of order `q`,
and let `λ` be a cocharacter of `G`. The limit `g ↦ lim_{t → 0} λ(t) g λ(t)⁻¹` is a homomorphism
from the dynamic parabolic subgroup `P(λ)` onto its Levi subgroup `Z(λ)`, with kernel `U(λ)`. Let
`A` be a commutative ring with a chosen unit `r` such that `r² = q`. This file specializes
normalized parabolic induction `TauCeti.SmoothRep.normalizedParabolicInd` to these groups: it sends
a smooth representation `σ` of `Z(λ)(K)` to

`i_{P(λ)}^G(σ) = Ind_{P(λ)(K)}^{G(K)}(δ^{1/2} ⊗ σ)`,

with `σ` inflated to `P(λ)(K)` along the limit, and with the character `δ^{1/2}` of
`BialgHom.parabolicModulusChar`.

The only assumption on `G` for the definition is that `U(λ)` is smooth. This holds if `G` is smooth.
If `G` is smooth and `P(λ)` is a parabolic subgroup, then `G(K) ⧸ P(λ)(K)` is compact. The functor
is then exact and preserves admissibility, over every commutative ring `A`. Every smooth character
`χ` of `G(K)` takes the same values at a point of `P(λ)(K)` and at its limit, so induction is
compatible with the twists by `χ` and by its restriction to `Z(λ)(K)`.

## Main definitions

* `TauCeti.SmoothRep.normalizedParabolicIndCocharacter A l r`: normalized parabolic induction from
  `Z(λ)(K)` to `G(K)`.
* `TauCeti.SmoothRep.normalizedParabolicIndCocharacterCompTwistIso`: compatibility with twists by
  smooth characters of `G(K)`.

## Main results

* `TauCeti.SmoothRep.normalizedParabolicIndCocharacter_obj_apply_mul`: the covariance
  `f (p * g) = δ^{1/2}(p) • σ (lim p) (f g)`.
* `TauCeti.SmoothRep.preservesHomology_normalizedParabolicIndCocharacter`: the functor is exact.
* `TauCeti.SmoothRep.isAdmissible_normalizedParabolicIndCocharacter_obj`: the functor preserves
  admissibility.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.1.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open CategoryTheory Representation TauCeti.Cocharacter TauCeti.PointTopology ValuativeRel

universe a u w

namespace TauCeti.SmoothRep

variable {K H : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing H] [HopfAlgebra K H] (l : H →ₐc[K] LaurentPolynomial K)
  (A : Type a) [CommRing A] [Algebra.Smooth K (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)]

/-- **Normalized parabolic induction for a cocharacter** `λ` of an affine group `G` over a
nonarchimedean local field `K`. A smooth representation `σ` of the Levi subgroup `Z(λ)(K)` is
inflated to the dynamic parabolic subgroup `P(λ)(K)` along the limit homomorphism, twisted by the
square root `BialgHom.parabolicModulusChar l r` of the modulus character and smoothly induced to
`G(K)`. Here `r` is a unit of `A` with `r² = q`, for the order `q` of the residue field of `K`. -/
noncomputable abbrev normalizedParabolicIndCocharacter (r : Aˣ) :
    SmoothRep.{max u w} A (levi K l) ⥤ SmoothRep.{max u w} A (WithConv (H →ₐ[K] K)) :=
  normalizedParabolicInd.{a, u, u, w} A (continuousLimitToLevi K l)
    parabolic_le_normalizer_unipotent (one_lt_natCard_residueField (K := K) (R := ℕ))
    (fun p ↦ ⟨_, l.conjModulus_unipotent_eq_zpow p⟩) r

variable {A l} (r : Aˣ)

/-- A vector `f` of the normalized parabolic induction of `σ` satisfies
`f (p * g) = δ^{1/2}(p) • σ (lim p) (f g)`, where `lim p = lim_{t → 0} λ(t) p λ(t)⁻¹`. -/
theorem normalizedParabolicIndCocharacter_obj_apply_mul (W : SmoothRep.{max u w} A (levi K l))
    (f : ((normalizedParabolicIndCocharacter.{a, u, w} l A r).obj W).obj) (p : parabolic K l)
    (g : WithConv (H →ₐ[K] K)) :
    f.val.val (p * g) = l.parabolicModulusChar r p • W.obj.ρ (limitToLevi K l p) (f.val.val g) := by
  rw [l.parabolicModulusChar_def, ← coe_continuousLimitToLevi]
  exact twistedParabolicInd_obj_apply_mul.{a, u, u, w} _ _ W f p g

/-- **Normalized parabolic induction for a parabolic subgroup `P(λ)` is exact**, over every
commutative ring of coefficients. The proof only uses that `G(K) ⧸ P(λ)(K)` is compact, and under
this hypothesis instance search finds the result. -/
theorem preservesHomology_normalizedParabolicIndCocharacter [Algebra.Smooth K H]
    (hl : HopfIdeal.IsParabolic K (.of K H) (parabolicDefiningHopfIdeal l)) :
    (normalizedParabolicIndCocharacter.{a, u, w} l A r).PreservesHomology :=
  have := hl.compactSpace_quotient_parabolic
  inferInstance

/-- **Normalized parabolic induction for a cocharacter preserves admissibility**, over every
commutative ring of coefficients, if `G(K) ⧸ P(λ)(K)` is compact. This is the case if `P(λ)` is a
parabolic subgroup, by `TauCeti.HopfIdeal.IsParabolic.compactSpace_quotient_parabolic`. -/
theorem isAdmissible_normalizedParabolicIndCocharacter_obj
    [CompactSpace (WithConv (H →ₐ[K] K) ⧸ parabolic K l)] (W : SmoothRep.{max u w} A (levi K l))
    [IsAdmissible W.obj.ρ] :
    IsAdmissible ((normalizedParabolicIndCocharacter.{a, u, w} l A r).obj W).obj.ρ :=
  isAdmissible_normalizedParabolicInd_obj.{a, u, u, w} W
    (by
      rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal l (A := K)]
      exact isClosed_quotientPointsSubgroup K (.of K H) _)
    (isOpenQuotientMap_continuousLimitToLevi l).isOpenMap _ _ _ r

section Twist

variable {χ : WithConv (H →ₐ[K] K) →* Aˣ} (hχ : IsSmoothCharacter χ)

/-- Zero is a limit of units of a nonarchimedean local field. -/
private theorem zero_mem_closure_range_units :
    (0 : K) ∈ closure (Set.range ((↑) : Kˣ → K)) := by
  have h : Set.range ((↑) : Kˣ → K) = {0}ᶜ := by
    ext x
    exact isUnit_iff_ne_zero
  rw [h, closure_compl_singleton]
  exact Set.mem_univ 0

/-- **Normalized parabolic induction is compatible with twists**: for every smooth character `χ` of
`G(K)`, twisting the induced representation by `χ` is inducing the twist by the restriction of `χ`
to `Z(λ)(K)`. -/
noncomputable def normalizedParabolicIndCocharacterCompTwistIso :
    normalizedParabolicIndCocharacter.{a, u, w} l A r ⋙ twist χ hχ ≅
      twist (χ.comp (levi K l).subtype) (hχ.comp continuous_subtypeVal) ⋙
        normalizedParabolicIndCocharacter.{a, u, w} l A r :=
  twistedParabolicIndCompTwistIso.{a, u, u, w} _ _ hχ _ fun p ↦ by
    simpa using (hχ.apply_limit zero_mem_closure_range_units p).symm

/-- The compatibility of normalized parabolic induction with twists sends `f` to
`g ↦ χ(g) f(g)`. -/
theorem normalizedParabolicIndCocharacterCompTwistIso_hom_app_hom_hom_apply_val_val
    (W : SmoothRep.{max u w} A (levi K l))
    (f : ((normalizedParabolicIndCocharacter.{a, u, w} l A r).obj W).obj)
    (g : WithConv (H →ₐ[K] K)) :
    (((normalizedParabolicIndCocharacterCompTwistIso.{a, u, w} r hχ).hom.app W).hom.hom f).val.val
      g = χ g • f.val.val g :=
  twistedParabolicIndCompTwistIso_hom_app_hom_hom_apply_val_val.{a, u, u, w} _ _ hχ _ _ W f g

/-- The inverse of the compatibility of normalized parabolic induction with twists sends `f` to
`g ↦ χ(g)⁻¹ f(g)`. -/
theorem normalizedParabolicIndCocharacterCompTwistIso_inv_app_hom_hom_apply_val_val
    (W : SmoothRep.{max u w} A (levi K l))
    (f : ((normalizedParabolicIndCocharacter.{a, u, w} l A r).obj
      ((twist (χ.comp (levi K l).subtype) (hχ.comp continuous_subtypeVal)).obj W)).obj)
    (g : WithConv (H →ₐ[K] K)) :
    (((normalizedParabolicIndCocharacterCompTwistIso.{a, u, w} r hχ).inv.app W).hom.hom f).val.val
      g = (χ g)⁻¹ • f.val.val g :=
  twistedParabolicIndCompTwistIso_inv_app_hom_hom_apply_val_val.{a, u, u, w} _ _ hχ _ _ W f g

end Twist

end TauCeti.SmoothRep
