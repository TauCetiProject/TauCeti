/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.DynamicParabolicModulus
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized

/-!
# The Jacquet functors of a dynamic parabolic subgroup

Let `λ` be a cocharacter of an affine group `G`, with dynamic subgroups `P(λ)`, `U(λ)` and `Z(λ)`.
If `G` is a connected reductive group over a field, then `P(λ)` is a parabolic subgroup with
unipotent radical `U(λ)` and Levi subgroup `Z(λ)`. This file specializes the Jacquet functor
`V ↦ V_{U(λ)}` to `P(λ)`, as a functor from smooth representations of `G(E)` to smooth
representations of a subgroup `M` of `P(λ)(E)`. Over a nonarchimedean local field, and for smooth
`U(λ)`, it also specializes the normalized Jacquet functor `V ↦ δ^{-1/2} ⊗ V_{U(λ)}`.

The subgroup `M` is arbitrary, because the main example `Z(λ)(E)` is contained in both `P(λ)(E)` and
`P(-λ)(E)`, and one wants to compare the functors of the two parabolic subgroups on it.

## Main definitions

* `BialgHom.jacquetFunctor`: the Jacquet functor of `P(λ)`.
* `BialgHom.normalizedJacquetFunctor`: the normalized Jacquet functor of `P(λ)`.

## Main results

* `BialgHom.normalizedJacquetFunctor_obj_obj_ρ_apply_mk`: the action on the normalized Jacquet
  module, in terms of `BialgHom.parabolicModulusChar`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.2.
-/

public section

open CategoryTheory Representation ValuativeRel WithConv
open TauCeti TauCeti.Cocharacter TauCeti.SmoothRep TauCeti.ContinuousMonoidHom
open scoped TauCeti.PointTopology

universe w u v

namespace BialgHom

/-- **The Jacquet functor of a dynamic parabolic subgroup** `V ↦ V_{U(λ)}`, from smooth
representations of `G(E)` to smooth representations of a subgroup `M` of `P(λ)(E)`, for instance of
`Z(λ)(E)`, which is also contained in `P(-λ)(E)`. -/
noncomputable abbrev jacquetFunctor {E H R : Type*} [CommRing E] [TopologicalSpace E]
    [IsTopologicalRing E] [CommRing R] [Algebra R E] [CommRing H] [HopfAlgebra R H]
    (A : Type u) [CommRing A] (l : H →ₐc[R] LaurentPolynomial R)
    {M : Subgroup (WithConv (H →ₐ[R] E))} (hM : M ≤ parabolic E l) :
    SmoothRep.{w} A (WithConv (H →ₐ[R] E)) ⥤ SmoothRep.{w} A M :=
  resFunctor A (⟨(parabolic E l).subtype, continuous_subtypeVal⟩ :
      parabolic E l →ₜ* WithConv (H →ₐ[R] E)) ⋙
    SmoothRep.jacquetFunctor A ((unipotent E l).subgroupOf (parabolic E l)) (subgroupInclusion hM)

variable {F H : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommRing H] [HopfAlgebra F H]

/-- **The normalized Jacquet functor of a dynamic parabolic subgroup** `V ↦ δ^{-1/2} ⊗ V_{U(λ)}`,
from smooth representations of `G(F)` to smooth representations of a subgroup `M` of `P(λ)(F)`, for
instance of `Z(λ)(F)`, which is also contained in `P(-λ)(F)`. Here `δ^{1/2}` is the square root
`BialgHom.parabolicModulusChar` of the modulus character of `P(λ)(F)` given by the unit `r`, which
for the usual normalization is a square root of the order of the residue field. -/
noncomputable abbrev normalizedJacquetFunctor (A : Type u) [CommRing A]
    (l : H →ₐc[F] LaurentPolynomial F)
    [Algebra.Smooth F (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)] (r : Aˣ)
    {M : Subgroup (WithConv (H →ₐ[F] F))} (hM : M ≤ parabolic F l) :
    SmoothRep.{w} A (WithConv (H →ₐ[F] F)) ⥤ SmoothRep.{w} A M :=
  resFunctor A (⟨(parabolic F l).subtype, continuous_subtypeVal⟩ :
      parabolic F l →ₜ* WithConv (H →ₐ[F] F)) ⋙
    SmoothRep.normalizedJacquetFunctor A (subgroupInclusion hM)
      parabolic_le_normalizer_unipotent (one_lt_natCard_residueField (K := F) (R := ℕ))
      (fun p ↦ ⟨_, conjModulus_unipotent_eq_zpow l p⟩) r

/-- An element `m` of `M` acts on the normalized Jacquet module by `δ^{-1/2}(m)` times its action on
representatives, for the character `δ^{1/2}` given by `BialgHom.parabolicModulusChar`. -/
theorem normalizedJacquetFunctor_obj_obj_ρ_apply_mk {A : Type u} [CommRing A]
    (l : H →ₐc[F] LaurentPolynomial F)
    [Algebra.Smooth F (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)] (r : Aˣ)
    {M : Subgroup (WithConv (H →ₐ[F] F))} (hM : M ≤ parabolic F l)
    (V : SmoothRep.{w} A (WithConv (H →ₐ[F] F))) (m : M) (v : V.obj) :
    ((l.normalizedJacquetFunctor A r hM).obj V).obj.ρ m
        (Coinvariants.mk (((resFunctor A (⟨(parabolic F l).subtype, continuous_subtypeVal⟩ :
          parabolic F l →ₜ* WithConv (H →ₐ[F] F))).obj V).obj.ρ.comp
            ((unipotent F l).subgroupOf (parabolic F l)).subtype) v) =
      (l.parabolicModulusChar r (Subgroup.inclusion hM m))⁻¹ •
        Coinvariants.mk (((resFunctor A (⟨(parabolic F l).subtype, continuous_subtypeVal⟩ :
          parabolic F l →ₜ* WithConv (H →ₐ[F] F))).obj V).obj.ρ.comp
            ((unipotent F l).subgroupOf (parabolic F l)).subtype) (V.obj.ρ m v) := by
  rw [parabolicModulusChar_def]
  exact SmoothRep.normalizedJacquetFunctor_obj_obj_ρ_apply_mk parabolic_le_normalizer_unipotent
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun p ↦ ⟨_, conjModulus_unipotent_eq_zpow l p⟩) r (subgroupInclusion hM)
    ((resFunctor A (⟨(parabolic F l).subtype, continuous_subtypeVal⟩ :
      parabolic F l →ₜ* WithConv (H →ₐ[F] F))).obj V) m v

end BialgHom
