/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical.Topology
public import TauCeti.RepresentationTheory.Smooth.Cuspidal.Basic
public import TauCeti.RepresentationTheory.Smooth.Induction.Parabolic
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Basic
import TauCeti.RepresentationTheory.Coinvariants.Restriction
import TauCeti.RepresentationTheory.Smooth.Induction.Coinvariants

/-!
# Quasi-cuspidal representations, Jacquet modules and parabolic induction

Let `G` be an affine group of finite type over a field `F` with a topology. A smooth representation
of `G(F)` is quasi-cuspidal exactly when its Jacquet modules `TauCeti.SmoothRep.jacquetFunctor` for
the proper parabolic subgroups are zero.

For a closed subgroup
`P` with unipotent radical `N`, a smooth representation `Z` of `P(F) ⧸ N(F)` can be inflated to
`P(F)` and induced to `G(F)`. By Frobenius reciprocity, a smooth representation of `G(F)` is
quasi-cuspidal exactly when it has no nonzero map to a representation induced in this way from a
proper parabolic subgroup `P`. This is the unnormalised parabolic induction
`TauCeti.SmoothRep.parabolicInd`, for the quotient homomorphism `P(F) → P(F) ⧸ N(F)`, which is
`TauCeti.HopfIdeal.leviQuotientMap`.

## Main results

* `TauCeti.SmoothRep.isQuasiCuspidal_iff_forall_isZero_jacquetFunctor_obj`: a smooth representation
  is quasi-cuspidal if and only if its Jacquet modules for the proper parabolic subgroups are zero.
* `TauCeti.SmoothRep.isQuasiCuspidal_iff_forall_hom_parabolicInd_eq_zero`: a smooth representation
  `X` is quasi-cuspidal if and only if every map from `X` to a representation parabolically induced
  from a proper parabolic subgroup is zero.
* `TauCeti.SmoothRep.not_isQuasiCuspidal_parabolicInd`: a nonzero representation parabolically
  induced from a proper parabolic subgroup is not quasi-cuspidal.

## References

* J. N. Bernstein, *Representations of `p`-adic groups* (lectures at Harvard University, written by
  K. E. Rumelhart, 1992), Chapter II, §1.3 and §3.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorem 3.2.4 and §5.1.
-/

public section

open CategoryTheory Representation
open scoped TauCeti.PointTopology

namespace TauCeti.SmoothRep

universe a u w

variable {F : Type u} [Field F] [TopologicalSpace F] {G : FiniteTypeCommHopfAlgCat.{u, u} F}
  {A : Type a} [CommRing A] {I : HopfIdeal F G}

/-- **Quasi-cuspidality through Jacquet modules.** A smooth representation of `G(F)` is
quasi-cuspidal if and only if its Jacquet module for each proper parabolic `F`-subgroup `P` is zero.
The Jacquet module may be taken along any continuous homomorphism `M → P(F)`, such as the inclusion
of a Levi factor. -/
theorem isQuasiCuspidal_iff_forall_isZero_jacquetFunctor_obj {M : HopfIdeal F G → Type*}
    [∀ I, Group (M I)] [∀ I, TopologicalSpace (M I)]
    (φ : ∀ I, M I →ₜ* CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F))
    {X : SmoothRep.{w} A (WithConv (G →ₐ[F] F))} :
    IsQuasiCuspidal X.obj.ρ ↔ ∀ I : HopfIdeal F G, I.IsParabolic F G.obj → I ≠ ⊥ →
      Limits.IsZero ((jacquetFunctor A (I.unipotentRadicalPoints.subgroupOf _) (φ I)).obj
        ((resFunctor A (ContinuousMonoidHom.subgroupSubtype _)).obj X)) := by
  rw [isQuasiCuspidal_iff_coinvariantsKer_eq_top, and_iff_right (inferInstance : IsSmooth X.obj.ρ)]
  refine forall_congr' fun I ↦ forall₂_congr fun _ _ ↦ ?_
  rw [isZero_jacquetFunctor_obj_iff, resFunctor_obj_obj, Rep.res_obj_ρ,
    ContinuousMonoidHom.coe_subgroupSubtype, Coinvariants.subsingleton_iff,
    coinvariantsKer_comp_subtype_subgroupOf _ I.unipotentRadicalPoints_le]

/-- **Quasi-cuspidality through parabolic induction.** A smooth representation of `G(F)` is
quasi-cuspidal if and only if every map from it to a representation parabolically induced from a
proper parabolic `F`-subgroup is zero. -/
theorem isQuasiCuspidal_iff_forall_hom_parabolicInd_eq_zero
    {X : SmoothRep.{max u w} A (WithConv (G →ₐ[F] F))} :
    IsQuasiCuspidal X.obj.ρ ↔ ∀ I : HopfIdeal F G, I.IsParabolic F G.obj → I ≠ ⊥ →
      ∀ Z, ∀ f : X ⟶ (parabolicInd.{a, u, u, w} A _ I.leviQuotientMap).obj Z, f = 0 := by
  rw [isQuasiCuspidal_iff_forall_isZero_jacquetFunctor_obj fun _ ↦ .id _]
  refine forall_congr' fun I ↦ forall₂_congr fun _ _ ↦ ?_
  rw [isZero_jacquetFunctor_obj_iff, resFunctor_obj_obj, Rep.res_obj_ρ,
    ContinuousMonoidHom.coe_subgroupSubtype]
  exact subsingleton_coinvariants_iff_forall_hom_ind_eq_zero _ X

/-- A quasi-cuspidal representation has no nonzero map to a representation parabolically induced
from a proper parabolic subgroup. -/
theorem _root_.Representation.IsQuasiCuspidal.hom_parabolicInd_eq_zero
    {X : SmoothRep.{max u w} A (WithConv (G →ₐ[F] F))} (hX : IsQuasiCuspidal X.obj.ρ)
    (hI : I.IsParabolic F G.obj) (hI' : I ≠ ⊥) {Z}
    (f : X ⟶ (parabolicInd.{a, u, u, w} A _ I.leviQuotientMap).obj Z) : f = 0 :=
  isQuasiCuspidal_iff_forall_hom_parabolicInd_eq_zero.mp hX I hI hI' Z f

/-- A nonzero representation that is parabolically induced from a proper parabolic subgroup is not
quasi-cuspidal. -/
theorem not_isQuasiCuspidal_parabolicInd (hI : I.IsParabolic F G.obj) (hI' : I ≠ ⊥) {Z}
    (hZ : ¬ Limits.IsZero ((parabolicInd.{a, u, u, w} A _ I.leviQuotientMap).obj Z)) :
    ¬ IsQuasiCuspidal ((parabolicInd.{a, u, u, w} A _ I.leviQuotientMap).obj Z).obj.ρ :=
  fun h ↦ hZ ((Limits.IsZero.iff_id_eq_zero _).mpr (h.hom_parabolicInd_eq_zero hI hI' (𝟙 _)))

end TauCeti.SmoothRep
