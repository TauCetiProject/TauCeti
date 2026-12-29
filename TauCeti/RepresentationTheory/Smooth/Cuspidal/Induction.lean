/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Cuspidal.Basic
public import TauCeti.RepresentationTheory.Smooth.Induction.Parabolic
import TauCeti.RepresentationTheory.Coinvariants.Restriction
import TauCeti.RepresentationTheory.Smooth.Induction.Coinvariants

/-!
# Quasi-cuspidal representations and parabolic induction

Let `G` be an affine group of finite type over a field `F` with a topology. For a closed subgroup
`P` with unipotent radical `N`, a smooth representation `Z` of `P(F) ⧸ N(F)` can be inflated to
`P(F)` and induced to `G(F)`. By Frobenius reciprocity, a smooth representation of `G(F)` is
quasi-cuspidal exactly when it has no nonzero map to a representation induced in this way from a
proper parabolic subgroup `P`. This is the
unnormalised parabolic induction `TauCeti.SmoothRep.parabolicInd`, for the quotient homomorphism
`P(F) → P(F) ⧸ N(F)`.

## Main definitions

* `TauCeti.HopfIdeal.leviQuotientMap`: the quotient homomorphism `P(F) → P(F) ⧸ N(F)`.

## Main results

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

/-- The quotient homomorphism `P(F) → P(F) ⧸ N(F)`, for the closed subgroup `P` cut out by a Hopf
ideal and its unipotent radical `N`. For a parabolic subgroup, `P(F) ⧸ N(F)` plays the role of the
Levi factor, and no splitting is chosen. -/
noncomputable abbrev _root_.TauCeti.HopfIdeal.leviQuotientMap (I : HopfIdeal F G) :
    CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F) →ₜ*
      CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F) ⧸
        I.unipotentRadicalPoints.subgroupOf _ :=
  QuotientTopGroup.mk _

/-- **Quasi-cuspidality through parabolic induction.** A smooth representation of `G(F)` is
quasi-cuspidal if and only if every map from it to a representation parabolically induced from a
proper parabolic `F`-subgroup is zero. -/
theorem isQuasiCuspidal_iff_forall_hom_parabolicInd_eq_zero
    {X : SmoothRep.{max u w} A (WithConv (G →ₐ[F] F))} :
    IsQuasiCuspidal X.obj.ρ ↔ ∀ I : HopfIdeal F G, I.IsParabolic F G.obj → I ≠ ⊥ →
      ∀ Z, ∀ f : X ⟶ (parabolicInd.{a, u, u, w} A _ I.leviQuotientMap).obj Z, f = 0 := by
  rw [isQuasiCuspidal_iff_coinvariantsKer_eq_top, and_iff_right (inferInstance : IsSmooth X.obj.ρ)]
  refine forall_congr' fun I ↦ forall₂_congr fun _ _ ↦ ?_
  -- `N(F)` is regarded as a subgroup of `G(F)` in the definition, and of `P(F)` in the induction.
  rw [← X.obj.ρ.coinvariantsKer_comp_subtype_subgroupOf I.unipotentRadicalPoints_le,
    ← Submodule.Quotient.subsingleton_iff]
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
