/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.Smooth.Induction
public import TauCeti.RepresentationTheory.Smooth.Res

/-!
# Frobenius reciprocity through coinvariants for smooth parabolic induction

Let `G` be a topological group (with separately continuous multiplication), `B ≤ G` a subgroup,
`N ◁ B` a normal subgroup, `X : SmoothRep A G` a smooth representation of `G` over a commutative
ring `A`, and `Y : SmoothRep A B` a smooth representation of `B` on which `N` acts trivially.

Composing the universal property of `N`-coinvariants (`Rep.toCoinvariantsHomEquiv`) with Frobenius
reciprocity for smooth induction (`TauCeti.SmoothRep.resIndHomEquiv`) identifies `G`-equivariant
maps `X ⟶ Ind_B^G Y` with `B`-equivariant maps from the `N`-coinvariants `(X|_B)_N` to `Y`:

* Forward: `f : (X|_B)_N ⟶ Y` corresponds to `x ↦ (g ↦ f (pr_N (X g x)))`.
* Inverse: `F : X ⟶ Ind_B^G Y` corresponds to `pr_N x ↦ F x 1`.

When `Z : SmoothRep A (B ⧸ N)` is a smooth representation of the quotient `B ⧸ N` (a Levi factor of
a parabolic subgroup `B = M N`), inflating `Z` along the continuous quotient homomorphism
`B →ₜ* B ⧸ N` yields a smooth `B`-representation, and composing
`Rep.quotientToCoinvariantsHomEquiv` with `resIndHomEquiv` identifies `B ⧸ N`-equivariant maps
`(X|_B)_N ⟶ Z` with `G`-equivariant maps `X ⟶ Ind_B^G (Inf_{B ⧸ N}^B Z)`.

## Main definitions

* `TauCeti.SmoothRep.coinvariantsIndHomEquiv`: the bijection
  `((Rep.res B.subtype X.obj).toCoinvariants N ⟶ Y.obj) ≃ (X ⟶ (indFunctor A B).obj Y)`.
* `TauCeti.SmoothRep.quotientCoinvariantsIndHomEquiv`: the bijection between
  `((Rep.res B.subtype X.obj).quotientToCoinvariants N ⟶ Z.obj)` and
  `X ⟶ Ind_B^G (Inf_{B ⧸ N}^B Z)`.

## Main results

* `TauCeti.SmoothRep.coinvariantsIndHomEquiv_apply_hom_hom_apply_val_val`:
  `((coinvariantsIndHomEquiv N hN f).hom.hom x).val.val g = f.hom (Coinvariants.mk _ (X g x))`.
* `TauCeti.SmoothRep.coinvariantsIndHomEquiv_symm_apply_hom_mk`:
  `((coinvariantsIndHomEquiv N hN).symm F).hom (Coinvariants.mk _ x) = (F.hom.hom x).val.val 1`.
* `TauCeti.SmoothRep.quotientCoinvariantsIndHomEquiv_apply_hom_hom_apply_val_val`:
  `((quotientCoinvariantsIndHomEquiv N f).hom.hom x).val.val g = f.hom (Coinvariants.mk _ (X g x))`.
* `TauCeti.SmoothRep.quotientCoinvariantsIndHomEquiv_symm_apply_hom_mk`:
  `((quotientCoinvariantsIndHomEquiv N).symm F).hom (Coinvariants.mk _ x)` equals
  `(F.hom.hom x).val.val 1`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §2.4 and §3.2.
* C. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften **335**, Springer (2006), §2.4 and §9.1.
-/

public section

open CategoryTheory Representation

namespace TauCeti.SmoothRep

universe u v w

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {B : Subgroup G}

/-- **Frobenius reciprocity through coinvariants for smooth induction.**
For a subgroup `B ≤ G`, a normal subgroup `N ◁ B`, a smooth representation `X` of `G`, and a smooth
representation `Y` of `B` on which `N` acts trivially, `B`-equivariant maps from the
`N`-coinvariants `(X|_B)_N` to `Y` correspond bijectively to `G`-equivariant maps `X ⟶ Ind_B^G Y`,
sending `f` to `x ↦ (g ↦ f (pr_N (X g x)))` and `F` to `pr_N x ↦ F x 1`. -/
noncomputable def coinvariantsIndHomEquiv (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Y : SmoothRep.{max v w} A B}
    (hN : ∀ n : N, Y.obj.ρ n = LinearMap.id) :
    ((Rep.res B.subtype X.obj).toCoinvariants N ⟶ Y.obj) ≃ (X ⟶ (indFunctor A B).obj Y) :=
  (Rep.toCoinvariantsHomEquiv N hN).trans (resIndHomEquiv X Y)

/-- Forward direction of `coinvariantsIndHomEquiv`: `f : (X|_B)_N ⟶ Y` maps to
`x ↦ (g ↦ f (pr_N (X g x)))`. -/
theorem coinvariantsIndHomEquiv_apply_hom_hom_apply_val_val (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Y : SmoothRep.{max v w} A B}
    (hN : ∀ n : N, Y.obj.ρ n = LinearMap.id)
    (f : (Rep.res B.subtype X.obj).toCoinvariants N ⟶ Y.obj) (x : X.obj) (g : G) :
    ((coinvariantsIndHomEquiv N hN f).hom.hom x).val.val g =
      f.hom (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) (X.obj.ρ g x)) := by
  rw [coinvariantsIndHomEquiv, Equiv.trans_apply, resIndHomEquiv_apply_hom_hom_apply_val_val,
    Rep.toCoinvariantsHomEquiv_apply, Rep.hom_comp, IntertwiningMap.comp_apply]
  simp [Rep.toCoinvariantsMkQ, Representation.toCoinvariantsMkQ]
  rfl

/-- Inverse direction of `coinvariantsIndHomEquiv`: `F : X ⟶ Ind_B^G Y` maps to
`pr_N x ↦ F x 1`. -/
theorem coinvariantsIndHomEquiv_symm_apply_hom_mk (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Y : SmoothRep.{max v w} A B}
    (hN : ∀ n : N, Y.obj.ρ n = LinearMap.id)
    (F : X ⟶ (indFunctor A B).obj Y) (x : X.obj) :
    ((coinvariantsIndHomEquiv N hN).symm F).hom
        (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) x) =
      (F.hom.hom x).val.val 1 := by
  rw [coinvariantsIndHomEquiv, Equiv.symm_trans_apply, Rep.toCoinvariantsHomEquiv_symm_apply_hom_mk,
    resIndHomEquiv_symm_apply_hom_apply]

/-- **Frobenius reciprocity for parabolic induction from a Levi quotient.**
For a subgroup `B ≤ G`, a normal subgroup `N ◁ B`, a smooth representation `X` of `G`, and a smooth
representation `Z` of the quotient `B ⧸ N`, `B ⧸ N`-equivariant maps from the `N`-coinvariants
`(X|_B)_N` to `Z` correspond bijectively to `G`-equivariant maps from `X` into the smooth induction
of the inflation of `Z` to `B`. -/
noncomputable def quotientCoinvariantsIndHomEquiv (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Z : SmoothRep.{max v w} A (B ⧸ N)} :
    ((Rep.res B.subtype X.obj).quotientToCoinvariants N ⟶ Z.obj) ≃
      (X ⟶ (indFunctor A B).obj
        ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z)) :=
  (Rep.quotientToCoinvariantsHomEquiv N (Rep.res B.subtype X.obj) Z.obj).trans
    (resIndHomEquiv X ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z))

/-- Forward direction of `quotientCoinvariantsIndHomEquiv`: `f : (X|_B)_N ⟶ Z` maps to
`x ↦ (g ↦ f (pr_N (X g x)))`. -/
theorem quotientCoinvariantsIndHomEquiv_apply_hom_hom_apply_val_val (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Z : SmoothRep.{max v w} A (B ⧸ N)}
    (f : (Rep.res B.subtype X.obj).quotientToCoinvariants N ⟶ Z.obj) (x : X.obj) (g : G) :
    ((quotientCoinvariantsIndHomEquiv N f).hom.hom x).val.val g =
      f.hom (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) (X.obj.ρ g x)) := by
  unfold quotientCoinvariantsIndHomEquiv
  exact (resIndHomEquiv_apply_hom_hom_apply_val_val
    (Y := (resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z)
    (Rep.quotientToCoinvariantsHomEquiv N (Rep.res B.subtype X.obj) Z.obj f) x g).trans
    (Rep.quotientToCoinvariantsHomEquiv_apply_hom_apply N (Rep.res B.subtype X.obj) Z.obj f
      (X.obj.ρ g x))

/-- Inverse direction of `quotientCoinvariantsIndHomEquiv`: `F : X ⟶ Ind_B^G (Inf Z)` maps to
`pr_N x ↦ F x 1`. -/
theorem quotientCoinvariantsIndHomEquiv_symm_apply_hom_mk (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Z : SmoothRep.{max v w} A (B ⧸ N)}
    (F : X ⟶ (indFunctor A B).obj
      ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z)) (x : X.obj) :
    ((quotientCoinvariantsIndHomEquiv N).symm F).hom
        (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) x) =
      (F.hom.hom x).val.val 1 :=
  (Rep.quotientToCoinvariantsHomEquiv_symm_apply_hom_mk N (Rep.res B.subtype X.obj) Z.obj
    ((resIndHomEquiv X _).symm F) x).trans (resIndHomEquiv_symm_apply_hom_apply F x)

end TauCeti.SmoothRep
