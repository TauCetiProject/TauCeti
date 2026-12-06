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

* `TauCeti.SmoothRep.toCoinvariantsIndHomEquiv`: the bijection
  `((Rep.res B.subtype X.obj).toCoinvariants N ⟶ Y.obj) ≃ (X ⟶ (indFunctor A B).obj Y)`.
* `TauCeti.SmoothRep.quotientToCoinvariantsIndHomEquiv`: the bijection between
  `((Rep.res B.subtype X.obj).quotientToCoinvariants N ⟶ Z.obj)` and
  `X ⟶ Ind_B^G (Inf_{B ⧸ N}^B Z)`.

## Main results

* `TauCeti.SmoothRep.toCoinvariantsIndHomEquiv_apply_hom_hom_apply_val_val`,
  `TauCeti.SmoothRep.toCoinvariantsIndHomEquiv_symm_apply_hom_mk`: pointwise evaluation of
  `toCoinvariantsIndHomEquiv` and its inverse.
* `TauCeti.SmoothRep.toCoinvariantsIndHomEquiv_comp`,
  `TauCeti.SmoothRep.toCoinvariantsIndHomEquiv_symm_comp`: naturality of
  `toCoinvariantsIndHomEquiv` in `Y` and `X`.
* `TauCeti.SmoothRep.quotientToCoinvariantsIndHomEquiv_apply_hom_hom_apply_val_val`,
  `TauCeti.SmoothRep.quotientToCoinvariantsIndHomEquiv_symm_apply_hom_mk`: pointwise evaluation of
  `quotientToCoinvariantsIndHomEquiv` and its inverse.
* `TauCeti.SmoothRep.quotientToCoinvariantsIndHomEquiv_comp`,
  `TauCeti.SmoothRep.quotientToCoinvariantsIndHomEquiv_symm_comp`: naturality of
  `quotientToCoinvariantsIndHomEquiv` in `Z` and `X`.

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
noncomputable def toCoinvariantsIndHomEquiv (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Y : SmoothRep.{max v w} A B}
    (hN : ∀ n : N, Y.obj.ρ n = LinearMap.id) :
    ((Rep.res B.subtype X.obj).toCoinvariants N ⟶ Y.obj) ≃ (X ⟶ (indFunctor A B).obj Y) :=
  (Rep.toCoinvariantsHomEquiv N hN).trans (resIndHomEquiv X Y)

/-- Forward direction of `toCoinvariantsIndHomEquiv`: `f : (X|_B)_N ⟶ Y` maps to
`x ↦ (g ↦ f (pr_N (X g x)))`. -/
@[simp]
theorem toCoinvariantsIndHomEquiv_apply_hom_hom_apply_val_val (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Y : SmoothRep.{max v w} A B}
    (hN : ∀ n : N, Y.obj.ρ n = LinearMap.id)
    (f : (Rep.res B.subtype X.obj).toCoinvariants N ⟶ Y.obj) (x : X.obj) (g : G) :
    ((toCoinvariantsIndHomEquiv N hN f).hom.hom x).val.val g =
      f.hom (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) (X.obj.ρ g x)) :=
  (resIndHomEquiv_apply_hom_hom_apply_val_val
    (Rep.toCoinvariantsHomEquiv N hN f) x g).trans
    (Rep.toCoinvariantsHomEquiv_apply_hom_apply N hN f (X.obj.ρ g x))

/-- Inverse direction of `toCoinvariantsIndHomEquiv`: `F : X ⟶ Ind_B^G Y` maps to
`pr_N x ↦ F x 1`. -/
@[simp]
theorem toCoinvariantsIndHomEquiv_symm_apply_hom_mk (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Y : SmoothRep.{max v w} A B}
    (hN : ∀ n : N, Y.obj.ρ n = LinearMap.id)
    (F : X ⟶ (indFunctor A B).obj Y) (x : X.obj) :
    ((toCoinvariantsIndHomEquiv N hN).symm F).hom
        (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) x) =
      (F.hom.hom x).val.val 1 := by
  rw [toCoinvariantsIndHomEquiv, Equiv.symm_trans_apply,
    Rep.toCoinvariantsHomEquiv_symm_apply_hom_mk, resIndHomEquiv_symm_apply_hom_apply]

/-- Naturality of `toCoinvariantsIndHomEquiv` in the target representation `Y` of `B`. -/
theorem toCoinvariantsIndHomEquiv_comp (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Y Y' : SmoothRep.{max v w} A B}
    (hY : ∀ n : N, Y.obj.ρ n = LinearMap.id) (hY' : ∀ n : N, Y'.obj.ρ n = LinearMap.id)
    (f : (Rep.res B.subtype X.obj).toCoinvariants N ⟶ Y.obj) (g : Y ⟶ Y') :
    toCoinvariantsIndHomEquiv N hY' (f ≫ g.hom) =
      toCoinvariantsIndHomEquiv N hY f ≫ (indFunctor A B).map g := by
  rw [toCoinvariantsIndHomEquiv, toCoinvariantsIndHomEquiv, Equiv.trans_apply, Equiv.trans_apply,
    Rep.toCoinvariantsHomEquiv_comp N hY hY' f g.hom, resIndHomEquiv_comp]

/-- Naturality of `(toCoinvariantsIndHomEquiv).symm` in the source representation `X` of `G`.
The induced map on `toCoinvariants N` is written via `Rep.resMap (QuotientGroup.mk' N)` using the
definitional equality
`Rep.res (QuotientGroup.mk' N) (M.quotientToCoinvariants N) = M.toCoinvariants N`
(`Rep.resOfQuotientIso` is `Iso.refl _`). -/
theorem toCoinvariantsIndHomEquiv_symm_comp (N : Subgroup B) [N.Normal]
    {X' X : SmoothRep.{max v w} A G} {Y : SmoothRep.{max v w} A B}
    (hY : ∀ n : N, Y.obj.ρ n = LinearMap.id)
    (f : X' ⟶ X) (F : X ⟶ (indFunctor A B).obj Y) :
    (toCoinvariantsIndHomEquiv N hY).symm (f ≫ F) =
      Rep.resMap (QuotientGroup.mk' N)
          ((Rep.quotientToCoinvariantsFunctor A N).map (Rep.resMap B.subtype f.hom)) ≫
        (toCoinvariantsIndHomEquiv N hY).symm F := by
  rw [toCoinvariantsIndHomEquiv, toCoinvariantsIndHomEquiv, Equiv.symm_trans_apply,
    Equiv.symm_trans_apply, resIndHomEquiv_symm_comp, Rep.toCoinvariantsHomEquiv_symm_comp]

/-- **Frobenius reciprocity for parabolic induction from a Levi quotient.**
For a subgroup `B ≤ G`, a normal subgroup `N ◁ B`, a smooth representation `X` of `G`, and a smooth
representation `Z` of the quotient `B ⧸ N`, `B ⧸ N`-equivariant maps from the `N`-coinvariants
`(X|_B)_N` to `Z` correspond bijectively to `G`-equivariant maps from `X` into the smooth induction
of the inflation of `Z` to `B`. -/
noncomputable def quotientToCoinvariantsIndHomEquiv (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Z : SmoothRep.{max v w} A (B ⧸ N)} :
    ((Rep.res B.subtype X.obj).quotientToCoinvariants N ⟶ Z.obj) ≃
      (X ⟶ (indFunctor A B).obj
        ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z)) :=
  (Rep.quotientToCoinvariantsHomEquiv N (Rep.res B.subtype X.obj) Z.obj).trans
    (resIndHomEquiv X ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z))

/-- Forward direction of `quotientToCoinvariantsIndHomEquiv`: `f : (X|_B)_N ⟶ Z` maps to
`x ↦ (g ↦ f (pr_N (X g x)))`. -/
@[simp]
theorem quotientToCoinvariantsIndHomEquiv_apply_hom_hom_apply_val_val (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Z : SmoothRep.{max v w} A (B ⧸ N)}
    (f : (Rep.res B.subtype X.obj).quotientToCoinvariants N ⟶ Z.obj) (x : X.obj) (g : G) :
    ((quotientToCoinvariantsIndHomEquiv N f).hom.hom x).val.val g =
      f.hom (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) (X.obj.ρ g x)) := by
  unfold quotientToCoinvariantsIndHomEquiv
  exact (resIndHomEquiv_apply_hom_hom_apply_val_val
    (Y := (resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z)
    (Rep.quotientToCoinvariantsHomEquiv N (Rep.res B.subtype X.obj) Z.obj f) x g).trans
    (Rep.quotientToCoinvariantsHomEquiv_apply_hom_apply N (Rep.res B.subtype X.obj) Z.obj f
      (X.obj.ρ g x))

/-- Inverse direction of `quotientToCoinvariantsIndHomEquiv`: `F : X ⟶ Ind_B^G (Inf Z)` maps to
`pr_N x ↦ F x 1`. -/
@[simp]
theorem quotientToCoinvariantsIndHomEquiv_symm_apply_hom_mk (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Z : SmoothRep.{max v w} A (B ⧸ N)}
    (F : X ⟶ (indFunctor A B).obj
      ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z)) (x : X.obj) :
    ((quotientToCoinvariantsIndHomEquiv N).symm F).hom
        (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) x) =
      (F.hom.hom x).val.val 1 :=
  (Rep.quotientToCoinvariantsHomEquiv_symm_apply_hom_mk N (Rep.res B.subtype X.obj) Z.obj
    ((resIndHomEquiv X _).symm F) x).trans (resIndHomEquiv_symm_apply_hom_apply F x)

/-- Naturality of `quotientToCoinvariantsIndHomEquiv` in the target representation `Z` of
`B ⧸ N`. -/
theorem quotientToCoinvariantsIndHomEquiv_comp (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Z Z' : SmoothRep.{max v w} A (B ⧸ N)}
    (f : (Rep.res B.subtype X.obj).quotientToCoinvariants N ⟶ Z.obj) (g : Z ⟶ Z') :
    quotientToCoinvariantsIndHomEquiv N (f ≫ g.hom) =
      quotientToCoinvariantsIndHomEquiv N f ≫
        (indFunctor A B).map
          ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).map g) := by
  unfold quotientToCoinvariantsIndHomEquiv
  exact (congrArg
    (resIndHomEquiv X ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z'))
    (Rep.quotientToCoinvariantsHomEquiv_comp N (Rep.res B.subtype X.obj) f g.hom)).trans
    (resIndHomEquiv_comp
      (Y := (resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z)
      (Y' := (resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z')
      (Rep.quotientToCoinvariantsHomEquiv N (Rep.res B.subtype X.obj) Z.obj f)
      ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).map g))

/-- Naturality of `(quotientToCoinvariantsIndHomEquiv).symm` in the source representation `X`
of `G`. -/
theorem quotientToCoinvariantsIndHomEquiv_symm_comp (N : Subgroup B) [N.Normal]
    {X' X : SmoothRep.{max v w} A G} {Z : SmoothRep.{max v w} A (B ⧸ N)}
    (f : X' ⟶ X)
    (F : X ⟶ (indFunctor A B).obj
      ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z)) :
    (quotientToCoinvariantsIndHomEquiv N).symm (f ≫ F) =
      (Rep.quotientToCoinvariantsFunctor A N).map (Rep.resMap B.subtype f.hom) ≫
        (quotientToCoinvariantsIndHomEquiv N).symm F := by
  unfold quotientToCoinvariantsIndHomEquiv
  exact (congrArg
    (Rep.quotientToCoinvariantsHomEquiv N (Rep.res B.subtype X'.obj) Z.obj).symm
    (resIndHomEquiv_symm_comp f F)).trans
    (Rep.quotientToCoinvariantsHomEquiv_symm_comp N Z.obj
      (Rep.resMap B.subtype f.hom)
      ((resIndHomEquiv X
        ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z)).symm F))

end TauCeti.SmoothRep
