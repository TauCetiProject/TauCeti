/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Transfer.Basic
public import TauCeti.RingTheory.DedekindDomain.LocallyFree.RankPicard
public import TauCeti.RingTheory.PicardGroup.RelNorm
import Mathlib.LinearAlgebra.Dimension.Domain
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Transfer.Pi
import TauCeti.Algebra.Module.Projective.RestrictScalars
import TauCeti.RingTheory.Finiteness.Basic

/-!
# The transfer on projective `K₀` of Dedekind domains

Let `A → B` be a finite torsion-free extension of Dedekind domains, of rank `d`. The rank and the
Steinitz class identify `K₀(A)` with `ℤ × Additive (ClassGroup A)`, and likewise for `B`
(`TauCeti.FiniteProjectiveModules.rankSteinitzEquiv`). In these coordinates the transfer
`K₀(B) → K₀(A)`, restriction of scalars, is

```text
(n, c) ↦ (d n, N(c) · st_A(B)ⁿ),
```

for `N` the relative norm of ideal classes and `st_A(B)` the Steinitz class of the `A`-module `B`.
The formula holds for every integer `n`, negative ranks included. The correction `st_A(B)ⁿ` measures
the failure of `B` to be free over `A`. In particular the composite `K₀(A) → K₀(B) → K₀(A)` of
extension and restriction of scalars is `(n, c) ↦ (d n, cᵈ · st_A(B)ⁿ)`; `simp` proves this from the
transfer formula. By the projection formula
`RingHom.finiteProjectiveModulesK0Restrict_map_extendScalars` the composite is multiplication by the
class `[B]`, but in general it is not multiplication by `d`.

In rank–Picard coordinates (`TauCeti.FiniteProjectiveModules.rankPicRingEquiv`) the Steinitz class
becomes the determinant, and the transfer is `(n, L) ↦ (d n, N(L) · sⁿ)`, for `N : Pic B →* Pic A`
the relative norm (`CommRing.Pic.relNorm`) and `s` the class of the determinant line of `B` over
`A`. For instance the class `(-1, 1)`, that is `-[B]`, goes to `(-d, s⁻¹)`. For a finite product of
extensions `B j` of `A` the transfer is the sum of the transfers from the factors, so the ranks
`dⱼ nⱼ` add up and the determinants `Nⱼ(Lⱼ) · sⱼ ^ nⱼ` multiply; the empty product gives zero.

The hypotheses `hfin` and `hproj` that define the transfer always hold here, since `B` is finite and
flat, hence projective, over `A`: they are `RingHom.finite_toModule_algebraMap A B` and
`RingHom.projective_toModule_algebraMap A B`.

## Main results

* `TauCeti.FiniteProjectiveModules.rankSteinitz_finiteProjectiveModulesK0Restrict`: the transfer in
  rank–Steinitz coordinates.
* `TauCeti.FiniteProjectiveModules.finiteProjectiveModulesK0Restrict_idealClassHom`: the transfer
  on reduced ideal classes is the relative norm.
* `TauCeti.FiniteProjectiveModules.det_finiteProjectiveModulesK0Restrict` and
  `TauCeti.FiniteProjectiveModules.rankPicRingEquiv_finiteProjectiveModulesK0Restrict`: the
  determinant of the transfer, and the transfer in rank–Picard coordinates.
* `rankPicRingEquiv_finiteProjectiveModulesK0Restrict_map_extendScalars`, in the same namespace:
  extension followed by restriction of scalars in rank–Picard coordinates.
* `TauCeti.FiniteProjectiveModules.rankSteinitz_fst_finiteProjectiveModulesK0Restrict_pi` and
  `TauCeti.FiniteProjectiveModules.det_finiteProjectiveModulesK0Restrict_pi`: the rank and the
  determinant of the transfer from a finite product of extensions, with
  `TauCeti.FiniteProjectiveModules.rankPicRingEquiv_finiteProjectiveModulesK0Restrict_pi` the
  transfer in rank–Picard coordinates.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Chapter II, §2.8.1 and
  Exercise 2.2.
-/

public section

open Module

universe u

namespace TauCeti.FiniteProjectiveModules

variable (A : Type u) {B : Type u} [CommRing A] [IsDedekindDomain A] [CommRing B]
  [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
  (hfin : letI := (algebraMap A B).toModule; Module.Finite A B)
  (hproj : letI := (algebraMap A B).toModule; Module.Projective A B)

section TorsionFree

variable [IsTorsionFree A B]

/-- **The transfer in rank–Steinitz coordinates.** For a finite torsion-free extension `A → B` of
Dedekind domains, restriction of scalars `K₀(B) → K₀(A)` is
`(n, c) ↦ ([B : A] n, N(c) · st_A(B)ⁿ)`, for every integer `n`. -/
@[simp]
theorem rankSteinitz_finiteProjectiveModulesK0Restrict
    (x : SplitK0.{u} (finiteProjectiveModules B).FullSubcategory) :
    rankSteinitz A ((algebraMap A B).finiteProjectiveModulesK0Restrict hfin hproj x) =
      ((finrank A B : ℤ) * (rankSteinitz B x).1,
        Additive.ofMul (ClassGroup.relNorm A (rankSteinitz B x).2.toMul *
          steinitzClass A B ^ (rankSteinitz B x).1)) := by
  -- the right-hand side is additive in `x`, so it suffices to compare values on projective modules
  let φ : ℤ × Additive (ClassGroup B) →+ ℤ × Additive (ClassGroup A) :=
    ((AddMonoidHom.mulLeft (finrank A B : ℤ)).comp (AddMonoidHom.fst _ _)).prod
      ((zmultiplesHom _ (Additive.ofMul (steinitzClass A B))).coprod
        (ClassGroup.relNorm A).toAdditive)
  suffices h : (rankSteinitz A).comp
      ((algebraMap A B).finiteProjectiveModulesK0Restrict hfin hproj) = φ.comp (rankSteinitz B) by
    simpa [φ, add_comm] using DFunLike.congr_fun h x
  refine SplitK0.hom_ext fun M ↦ ?_
  let : Module A M.obj := Module.compHom M.obj (algebraMap A B)
  have : IsScalarTower A B M.obj := .of_algebraMap_smul fun _ _ ↦ rfl
  let e := RingHom.finiteProjectiveModulesRestrictScalarsAlgebraMapEquiv hfin hproj M
  have : Module.Finite A M.obj := .equiv e
  have : Module.Projective A M.obj := .of_equiv e
  simp [φ, e.finrank_eq, steinitzClass_congr e, steinitzClass_restrictScalars A (S := B) M.obj,
    ← Algebra.IsAlgebraic.finrank_mul_finrank A B M.obj, add_comm]

/-- **The transfer on reduced ideal classes.** For a finite torsion-free extension `A → B` of
Dedekind domains, restriction of scalars sends the reduced class `[I] - [B]` of a nonzero ideal `I`
of `B` to the reduced class of its relative norm. -/
@[simp]
theorem finiteProjectiveModulesK0Restrict_idealClassHom (c : Additive (ClassGroup B)) :
    (algebraMap A B).finiteProjectiveModulesK0Restrict hfin hproj (idealClassHom B c) =
      idealClassHom A (Additive.ofMul (ClassGroup.relNorm A c.toMul)) :=
  (rankSteinitzEquiv A).injective (by simp)

end TorsionFree

section Pic

open CommRing

variable [Module.Projective A B]

/-- **The determinant of the transfer.** For a finite projective extension `A → B` of Dedekind
domains and a class `x` in `K₀(B)` of rank `n`, the determinant over `A` of the restriction of
scalars of `x` is `N(det_B x) · (det_A B)ⁿ`, for `N` the relative norm of Picard classes. -/
@[simp]
theorem det_finiteProjectiveModulesK0Restrict
    (x : SplitK0.{u} (finiteProjectiveModules B).FullSubcategory) :
    det A ((algebraMap A B).finiteProjectiveModulesK0Restrict hfin hproj x) =
      (Pic.relNorm A).toAdditive (det B x) +
        (rankSteinitz B x).1 • .ofMul (Pic.mk A (projectiveDeterminant A B)) := by
  rw [← equivPic_rankSteinitz_snd, ← equivPic_rankSteinitz_snd,
    rankSteinitz_finiteProjectiveModulesK0Restrict,
    ← ClassGroup.equivPic_steinitzClass_eq_mk_projectiveDeterminant]
  simp [Pic.relNorm_equivPic, -ClassGroup.equivPic_apply]

section RankPic

variable [Module ℤᵐᵒᵖ (Additive (Pic A))] [IsCentralScalar ℤ (Additive (Pic A))]
  [Module ℤᵐᵒᵖ (Additive (Pic B))] [IsCentralScalar ℤ (Additive (Pic B))]

/-- **The transfer in rank–Picard coordinates.** For a finite projective extension `A → B` of
Dedekind domains, restriction of scalars `K₀(B) → K₀(A)` is `(n, L) ↦ (d n, N(L) · sⁿ)`, for every
integer `n`, where `d` is the rank and `s` the determinant of `B` over `A`, and `N` is the relative
norm of Picard classes. -/
theorem rankPicRingEquiv_finiteProjectiveModulesK0Restrict
    (x : SplitK0.{u} (finiteProjectiveModules B).FullSubcategory) :
    rankPicRingEquiv A ((algebraMap A B).finiteProjectiveModulesK0Restrict hfin hproj x) =
      TrivSqZeroExt.inl ((finrank A B : ℤ) * (rankPicRingEquiv B x).fst) +
        TrivSqZeroExt.inr ((Pic.relNorm A).toAdditive (rankPicRingEquiv B x).snd +
          (rankPicRingEquiv B x).fst • .ofMul (Pic.mk A (projectiveDeterminant A B))) := by
  ext <;> simp

omit [Module ℤᵐᵒᵖ (Additive (Pic B))] [IsCentralScalar ℤ (Additive (Pic B))] in
/-- **Extension followed by restriction of scalars in rank–Picard coordinates.** For a finite
projective extension `A → B` of Dedekind domains, the composite `K₀(A) → K₀(B) → K₀(A)` is
`(n, L) ↦ (d n, Lᵈ · sⁿ)`, where `d` is the rank and `s` the determinant of `B` over `A`. -/
theorem rankPicRingEquiv_finiteProjectiveModulesK0Restrict_map_extendScalars
    (x : SplitK0.{u} (finiteProjectiveModules A).FullSubcategory) :
    rankPicRingEquiv A ((algebraMap A B).finiteProjectiveModulesK0Restrict hfin hproj
        (SplitK0.map.{u, u} (algebraMap A B).finiteProjectiveModulesExtendScalars x)) =
      TrivSqZeroExt.inl ((finrank A B : ℤ) * (rankPicRingEquiv A x).fst) +
        TrivSqZeroExt.inr (finrank A B • (rankPicRingEquiv A x).snd +
          (rankPicRingEquiv A x).fst • .ofMul (Pic.mk A (projectiveDeterminant A B))) := by
  -- any central right action of `ℤ` serves to form the square-zero extension
  let : Module ℤᵐᵒᵖ (Additive (Pic B)) := Module.compHom _ ((RingHom.id ℤ).fromOpposite mul_comm)
  have : IsCentralScalar ℤ (Additive (Pic B)) := ⟨fun _ _ ↦ rfl⟩
  rw [rankPicRingEquiv_finiteProjectiveModulesK0Restrict, rankPicRingEquiv_map_extendScalars]
  ext <;> simp [Pic.mapRingHom_algebraMap, Pic.mk_eq_self]

end RankPic

end Pic

section Pi

open CommRing

variable {J : Type} [Fintype J] (A : Type u) {B : J → Type u} [CommRing A] [IsDedekindDomain A]
  [∀ j, CommRing (B j)] [∀ j, IsDedekindDomain (B j)] [∀ j, Algebra A (B j)]
  [∀ j, Module.Finite A (B j)] [∀ j, Module.Projective A (B j)]
  (hfin : letI := (algebraMap A (∀ j, B j)).toModule; Module.Finite A (∀ j, B j))
  (hproj : letI := (algebraMap A (∀ j, B j)).toModule; Module.Projective A (∀ j, B j))

/-- **The rank of the transfer from a finite product.** For finite projective extensions `A → B j`
of Dedekind domains, a class over `Π j, B j` whose component over `B j` has rank `nⱼ` restricts to a
class of rank `∑ j, dⱼ nⱼ` over `A`, for `dⱼ` the rank of `B j` over `A`. -/
theorem rankSteinitz_fst_finiteProjectiveModulesK0Restrict_pi
    (x : SplitK0.{u} (finiteProjectiveModules (∀ j, B j)).FullSubcategory) :
    (rankSteinitz A
        ((algebraMap A (∀ j, B j)).finiteProjectiveModulesK0Restrict hfin hproj x)).1 =
      ∑ j, (finrank A (B j) : ℤ) * (rankSteinitz (B j) (SplitK0.map.{u, u}
        (Pi.evalRingHom B j).finiteProjectiveModulesExtendScalars x)).1 := by
  rw [RingHom.finiteProjectiveModulesK0Restrict_algebraMap_pi hfin hproj
    (fun j ↦ RingHom.finite_toModule_algebraMap A (B j))
    (fun j ↦ RingHom.projective_toModule_algebraMap A (B j)), map_sum, Prod.fst_sum]
  simp

/-- **The determinant of the transfer from a finite product.** For finite projective extensions
`A → B j` of Dedekind domains, a class over `Π j, B j` whose component over `B j` has rank `nⱼ` and
determinant `Lⱼ` restricts to a class of determinant `∏ j, Nⱼ(Lⱼ) · sⱼ ^ nⱼ` over `A`, for `Nⱼ` the
relative norm and `sⱼ` the determinant of `B j` over `A`. -/
theorem det_finiteProjectiveModulesK0Restrict_pi
    (x : SplitK0.{u} (finiteProjectiveModules (∀ j, B j)).FullSubcategory) :
    det A ((algebraMap A (∀ j, B j)).finiteProjectiveModulesK0Restrict hfin hproj x) =
      ∑ j, ((Pic.relNorm A).toAdditive (det (B j) (SplitK0.map.{u, u}
          (Pi.evalRingHom B j).finiteProjectiveModulesExtendScalars x)) +
        (rankSteinitz (B j) (SplitK0.map.{u, u}
          (Pi.evalRingHom B j).finiteProjectiveModulesExtendScalars x)).1 •
            .ofMul (Pic.mk A (projectiveDeterminant A (B j)))) := by
  rw [RingHom.finiteProjectiveModulesK0Restrict_algebraMap_pi hfin hproj
    (fun j ↦ RingHom.finite_toModule_algebraMap A (B j))
    (fun j ↦ RingHom.projective_toModule_algebraMap A (B j)), map_sum]
  simp

/-- **The transfer from a finite product in rank–Picard coordinates.** For finite projective
extensions `A → B j` of Dedekind domains, a class over `Π j, B j` with component `(nⱼ, Lⱼ)` over
`B j` restricts to `(∑ j, dⱼ nⱼ, ∏ j, Nⱼ(Lⱼ) · sⱼ ^ nⱼ)`, where `dⱼ` is the rank and `sⱼ` the
determinant of `B j` over `A`, and `Nⱼ` is the relative norm. -/
theorem rankPicRingEquiv_finiteProjectiveModulesK0Restrict_pi
    [Module ℤᵐᵒᵖ (Additive (Pic A))] [IsCentralScalar ℤ (Additive (Pic A))]
    [∀ j, Module ℤᵐᵒᵖ (Additive (Pic (B j)))] [∀ j, IsCentralScalar ℤ (Additive (Pic (B j)))]
    (x : SplitK0.{u} (finiteProjectiveModules (∀ j, B j)).FullSubcategory) :
    rankPicRingEquiv A ((algebraMap A (∀ j, B j)).finiteProjectiveModulesK0Restrict hfin hproj x) =
      TrivSqZeroExt.inl (∑ j, (finrank A (B j) : ℤ) * (rankPicRingEquiv (B j) (SplitK0.map.{u, u}
          (Pi.evalRingHom B j).finiteProjectiveModulesExtendScalars x)).fst) +
        TrivSqZeroExt.inr (∑ j, ((Pic.relNorm A).toAdditive (rankPicRingEquiv (B j)
            (SplitK0.map.{u, u} (Pi.evalRingHom B j).finiteProjectiveModulesExtendScalars x)).snd +
          (rankPicRingEquiv (B j) (SplitK0.map.{u, u}
            (Pi.evalRingHom B j).finiteProjectiveModulesExtendScalars x)).fst •
              .ofMul (Pic.mk A (projectiveDeterminant A (B j))))) := by
  ext
  · simp [rankSteinitz_fst_finiteProjectiveModulesK0Restrict_pi]
  · simp [det_finiteProjectiveModulesK0Restrict_pi]

end Pi

end TauCeti.FiniteProjectiveModules
