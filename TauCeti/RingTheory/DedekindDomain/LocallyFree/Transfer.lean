/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Transfer.Basic
public import TauCeti.RingTheory.DedekindDomain.LocallyFree.K0
import Mathlib.LinearAlgebra.Dimension.Domain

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
extension and restriction of scalars is `(n, c) ↦ (d n, cᵈ · st_A(B)ⁿ)`, which is multiplication by
the class `[B]` but in general not multiplication by `d`.

The hypotheses `hfin` and `hproj` that define the transfer always hold here, since `B` is finite and
flat, hence projective, over `A`: they are `RingHom.finite_toModule_algebraMap A B` and
`RingHom.projective_toModule_algebraMap A B`.

## Main results

* `TauCeti.FiniteProjectiveModules.rankSteinitz_finiteProjectiveModulesK0Restrict`: the transfer in
  rank–Steinitz coordinates.
* `TauCeti.FiniteProjectiveModules.finiteProjectiveModulesK0Restrict_idealClassHom`: the transfer
  on reduced ideal classes is the relative norm.
* `TauCeti.FiniteProjectiveModules.rankSteinitz_finiteProjectiveModulesK0Restrict_map_extendScalars`:
  the transfer of an extended class.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Chapter II, Exercise 2.2.
-/

public section

open Module

universe u

namespace TauCeti.FiniteProjectiveModules

variable (A : Type u) {B : Type u} [CommRing A] [IsDedekindDomain A] [CommRing B]
  [IsDedekindDomain B] [Algebra A B] [Module.Finite A B] [IsTorsionFree A B]
  (hfin : letI := (algebraMap A B).toModule; Module.Finite A B)
  (hproj : letI := (algebraMap A B).toModule; Module.Projective A B)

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

/-- **The transfer of an extended class.** For a finite torsion-free extension `A → B` of Dedekind
domains of rank `d`, extension followed by restriction of scalars is
`(n, c) ↦ (d n, cᵈ · st_A(B)ⁿ)` on `K₀(A)`. By the projection formula
`RingHom.finiteProjectiveModulesK0Restrict_map_extendScalars` it is multiplication by the class of
`B`. -/
theorem rankSteinitz_finiteProjectiveModulesK0Restrict_map_extendScalars
    (x : SplitK0.{u} (finiteProjectiveModules A).FullSubcategory) :
    rankSteinitz A ((algebraMap A B).finiteProjectiveModulesK0Restrict hfin hproj
        (SplitK0.map.{u, u} (algebraMap A B).finiteProjectiveModulesExtendScalars x)) =
      ((finrank A B : ℤ) * (rankSteinitz A x).1,
        Additive.ofMul ((rankSteinitz A x).2.toMul ^ finrank A B *
          steinitzClass A B ^ (rankSteinitz A x).1)) := by
  simp [ClassGroup.relNorm_extendedHom]

end TauCeti.FiniteProjectiveModules
