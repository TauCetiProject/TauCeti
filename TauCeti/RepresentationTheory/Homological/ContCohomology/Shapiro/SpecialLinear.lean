/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DetSection
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.LocallyCompact
import TauCeti.RepresentationTheory.Homological.ContCohomology.PerfectGroup
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal

/-!
# Shapiro's lemma from `SL_n(R)` to `GL_n(R)`

Let `R` be a commutative topological ring such that `GL_n(R)` is locally compact, for instance a
nonarchimedean local field. The determinant `GL_n(R) → Rˣ` has kernel `SL_n(R)` and, for `n ≥ 1`,
the continuous section `t ↦ diag(1, …, t, …, 1)` (`Matrix.GeneralLinearGroup.detSection`). So
continuous coinduction from `SL_n(R)` to `GL_n(R)` does not change continuous cohomology: for every
topological representation `X` of `SL_n(R)`, restriction to `SL_n(R)` followed by evaluation at
`1` is an isomorphism

```text
Hⁱ(GL_n(R), Coind_{SL_n(R)}^{GL_n(R)} X) ≅ Hⁱ(SL_n(R), X)
```

in every degree. For a representation `π` of `GL_n(R)` restricted to `SL_n(R)`, this identifies
the continuous cohomology of `GL_n(R)` with coefficients in `Coind_{SL_n(R)}^{GL_n(R)} π` with the
continuous cohomology of `SL_n(R)` with coefficients in `π`, the comparison used to pass between
the two groups in the study of mod `p` representations of `GL₂(F)`.

## Main results

* `TauCeti.ContinuousCohomology.isIso_map_coindEvalOne_toGL`: the Shapiro map along
  `SL_n(R) → GL_n(R)` is an isomorphism in every degree.
* `TauCeti.ContinuousCohomology.coindShapiroIsoToGL`: the resulting isomorphism
  `Hⁱ(GL_n(R), Coind X) ≅ Hⁱ(SL_n(R), X)` in `TopModuleCat k`.
* `TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_one_coind_toGL`: when `SL_n(R)`
  is perfect, for instance over an infinite field, `H¹(GL_n(R), Coind X)` vanishes when `SL_n(R)`
  acts trivially on `X`.

## References

* P. Colmez, G. Dospinescu, W. Nizioł, *Factorisation de la cohomologie étale p-adique de la tour
  de Drinfeld*, Forum Math. Pi 11 (2023), e16, proof of Corollary 3.13, p. 37.
* A. Borel and N. Wallach, *Continuous cohomology, discrete subgroups, and representations of
  reductive groups*, 2nd ed., Math. Surveys Monogr. 67, American Mathematical Society, 2000,
  Chapter IX, Proposition 2.3.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.ContinuousCohomology

universe u v₁ v₂ w

variable {k : Type u} [Ring k] [TopologicalSpace k]
  {n : Type v₁} {R : Type v₂} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [LocallyCompactSpace (GL n R)]

/-- **Shapiro's lemma from `SL_n(R)` to `GL_n(R)`**: if `GL_n(R)` is locally compact, then for every
topological representation `X` of `SL_n(R)` the compatible-pair map of the inclusion
`SL_n(R) → GL_n(R)` and evaluation at `1` induces an isomorphism
`Hⁱ(GL_n(R), Coind_{SL_n(R)}^{GL_n(R)} X) ≅ Hⁱ(SL_n(R), X)` in `TopModuleCat k` in every degree. -/
theorem isIso_map_coindEvalOne_toGL (X : TopRep.{max v₁ v₂ w} k (SpecialLinearGroup n R)) (i : ℕ) :
    IsIso (_root_.ContinuousCohomology.resMap
      (⟨SpecialLinearGroup.toGL, SpecialLinearGroup.continuous_toGL⟩ :
        SpecialLinearGroup n R →ₜ* GL n R)
      (TopRep.coindEvalOne ⟨SpecialLinearGroup.toGL, SpecialLinearGroup.continuous_toGL⟩ X) i) := by
  have h := isIso_map_coindEvalOne_of_range_eq_ker (X := X) (n := i)
    ⟨SpecialLinearGroup.toGL, SpecialLinearGroup.continuous_toGL⟩
    SpecialLinearGroup.isEmbedding_toGL
    (⟨GeneralLinearGroup.det, GeneralLinearGroup.continuous_det⟩ : GL n R →ₜ* Rˣ)
    SpecialLinearGroup.range_toGL_eq_ker_det
  rcases isEmpty_or_nonempty n with hn | hn
  -- without coordinates every invertible matrix has determinant `1`, so `1` is a section
  · refine h (fun _ ↦ 1) continuous_const fun g ↦ ?_
    exact Units.ext (by simp [GeneralLinearGroup.val_det_apply, det_isEmpty])
  -- otherwise the determinant section `t ↦ diag(1, …, t, …, 1)` is a continuous section
  · obtain ⟨i₀⟩ := id hn
    refine h (GeneralLinearGroup.detSection R i₀) ((continuous_diagGL.comp
      (continuous_mulSingle i₀)).congr fun t ↦ (GeneralLinearGroup.detSection_apply i₀ t).symm)
      fun g ↦ by simp

/-- **Shapiro's lemma from `SL_n(R)` to `GL_n(R)`**, packaged as the isomorphism
`Hⁱ(GL_n(R), Coind_{SL_n(R)}^{GL_n(R)} X) ≅ Hⁱ(SL_n(R), X)` in `TopModuleCat k`, for `GL_n(R)`
locally compact. -/
noncomputable def coindShapiroIsoToGL (X : TopRep.{max v₁ v₂ w} k (SpecialLinearGroup n R))
    (i : ℕ) :
    continuousCohomology i (TopRep.coind
      (⟨SpecialLinearGroup.toGL, SpecialLinearGroup.continuous_toGL⟩ :
        SpecialLinearGroup n R →ₜ* GL n R) X) ≅ continuousCohomology i X :=
  haveI := isIso_map_coindEvalOne_toGL X i
  asIso (_root_.ContinuousCohomology.resMap _
    (TopRep.coindEvalOne ⟨SpecialLinearGroup.toGL, SpecialLinearGroup.continuous_toGL⟩ X) i)

/-- The forward morphism of `coindShapiroIsoToGL` is `ContinuousCohomology.resMap` along the
inclusion `SL_n(R) → GL_n(R)` and evaluation at `1`. -/
@[simp]
theorem coindShapiroIsoToGL_hom (X : TopRep.{max v₁ v₂ w} k (SpecialLinearGroup n R)) (i : ℕ) :
    (coindShapiroIsoToGL X i).hom =
      _root_.ContinuousCohomology.resMap
        (⟨SpecialLinearGroup.toGL, SpecialLinearGroup.continuous_toGL⟩ :
          SpecialLinearGroup n R →ₜ* GL n R)
        (TopRep.coindEvalOne ⟨SpecialLinearGroup.toGL, SpecialLinearGroup.continuous_toGL⟩ X) i :=
  (rfl)

/-- If `SL_n(R)` is perfect and `GL_n(R)` is locally compact, `H¹(GL_n(R), Coind X)` vanishes for
every topological representation `X` of `SL_n(R)` on which `SL_n(R)` acts trivially: by Shapiro's
lemma it is `H¹(SL_n(R), X)`, which vanishes because `SL_n(R)` is perfect. This applies to every
infinite field through the instance `Matrix.SpecialLinearGroup.isPerfect_of_infinite`. -/
theorem subsingleton_continuousCohomology_one_coind_toGL [Group.IsPerfect (SpecialLinearGroup n R)]
    {X : TopRep.{max v₁ v₂ w} k (SpecialLinearGroup n R)} (htriv : ∀ g x, X.ρ g x = x) :
    Subsingleton (continuousCohomology 1 (TopRep.coind
      (⟨SpecialLinearGroup.toGL, SpecialLinearGroup.continuous_toGL⟩ :
        SpecialLinearGroup n R →ₜ* GL n R) X)) :=
  have := subsingleton_continuousCohomology_one_of_isPerfect htriv
  (coindShapiroIsoToGL X 1).toContinuousLinearEquiv.toEquiv.subsingleton

end TauCeti.ContinuousCohomology
