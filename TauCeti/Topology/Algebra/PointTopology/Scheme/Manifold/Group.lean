/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Basic
import TauCeti.Geometry.Lie.RestrictScalars
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.GroupScheme

/-!
# The Lie group of points of a smooth group scheme

Let `K` be a complete nontrivially normed field, such as `ℂ`, and `G` a group scheme, affine or not,
smooth of relative dimension `n` over `Spec K`. The group `G(K)` with its manifold structure
(`TauCeti.SchemePointTopology.instChartedSpacePoints`) is an analytic Lie group modelled on `Kⁿ`, a
complex Lie group for `K = ℂ`: products and inverses of analytic families of points are analytic. A
homomorphism of group schemes induces an analytic homomorphism.

A smooth group scheme over a field is automatically smooth of constant relative dimension
(`TauCeti.GroupScheme.exists_smoothOfRelativeDimension`). For `G` of finite type
over `ℂ` the Lie group `G(ℂ)` is Hausdorff (`TauCeti.SchemePointTopology.t2Space_of_isSeparated`,
as group schemes over a field are separated) and second-countable
(`TauCeti.SchemePointTopology.secondCountableTopology_of_quasiCompact`).

## Main definitions

* `TauCeti.SchemePointTopology.mapContMDiffMonoidMorphism`: the analytic homomorphism of points
  induced by a homomorphism of smooth monoid schemes.

## Main results

* `TauCeti.SchemePointTopology.instContMDiffMulPoints`: the points of a smooth monoid scheme are an
  analytic monoid.
* `TauCeti.SchemePointTopology.instLieGroupPoints`: the points of a smooth group scheme are an
  analytic Lie group.
* `TauCeti.SchemePointTopology.lieGroup_real_points`: the complex points of a smooth group scheme
  over `Spec ℂ` are a real Lie group.
* `TauCeti.SchemePointTopology.contMDiff_mapMonoidHom`: homomorphisms are analytic.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 1.22, for the separatedness of group schemes
  over a field.
-/

public section

open CategoryTheory AlgebraicGeometry

open scoped ContDiff Manifold TauCeti.PointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] {n : ℕ}

section Monoid

variable {A : Over (Spec (.of K))} [MonObj A] [SmoothOfRelativeDimension n A.hom]

/-- **The points of a smooth monoid scheme are an analytic monoid.** -/
instance instContMDiffMulPoints : ContMDiffMul 𝓘(K, Fin n → K) ω (Points (R := K) A.hom) where
  contMDiff_mul _ := contMDiffAt_iff_isAnalyticFamilyAt_extChartAt_symm.2 <|
    (contMDiffAt_iff_isAnalyticFamilyAt_extChartAt_symm.1 contMDiffAt_fst).mul
      (contMDiffAt_iff_isAnalyticFamilyAt_extChartAt_symm.1 contMDiffAt_snd)

variable {m : ℕ} {B : Over (Spec (.of K))} [MonObj B] [SmoothOfRelativeDimension m B.hom]

/-- **Homomorphisms of smooth monoid schemes are analytic on points.** -/
theorem contMDiff_mapMonoidHom (g : A ⟶ B) [IsMonHom g] :
    ContMDiff 𝓘(K, Fin n → K) 𝓘(K, Fin m → K) ω (mapMonoidHom (R := K) g) :=
  (contMDiff_map g.left (Over.w g)).congr (mapMonoidHom_apply g)

variable (n m) in
/-- The analytic homomorphism of points induced by a homomorphism of smooth monoid schemes, for
instance of smooth group schemes. -/
noncomputable def mapContMDiffMonoidMorphism (g : A ⟶ B) [IsMonHom g] :
    ContMDiffMonoidMorphism 𝓘(K, Fin n → K) 𝓘(K, Fin m → K) ω (Points (R := K) A.hom)
      (Points (R := K) B.hom) where
  toMonoidHom := mapMonoidHom g
  contMDiff_toFun := contMDiff_mapMonoidHom g

/-- The analytic homomorphism `mapContMDiffMonoidMorphism g` is the action of `g` on points. -/
@[simp]
theorem mapContMDiffMonoidMorphism_apply (g : A ⟶ B) [IsMonHom g] (x : Points (R := K) A.hom) :
    mapContMDiffMonoidMorphism n m g x = map g.left (Over.w g) x :=
  mapMonoidHom_apply g x

end Monoid

/-- **The Lie group of points of a smooth group scheme.** The `K`-points of a group scheme smooth
of relative dimension `n` over `Spec K` are an analytic Lie group modelled on `Kⁿ`; for `K = ℂ`, a
complex Lie group. The group scheme need not be affine. -/
instance instLieGroupPoints {G : Over (Spec (.of K))} [GrpObj G]
    [SmoothOfRelativeDimension n G.hom] :
    LieGroup 𝓘(K, Fin n → K) ω (Points (R := K) G.hom) where
  contMDiff_inv _ := contMDiffAt_iff_isAnalyticFamilyAt_extChartAt_symm.2
    (contMDiffAt_iff_isAnalyticFamilyAt_extChartAt_symm.1 contMDiffAt_id).inv

/-- The complex points of a smooth group scheme over `Spec ℂ`, with the atlas of étale charts, are
a real Lie group. -/
theorem lieGroup_real_points {A : Over (Spec (.of ℂ))} [GrpObj A] (n : ℕ)
    [SmoothOfRelativeDimension n A.hom] :
    LieGroup 𝓘(ℝ, Fin n → ℂ) ∞ (Points (R := ℂ) A.hom) :=
  have : LieGroup 𝓘(ℂ, Fin n → ℂ) ∞ (Points (R := ℂ) A.hom) :=
    LieGroup.of_le (n := ω) le_top
  LieGroup.restrictScalars_self ℝ (𝕜 := ℂ)

end TauCeti.SchemePointTopology
