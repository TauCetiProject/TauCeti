/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Immersion
public import TauCeti.Topology.Algebra.PointTopology.Scheme.ClosedImmersion
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Basic
import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Transport
import TauCeti.Geometry.Manifold.ConstantRank.NormalForm
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Vanishing
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Immersions and the manifold of points of a smooth scheme

Let `X` be a scheme smooth of relative dimension `n` over a complete nontrivially normed field `K`,
so that `X(K)` is an analytic manifold modelled on `Kⁿ`, and let `φ : P → X(K)` be an analytic
family of points parametrised by a normed space `P`. The family is constant to first order at `w`
in the direction `v`
(`TauCeti.SchemePointTopology.IsFirstOrderConstAt`), a condition on the derivatives of the regular
functions near `φ w`, exactly when the derivative of `φ` at `w`, a map of tangent spaces of
manifolds, vanishes on `v`. So the analytic immersions in the sense of families of points are the
analytic maps whose derivative is injective.

Let `g : X ⟶ Y` be a formally unramified morphism, for instance an immersion, of schemes over `K`
that are smooth of fixed relative dimensions `m` and `n`. Then `g : X(K) → Y(K)` has injective
derivative at every point: in a chart of `X(K)` this says that `g` preserves analytic immersions,
which holds because a `K[ε]`-point of `X` is determined by its reduction and its image in `Y`. If
`K` has characteristic zero, as for `ℝ`, `ℂ` and `ℚ_p`, the normal form of analytic maps with
injective derivative (`ContMDiffOn.isImmersionAt_of_injective_mfderiv_of_omega`) shows that `g` is
an immersion of analytic manifolds. If `g` is moreover an immersion of schemes it is an analytic
embedding, whose image is an analytic submanifold if `X(K)` is nonempty; for a closed immersion the
image is closed (`TauCeti.SchemePointTopology.isClosedEmbedding_of_isClosedImmersion`). In
particular a closed immersion of complex schemes, smooth of fixed relative dimensions, embeds the
complex manifold `X(ℂ)`, if it is nonempty, in `Y(ℂ)` as a closed complex submanifold.

## Main results

* `TauCeti.SchemePointTopology.isFirstOrderConstAt_iff_mfderiv_apply_eq_zero`: constancy to first
  order in terms of the derivative.
* `TauCeti.SchemePointTopology.isAnalyticImmersionAt_iff_injective_mfderiv`: an analytic family is
  an analytic immersion at `w` exactly when its derivative at `w` is injective.
* `AlgebraicGeometry.Scheme.Hom.injective_mfderiv_pointsMap`: a formally unramified morphism of
  schemes smooth of fixed relative dimensions has injective derivative on points.
* `AlgebraicGeometry.Scheme.Hom.isImmersion_pointsMap`: in characteristic zero it induces an
  analytic immersion on points.
* `AlgebraicGeometry.Scheme.Hom.isSmoothEmbedding_pointsMap`: in characteristic zero an immersion of
  schemes smooth of fixed relative dimensions is an analytic embedding on points.
* `AlgebraicGeometry.Scheme.Hom.isMAnalyticSubmanifold_range_pointsMap`: its image, if nonempty, is
  an analytic submanifold.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 4, for immersions of manifolds.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII, Propositions
  3.1 and 3.2, for unramified morphisms and immersions over `ℂ`.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Filter

open scoped ContDiff Manifold TauCeti.PointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of K)} {n : ℕ} [SmoothOfRelativeDimension n f]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace K P] {φ : P → Points (R := K) f} {w v : P}

/-- **Constancy to first order is the vanishing of the derivative.** An analytic family `φ` of
points of a smooth scheme is constant to first order at `w` in the direction `v` exactly when its
derivative at `w`, as a map to the manifold of points, vanishes on `v`. -/
theorem isFirstOrderConstAt_iff_mfderiv_apply_eq_zero (hφ : IsAnalyticFamilyAt φ w) :
    IsFirstOrderConstAt φ w v ↔ mfderiv 𝓘(K, P) 𝓘(K, Fin n → K) φ w v = 0 := by
  have hd : MDifferentiableAt 𝓘(K, P) 𝓘(K, Fin n → K) φ w :=
    (contMDiffAt_iff_isAnalyticFamilyAt.2 hφ).mdifferentiableAt (by simp)
  constructor
  · intro h
    -- In the étale chart at `φ w` the coordinates of `φ` are values of regular functions.
    obtain ⟨U, z, -, hz⟩ := isEtaleChart_iff.1 (isEtaleChart_chartAt (n := n) (φ w))
    have hw := mem_chart_source (Fin n → K) (φ w)
    have hdc : DifferentiableAt K (fun p ↦ chartAt (Fin n → K) (φ w) (φ p)) w :=
      hd.differentiableAt_chartAt_comp
    rw [← hφ.continuousAt.fderiv_extChartAt_comp_apply_eq_zero_iff (mem_extChartAt_source (φ w)) v,
      extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
    refine funext fun i ↦ ?_
    have hi : (fun p ↦ (φ p).val.sectionValue (z i)) =ᶠ[nhds w]
        fun p ↦ chartAt (Fin n → K) (φ w) (φ p) i := by
      filter_upwards [hφ.continuousAt.preimage_mem_nhds
        ((chartAt (Fin n → K) (φ w)).open_source.mem_nhds hw)] with p hp
      exact ((hz _ hp).2 i).symm
    have h0 := isFirstOrderConstAt_iff.1 h U (hz _ hw).1 (z i)
    rw [hi.fderiv_eq, fderiv_apply hdc] at h0
    exact h0
  · intro h
    refine isFirstOrderConstAt_iff.2 fun U hU s ↦ ?_
    have hs : MDifferentiableAt 𝓘(K, Fin n → K) 𝓘(K)
        (fun p : Points (R := K) f ↦ p.val.sectionValue s) (φ w) :=
      (contMDiffAt_sectionValue s hU).mdifferentiableAt (by simp)
    exact (fderiv_comp_apply_eq_mfderiv hs hd v).trans (by rw [h]; exact map_zero _)

/-- **Analytic immersions are the analytic maps with injective derivative**: a family `φ` of points
of a smooth scheme, analytic at `w`, is an analytic immersion at `w` exactly when its derivative
at `w`, as a map to the manifold of points, is injective. -/
theorem isAnalyticImmersionAt_iff_injective_mfderiv (hφ : IsAnalyticFamilyAt φ w) :
    IsAnalyticImmersionAt φ w ↔
      Function.Injective (mfderiv 𝓘(K, P) 𝓘(K, Fin n → K) φ w) := by
  rw [isAnalyticImmersionAt_iff, and_iff_right hφ, injective_iff_map_eq_zero]
  exact forall_congr' fun v ↦
    imp_congr_left (isFirstOrderConstAt_iff_mfderiv_apply_eq_zero (n := n) hφ)

section Morphism

variable {Y : Scheme.{u}} (g : X ⟶ Y) {fX : X ⟶ Spec (.of K)} {fY : Y ⟶ Spec (.of K)}
  (hg : g ≫ fY = fX) {m n : ℕ} [SmoothOfRelativeDimension m fX] [SmoothOfRelativeDimension n fY]

/-- **Formally unramified morphisms have injective differential on points.** Let `g : X ⟶ Y` be a
formally unramified morphism, for instance an immersion, between schemes over a complete
nontrivially normed field `K` that are smooth of relative dimensions `m` and `n`. Then the
derivative of `g : X(K) → Y(K)` is injective at every point. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.injective_mfderiv_pointsMap [FormallyUnramified g]
    (x : Points (R := K) fX) :
    Function.Injective (mfderiv 𝓘(K, Fin m → K) 𝓘(K, Fin n → K) (map g hg) x) := by
  -- the inverse of the chart at `x` is an analytic family of points, and an immersion
  have hloc := isLocalDiffeomorphAt_extChartAt_symm (I := 𝓘(K, Fin m → K)) (n := ω) (x := x)
    (by rw [(isOpen_extChartAt_target x).interior_eq]; exact mem_extChartAt_target x)
  have hφ := contMDiffAt_iff_isAnalyticFamilyAt.1 hloc.contMDiffAt
  -- so its image under `g` is an immersion as well
  have h := (isAnalyticImmersionAt_iff_injective_mfderiv (n := n) (hφ.map g hg)).1
    ((isAnalyticImmersionAt_map_iff hφ g hg).2
      ((isAnalyticImmersionAt_iff_injective_mfderiv hφ).2
        (hloc.isInvertible_mfderiv (by simp)).injective))
  rw [← extChartAt_to_inv (I := 𝓘(K, Fin m → K)) x]
  exact (hloc.injective_mfderiv_comp_iff (by simp)).1 h

end Morphism

section CharZero

variable [CharZero K] {Y : Scheme.{u}} (g : X ⟶ Y) {fX : X ⟶ Spec (.of K)} {fY : Y ⟶ Spec (.of K)}
  (hg : g ≫ fY = fX) {m n : ℕ} [SmoothOfRelativeDimension m fX] [SmoothOfRelativeDimension n fY]

/-- **Formally unramified morphisms are immersions on points.** Over a complete nontrivially
normed field of characteristic zero, a formally unramified morphism of schemes smooth of relative
dimensions `m` and `n` induces an analytic immersion of the manifolds of points. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isImmersion_pointsMap [FormallyUnramified g] :
    Manifold.IsImmersion 𝓘(K, Fin m → K) 𝓘(K, Fin n → K) ω (map (R := K) g hg) :=
  isImmersion_iff_forall_isImmersionAt.2 fun x ↦
    (contMDiff_map g hg).contMDiffOn.isImmersionAt_of_injective_mfderiv_of_omega isOpen_univ
      (Set.mem_univ x) (g.injective_mfderiv_pointsMap hg x)

/-- **Immersions of smooth schemes are analytic embeddings on points**, for schemes smooth of
relative dimensions `m` and `n` over a complete nontrivially normed field of characteristic zero.
For a closed immersion the image is moreover closed, by
`TauCeti.SchemePointTopology.isClosedEmbedding_of_isClosedImmersion`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isSmoothEmbedding_pointsMap [IsImmersion g] :
    Manifold.IsSmoothEmbedding 𝓘(K, Fin m → K) 𝓘(K, Fin n → K) ω (map (R := K) g hg) :=
  ⟨g.isImmersion_pointsMap hg, g.isEmbedding_pointsMap hg⟩

/-- **The points of a smooth subscheme are a submanifold.** Over a complete nontrivially
normed field `K` of characteristic zero, let `g : X ⟶ Y` be an immersion of schemes smooth of
relative dimensions `m` and `n`, with `X(K)` nonempty. Then the image of `X(K)` is an
`m`-dimensional analytic submanifold of `Y(K)`, a complex submanifold if `K = ℂ`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isMAnalyticSubmanifold_range_pointsMap [IsImmersion g]
    [Nonempty (Points (R := K) fX)] :
    IsMAnalyticSubmanifold 𝓘(K, Fin n → K) (.refl K _) m (Set.range (map (R := K) g hg)) :=
  (g.isSmoothEmbedding_pointsMap hg).isMAnalyticSubmanifold_range (.refl K _) _

end CharZero

end TauCeti.SchemePointTopology
