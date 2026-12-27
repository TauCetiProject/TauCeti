/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Geometry.Lie.Tangent.Differential
public import TauCeti.RingTheory.Ideal.Cotangent.Basic
public import TauCeti.Topology.Algebra.PointTopology.AnalyticChart
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Group
import Mathlib.RingTheory.RingHom.Smooth
import TauCeti.Topology.Algebra.PointTopology.Smooth.Chart
import TauCeti.Topology.Algebra.PointTopology.Smooth.TangentSpace

/-!
# The tangent space of the manifold of points of a smooth affine scheme

Let `K` be a complete nontrivially normed field, of any characteristic, and `A` a `K`-algebra whose
spectrum is smooth of relative dimension `n` over `K`. The `K`-points of `Spec A` are an analytic
manifold modelled on `Kⁿ` (`TauCeti.SchemePointTopology.instIsManifoldPoints`). Its tangent space at
the point of `p : A →ₐ[K] K` is the dual of the cotangent space `𝔪 ⧸ 𝔪 ^ 2`, for `𝔪` the kernel of
`p`: a tangent vector `v` corresponds to the functional that sends the class of `a - p a` to the
derivative at `v` of the function `a` on the manifold of points
(`TauCeti.SchemePointTopology.tangentSpaceEquiv`). This is natural in `A`.

For a Hopf algebra `H` the points of `Spec H` are an analytic Lie group, and the same construction
at the unit identifies its Lie algebra with the dual of the cotangent space of `H` at the counit
(`TauCeti.SchemePointTopology.groupLieAlgebraEquiv`). The differential of the homomorphism of
points given by a homomorphism `φ` of Hopf algebras is the dual of the cotangent map of `φ`
(`TauCeti.SchemePointTopology.groupLieAlgebraEquiv_groupLieAlgebraMap`).

The link between the manifold of points of `Spec A`, whose charts are étale charts of the scheme,
and the results on spaces of algebra homomorphisms `A →ₐ[K] K` is that an étale chart is an analytic
chart of the space of algebra homomorphisms
(`TauCeti.SchemePointTopology.IsEtaleChart.isAnalyticChart_affineHomeomorph_trans`).

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  §4, p. 11.
* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1.
-/

public section

open CategoryTheory AlgebraicGeometry Topology Filter

open scoped ContDiff Manifold TauCeti.PointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] {n : ℕ}
  {A : Type u} [CommRing A] [Algebra K A]

omit [CompleteSpace K] in
/-- An algebra is smooth if its spectrum is. -/
private theorem algebraSmooth_of_smooth_specAlgebraMap [Smooth (Spec.algebraMap K A)] :
    Algebra.Smooth K A :=
  RingHom.smooth_algebraMap.1
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 ‹Smooth (Spec.algebraMap K A)›)

/-- **Étale charts are analytic charts of the space of algebra homomorphisms.** Let `Spec A` be
smooth over `K`. An étale chart of its manifold of points, read on the space of homomorphisms
`A →ₐ[K] K`, is an analytic chart. -/
theorem IsEtaleChart.isAnalyticChart_affineHomeomorph_trans [Smooth (Spec.algebraMap K A)]
    {e : OpenPartialHomeomorph (Points (R := K) (Spec.algebraMap K A)) (Fin n → K)}
    (he : IsEtaleChart e) :
    PointTopology.IsAnalyticChart
      ((affineHomeomorph (k := K) (R := K) A).toOpenPartialHomeomorph.trans e) where
  analyticAt_symm_apply {w} hw a := by
    have hw' : w ∈ e.target := by simpa using hw
    refine isAnalyticFamilyAt_homEquivAlgHom_symm_iff.1
      ((he.isAnalyticFamilyAt_symm hw').congr (.of_forall fun z ↦ ?_)) a
    simp
  exists_eventually_eq {x} hx := by
    have hx' : affineHomeomorph (k := K) (R := K) A x ∈ e.source := by simpa using hx
    have : Algebra.Smooth K A := algebraSmooth_of_smooth_specAlgebraMap
    -- compare with a chart that is known to be analytic
    obtain ⟨e₀, -, -, hx₀, -, -, -, he₀⟩ := Algebra.Smooth.exists_openPartialHomeomorph_points x
    obtain ⟨J, hJ, a, Φ, hΦ, heΦ⟩ := he₀.exists_eventually_eq hx₀
    have hΦx : e₀ x = Φ fun i ↦ x (a i) := heΦ.self_of_nhds
    have hfamily : IsAnalyticFamilyAt
        (fun z ↦ (Spec.homEquivAlgHom.symm (e₀.symm z) : Points (R := K) (Spec.algebraMap K A)))
        (e₀ x) :=
      isAnalyticFamilyAt_homEquivAlgHom_symm_iff.2 (he₀.analyticAt_symm_apply (e₀.map_source hx₀))
    have han := he.analyticAt_comp hfamily (by simpa [e₀.left_inv hx₀] using hx')
    refine ⟨J, hJ, a, fun z ↦ e (Spec.homEquivAlgHom.symm (e₀.symm (Φ z))),
      (hΦx ▸ han).comp hΦ, ?_⟩
    filter_upwards [heΦ, e₀.open_source.mem_nhds hx₀] with y hy hy₀
    simp [← hy, e₀.left_inv hy₀]

section TangentSpace

variable [SmoothOfRelativeDimension n (Spec.algebraMap K A)]

variable {x : Points (R := K) (Spec.algebraMap K A)} {p : A →ₐ[K] K}

variable (n) in
/-- **The tangent space of the manifold of points of a smooth affine scheme.** At the point `x` of
`p : A →ₐ[K] K`, it is the dual of the cotangent space `𝔪 ⧸ 𝔪 ^ 2` of the kernel `𝔪` of `p`. The
functional of a tangent vector `v` sends the class of `a - p a` to the derivative of the function
`a` in the direction `v` (`tangentSpaceEquiv_kerCotangentMap`). -/
noncomputable def tangentSpaceEquiv (hp : Spec.homEquivAlgHom.symm p = x) :
    TangentSpace 𝓘(K, Fin n → K) x ≃ₗ[K]
      Module.Dual K (RingHom.ker (p : A →+* K)).Cotangent :=
  have : Smooth (Spec.algebraMap K A) := SmoothOfRelativeDimension.smooth n _
  have : Algebra.Smooth K A := algebraSmooth_of_smooth_specAlgebraMap
  -- the tangent space is the model space `Fin n → K` by definition, read in the preferred chart
  (isEtaleChart_chartAt (n := n) x).isAnalyticChart_affineHomeomorph_trans.tangentEquiv
    (x := p) (by simp [hp])

/-- The functional of a tangent vector `v` sends the class of `a - p a` to the derivative of the
function `a` in the direction `v`. -/
@[simp]
theorem tangentSpaceEquiv_kerCotangentMap (hp : Spec.homEquivAlgHom.symm p = x)
    (v : TangentSpace 𝓘(K, Fin n → K) x) (a : A) :
    tangentSpaceEquiv n hp v (p.kerCotangentMap a) =
      mvfderiv 𝓘(K, Fin n → K)
        (fun y : Points (R := K) (Spec.algebraMap K A) ↦ Spec.homEquivAlgHom y a) x v := by
  have : Smooth (Spec.algebraMap K A) := SmoothOfRelativeDimension.smooth n _
  have : Algebra.Smooth K A := algebraSmooth_of_smooth_specAlgebraMap
  have hd := (contMDiff_homEquivAlgHom_apply (n := n) a).mdifferentiable (by simp) x
  subst hp
  let e := (affineHomeomorph (k := K) (R := K) A).toOpenPartialHomeomorph.trans
    (chartAt (Fin n → K) (Spec.homEquivAlgHom.symm p : Points (R := K) (Spec.algebraMap K A)))
  -- in the preferred chart, the function `a - p a` is the function `a` minus a constant
  have hsub : (fun w ↦ e.symm w (p.augmentationProjection a : A)) =
      fun w ↦ writtenInExtChartAt 𝓘(K, Fin n → K) 𝓘(K, K) (Spec.homEquivAlgHom.symm p)
        (fun y : Points (R := K) (Spec.algebraMap K A) ↦ Spec.homEquivAlgHom y a) w - p a := by
    funext w
    simp [e, writtenInExtChartAt]
  have hbase : e p = extChartAt 𝓘(K, Fin n → K) (Spec.homEquivAlgHom.symm p)
      (Spec.homEquivAlgHom.symm p : Points (R := K) (Spec.algebraMap K A)) := by
    simp [e]
  rw [AlgHom.kerCotangentMap_apply, hd.mvfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  refine (PointTopology.IsAnalyticChart.tangentEquiv_toCotangent
    (E := Fin n → K) _ _ v _).trans ?_
  -- the tangent space at the point is the model space `Fin n → K` by definition
  exact congrArg (fun D : (Fin n → K) →L[K] K ↦ D v)
    ((congrArg₂ (fderiv K) hsub hbase).trans (fderiv_sub_const _))

/-- For a homomorphism `φ : A →ₐ[K] B`, the derivative of the function `a` on the points of `Spec A`
along the image of a tangent vector `v` under `Spec φ` is the derivative of `φ a` along `v`. The
image `x'` of the base point `x` is a variable, so that it can be written in another form. -/
theorem mvfderiv_homEquivAlgHom_mfderiv_map {m : ℕ} {B : Type u} [CommRing B] [Algebra K B]
    [SmoothOfRelativeDimension m (Spec.algebraMap K B)] (φ : A →ₐ[K] B)
    (hφ : Spec.map (CommRingCat.ofHom (φ : A →+* B)) ≫ Spec.algebraMap K A = Spec.algebraMap K B)
    {x : Points (R := K) (Spec.algebraMap K B)} {x' : Points (R := K) (Spec.algebraMap K A)}
    (hx : map (Spec.map (CommRingCat.ofHom (φ : A →+* B))) hφ x = x')
    (v : TangentSpace 𝓘(K, Fin m → K) x) (a : A) :
    mvfderiv 𝓘(K, Fin n → K)
        (fun y : Points (R := K) (Spec.algebraMap K A) ↦ Spec.homEquivAlgHom y a) x'
        (mfderiv 𝓘(K, Fin m → K) 𝓘(K, Fin n → K)
          (map (Spec.map (CommRingCat.ofHom (φ : A →+* B))) hφ) x v) =
      mvfderiv 𝓘(K, Fin m → K)
        (fun y : Points (R := K) (Spec.algebraMap K B) ↦ Spec.homEquivAlgHom y (φ a)) x v := by
  subst hx
  rw [← mvfderiv_comp_apply x
    ((contMDiff_homEquivAlgHom_apply (n := n) a).mdifferentiable (by simp) _)
    ((contMDiff_map (K := K) (n := m) (m := n) _ hφ).mdifferentiable (by simp) x) v]
  congr 2
  exact funext fun y ↦ homEquivAlgHom_map_apply φ hφ y a

/-- **Naturality of the tangent space of points.** For a homomorphism `φ : A →ₐ[K] B`, the
differential of the map of points of `Spec φ` is the dual of the map of cotangent spaces: the
functional of the image of `v` sends the class of `a` to the value of the functional of `v` at the
class of `φ a`. -/
theorem tangentSpaceEquiv_mfderiv_map {m : ℕ} {B : Type u} [CommRing B] [Algebra K B]
    [SmoothOfRelativeDimension m (Spec.algebraMap K B)] (φ : A →ₐ[K] B)
    (hφ : Spec.map (CommRingCat.ofHom (φ : A →+* B)) ≫ Spec.algebraMap K A = Spec.algebraMap K B)
    {x : Points (R := K) (Spec.algebraMap K B)} {q : B →ₐ[K] K}
    (hq : Spec.homEquivAlgHom.symm q = x)
    (hqφ : Spec.homEquivAlgHom.symm (q.comp φ) =
      map (Spec.map (CommRingCat.ofHom (φ : A →+* B))) hφ x)
    (v : TangentSpace 𝓘(K, Fin m → K) x) (a : A) :
    tangentSpaceEquiv n hqφ (mfderiv 𝓘(K, Fin m → K) 𝓘(K, Fin n → K)
        (map (Spec.map (CommRingCat.ofHom (φ : A →+* B))) hφ) x v)
        ((q.comp φ).kerCotangentMap a) =
      tangentSpaceEquiv m hq v (q.kerCotangentMap (φ a)) := by
  rw [tangentSpaceEquiv_kerCotangentMap, tangentSpaceEquiv_kerCotangentMap]
  exact mvfderiv_homEquivAlgHom_mfderiv_map φ hφ rfl v a

end TangentSpace

section Group

variable {H : Type u} [CommRing H] [HopfAlgebra K H]

variable [SmoothOfRelativeDimension n ((Spec (.of H)).asOver (Spec (.of K))).hom]

omit [CompleteSpace K] in
/-- The structure morphism of `Spec H` as an object over `Spec K` is `Spec.algebraMap K H`. -/
private theorem smoothOfRelativeDimension_algebraMap :
    SmoothOfRelativeDimension n (Spec.algebraMap K H) :=
  -- `Scheme.asOver` unfolds through the instance `specOverSpec` to
  -- `Spec.map (CommRingCat.ofHom (algebraMap K H))`, which is `Spec.algebraMap K H`. Below, points
  -- of `((Spec (.of H)).asOver (Spec (.of K))).hom` are identified with points of
  -- `Spec.algebraMap K H` by this definitional equality.
  ‹SmoothOfRelativeDimension n ((Spec (.of H)).asOver (Spec (.of K))).hom›

variable (K H n) in
/-- **The Lie algebra of the Lie group of points of a smooth affine group scheme.** For a Hopf
algebra `H` with `Spec H` smooth of relative dimension `n` over `K`, the Lie algebra of the analytic
Lie group of `K`-points of `Spec H` is the dual of the cotangent space of `H` at the counit. The
functional of a tangent vector `v` sends the class of `h - ε h` to the derivative of the function
`h` in the direction `v` (`groupLieAlgebraEquiv_cotangentMap`). -/
noncomputable def groupLieAlgebraEquiv :
    GroupLieAlgebra 𝓘(K, Fin n → K)
        (Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom) ≃ₗ[K]
      Module.Dual K (Bialgebra.CotangentSpace K H) :=
  have : SmoothOfRelativeDimension n (Spec.algebraMap K H) := smoothOfRelativeDimension_algebraMap
  tangentSpaceEquiv n homEquivAlgHom_symm_counitAlgHom

/-- The functional of a tangent vector `v` at the unit sends the cotangent class of `h` to the
derivative of the function `h` in the direction `v`. -/
@[simp]
theorem groupLieAlgebraEquiv_cotangentMap
    (v : GroupLieAlgebra 𝓘(K, Fin n → K)
      (Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom)) (h : H) :
    groupLieAlgebraEquiv K n H v (Bialgebra.cotangentMap K H h) =
      mvfderiv 𝓘(K, Fin n → K)
        (fun y : Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom ↦
          Spec.homEquivAlgHom y h) 1 v := by
  have : SmoothOfRelativeDimension n (Spec.algebraMap K H) := smoothOfRelativeDimension_algebraMap
  rw [Bialgebra.cotangentMap_eq_kerCotangentMap]
  exact tangentSpaceEquiv_kerCotangentMap homEquivAlgHom_symm_counitAlgHom v h

/-- **The differential of a homomorphism of points.** Let `g : Spec H' ⟶ Spec H` be the homomorphism
of smooth affine group schemes given by a homomorphism `φ : H →ₐc[K] H'` of Hopf algebras. The
differential at the unit of the homomorphism of points of `g` is the dual of the cotangent map
of `φ`. -/
theorem groupLieAlgebraEquiv_groupLieAlgebraMap {m : ℕ} {H' : Type u} [CommRing H']
    [HopfAlgebra K H'] [SmoothOfRelativeDimension m ((Spec (.of H')).asOver (Spec (.of K))).hom]
    (φ : H →ₐc[K] H')
    (g : (Spec (.of H')).asOver (Spec (.of K)) ⟶ (Spec (.of H)).asOver (Spec (.of K))) [IsMonHom g]
    (hg : g.left = Spec.map (CommRingCat.ofHom (φ : H →+* H')))
    (v : GroupLieAlgebra 𝓘(K, Fin m → K)
      (Points (R := K) ((Spec (.of H')).asOver (Spec (.of K))).hom)) :
    groupLieAlgebraEquiv K n H
        ((mapMonoidHom (R := K) g).groupLieAlgebraMap 𝓘(K, Fin m → K) 𝓘(K, Fin n → K) v) =
      Derivation.dualCotangentMap φ (groupLieAlgebraEquiv K m H' v) := by
  ext c
  obtain ⟨h, rfl⟩ := Bialgebra.cotangentMap_surjective K H c
  rw [groupLieAlgebraEquiv_cotangentMap, Derivation.dualCotangentMap_apply_cotangentMap,
    groupLieAlgebraEquiv_cotangentMap, MonoidHom.groupLieAlgebraMap_apply]
  have : SmoothOfRelativeDimension n (Spec.algebraMap K H) := smoothOfRelativeDimension_algebraMap
  have : SmoothOfRelativeDimension m (Spec.algebraMap K H') := smoothOfRelativeDimension_algebraMap
  have hφ : Spec.map (CommRingCat.ofHom (φ : H →+* H')) ≫ Spec.algebraMap K H =
      Spec.algebraMap K H' := hg ▸ Over.w g
  have hmap : ⇑(mapMonoidHom (R := K) g) =
      map (Spec.map (CommRingCat.ofHom (φ : H →+* H'))) hφ :=
    funext fun y ↦ (mapMonoidHom_apply g y).trans (Subtype.ext
      (((map_val _ _ y).trans (congrArg (y.val ≫ ·) hg)).trans (map_val _ hφ y).symm))
  have hone : map (Spec.map (CommRingCat.ofHom (φ : H →+* H'))) hφ
      (1 : Points (R := K) ((Spec (.of H')).asOver (Spec (.of K))).hom) =
      (1 : Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom) :=
    hmap ▸ map_one (mapMonoidHom (R := K) g)
  rw [hmap]
  exact mvfderiv_homEquivAlgHom_mfderiv_map (φ : H →ₐ[K] H') hφ hone v h

end Group

end TauCeti.SchemePointTopology
