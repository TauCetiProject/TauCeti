/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Smooth.Locus
public import TauCeti.Topology.Algebra.PointTopology.Basic
import Mathlib.RingTheory.Etale.Field
import TauCeti.FieldTheory.Separable.AlgHom
import TauCeti.Topology.Algebra.PointTopology.Smooth.Basic

/-!
# Separable points are dense near a smooth point

Let `K` be a complete nontrivially normed field, `k` a dense subfield, and `A` a finitely presented
`k`-algebra. This file shows that every neighbourhood of a `K`-point of `A` at which `A`
is smooth contains a point all of whose values are separable over `k`. For example, a smooth
algebra over the maximal unramified extension of a nonarchimedean local field which has a point over
the completion of this extension has a point over the extension itself.

Near the given point, `A` has étale coordinates, and the corresponding map from the points of `A` to
affine space is open. So some point near the given one has coordinates in `k`, and it factors
through an étale `k`-algebra, the fibre over these coordinates.

## Main results

* `TauCeti.PointTopology.exists_mem_forall_isSeparable_apply`: every neighbourhood of a smooth
  `K`-point contains a point with values separable over `k`.
* `TauCeti.PointTopology.dense_setOf_forall_isSeparable_apply`: if `A` is smooth over `k`, the
  points with values separable over `k` are dense.

## References

* [The Stacks Project, Tag 056U](https://stacks.math.columbia.edu/tag/056U): the closed points of a
  smooth scheme over a field with separable residue field are dense, for the Zariski topology. For
  this see `TauCeti.RingTheory.Smooth.SeparablePoint`.
* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, 1990, §2.2, for the étale
  coordinates of a smooth scheme.
-/

public section

open Filter Topology TensorProduct

namespace TauCeti.PointTopology

variable {k K A : Type*} [Field k] [NontriviallyNormedField K] [CompleteSpace K] [Algebra k K]
  [CommRing A] [Algebra k A]

attribute [local instance] RingHom.ker_isPrime in
/-- **Separable points near a smooth point.** Let `k` be a dense subfield of a complete nontrivially
normed field `K`, and let `x` be a `K`-point of a finitely presented `k`-algebra `A` which is smooth
at `x`. Then every neighbourhood of `x` contains a point `y` such that `y a` is separable over `k`
for all `a : A`. -/
theorem exists_mem_forall_isSeparable_apply [Algebra.FinitePresentation k A]
    (hk : DenseRange (algebraMap k K)) {x : A →ₐ[k] K}
    [Algebra.IsSmoothAt k (RingHom.ker (x : A →+* K))] {U : Set (A →ₐ[k] K)} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ U, ∀ a, IsSeparable k (y a) := by
  -- the coordinates of the points near `x` fill a neighbourhood in `Kⁿ`, which meets `kⁿ`
  obtain ⟨g, n, _, _, _, y, -, rfl, hy⟩ := x.exists_isStandardEtale_nhds_le_map
  obtain ⟨_, ⟨z, hz, h⟩, c, rfl⟩ := mem_closure_iff_nhds.1 (DenseRange.piMap (fun _ ↦ hk) _) _
    (hy (image_mem_map (((continuous_comap _).tendsto y) hU)))
  refine ⟨_, hz, fun a ↦ ?_⟩
  -- a point `z` with coordinates `c` in `kⁿ` factors through the fibre `k ⊗ A[1/g]` over `c`
  let : Algebra (MvPolynomial (Fin n) k) k := (MvPolynomial.aeval c).toAlgebra
  have hc (p : MvPolynomial (Fin n) k) :
      algebraMap k K (MvPolynomial.aeval c p) = z (algebraMap _ _ p) := by
    refine DFunLike.congr_fun (f := (Algebra.ofId k K).comp (MvPolynomial.aeval c))
      (g := z.comp (IsScalarTower.toAlgHom k _ _)) (MvPolynomial.algHom_ext fun i ↦ ?_) p
    simpa using (congrFun h i).symm
  let : Algebra (MvPolynomial (Fin n) k) K := Algebra.compHom K (algebraMap _ k)
  have : IsScalarTower (MvPolynomial (Fin n) k) k K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k (MvPolynomial (Fin n) k) k := .of_algebraMap_eq fun r ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  let z' : Localization.Away g →ₐ[MvPolynomial (Fin n) k] K :=
    { (z : _ →+* K) with commutes' := fun p ↦ (hc p).symm }
  have hz' : ⇑z' = z := (AlgHom.coe_mk _ _).trans (AlgHom.coe_toRingHom z)
  let ψ := AlgHom.liftEquiv (MvPolynomial (Fin n) k) k (Localization.Away g) K z'
  -- this fibre is étale over `k`, so its quotient by the kernel of the point is separable over `k`
  have := RingHom.ker_isPrime (RingHomClass.toRingHom ψ)
  have h := (Algebra.IsSeparable.isSeparable k
    (Ideal.Quotient.mk (RingHom.ker (RingHomClass.toRingHom ψ))
      (1 ⊗ₜ algebraMap A (Localization.Away g) a))).algHom (Ideal.kerLiftAlg ψ)
  rw [Ideal.kerLiftAlg_mk, AlgHom.liftEquiv_tmul, one_smul, hz'] at h
  simpa only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply] using h

variable (A) in
/-- **Density of the separable points.** If `k` is a dense subfield of a complete nontrivially
normed field `K` and `A` is a smooth `k`-algebra, then the `K`-points of `A` with values separable
over `k` are dense. -/
theorem dense_setOf_forall_isSeparable_apply [Algebra.Smooth k A]
    (hk : DenseRange (algebraMap k K)) : Dense {y : A →ₐ[k] K | ∀ a, IsSeparable k (y a)} := by
  refine fun x ↦ mem_closure_iff_nhds.2 fun U hU ↦ ?_
  have := RingHom.ker_isPrime (x : A →+* K)
  exact exists_mem_forall_isSeparable_apply hk hU

end TauCeti.PointTopology
