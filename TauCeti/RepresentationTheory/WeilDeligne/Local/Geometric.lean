/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
public import TauCeti.RepresentationTheory.WeilDeligne.Geometric.GroupValued
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Geometric parameters of the Weil group of a local field

Let `F` be a nonarchimedean local field with residue field of cardinality `q`, and let `W_F` be its
Weil group, with the degree `TauCeti.ClassFieldTheory.weilDegree F` for which arithmetic Frobenius
lifts have degree `1`. Let `φ : W_F → G(K)` be a homomorphism with open kernel into the points of an
affine group `G`, such as the L-group of a reductive group over `F`, with values in a field `K` of
characteristic zero. Its inertia image is finite, because the inertia group is compact
(`TauCeti.ClassFieldTheory.finite_image_ker_weilDegree`).

So the condition that `φ` is geometric (`TauCeti.HopfAlgebra.IsGeometricHom`) is that of Ciubotaru
and Harris: the eigenvalues of a geometric Frobenius lift on one faithful representation of `G` are
Weil `q`-numbers of integer weights
(`TauCeti.ClassFieldTheory.isGeometricHom_iff_isMixed_endOfPoint_of_weilDegree_eq`). It
depends neither on the faithful representation nor on the lift, and the weights of `φ` on any
representation do not depend on the lift either
(`TauCeti.ClassFieldTheory.weightMultiset_endOfPoint_apply_eq_of_weilDegree_eq`).

## Main results

* `TauCeti.ClassFieldTheory.isGeometricHom_iff_isMixed_endOfPoint_of_weilDegree_eq`: geometricity is
  tested on one faithful representation and one geometric Frobenius lift.
* `TauCeti.ClassFieldTheory.weightMultiset_endOfPoint_apply_eq_of_weilDegree_eq`: the weights of a
  parameter on a representation do not depend on the Frobenius lift.

## References

* D. Ciubotaru, M. Harris, *Geometric local parameters and the purity of discrete series*,
  §2.3, Definition 2.5.
-/

public section

open _root_.ValuativeRel TauCeti.HopfAlgebra WithConv

namespace TauCeti.ClassFieldTheory

universe u v w

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- For a parameter of the Weil group of a local field with open kernel, the weights of `φ(w)` on a
representation `M` depend only on the degree of `w`. In particular they agree for all Frobenius
lifts. -/
theorem weightMultiset_endOfPoint_apply_eq_of_weilDegree_eq {k : Type u} {H : Type v} {K : Type w}
    [Field k] [Semiring H] [_root_.HopfAlgebra k H] [Field K] [Algebra k K] [Algebra ℚ K] {q : ℝ}
    {φ : WeilGroup F →* WithConv (H →ₐ[k] K)} (hφ : IsOpen (φ.ker : Set (WeilGroup F)))
    {w w' : WeilGroup F} (h : weilDegree F w = weilDegree F w') (M : Type*) [AddCommGroup M]
    [Module k M] [Comodule k H M] [Module.Finite k M] :
    weightMultiset q (Comodule.endOfPoint M (φ w).ofConv) =
      weightMultiset q (Comodule.endOfPoint M (φ w').ofConv) :=
  weightMultiset_endOfPoint_apply_eq_of_finite_image_ker (finite_image_ker_weilDegree φ hφ) h M

/-- **Geometric local parameters.** Let `q` be the cardinality of the residue field of `F`, let `φ`
be a homomorphism with open kernel from the Weil group of `F` to the `K`-points of an affine group,
let `V` be a faithful representation of the group, and let `Φ` be a geometric Frobenius lift. Then
`φ` is geometric, that is every eigenvalue of every `φ(w)` on every representation is a Weil
`q`-number of some integer weight, exactly when every eigenvalue of `φ(Φ)` on `V` is. -/
theorem isGeometricHom_iff_isMixed_endOfPoint_of_weilDegree_eq {k H V : Type u} {K : Type w}
    [Field k] [CommRing H] [_root_.HopfAlgebra k H] [AddCommGroup V] [Module k V] [Comodule k H V]
    [Module.Finite k V] [Field K] [Algebra k K] [Algebra ℚ K]
    {φ : WeilGroup F →* WithConv (H →ₐ[k] K)} (hφ : IsOpen (φ.ker : Set (WeilGroup F)))
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) {Φ : WeilGroup F}
    (hΦ : weilDegree F Φ = Multiplicative.ofAdd (-1)) :
    IsGeometricHom φ (Nat.card 𝓀[F]) ↔
      IsMixed (Nat.card 𝓀[F]) (Comodule.endOfPoint V (φ Φ).ofConv) := by
  refine isGeometricHom_iff_isMixed_endOfPoint_apply hV
    (Nat.one_lt_cast.mpr Finite.one_lt_card) (finite_image_ker_weilDegree φ hφ) ?_
  rw [MonoidHom.range_eq_top.mpr (surjective_weilDegree F), hΦ, eq_comm,
    (MulEquiv.refl _).zpowers_eq_top_iff_isUnit_toAdd]
  simp

end TauCeti.ClassFieldTheory
