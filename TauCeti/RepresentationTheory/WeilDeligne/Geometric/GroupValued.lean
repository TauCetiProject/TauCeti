/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.MixedPoint
public import TauCeti.RepresentationTheory.WeilDeligne.Geometric.Basic

/-!
# Geometric parameters with values in an affine group

Let `H` be a Hopf algebra over a field `k`, the coordinate algebra of an affine group `G`, let `K`
be a field of characteristic zero over `k`, and let `φ : W → G(K)` be a homomorphism from a group
`W`. Following Ciubotaru and Harris, `φ` is *geometric* relative to a real number `q`
(`MonoidHom.IsGeometric`) if on every finite-dimensional representation `τ` of `G` every eigenvalue
of every `τ(φ(w))` is a Weil `q`-number of some integer weight.

The main example is a local Langlands parameter. There `W` is the Weil group of a local field with
residue field of cardinality `q`, and `G` is the L-group of a reductive group, the semidirect
product of the dual group by a finite Galois group `Γ`. This is an affine group, whose coordinate
algebra is constructed in `TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct`. The
projection of an L-parameter to `Γ` plays no role in this condition, so it is not part of the data
here. No semisimplicity is assumed either.

The definition involves all representations of `G` and all elements of `W`, but it can be tested on
a single operator.

* It does not depend on the representation: one faithful representation `V` of `G` suffices
  (`MonoidHom.isGeometric_iff_of_isFaithful`).
* If `φ` has finite inertia image, it does not depend on the Frobenius lift. More precisely, let `d`
  be a homomorphism on `W`, such as the degree, whose kernel has finite image under `φ`. Then two
  elements with the same image under `d` are mixed together and have the same weights on every
  representation, and `φ` is geometric as soon as `φ(Φ)` is mixed for one element `Φ` whose image
  generates the image of `d` (`MonoidHom.isGeometric_iff_isMixedPoint_apply`).

Together, `φ` is geometric exactly when the eigenvalues of one Frobenius lift on one faithful
representation are Weil `q`-numbers of integer weights
(`MonoidHom.isGeometric_iff_isMixed_endOfPoint_apply`).

Both hypotheses are needed. For `q > 1` every `φ` satisfies the condition on a trivial
representation, and an element of infinite order in inertia is not controlled by a Frobenius lift.

## Main definitions

* `MonoidHom.IsGeometric`: every `φ(w)` is a mixed point (`TauCeti.HopfAlgebra.IsMixedPoint`).

## Main results

* `MonoidHom.isGeometric_iff_forall_comodule`: `φ` is geometric exactly when its composite with
  every finite-dimensional representation of `G` is a geometric representation
  (`Representation.IsGeometric`).
* `MonoidHom.isGeometric_iff_of_isFaithful`, `MonoidHom.isGeometric_iff_isMixedPoint_apply`,
  `MonoidHom.isGeometric_iff_isMixed_endOfPoint_apply`: independence of the representation and of
  the Frobenius lift.
* `MonoidHom.weightMultiset_endOfPoint_apply_eq`: the weights of `φ(w)` on a representation depend
  only on `d w`.
* `MonoidHom.IsGeometric.mapDomain`, `MonoidHom.isGeometric_mapDomain_comp_iff`: morphisms of affine
  groups preserve geometric parameters, and closed immersions reflect them.
* `MonoidHom.isGeometric_conj_comp_iff`, `MonoidHom.isGeometric_mapValue_comp_iff`,
  `MonoidHom.isGeometric_baseChangePointsMulEquiv_comp_iff`: invariance under conjugation and under
  change of the coefficient field.

## References

* D. Ciubotaru, M. Harris, *Geometric local parameters and the purity of discrete series*,
  §2.3, Definition 2.5.
-/

public section

open TauCeti TauCeti.HopfAlgebra WithConv
open scoped TensorProduct

namespace MonoidHom

universe u v w

section Monoid

variable {W : Type*} [Monoid W] {k : Type u} {H : Type v} {K : Type w} [Field k] [Semiring H]
  [HopfAlgebra k H] [Field K] [Algebra k K] [Algebra ℚ K] {q : ℝ}

/-- A homomorphism `φ` from `W` to the `K`-points of the affine group with coordinate Hopf algebra
`H` over `k` is *geometric* relative to `q` if every `φ(w)` is a mixed point: on every
finite-dimensional representation of the group, every eigenvalue of `φ(w)` is a Weil `q`-number of
some integer weight. -/
def IsGeometric (φ : W →* WithConv (H →ₐ[k] K)) (q : ℝ) : Prop :=
  ∀ w, IsMixedPoint q (φ w)

variable {φ : W →* WithConv (H →ₐ[k] K)}

theorem isGeometric_iff : φ.IsGeometric q ↔ ∀ w, IsMixedPoint q (φ w) :=
  Iff.rfl

/-- The values of a geometric parameter are mixed points. -/
theorem IsGeometric.isMixedPoint (h : φ.IsGeometric q) (w : W) : IsMixedPoint q (φ w) :=
  h w

/-- The composite of a geometric parameter with a finite-dimensional representation of the group is
a geometric representation. -/
theorem IsGeometric.pointsRepresentation_comp (h : φ.IsGeometric q) (M : Type*) [AddCommGroup M]
    [Module k M] [Comodule k H M] [Module.Finite k M] :
    Representation.IsGeometric ((Comodule.pointsRepresentation M).comp φ) q :=
  Representation.isGeometric_iff.mpr fun w ↦ by
    simpa using (h w).isMixed_endOfPoint M

/-- A parameter is geometric exactly when its composite with every finite-dimensional
representation of the group is a geometric representation. -/
theorem isGeometric_iff_forall_comodule :
    φ.IsGeometric q ↔
      ∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M],
        Representation.IsGeometric ((Comodule.pointsRepresentation M).comp φ) q :=
  ⟨fun h M _ _ _ _ ↦ h.pointsRepresentation_comp M, fun h w ↦ isMixedPoint_def.mpr
    fun M _ _ _ _ ↦ by simpa using (h M).isMixed w⟩

/-- The trivial parameter is geometric exactly relative to the real numbers `q > 1`. -/
@[simp]
theorem isGeometric_one_iff : (1 : W →* WithConv (H →ₐ[k] K)).IsGeometric q ↔ 1 < q := by
  simp [isGeometric_iff]

/-- The restriction of a geometric parameter along a homomorphism is geometric. -/
theorem IsGeometric.comp {W' : Type*} [Monoid W'] (h : φ.IsGeometric q) (f : W' →* W) :
    (φ.comp f).IsGeometric q :=
  fun w ↦ h (f w)

/-- Conjugate parameters are geometric together. -/
@[simp]
theorem isGeometric_conj_comp_iff (x : WithConv (H →ₐ[k] K)) :
    ((MulAut.conj x : WithConv (H →ₐ[k] K) →* WithConv (H →ₐ[k] K)).comp φ).IsGeometric q ↔
      φ.IsGeometric q := by
  simp [isGeometric_iff]

/-- The composite of a geometric parameter with a morphism of affine groups, given by a bialgebra
map `f` of coordinate algebras, is geometric. -/
theorem IsGeometric.mapDomain {H' : Type*} [Semiring H'] [HopfAlgebra k H'] (h : φ.IsGeometric q)
    (f : H' →ₐc[k] H) : ((BialgHom.mapDomain f).comp φ).IsGeometric q :=
  fun w ↦ (h w).mapDomain f

/-- The composite of a parameter with a closed immersion of affine groups, given by a surjective
bialgebra map `f` of coordinate algebras, is geometric exactly when the parameter is. -/
theorem isGeometric_mapDomain_comp_iff {H' : Type*} [Semiring H'] [HopfAlgebra k H']
    {f : H' →ₐc[k] H} (hf : Function.Surjective f) :
    ((BialgHom.mapDomain f).comp φ).IsGeometric q ↔ φ.IsGeometric q :=
  forall_congr' fun _ ↦ isMixedPoint_mapDomain_iff_of_surjective hf

/-- Extending the field of values of a parameter does not change whether it is geometric. -/
@[simp]
theorem isGeometric_mapValue_comp_iff {L : Type*} [Field L] [Algebra k L] [Algebra ℚ L]
    (f : K →ₐ[k] L) :
    ((AlgHom.mapValue (H := H) f).comp φ).IsGeometric q ↔ φ.IsGeometric q :=
  forall_congr' fun _ ↦ isMixedPoint_mapValue_iff f

/-- Extending the field of definition of the group does not change whether a parameter is
geometric. Together with `isGeometric_mapValue_comp_iff` this gives the invariance of geometricity
under transport of the group and the parameter along any homomorphism of coefficient fields. -/
@[simp]
theorem isGeometric_baseChangePointsMulEquiv_comp_iff {F : Type*} [Field F] [Algebra k F]
    [Algebra F K] [IsScalarTower k F K] :
    ((AlgHom.baseChangePointsMulEquiv (k := k) (K := F) (A := H) (R := K) :
      WithConv (H →ₐ[k] K) →* WithConv (F ⊗[k] H →ₐ[F] K)).comp φ).IsGeometric q ↔
      φ.IsGeometric q :=
  forall_congr' fun _ ↦ isMixedPoint_baseChangePointsMulEquiv_iff

end Monoid

section Faithful

variable {W : Type*} [Monoid W] {k H V : Type u} {K : Type w} [Field k] [CommRing H]
  [HopfAlgebra k H] [AddCommGroup V] [Module k V] [Comodule k H V] [Module.Finite k V] [Field K]
  [Algebra k K] [Algebra ℚ K] {q : ℝ} {φ : W →* WithConv (H →ₐ[k] K)}

/-- **Geometricity is independent of the representation.** For `q > 1`, a parameter is geometric
exactly when its composite with one faithful finite-dimensional representation is a geometric
representation. -/
theorem isGeometric_iff_of_isFaithful (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hq : 1 < q) :
    φ.IsGeometric q ↔ Representation.IsGeometric ((Comodule.pointsRepresentation V).comp φ) q := by
  simp only [isGeometric_iff, Representation.isGeometric_iff, comp_apply,
    Comodule.pointsRepresentation_apply, isMixedPoint_iff_isMixed_endOfPoint_of_isFaithful hV hq]

end Faithful

section Degree

variable {W N : Type*} [Group W] {k : Type u} {H : Type v} {K : Type w} [Field k] [Semiring H]
  [HopfAlgebra k H] [Field K] [Algebra k K] [Algebra ℚ K] {q : ℝ} {φ : W →* WithConv (H →ₐ[k] K)}

omit [Algebra ℚ K] in
private theorem finite_image_pointsRepresentation_comp [MulOneClass N] {d : W →* N}
    (hd : (φ '' (d.ker : Set W)).Finite) (M : Type*) [AddCommGroup M] [Module k M]
    [Comodule k H M] :
    ((Comodule.pointsRepresentation (A := K) M).comp φ '' (d.ker : Set W)).Finite := by
  rw [coe_comp, Set.image_comp]
  exact hd.image _

/-- **Independence of the Frobenius lift.** If the kernel of a homomorphism `d` has finite image
under `φ`, then for two elements `w`, `w'` with `d w = d w'`, such as two Frobenius lifts for `d`
the degree, `φ(w)` is mixed exactly when `φ(w')` is. -/
theorem isMixedPoint_apply_iff_of_finite_image_ker [MulOneClass N] {d : W →* N}
    (hd : (φ '' (d.ker : Set W)).Finite) {w w' : W} (h : d w = d w') :
    IsMixedPoint q (φ w) ↔ IsMixedPoint q (φ w') := by
  simp only [isMixedPoint_def, ← Comodule.pointsRepresentation_apply]
  exact forall_congr' fun M ↦ forall₄_congr fun _ _ _ _ ↦
    Representation.isMixed_apply_iff_of_finite_image_ker
      (finite_image_pointsRepresentation_comp hd M) h

/-- If the kernel of a homomorphism `d` has finite image under `φ`, then the weights of `φ(w)` on a
finite-dimensional representation `M` depend only on `d w`. For `d` the degree, the weights of a
parameter on `M` do not depend on the Frobenius lift. -/
theorem weightMultiset_endOfPoint_apply_eq [MulOneClass N] {d : W →* N}
    (hd : (φ '' (d.ker : Set W)).Finite) {w w' : W} (h : d w = d w') (M : Type*) [AddCommGroup M]
    [Module k M] [Comodule k H M] [Module.Finite k M] :
    weightMultiset q (Comodule.endOfPoint M (φ w).ofConv) =
      weightMultiset q (Comodule.endOfPoint M (φ w').ofConv) := by
  simpa using Representation.weightMultiset_apply_eq_of_finite_image_ker
    (finite_image_pointsRepresentation_comp hd M) h

variable [Group N] {d : W →* N} {Φ : W}

/-- **Geometricity is tested on one Frobenius lift.** Let `d` be a homomorphism whose kernel has
finite image under `φ`, and let `Φ` be an element for which `d Φ` generates the image of `d`, as for
the degree of a local Weil group and a Frobenius lift. Then `φ` is geometric exactly when `φ(Φ)` is
mixed. -/
theorem isGeometric_iff_isMixedPoint_apply (hd : (φ '' (d.ker : Set W)).Finite)
    (hΦ : d.range = Subgroup.zpowers (d Φ)) : φ.IsGeometric q ↔ IsMixedPoint q (φ Φ) := by
  simp only [isGeometric_iff_forall_comodule, isMixedPoint_def,
    ← Comodule.pointsRepresentation_apply]
  exact forall_congr' fun M ↦ forall₄_congr fun _ _ _ _ ↦
    Representation.isGeometric_iff_isMixed_apply (finite_image_pointsRepresentation_comp hd M) hΦ

end Degree

section FaithfulDegree

variable {W N : Type*} [Group W] [Group N] {d : W →* N} {Φ : W} {k H V : Type u} {K : Type w}
  [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup V] [Module k V] [Comodule k H V]
  [Module.Finite k V] [Field K] [Algebra k K] [Algebra ℚ K] {q : ℝ}
  {φ : W →* WithConv (H →ₐ[k] K)}

/-- **One faithful representation and one Frobenius lift suffice.** Let `q > 1`, let `d` be a
homomorphism whose kernel has finite image under `φ`, and let `Φ` be an element for which `d Φ`
generates the image of `d`. Then `φ` is geometric exactly when every eigenvalue of `φ(Φ)` on one
faithful representation `V` is a Weil `q`-number of some integer weight. -/
theorem isGeometric_iff_isMixed_endOfPoint_apply
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) (hq : 1 < q)
    (hd : (φ '' (d.ker : Set W)).Finite) (hΦ : d.range = Subgroup.zpowers (d Φ)) :
    φ.IsGeometric q ↔ IsMixed q (Comodule.endOfPoint V (φ Φ).ofConv) := by
  rw [isGeometric_iff_isMixedPoint_apply hd hΦ,
    isMixedPoint_iff_isMixed_endOfPoint_of_isFaithful hV hq]

end FaithfulDegree

end MonoidHom
