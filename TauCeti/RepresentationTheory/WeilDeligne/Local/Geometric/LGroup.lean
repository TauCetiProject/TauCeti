/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
public import TauCeti.RepresentationTheory.Langlands.AdmissibleParameter.Basic
public import TauCeti.RepresentationTheory.Langlands.LHom.Geometric
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Geometric L-parameters of a local field

Let `F` be a nonarchimedean local field with residue field of cardinality `q` and Weil group `W_F`.
Let a group `W` act on an affine group `G = Spec H` through a homomorphism `σ : W →* Aut H` with
finite range, for example `W = W_F` for the Weil form of an L-group, or a finite Galois group for
its finite Galois form. Let `K` be a field of characteristic zero. This file
specializes the results on geometric homomorphisms to an L-group
(`TauCeti.Langlands.LGroup.IsGeometricHom`) to a homomorphism `f` from `W_F` to `G(K) ⋊ W`, such as
an L-parameter.

The hypothesis on `f` is that of Ciubotaru and Harris that the inertia image is finite: `f` has
finitely many `G(K)`-coordinates on the kernel of the degree
`TauCeti.ClassFieldTheory.weilDegree F`, which is the inertia group. It holds if the
`G(K)`-coordinate of `f` is trivial on an open subgroup, because the inertia group is compact. Then
`f` is geometric relative to `q` exactly when, on one faithful representation of one finite form
`G ⋊ Q`, all eigenvalues of one Frobenius lift are Weil `q`-numbers of integer weights. The lift can
be arithmetic or geometric.

## Main results

* `TauCeti.Langlands.LGroup.finite_image_left_ker_weilDegree`: the inertia image is finite if the
  `G(K)`-coordinate is trivial on an open subgroup.
* `TauCeti.Langlands.LGroup.isGeometricHom_iff_isMixed_apply_of_isUnit_weilDegree` and
  `TauCeti.Langlands.LGroup.isGeometricHom_iff_isMixed_endOfPoint_of_isUnit_weilDegree`:
  geometricity is tested at one Frobenius lift, and there on one faithful representation.
* `TauCeti.Langlands.LGroup.weightMultiset_endOfPoint_apply_eq_of_weilDegree_eq`: the weights do not
  depend on the Frobenius lift.
* `TauCeti.Langlands.LHom.isGeometric_iff_isMixed_of_isUnit_weilDegree`: the criterion for
  L-homomorphisms.
* `TauCeti.Langlands.AdmissibleParameter.isGeometricHom_weil_iff`: the criterion for admissible
  parameters.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.3, Definition 2.5.
-/

public section

open CategoryTheory WithConv SemidirectProduct TauCeti.ClassFieldTheory
open _root_.ValuativeRel

namespace TauCeti.Langlands

universe u

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type*} [Group W]
  {σ : W →* Aut H} {K : Type u} [Field K] [Algebra k K]

namespace LGroup

variable {f : WeilGroup F →* LGroup σ K}

/-- **Finite inertia image.** If the `G(K)`-coordinate of a homomorphism from the Weil group to the
L-group is trivial on an open subgroup, then it has finitely many values on the inertia group. -/
theorem finite_image_left_ker_weilDegree (U : OpenSubgroup (WeilGroup F))
    (hU : ∀ u ∈ U, (f u).left = 1) :
    ((fun w ↦ (f w).left) '' ((weilDegree F).ker : Set (WeilGroup F))).Finite :=
  (isLocallyConstant_of_le_rightTranslationStabilizer U.isOpen fun u hu ↦
    mem_rightTranslationStabilizer.mpr fun w ↦ by simp [hU u hu]).finite_image_of_isCompact
      (isCompact_ker_weilDegree F)

section Weights

variable {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H} {η : W →* Q} (h : ρ.comp η = σ)
  [Algebra ℚ K] {q : ℝ}

/-- **The weights do not depend on the Frobenius lift.** If a homomorphism from the Weil group to
the L-group has finite inertia image, then the weights of `f w` on a finite-dimensional
representation `M` of a finite form depend only on the degree of `w`. -/
theorem weightMultiset_endOfPoint_apply_eq_of_weilDegree_eq
    (hf : ((fun w ↦ (f w).left) '' ((weilDegree F).ker : Set (WeilGroup F))).Finite)
    {w w' : WeilGroup F} (hw : weilDegree F w = weilDegree F w') (M : Type*) [AddCommGroup M]
    [Module k M] [Comodule k (ConstantGroup.action ρ).coordinateHopfAlgebra M]
    [Module.Finite k M] :
    weightMultiset q (Comodule.endOfPoint M (toFiniteForm h (f w)).ofConv) =
      weightMultiset q (Comodule.endOfPoint M (toFiniteForm h (f w')).ofConv) :=
  weightMultiset_endOfPoint_apply_eq_of_finite_image_left h hf hw M

end Weights

variable [Finite σ.range] [Algebra ℚ K]

/-- **Geometricity is tested at one Frobenius lift.** A homomorphism from the Weil group to the
L-group with finite inertia image is geometric relative to `q` exactly when its value at one element
of degree `1` or `-1`, that is, at an arithmetic or geometric Frobenius lift, is mixed. -/
theorem isGeometricHom_iff_isMixed_apply_of_isUnit_weilDegree {q : ℝ}
    (hf : ((fun w ↦ (f w).left) '' ((weilDegree F).ker : Set (WeilGroup F))).Finite)
    {Φ : WeilGroup F} (hΦ : IsUnit (weilDegree F Φ).toAdd) :
    IsGeometricHom f q ↔ IsMixed q (f Φ) :=
  isGeometricHom_iff_isMixed_apply hf (range_weilDegree_eq_zpowers hΦ)

/-- **Geometric L-parameters of a local field.** Let `q` be the cardinality of the residue field of
`F`, let `f` be a homomorphism from the Weil group of `F` to the L-group with finite inertia image,
let `V` be a faithful representation of a finite form `G ⋊ Q`, and let `Φ` be a Frobenius lift,
arithmetic or geometric. Then `f` is geometric, that is, every eigenvalue of every `f w` on every
representation of every finite form is a Weil `q`-number of some integer weight, exactly when every
eigenvalue of `f Φ` on `V` is. -/
theorem isGeometricHom_iff_isMixed_endOfPoint_of_isUnit_weilDegree {Q : Type u} [Group Q] [Finite Q]
    {ρ : Q →* Aut H} {η : W →* Q} (h : ρ.comp η = σ) {V : Type u} [AddCommGroup V] [Module k V]
    [Comodule k (ConstantGroup.action ρ).coordinateHopfAlgebra V] [Module.Finite k V]
    (hV : Comodule.IsFaithful (k := k) (H := (ConstantGroup.action ρ).coordinateHopfAlgebra)
      (V := V)) (hf : ((fun w ↦ (f w).left) '' ((weilDegree F).ker : Set (WeilGroup F))).Finite)
    {Φ : WeilGroup F} (hΦ : IsUnit (weilDegree F Φ).toAdd) :
    IsGeometricHom f (Nat.card 𝓀[F]) ↔ TauCeti.IsMixed (Nat.card 𝓀[F])
      (Comodule.endOfPoint V (toFiniteForm h (f Φ)).ofConv) :=
  isGeometricHom_iff_isMixed_endOfPoint_apply h hV (Nat.one_lt_cast.mpr Finite.one_lt_card) hf
    (range_weilDegree_eq_zpowers hΦ)

end LGroup

/-- **Geometric L-homomorphisms over a local field.** Let the cocycle of an L-homomorphism over the
Weil group have finitely many values on the inertia group. Then the L-homomorphism `(f, a)` is
geometric exactly when `(a(Φ), Φ)` is mixed for one Frobenius lift `Φ`, arithmetic or geometric. -/
theorem LHom.isGeometric_iff_isMixed_of_isUnit_weilDegree [Algebra ℚ k] [TopologicalSpace k]
    [IsTopologicalSemiring k] {H' : _root_.CommHopfAlgCat.{u} k} {σ : WeilGroup F →* Aut H}
    {τ : WeilGroup F →* Aut H'} [Finite τ.range] {q : ℝ} {φ : LHom σ τ}
    (hφ : (φ.cocycle '' ((weilDegree F).ker : Set (WeilGroup F))).Finite) {Φ : WeilGroup F}
    (hΦ : IsUnit (weilDegree F Φ).toAdd) :
    φ.IsGeometric q ↔ LGroup.IsMixed q (φ.pointHom (inr Φ)) := by
  rw [LHom.isGeometric_def, LGroup.isGeometricHom_iff_isMixed_apply_of_isUnit_weilDegree
    (by simpa using hφ) hΦ, MonoidHom.comp_apply, MonoidHom.coe_ofClass]

/-- **Geometric admissible parameters.** The restriction to the Weil group of an admissible
parameter of a local field is geometric exactly when its value at one Frobenius lift, arithmetic or
geometric, is mixed. -/
theorem AdmissibleParameter.isGeometricHom_weil_iff [Algebra ℚ k] [TopologicalSpace k]
    {σ : WeilGroup F →* Aut H} [Finite σ.range] {q : ℝ}
    (φ : AdmissibleParameter σ (weilDegree F).ker) {Φ : WeilGroup F}
    (hΦ : IsUnit (weilDegree F Φ).toAdd) :
    LGroup.IsGeometricHom φ.weil q ↔ LGroup.IsMixed q (φ (Φ, 1)) := by
  rw [← weil_apply]
  exact LGroup.isGeometricHom_iff_isMixed_apply_of_isUnit_weilDegree
    (by simpa using φ.finite_image_left) hΦ

end TauCeti.Langlands
