/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Evaluation.DeterminantTests
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.End.Restrict
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent.DetConjLinear
import TauCeti.LinearAlgebra.Projection

/-!
# Determinants from invariant polynomial tests

Let `U` be a set of invertible matrices. Consider polynomial functions on the
general linear group that are invariant under right translation by `U` and
take the value one at the identity. We use the same degree bound for the
defining representation and for conjugation on matrices. For the ordinary
determinant it suffices that each matrix in `U` has determinant one.

Suppose that the elements of `U` are unipotent. Two conditions on the
tests control determinants on invariant subspaces.

* Suppose that every eigenvalue of right translation by `s` on these tests
  is at least one and `s` has determinant one. Then conjugation by `s` has
  determinant at least one on every subspace stable under conjugation by
  `U` and `s`.
* Suppose that a test takes the value one at `s` whenever it is an
  eigenvector for right translation by `g` and is left invariant under `U`
  on a set `K`. Then conjugation by `s` has determinant one on subspaces
  stable under conjugation by `K`, `U`, `g` and `s`. For the defining
  representation, a compatible pair of subspaces suffices.

These estimates compare volume changes under a split element on a Lie
subalgebra and on the ambient Lie algebra. The last result also applies
to inverse images of weight spaces in a quotient of an invariant flag.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §§6.3 and 8.2.
-/

public section

open Matrix Module LinearMap

namespace TauCeti.InvariantDeterminants

variable {ι k : Type*} [Fintype ι] [DecidableEq ι]

local notation "coordGL" => (fun g : GeneralLinearGroup ι k ↦ Function.uncurry g.val)

section Ring

variable [CommRing k] {U K : Set (GeneralLinearGroup ι k)}
  {g s : GeneralLinearGroup ι k}

/-- Suppose every matrix in `U` has determinant one. Then `s` has determinant
one if each normalized polynomial test invariant under `U` on both sides
takes the value one at `s` whenever it is an eigenvector for right translation
by `g`. Left invariance is only needed on `K`. -/
theorem det_eq_one
    (hfixed : ∀ {f : GeneralLinearGroup ι k → k},
      f ∈ polynomialsDegLEVia coordGL (determinantTestDegree ι) →
      (∀ x, ∀ u ∈ U, f (x * u) = f x) → f 1 = 1 →
      (∀ x ∈ K, ∀ u ∈ U, f (u * x) = f x) →
      (∃ r : k, ∀ x, f (x * g) = r * f x) → f s = 1)
    (hd : ∀ u ∈ U, u.val.det = 1) : s.val.det = 1 := by
  refine hfixed det_mem_polynomialsDegLEVia_entries ?_ Matrix.det_one ?_
    ⟨g.val.det, fun x ↦ by rw [Units.val_mul, Matrix.det_mul, mul_comm]⟩
  · intro x u hu
    rw [Units.val_mul, Matrix.det_mul, hd u hu, mul_one]
  · intro x _ u hu
    rw [Units.val_mul, Matrix.det_mul, hd u hu, one_mul]

end Ring

variable [Field k] {U K : Set (GeneralLinearGroup ι k)} {g s : GeneralLinearGroup ι k}

/-- Suppose every matrix in `U` is unipotent and `s` has determinant one.
Assume that each eigenvalue of right translation by `s` on the normalized polynomial
tests invariant under right translation by `U` is at least one. Then conjugation by `s`
has determinant at least one on every subspace stable under conjugation by `U` and `s`. -/
theorem one_le_det_restrict_conjLinear [LE k] {D : Submodule k (Matrix ι ι k)}
    (hbound : ∀ {f : GeneralLinearGroup ι k → k},
      f ∈ polynomialsDegLEVia coordGL (determinantTestDegree ι) →
      (∀ x, ∀ u ∈ U, f (x * u) = f x) → f 1 = 1 →
      ∀ r : k, (∀ x, f (x * s) = r * f x) → 1 ≤ r)
    (hd : s.val.det = 1) (hn : ∀ u ∈ U, IsNilpotent (u.val - 1))
    (hu : ∀ u ∈ U, ∀ v ∈ D, Units.conjLinear k u v ∈ D)
    (hs : ∀ v ∈ D, Units.conjLinear k s v ∈ D) :
    1 ≤ LinearMap.det ((Units.conjLinear k s).restrict hs) := by
  obtain ⟨π, hπ⟩ := D.subtype.exists_leftInverse_of_injective D.ker_subtype
  refine hbound (blockDet_detConjLinear_mem_polynomialsDegLEVia π)
    (fun x u h ↦ π.blockDet_detConjLinear_mul_of_isNilpotent_sub_one x (hn u h) (hu u h))
    (by rw [map_one, blockDet_one π hπ]) _ (fun x ↦ ?_)
  rw [map_mul, detConjLinear_eq_conjLinear_of_det_eq_one hd, End.mul_eq_comp,
    blockDet_comp _ _ hs]

variable
  (hfixed : ∀ {f : GeneralLinearGroup ι k → k},
    f ∈ polynomialsDegLEVia (fun a : GeneralLinearGroup ι k ↦ Function.uncurry a.val)
      (determinantTestDegree ι) →
    (∀ x, ∀ u ∈ U, f (x * u) = f x) → f 1 = 1 →
    (∀ x ∈ K, ∀ u ∈ U, f (u * x) = f x) →
    (∃ r : k, ∀ x, f (x * g) = r * f x) → f s = 1)
  (hn : ∀ u ∈ U, IsNilpotent (u.val - 1))

include hfixed hn

/-- Suppose every matrix in `U` is unipotent.
If `K`, `U`, `g` and `s` preserve a subspace under conjugation, the
two-sided test condition gives determinant one for conjugation by `s`
on that subspace. -/
theorem det_restrict_conjLinear_eq_one {D : Submodule k (Matrix ι ι k)}
    (hu : ∀ u ∈ U, ∀ v ∈ D, Units.conjLinear k u v ∈ D)
    (hg : ∀ v ∈ D, Units.conjLinear k g v ∈ D)
    (hs : ∀ v ∈ D, Units.conjLinear k s v ∈ D)
    (hk : ∀ x ∈ K, ∀ v ∈ D, Units.conjLinear k x v ∈ D) :
    LinearMap.det ((Units.conjLinear k s).restrict hs) = 1 := by
  obtain ⟨π, hπ⟩ := D.subtype.exists_leftInverse_of_injective D.ker_subtype
  have hg' (v) (hv : v ∈ D) := detConjLinear_mem_iff.mpr (hg v hv)
  have hd : s.val.det = 1 := det_eq_one (g := g) (K := K) hfixed
    (fun u h ↦ Matrix.det_eq_one_of_isNilpotent_sub_one (hn u h))
  rw [← blockDet_restrict π hπ, ← detConjLinear_eq_conjLinear_of_det_eq_one hd]
  refine hfixed (blockDet_detConjLinear_mem_polynomialsDegLEVia π)
    (fun x u h ↦ π.blockDet_detConjLinear_mul_of_isNilpotent_sub_one x (hn u h) (hu u h))
    (by rw [map_one, blockDet_one π hπ]) ?_
    ⟨LinearMap.det ((detConjLinear g).restrict hg'), fun x ↦ ?_⟩
  · intro x hxm u hum
    have hu' (v) (hv : v ∈ D) := detConjLinear_mem_iff.mpr (hu u hum v hv)
    have hx' (v) (hv : v ∈ D) := detConjLinear_mem_iff.mpr (hk x hxm v hv)
    simpa only [map_mul, one_mul,
      det_restrict_detConjLinear_eq_one_of_isNilpotent_sub_one (hn u hum) hu'] using
      blockDet_mul_mul_of_mapsTo π 1 hu' hx'
  · rw [map_mul, End.mul_eq_comp]
    exact blockDet_comp π _ hg'

/-- Suppose every matrix in `U` is unipotent.
Let `U` preserve both `D` and `Z`, and let `g` and `s` preserve `D`.
If each matrix in `K` sends `D` into `D ⊔ Z` and preserves `D ⊓ Z`, then
the two-sided condition on tests gives determinant one for `s` on `D`. -/
theorem det_restrict_toLin'_eq_one {D Z : Submodule k (ι → k)}
    (ht : ∀ x ∈ K, ∀ v ∈ D ⊓ Z, x.val *ᵥ v ∈ D ⊓ Z)
    (hx : ∀ x ∈ K, ∀ v ∈ D, x.val *ᵥ v ∈ D ⊔ Z)
    (hu : ∀ u ∈ U, ∀ v ∈ D, u.val *ᵥ v ∈ D)
    (hz : ∀ u ∈ U, ∀ v ∈ Z, u.val *ᵥ v ∈ Z)
    (hg : ∀ v ∈ D, g.val *ᵥ v ∈ D)
    (hs : ∀ v ∈ D, Matrix.toLin' s.val v ∈ D) :
    LinearMap.det ((Matrix.toLin' s.val).restrict hs) = 1 := by
  obtain ⟨π, hπ, hp⟩ := D.exists_retraction_preserving Z
  simp only [← Matrix.mulVecLin_apply] at ht hx hu hz hg
  have hd (u) (hum : u ∈ U) :
      LinearMap.det (u.val.mulVecLin.restrict (hu u hum)) = 1 := by
    have h := (LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff ι k u).2 (hn u hum)
    rw [LinearMap.GeneralLinearGroup.isUnipotent_def, Matrix.GeneralLinearGroup.coe_toLin] at h
    exact LinearMap.det_eq_one_of_isNilpotent_sub_one
      (Module.End.isNilpotent_restrict_sub_one (hu u hum) h)
  rw [← blockDet_restrict π hπ]
  refine hfixed (blockDet_toLin'_mem_polynomialsDegLEVia π) ?_ ?_ ?_
    ⟨LinearMap.det (g.val.mulVecLin.restrict hg), fun x ↦ ?_⟩
  · intro x u hum
    simp only [Units.val_mul, Matrix.toLin'_apply', Matrix.mulVecLin_mul]
    rw [blockDet_comp _ _ (hu _ hum), hd u hum, one_mul]
  · rw [Units.val_one, Matrix.toLin'_apply', Matrix.mulVecLin_one, ← Module.End.one_eq_id]
    exact blockDet_one π hπ
  · intro x hxm u hum
    let := Module.Free.of_divisionRing k (Z.comap D.subtype)
    let := Module.Free.of_divisionRing k (D ⧸ Z.comap D.subtype)
    simp only [Units.val_mul, Matrix.toLin'_apply', Matrix.mulVecLin_mul]
    rw [blockDet_comp_left_of_mapsTo_sup (D := D) (Z := Z)
      (A := u.val.mulVecLin) (B := x.val.mulVecLin) π hp
      (hu u hum) (hz u hum) (hx x hxm) (ht x hxm), hd u hum, one_mul]
  · simp only [Units.val_mul, Matrix.toLin'_apply', Matrix.mulVecLin_mul]
    exact blockDet_comp π _ hg

end TauCeti.InvariantDeterminants
