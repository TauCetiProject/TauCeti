/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.MulBy
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group
import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality
import TauCeti.Topology.Algebra.PointTopology.Scheme.Surjective

/-!
# Multiplication by an integer on the points of an abelian scheme

Multiplication by an integer `n` on an abelian scheme `A` over `Spec k`
(`TauCeti.AlgebraicGeometry.AbelianScheme.mulBy`) is the `n`-th power of the identity for the group
law on morphisms into `A`, so it sends an `R`-point of `A` to its `n`-th power in the group of
points (`TauCeti.SchemePointTopology.map_zpow_left`). Over an algebraically closed field `K`, a
surjective morphism locally of finite type is surjective on `K`-points
(`TauCeti.SchemePointTopology.map_surjective_of_surjective`), so every `K`-point of `A` is an
`n`-th power whenever `[n]` is surjective, in particular whenever `n ≠ 0`, in every
characteristic (`TauCeti.AlgebraicGeometry.AbelianScheme.surjective_mulBy_left`). No topology on
the points is used.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.map_mulBy_left`: multiplication by `n` sends a point
  to its `n`-th power.
* `TauCeti.AlgebraicGeometry.AbelianScheme.surjective_zpow_points`: the points of an abelian
  scheme over an algebraically closed field are divisible by every `n` for which `[n]` is
  surjective.
* `TauCeti.AlgebraicGeometry.AbelianScheme.surjective_pow_points`: they are divisible by every
  nonzero natural number `n`, in every characteristic.
* `TauCeti.AlgebraicGeometry.AbelianScheme.one_val_closedPoint`: over a field, the unit of the
  group of points is supported at the zero point.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

/-- **Multiplication by `n` on points.** The morphism `[n]` of an abelian scheme `A` over
`Spec k` sends an `R`-point of `A` to its `n`-th power. -/
@[simp]
theorem map_mulBy_left {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (A : AbelianScheme (Spec (.of k))) (n : ℤ) (x : Points (R := R) A.toOver.hom) :
    map (A.mulBy n).left (Over.w _) x = x ^ n := by
  simp only [mulBy_eq_zpow, map_zpow_left, Over.id_left, map_id]

/-- **Points over an algebraically closed field are divisible where `[n]` is surjective.** If `K`
is algebraically closed and multiplication by the integer `n` on an abelian scheme `A` over
`Spec K` is surjective, every `K`-point of `A` is an `n`-th power. -/
theorem surjective_zpow_points {K : Type u} [Field K] [IsAlgClosed K]
    (A : AbelianScheme (Spec (.of K))) (n : ℤ) [Surjective (A.mulBy n).left] :
    Function.Surjective fun x : Points (R := K) A.toOver.hom ↦ x ^ n := by
  have h : (fun x : Points (R := K) A.toOver.hom ↦ x ^ n) = map (A.mulBy n).left (Over.w _) :=
    funext fun x ↦ (map_mulBy_left A n x).symm
  rw [h]
  exact map_surjective_of_surjective _ _

/-- **Points over an algebraically closed field are divisible.** If `K` is algebraically closed
and the natural number `n` is nonzero, every `K`-point of an abelian scheme over `Spec K` is an
`n`-th power, in every characteristic. -/
theorem surjective_pow_points {K : Type u} [Field K] [IsAlgClosed K]
    (A : AbelianScheme (Spec (.of K))) {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective fun x : Points (R := K) A.toOver.hom ↦ x ^ n := by
  have := surjective_mulBy_left (A := A) (n := n) (.inl (Int.natCast_ne_zero.mpr hn))
  simpa using A.surjective_zpow_points (n : ℤ)

/-- The unit of the group of points of an abelian scheme over `Spec K` is supported at the zero
point of its abelian variety. -/
theorem one_val_closedPoint {K : Type u} [Field K] (A : AbelianScheme (Spec (.of K))) :
    (1 : Points (R := K) A.toOver.hom).val (IsLocalRing.closedPoint K) =
      A.toAbelianVariety.zeroPoint := by
  have h : (1 : Points (R := K) A.toOver.hom).val = A.toAbelianVariety.zeroSection := by
    rw [one_val, Spec.algebraMap_self]
    -- `zeroSection` is `η[A.toOver].left` once the adapter `toAbelianVariety` is unfolded, which
    -- `rw` does not do.
    exact Category.id_comp _
  exact (congrArg (fun s : Spec (.of K) ⟶ A.toOver.left ↦ s (IsLocalRing.closedPoint K)) h).trans
    A.toAbelianVariety.zeroPoint_def.symm

end TauCeti.AlgebraicGeometry.AbelianScheme
