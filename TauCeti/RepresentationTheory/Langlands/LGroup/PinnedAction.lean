/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Faithful
public import TauCeti.RepresentationTheory.Langlands.LGroup.Semisimple
import TauCeti.GroupTheory.SemidirectProduct

/-!
# L-groups of pinned actions

Let `W` act on a pinned group `H` by a lift of a based action `a : W → Aut(Ψ, Δ)`, as in the
definition of the L-group of a reductive group. The general results on `H(A) ⋊ W` have conditions on
the action of `W` on `H`. This file states them in terms of `a`, that is, in terms of root data:

* the L-group is a topological group if `a` has open kernel;
* `(1, w)` commutes with `H(A)` exactly when `a w = 1`, if the unit group of `A` has exponent zero;
* `(1, w)` is semisimple over a field exactly when the order of `a w` is not zero in the field.

The last statement shows where the characteristic of the coefficients enters. In characteristic `ℓ`,
an element `w` which acts on the root datum with order divisible by `ℓ` gives an element `(1, w)`
which is not semisimple.

## Main results

* `TauCeti.Langlands.LGroup.isTopologicalGroup_of_pinnedAction`
* `TauCeti.Langlands.LGroup.forall_commute_inl_inr_iff_of_pinnedAction`
* `TauCeti.Langlands.LGroup.isSemisimple_inr_iff_of_pinnedAction`

## References

* A. Borel, *Automorphic L-functions*, §§2 and 8.
* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.1.
-/

public section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat
open TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti.Langlands.LGroup

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {R : Type u} [CommRing R] [IsDomain R]
  [CharZero R] {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] [Algebra.Smooth R H]
  {r : ℕ} {P : RootDatum ι X Y} {b : P.Base} {p : Pinning R H r}
  {M : p.torus.RootModel p.borel b} {W : Type*} [Group W] {a : W →* b.basedAut}
  (L : M.PinnedAction a)

include L

/-- **The L-group of a pinned action is a topological group** if the based action which it lifts
has open kernel. -/
theorem isTopologicalGroup_of_pinnedAction [TopologicalSpace W] [IsTopologicalGroup W]
    (ha : IsOpen (a.ker : Set W)) (A : Type*) [CommRing A] [Algebra R A] [TopologicalSpace A]
    [IsTopologicalSemiring A] : IsTopologicalGroup (LGroup L.coordinate A) :=
  isTopologicalGroup (by rwa [L.ker_coordinate]) A

/-- **The element `(1, w)` commutes with all points of the pinned group exactly when `w` acts
trivially on the based root datum**, for points in a ring whose unit group has exponent zero. This
holds for a domain with infinitely many units (`Units.exponent_eq_zero_iff_infinite`) and for a
nonzero algebra over an infinite field, whose unit group contains that of the field
(`Monoid.exponent_dvd_of_monoidHom`). -/
theorem forall_commute_inl_inr_iff_of_pinnedAction {A : Type*} [CommRing A]
    (hA : Monoid.exponent Aˣ = 0) [Algebra R A] {w : W} :
    (∀ g, Commute (inl g : LGroup L.coordinate A) (inr w)) ↔ a w = 1 := by
  simp_rw [commute_inr_iff, left_inl, right_inl, Commute.one_left, and_true]
  rw [← L.pointsAction_coordinate_apply_eq_one_iff hA, MulEquiv.ext_iff]
  simp only [MulAut.one_apply]

/-- **The element `(1, w)` is semisimple exactly when the order of `w` on the based root datum is
not zero in the field.** -/
theorem isSemisimple_inr_iff_of_pinnedAction {E : Type u} [Field E] [Algebra R E]
    [Finite a.range] {K : Type u} [Field K] [Algebra E K] (w : W) :
    IsSemisimple (inr w : LGroup (baseChangeAction E L.coordinate) K) ↔
      (orderOf (a w) : K) ≠ 0 := by
  rw [isSemisimple_inr_iff, L.orderOf_baseChangeAction_coordinate_apply]

end TauCeti.Langlands.LGroup
