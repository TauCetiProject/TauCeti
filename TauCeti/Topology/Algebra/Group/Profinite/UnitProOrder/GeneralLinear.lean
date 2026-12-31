/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.Algebra.Ring.Card
import TauCeti.Data.Nat.Cast.IsUnit
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Algebra.ValuativeRel.Nonarchimedean
import TauCeti.Topology.Instances.Matrix

/-!
# Compact open subgroups of `GL m F` of invertible pro-order

Let `F` be a nonarchimedean local field with residue field of order `q`. As soon as `q` is a unit in
a semiring `A`, the group `GL m F` has arbitrarily small compact open subgroups of pro-order
invertible in `A`. So there are Haar measures on `GL m F` with values in `A`.

The reason is that `GL m F` has a compact open subgroup that is pro-`p`, for the prime `p` dividing
`q` (`TauCeti.GeneralLinear.exists_openSubgroup_isCompact_isProP`). The finite quotients of this
subgroup and of its open subgroups have orders that are powers of `p`.

## Main results

* `TauCeti.hasCofinalUnitProOrder_generalLinearGroup`: if `q` is a unit in `A`, the compact open
  subgroups of `GL m F` of invertible pro-order in `A` form a neighbourhood basis of `1`.

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §7.
-/

public section

open Matrix Topology ValuativeRel

namespace TauCeti

variable {m : Type*} [Fintype m] [DecidableEq m] {F : Type*} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : Type*} [Semiring A]

variable (m) in
/-- **Compact open subgroups of `GL m F` of invertible pro-order.** If the order of the residue
field of `F` is a unit in `A`, then the compact open subgroups of `GL m F` of invertible pro-order
in `A` form a neighbourhood basis of `1`. -/
theorem hasCofinalUnitProOrder_generalLinearGroup (hq : IsUnit (Nat.card 𝓀[F] : A)) :
    HasCofinalUnitProOrder A (GL m F) := by
  -- A compact open subgroup that is pro-`p`, for the prime `p` dividing `q`.
  obtain ⟨U, hUc, hU⟩ := GeneralLinear.exists_openSubgroup_isCompact_isProP F m (ringChar 𝓀[F])
  have : CompactSpace U := isCompact_iff_compactSpace.1 hUc
  have : IsTopologicalGroup U := inferInstanceAs (IsTopologicalGroup U.toSubgroup)
  have : TotallyDisconnectedSpace U := inferInstanceAs (TotallyDisconnectedSpace U.toSubgroup)
  exact U.hasCofinalUnitProOrder_iff.1 <|
    (hU.hasUnitProOrder (hq.natCast_of_dvd (ringChar_dvd_natCard _))).hasCofinalUnitProOrder

end TauCeti
