/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Isotopies of linearly ordered spaces

A homotopy between maps of linearly ordered spaces with the order topology whose slices are
strictly increasing and onto is an isotopy: a strictly increasing map with order-connected range
is an embedding (`StrictMono.isEmbedding_of_ordConnected`).

## Main definitions

* `TauCeti.Isotopy.ofStrictMono`: a homotopy of linearly ordered spaces with strictly increasing,
  onto slices, as an isotopy.
-/

public section

open Set unitInterval

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [LinearOrder X] [OrderTopology X]
  [TopologicalSpace Y] [LinearOrder Y] [OrderTopology Y]

/-- A homotopy between maps of linearly ordered spaces whose slices are strictly increasing and
onto is an isotopy: each slice is strictly increasing with order-connected range, hence an
embedding. -/
def Isotopy.ofStrictMono {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁)
    (hmono : ∀ t, StrictMono fun x ↦ H (t, x))
    (hsurj : ∀ t, Function.Surjective fun x ↦ H (t, x)) : Isotopy f₀ f₁ where
  toHomotopy := H
  prop' t := (hmono t).isEmbedding_of_ordConnected
    (by rw [(hsurj t).range_eq]; exact ordConnected_univ)

@[simp]
theorem Isotopy.ofStrictMono_apply {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁)
    (hmono : ∀ t, StrictMono fun x ↦ H (t, x))
    (hsurj : ∀ t, Function.Surjective fun x ↦ H (t, x)) (p : I × X) :
    Isotopy.ofStrictMono H hmono hsurj p = H p :=
  (rfl)

end TauCeti
