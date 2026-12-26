/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Smallness of initial segments of the ordinals

The ordinals below a given ordinal form a small type. Mathlib has this for the set `Set.Iio a` as
`Ordinal.small_Iio`; this file provides it for the subtype `{b // b < a}`, the form in which it
says that the order of the ordinals is a set-like relation.

## Main declarations

* `Ordinal.small_subtype_lt`: the type of the ordinals below a given ordinal is small.
-/

public section

universe u

namespace Ordinal

/-- The order of the ordinals is set-like: the ordinals below a given one form a small type. -/
instance small_subtype_lt (a : Ordinal.{u}) : Small.{u} {b // b < a} :=
  inferInstanceAs (Small.{u} (Set.Iio a))

end Ordinal
