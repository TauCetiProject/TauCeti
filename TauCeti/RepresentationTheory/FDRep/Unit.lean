/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.FDRep
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# The trivial representation is simple

The tensor unit of the category `FDRep k G` of finite-dimensional representations of a monoid `G`
over a field `k` is the trivial representation on `k`, which is simple because it is a line. The
theory of fusion categories asks for this as an instance.

## Main results

* `TauCeti.FDRep.simple_tensorUnit`: the tensor unit of `FDRep k G` is simple.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.FDRep

universe u v

/-- The trivial representation, the tensor unit of `FDRep k G`, is simple. -/
instance simple_tensorUnit {k : Type u} {G : Type v} [Field k] [Monoid G] :
    Simple (𝟙_ (FDRep k G)) :=
  -- The tensor unit is by definition the trivial representation on `k`.
  FDRep.simple_of_of_isIrreducible (Representation.trivial k G k)

end TauCeti.FDRep
