/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Basic
public import TauCeti.CategoryTheory.ObjectProperty.OfObjOn

/-!
# Costandard factors of finite flags

Restrict the costandards to the allowed labels, up to isomorphism. These are
the target factors for flag orthogonality in a quasihereditary order.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [LE I] (E : I → ModuleCat.{v} R)

/-- Costandards with labels in `s`, up to isomorphism. -/
abbrev costandardObjects (s : Set I) : ObjectProperty (ModuleCat.{v} R) :=
  ObjectProperty.ofObjOn (costandard E) s

end TauCeti.StratifiedAlgebras
