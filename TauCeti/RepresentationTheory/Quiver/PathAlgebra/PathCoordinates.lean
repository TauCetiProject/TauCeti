/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic

/-!
# Path coordinates of products

Multiplication by a path transports coefficients along concatenation. Iterate the arrow
identities of `PathAlgebra.Basic`, using vertex idempotents for paths of length zero.
-/

public section

open _root_.Quiver

namespace TauCeti.PathAlgebra

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Semiring k] {a b c : Q}

/-- Left multiplication by a path appends it to the path indexing a coefficient. -/
theorem pathAlgebraBasis_repr_ofPath_mul_comp (r : _root_.Quiver.Path b c)
    (p : _root_.Quiver.Path a b) (f : pathAlgebra k Q) :
    (pathAlgebraBasis k Q).repr (ofPath ⟨b, c, r⟩ * f) ⟨a, c, p.comp r⟩ =
      (pathAlgebraBasis k Q).repr f ⟨a, b, p⟩ := by
  classical
  induction r with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, Path.comp_nil,
      pathAlgebraBasis_repr_vertexIdempotent_mul, ite_eq_left rfl]
  | cons r e ih =>
    rw [← ofArrow_mul_ofPath, mul_assoc, Path.comp_cons,
      pathAlgebraBasis_repr_ofArrow_mul_cons, ih]

/-- Right multiplication by a path prepends it to the path indexing a coefficient. -/
theorem pathAlgebraBasis_repr_mul_ofPath_comp (l : _root_.Quiver.Path a b)
    (p : _root_.Quiver.Path b c) (f : pathAlgebra k Q) :
    (pathAlgebraBasis k Q).repr (f * ofPath ⟨a, b, l⟩) ⟨a, c, l.comp p⟩ =
      (pathAlgebraBasis k Q).repr f ⟨b, c, p⟩ := by
  classical
  induction l generalizing f with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, Path.nil_comp, pathAlgebraBasis_repr_mul_vertexIdempotent,
      ite_eq_left rfl]
  | cons l e ih =>
    rw [← ofArrow_mul_ofPath, ← mul_assoc, ← Path.comp_toPath_eq_cons, Path.comp_assoc,
      ih, pathAlgebraBasis_repr_mul_ofArrow_toPath_comp]

end TauCeti.PathAlgebra
