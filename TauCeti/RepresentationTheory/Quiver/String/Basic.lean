/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic
public import TauCeti.Combinatorics.Quiver.Path.Factor
import TauCeti.Combinatorics.Quiver.Prefunctor

/-!
# Finite strings of a bound quiver

A word is a path in the doubled quiver, in traversal order. The endpoints are part of
its type. A string has no adjacent cancellation and no nonempty direct or inverse
factor killed by the ideal. Testing whole factors matters for nonquadratic relations.

The predicate makes sense for arbitrary ideals. Ignoring length-zero tests includes
one trivial string per vertex even before assuming admissibility.

## References

* M. C. R. Butler and C. M. Ringel, *Auslander–Reiten sequences with few middle terms
  and applications to string algebras*, §3.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver
open _root_.Quiver.Path (IsInfix isInfix_comp_left isInfix_comp_right)

universe u v w

variable {k : Type w} [Semiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- A finite string avoids backtracking and the zero paths in either orientation. -/
structure IsString (I : Ideal (pathAlgebra k Q)) {a b : Symmetrify Q} (w : Path a b) : Prop where
  /-- No arrow is immediately followed by its formal inverse. -/
  reduced : ∀ {i j : Symmetrify Q} (e : i ⟶ j), ¬ IsInfix (e.toPath.cons (reverse e)) w
  /-- Direct factors survive. -/
  direct : ∀ {i j : Q} (p : Path i j), p.length ≠ 0 →
    IsInfix (Symmetrify.of.mapPath p) w → (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∉ I
  /-- Inverses of reversed factors survive. -/
  inverse : ∀ {i j : Q} (p : Path i j), p.length ≠ 0 →
    IsInfix (Symmetrify.of.mapPath p).reverse w → (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∉ I

namespace IsString

variable {I J : Ideal (pathAlgebra k Q)} {a b c d : Symmetrify Q} {p : Path a b}

/-- Every vertex supports a trivial string. -/
@[simp]
theorem nil (I : Ideal (pathAlgebra k Q)) (a : Symmetrify Q) :
    IsString I (Path.nil : Path a a) where
  reduced e h := by simpa using h.length_le
  direct p hp h := absurd (by simpa using h.length_le) hp
  inverse p hp h := absurd (by simpa using h.length_le) hp

/-- Removing relations preserves strings. -/
theorem of_le (h : IsString I p) (hle : J ≤ I) : IsString J p where
  reduced := h.reduced
  direct q hn hf hq := h.direct q hn hf (hle hq)
  inverse q hn hf hq := h.inverse q hn hf (hle hq)

/-- Every contiguous factor of a string is a string. -/
theorem factor (h : IsString I p) {q : Path c d} (hf : IsInfix q p) : IsString I q where
  reduced e he := h.reduced e (he.trans hf)
  direct r hn hr := h.direct r hn (hr.trans hf)
  inverse r hn hr := h.inverse r hn (hr.trans hf)

/-- Restrict a string to a prefix. -/
theorem «prefix» {q : Path b c} (h : IsString I (p.comp q)) : IsString I p :=
  h.factor (isInfix_comp_right p q)

/-- Restrict a string to a suffix. -/
theorem suffix {q : Path b c} (h : IsString I (p.comp q)) : IsString I q :=
  h.factor (isInfix_comp_left p q)

/-- Formal inversion preserves strings. -/
theorem reverse (h : IsString I p) : IsString I p.reverse where
  reduced e he := by
    have hr := he.reverse
    rw [Path.reverse_reverse, Path.reverse, reverse_reverse, Path.reverse_toPath] at hr
    exact h.reduced e hr
  direct q hn hq := h.inverse q hn (by simpa only [Path.reverse_reverse] using hq.reverse)
  inverse q hn hq := h.direct q hn (by simpa only [Path.reverse_reverse] using hq.reverse)

/-- Either orientation gives the same string test. -/
@[simp]
theorem reverse_iff : IsString I p.reverse ↔ IsString I p :=
  ⟨fun h => by simpa only [Path.reverse_reverse] using h.reverse, reverse⟩

end IsString

end TauCeti.PathAlgebra
