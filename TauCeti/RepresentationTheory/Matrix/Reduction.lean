/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Reductions of matrix representations

Let `ρ : G →* Mₙ(O)` be a representation of a monoid `G` by matrices over a commutative ring `O`.
For `a ∈ O`, `G` acts on `(O ⧸ a)ⁿ` through the matrices `ρ g`
(`TauCeti.reductionRepresentation ρ a`). When the matrices `ρ g` span `Mₙ(O)` as an `O`-module,
the translates `ρ g • e_i` of any basis vector span `(O ⧸ a)ⁿ`
(`TauCeti.span_range_smul_single_eq_top`): a matrix with a single nonzero column, the `i`-th,
sends `e_i` to any prescribed vector.

## Main definitions

* `TauCeti.reductionRepresentation ρ a`: the representation of `G` on `(O ⧸ a)ⁿ`.

## Main results

* `TauCeti.span_range_smul_single_eq_top`: the translates of a basis vector span `(O ⧸ a)ⁿ`.

## Provenance

`TauCeti.span_range_smul_single_eq_top` is adapted from leanprover-community/riemann-hypothesis
at bc0e48a9c6 (Apache 2.0; descends from lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/New/Congruences/Selmer/SelmerData.lean`, `New.Selmer.span_range_smul_single_eq_top`, where
`G` is an absolute Galois group and `O` a ring of `ℓ`-adic integers.
-/

public section

noncomputable section

open Matrix.Module Submodule

namespace TauCeti

variable {G O n : Type*} [Monoid G] [CommRing O] [Fintype n] [DecidableEq n]

variable (ρ : G →* Matrix n n O)

/-- The representation of `G` on `(O ⧸ a)ⁿ` in which `g` acts by the matrix `ρ g`. -/
def reductionRepresentation (a : O) : Representation O G (n → O ⧸ Ideal.span {a}) :=
  (Algebra.lsmul O O (n → O ⧸ Ideal.span {a})).toMonoidHom.comp ρ

/-- In `reductionRepresentation ρ a`, `g` acts by the matrix `ρ g`. -/
@[simp]
theorem reductionRepresentation_apply (a : O) (g : G) (w : n → O ⧸ Ideal.span {a}) :
    reductionRepresentation ρ a g w = ρ g • w :=
  (rfl)

variable {ρ}

/-- If the matrices `ρ g` span `Mₙ(O)`, the translates `ρ g • e_i` of a basis vector span
`(O ⧸ a)ⁿ`. -/
theorem span_range_smul_single_eq_top (hρ : span O (Set.range ρ) = ⊤) (a : O) (i : n) :
    span O (Set.range fun g : G ↦ ρ g • (Pi.single i 1 : n → O ⧸ Ideal.span {a})) = ⊤ := by
  let L : Matrix n n O →ₗ[O] (n → O ⧸ Ideal.span {a}) :=
    { toFun M := M • Pi.single i 1
      map_add' M M' := add_smul M M' _
      map_smul' r M := smul_assoc r M _ }
  have hrange : (Set.range fun g : G ↦ ρ g • (Pi.single i 1 : n → O ⧸ Ideal.span {a})) =
      L '' Set.range ρ := by
    rw [← Set.range_comp]
    simp [L, Function.comp_def]
  rw [hrange, ← Submodule.map_span, hρ, Submodule.map_top, LinearMap.range_eq_top]
  intro w
  choose w' hw' using fun j ↦ Ideal.Quotient.mk_surjective (I := Ideal.span {a}) (w j)
  refine ⟨Matrix.of fun j k ↦ if k = i then w' j else 0, funext fun j ↦ ?_⟩
  simp [L, Pi.single_apply, hw', Algebra.smul_def]

end TauCeti
