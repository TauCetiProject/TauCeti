/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Symmetries.Basic

/-!
# The cyclotomic anti-involution and strand blocks

The anti-involution `ω` of the cyclotomic quotient fixes every sequence idempotent, dot and
crossing, so it commutes with the placement `R^Λₙ → R^Λₘ` on the first `n ≤ m` strands. It
therefore exchanges the left and right `R^Λₙ`-module structures on `R^Λₘ`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the use of the anti-involution to pass between
  left and right modules.
-/

public section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open MulOpposite

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n m : ℕ}

/-- The cyclotomic anti-involution commutes with placement on the initial strands. -/
@[simp]
theorem unop_reverseOpEquiv_initialBlockMap (h : n ≤ m) (z : CyclotomicQuiverHeckeAlgebra P n Λ) :
    unop (reverseOpEquiv P m Λ (initialBlockMap P Λ n m h z)) =
      initialBlockMap P Λ n m h (unop (reverseOpEquiv P n Λ z)) := by
  obtain ⟨z, rfl⟩ := mkAlgHom_surjective z
  simp [QuiverHeckeAlgebra.unop_reverseOpEquiv_blockMap]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
