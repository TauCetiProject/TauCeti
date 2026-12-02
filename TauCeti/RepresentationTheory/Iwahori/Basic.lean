/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

/-!
# Basic lemmas for representations of `GL_m(K)` at pro-`p` Iwahori level

Let `K` be a field with valuation subring `A`, `m` a finite linear order, and
`I₁ ⊆ GL_m(K)` the image of the pro-`p` Iwahori subgroup `TauCeti.iwahoriOne m A`.

## Main results

* `Representation.transvectionUnit_apply_permutationGL_inv_eq`: for an `I₁`-invariant vector `x`
  and a permutation `σ : Equiv.Perm m`, `ρ (permutationGL σ⁻¹) x` is fixed by any transvection
  `x_{ab}(r)` whose parameter satisfies `A.valuation r < 1`, or `A.valuation r ≤ 1` and
  `σ a < σ b`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from `src/Lib/LocalGL/Iwahori/QuadraticRelation.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.transvectionGL_apply_permGL_inv`.
-/

public section

open Matrix

namespace Representation

variable {R K V m : Type*} [CommRing R] [Field K] [AddCommGroup V] [Module R V]
  [Fintype m] [LinearOrder m]

/-- If `x` is fixed by the pro-`p` Iwahori subgroup `I₁` for a valuation subring `A`, then
`ρ (permutationGL σ⁻¹) x` is fixed by every transvection `x_{ab}(r)` with `A.valuation r < 1`, or
with `A.valuation r ≤ 1` and `σ a < σ b`. -/
theorem transvectionUnit_apply_permutationGL_inv_eq (ρ : Representation R (GL m K) V)
    {A : ValuationSubring K} {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))).subtype))
    {σ : Equiv.Perm m} {a b : m} (hab : a ≠ b) {r : K}
    (hr : A.valuation r < 1 ∨ (A.valuation r ≤ 1 ∧ σ a < σ b)) :
    ρ (TauCeti.transvectionUnit hab r) (ρ (TauCeti.permutationGL σ⁻¹) x) =
      ρ (TauCeti.permutationGL σ⁻¹) x := by
  have hconj : TauCeti.transvectionUnit hab r * TauCeti.permutationGL σ⁻¹ =
      TauCeti.permutationGL σ⁻¹ * TauCeti.transvectionUnit (σ.injective.ne hab) r := by
    rw [← TauCeti.permutationGL_inv_mul_transvectionUnit_mul_permutationGL (A := K) σ⁻¹ hab r]
    group
  have hmem := TauCeti.transvectionUnit_mem_map_iwahoriOne (A := A) (σ.injective.ne hab) hr
  have hfix : ρ (TauCeti.transvectionUnit (σ.injective.ne hab) r) x = x := hx ⟨_, hmem⟩
  rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp, hfix]

end Representation
