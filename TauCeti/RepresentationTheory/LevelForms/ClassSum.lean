/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker
public import TauCeti.RepresentationTheory.LevelForms.Basic

/-!
# Gram matrices for unweighted class sums

Evaluate a level form at the chosen double coset representatives and record each value in
coefficient coordinates. If `Q` represents the coefficient pairing over an `RCLike` field,
the unweighted class sum is the conjugated coordinate dot product with Gram matrix
`1 ⊗ₖ Q`, with one copy of `Q` per class. This identity does not require `Q` to be
positive definite.
At a free level every stabilizer has order one, so no stabilizer weights enter the product.

The construction follows `New.LevelPlaces.LevelForm.valueCoord`, `valueMetric` and
`inner_eq_valueCoord` in `grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`.
-/

public section

open Matrix
open scoped ComplexOrder InnerProductSpace Kronecker

namespace Representation

variable {G : Type*} [Group G] {J : Subgroup G} {ι : Type*}

section Coordinates

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The coordinates of a level form are the coefficient coordinates of its values at the
chosen points, indexed by the class and the coefficient index. -/
def levelFormsValueCoord (ρ : Representation R Jᵐᵒᵖ M) (Γ : Subgroup G)
    (c : DoubleCoset.Quotient (Γ : Set G) J → G) (e : M →ₗ[R] (ι → R)) :
    ρ.levelForms Γ →ₗ[R] (DoubleCoset.Quotient (Γ : Set G) J × ι → R) :=
  LinearMap.pi fun i ↦
    (LinearMap.proj i.2).comp (e.comp ((LinearMap.proj (c i.1)).comp (ρ.levelForms Γ).subtype))

/-- The coordinate in position `(q, j)` is the `j`th coefficient of the value at `c q`. -/
@[simp] theorem levelFormsValueCoord_apply (ρ : Representation R Jᵐᵒᵖ M) (Γ : Subgroup G)
    (c : DoubleCoset.Quotient (Γ : Set G) J → G) (e : M →ₗ[R] (ι → R))
    (f : ρ.levelForms Γ) (q : DoubleCoset.Quotient (Γ : Set G) J) (j : ι) :
    ρ.levelFormsValueCoord Γ c e f (q, j) = e ((f : G → M) (c q)) j := (rfl)

end Coordinates

/-- The unweighted class sum has the Gram matrix obtained by repeating the coefficient
Gram matrix once per class. This identity does not require the coefficient Gram matrix to
be positive definite on the entire coordinate space. -/
theorem levelForms_classSum_eq_dotProduct {𝕜 M : Type*} [RCLike 𝕜] [SeminormedAddCommGroup M]
    [InnerProductSpace 𝕜 M] (ρ : Representation 𝕜 Jᵐᵒᵖ M) (Γ : Subgroup G)
    [Fintype (DoubleCoset.Quotient (Γ : Set G) J)]
    [DecidableEq (DoubleCoset.Quotient (Γ : Set G) J)] [Fintype ι]
    (c : DoubleCoset.Quotient (Γ : Set G) J → G) (e : M →ₗ[𝕜] (ι → 𝕜))
    (Q : Matrix ι ι 𝕜)
    (hinner : ∀ x y : M, ⟪x, y⟫_𝕜 = star (e x) ⬝ᵥ (Q *ᵥ e y)) (f g : ρ.levelForms Γ) :
    let C := DoubleCoset.Quotient (Γ : Set G) J
    let coord := ρ.levelFormsValueCoord Γ c e
    ∑ q, ⟪(f : G → M) (c q), (g : G → M) (c q)⟫_𝕜 =
      star (coord f) ⬝ᵥ (((1 : Matrix C C 𝕜) ⊗ₖ Q) *ᵥ coord g) := by
  dsimp only
  rw [Matrix.star_dotProduct_one_kronecker_mulVec]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simpa only [levelFormsValueCoord_apply] using hinner ((f : G → M) (c q)) ((g : G → M) (c q))

end Representation
