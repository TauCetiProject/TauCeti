/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.RepresentationTheory.LevelForms.Basic
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Rational Gram matrices for class-sum pairings

Evaluate a level form at the chosen double coset representatives and record each value in
coefficient coordinates. An injective coefficient map makes these coordinates determine the form.
If a rational matrix `Q` represents the coefficient pairing, its unweighted sum has one copy of
that matrix in each diagonal block. At a free level with an inner-product-preserving
coefficient action, the class sum of inner products equals `star x ⬝ᵥ (A *ᵥ y)` for the two
value-coordinate vectors `x`, `y` and the complex realization `A` of `1 ⊗ₖ Q`.

The construction follows `New.LevelPlaces.LevelForm.valueCoord`, `valueMetric` and
`inner_eq_valueCoord` in `grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`.
-/

public section

open Matrix MulOpposite
open TauCeti (doubleCosetClassSum doubleCosetClassSum_eq_finsum mackeySubgroup)
open scoped InnerProductSpace Kronecker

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

/-- With injective coefficient coordinates, evaluating at one representative of each double
coset determines the level form. -/
theorem levelFormsValueCoord_injective (ρ : Representation R Jᵐᵒᵖ M) (Γ : Subgroup G)
    (c : DoubleCoset.Quotient (Γ : Set G) J → G) (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
    (e : M →ₗ[R] (ι → R)) (he : Function.Injective e) :
    Function.Injective (ρ.levelFormsValueCoord Γ c e) := by
  intro f g h
  apply levelForms_ext c hc
  intro q
  apply he
  funext j
  simpa only [levelFormsValueCoord_apply] using congrFun h (q, j)

end Coordinates

/-- Summing the inner products at the chosen points amounts to pairing value-coordinate
vectors against the repeated Gram matrix. The matrix need not be positive definite. -/
theorem levelForms_sum_inner_eq_star_levelFormsValueCoord_dotProduct_mulVec
    {M : Type*} [SeminormedAddCommGroup M]
    [InnerProductSpace ℂ M] (ρ : Representation ℂ Jᵐᵒᵖ M) (Γ : Subgroup G)
    [Fintype (DoubleCoset.Quotient (Γ : Set G) J)]
    [DecidableEq (DoubleCoset.Quotient (Γ : Set G) J)] [Fintype ι]
    (c : DoubleCoset.Quotient (Γ : Set G) J → G) (e : M →ₗ[ℂ] (ι → ℂ))
    (Q : Matrix ι ι ℚ)
    (hinner : ∀ x y : M, ⟪x, y⟫_ℂ = star (e x) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ e y))
    (f g : ρ.levelForms Γ) :
    let C := DoubleCoset.Quotient (Γ : Set G) J
    let A := ((1 : Matrix C C ℚ) ⊗ₖ Q).map (algebraMap ℚ ℂ)
    let coord := ρ.levelFormsValueCoord Γ c e
    ∑ q, ⟪(f : G → M) (c q), (g : G → M) (c q)⟫_ℂ = star (coord f) ⬝ᵥ (A *ᵥ coord g) := by
  dsimp only
  rw [Matrix.map_kronecker, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.dotProduct_one_kronecker_mulVec]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hstar : (fun j ↦ star (ρ.levelFormsValueCoord Γ c e f) (q, j)) =
      star (e ((f : G → M) (c q))) := by
    funext j
    simp only [Pi.star_apply, levelFormsValueCoord_apply]
  simpa only [hstar, levelFormsValueCoord_apply] using
    hinner ((f : G → M) (c q)) ((g : G → M) (c q))

/-- At a free level with a unitary coefficient action the class-sum pairing is the unweighted
sum of the coefficient inner products at any system of representatives. -/
theorem doubleCosetClassSum_inner_eq_sum_inner
    {M : Type*} [SeminormedAddCommGroup M] [InnerProductSpace ℂ M]
    (ρ : Representation ℂ Jᵐᵒᵖ M) (Γ : Subgroup G)
    [Fintype (DoubleCoset.Quotient (Γ : Set G) J)]
    (c : DoubleCoset.Quotient (Γ : Set G) J → G) (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
    (hfree : ∀ q, Nat.card (mackeySubgroup (c q) J Γ) = 1)
    (hρ : ∀ u x y, ⟪ρ (op u) x, ρ (op u) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (f g : ρ.levelForms Γ) :
    doubleCosetClassSum Γ J (fun a ↦ ⟪(f : G → M) a, (g : G → M) a⟫_ℂ) =
      ∑ q, ⟪(f : G → M) (c q), (g : G → M) (c q)⟫_ℂ := by
  have hleft (γ : G) (hγ : γ ∈ Γ) (a : G) :
      ⟪(f : G → M) (γ * a), (g : G → M) (γ * a)⟫_ℂ = ⟪(f : G → M) a, (g : G → M) a⟫_ℂ := by
    rw [levelForms_apply_mul_left f hγ, levelForms_apply_mul_left g hγ]
  have hright (u : G) (hu : u ∈ J) (a : G) :
      ⟪(f : G → M) (a * u), (g : G → M) (a * u)⟫_ℂ = ⟪(f : G → M) a, (g : G → M) a⟫_ℂ := by
    rw [levelForms_apply_mul_right f ⟨u, hu⟩, levelForms_apply_mul_right g ⟨u, hu⟩, hρ]
  rw [doubleCosetClassSum_eq_finsum hleft hright c hc, finsum_eq_sum_of_fintype]
  simp only [hfree, Nat.cast_one, inv_one, one_smul]

/-- At a level with trivial stabilizers and an inner-product-preserving coefficient action,
the class sum of inner products is independent of the choice of representatives. If `Q` represents
the coefficient inner product in the coordinates `e`, the class sum pairs the value coordinates
using one copy of `Q`, cast to `ℂ`, per class. -/
theorem doubleCosetClassSum_inner_eq_star_levelFormsValueCoord_dotProduct_mulVec
    {M : Type*} [SeminormedAddCommGroup M] [InnerProductSpace ℂ M]
    (ρ : Representation ℂ Jᵐᵒᵖ M) (Γ : Subgroup G)
    [Fintype (DoubleCoset.Quotient (Γ : Set G) J)]
    [DecidableEq (DoubleCoset.Quotient (Γ : Set G) J)] [Fintype ι]
    (c : DoubleCoset.Quotient (Γ : Set G) J → G) (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
    (hfree : ∀ q, Nat.card (mackeySubgroup (c q) J Γ) = 1)
    (hρ : ∀ u x y, ⟪ρ (op u) x, ρ (op u) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (e : M →ₗ[ℂ] (ι → ℂ)) (Q : Matrix ι ι ℚ)
    (hinner : ∀ x y : M, ⟪x, y⟫_ℂ = star (e x) ⬝ᵥ (Q.map (algebraMap ℚ ℂ) *ᵥ e y))
    (f g : ρ.levelForms Γ) :
    let C := DoubleCoset.Quotient (Γ : Set G) J
    let A := ((1 : Matrix C C ℚ) ⊗ₖ Q).map (algebraMap ℚ ℂ)
    let coord := ρ.levelFormsValueCoord Γ c e
    doubleCosetClassSum Γ J (fun a ↦ ⟪(f : G → M) a, (g : G → M) a⟫_ℂ) =
      star (coord f) ⬝ᵥ (A *ᵥ coord g) := by
  dsimp only
  rw [ρ.doubleCosetClassSum_inner_eq_sum_inner Γ c hc hfree hρ]
  exact ρ.levelForms_sum_inner_eq_star_levelFormsValueCoord_dotProduct_mulVec Γ c e Q hinner f g

end Representation
