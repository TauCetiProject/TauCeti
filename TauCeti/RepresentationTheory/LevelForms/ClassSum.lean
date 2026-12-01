/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.RepresentationTheory.LevelForms.InnerProduct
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

namespace TauCeti

/-- If the coefficient pairing is given by `Q` at each class, the sum is given by
one copy of `Q` per class, with coordinates indexed by pairs of class and coefficient. -/
theorem sum_inner_eq_blockGram {C ι 𝕜 M : Type*} [Fintype C] [DecidableEq C] [Fintype ι]
    [NonAssocSemiring 𝕜] [Star 𝕜] [Inner 𝕜 M] (e : M → ι → 𝕜) (Q : Matrix ι ι 𝕜)
    (x y : C → M) (hinner : ∀ q, ⟪x q, y q⟫_𝕜 = star (e (x q)) ⬝ᵥ (Q *ᵥ e (y q))) :
    ∑ q, ⟪x q, y q⟫_𝕜 = star (fun p : C × ι ↦ e (x p.1) p.2) ⬝ᵥ
      (((1 : Matrix C C 𝕜) ⊗ₖ Q) *ᵥ fun p ↦ e (y p.1) p.2) := by
  rw [Matrix.dotProduct_one_kronecker_mulVec]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Pi.star_apply]
  rw [← show star (e (x q)) = (fun j ↦ star (e (x q) j)) from funext (Pi.star_apply _)]
  exact hinner q

end TauCeti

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

section ClassCoordinates

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The coefficient coordinates of the components of an `L²` product of fixed value spaces. -/
noncomputable def levelFormsClassCoord (ρ : Representation R Jᵐᵒᵖ M) (Γ : Subgroup G)
    (c : DoubleCoset.Quotient (Γ : Set G) J → G) (e : M →ₗ[R] (ι → R)) :
    ρ.LevelFormsPiLp Γ c →ₗ[R] (DoubleCoset.Quotient (Γ : Set G) J × ι → R) :=
  let E := (q : DoubleCoset.Quotient (Γ : Set G) J) → ↥(ρ.levelFormsFixedSpace Γ (c q))
  LinearMap.pi (fun p ↦ LinearMap.proj p.2 ∘ₗ e ∘ₗ
    (ρ.levelFormsFixedSpace Γ (c p.1)).subtype ∘ₗ (LinearMap.proj p.1 : E →ₗ[R] _)) ∘ₗ
    (WithLp.linearEquiv 2 R E).toLinearMap

/-- A class coordinate is the corresponding coefficient of the value at that class. -/
@[simp] theorem levelFormsClassCoord_apply (ρ : Representation R Jᵐᵒᵖ M) (Γ : Subgroup G)
    (c : DoubleCoset.Quotient (Γ : Set G) J → G) (e : M →ₗ[R] (ι → R))
    (x : ρ.LevelFormsPiLp Γ c) (p : DoubleCoset.Quotient (Γ : Set G) J × ι) :
    ρ.levelFormsClassCoord Γ c e x p = e (x p.1 : M) p.2 := (rfl)

end ClassCoordinates

/-- The Gram pairing on the `L²` product is given by the repeated coefficient Gram matrix.
The coefficient Gram identity is needed only within the fixed subspace of each class. -/
theorem inner_eq_levelFormsClassCoord {𝕜 M : Type*} [RCLike 𝕜] [NormedAddCommGroup M]
    [InnerProductSpace 𝕜 M] (ρ : Representation 𝕜 Jᵐᵒᵖ M) (Γ : Subgroup G)
    [Fintype (DoubleCoset.Quotient (Γ : Set G) J)]
    [DecidableEq (DoubleCoset.Quotient (Γ : Set G) J)] [Fintype ι]
    (c : DoubleCoset.Quotient (Γ : Set G) J → G) (e : M →ₗ[𝕜] (ι → 𝕜))
    (Q : Matrix ι ι 𝕜)
    (hinner : ∀ q (x y : ρ.levelFormsFixedSpace Γ (c q)),
      ⟪(x : M), (y : M)⟫_𝕜 = star (e (x : M)) ⬝ᵥ (Q *ᵥ e (y : M)))
    (x y : ρ.LevelFormsPiLp Γ c) :
    ⟪x, y⟫_𝕜 = star (ρ.levelFormsClassCoord Γ c e x) ⬝ᵥ
      (((1 : Matrix _ _ 𝕜) ⊗ₖ Q) *ᵥ ρ.levelFormsClassCoord Γ c e y) := by
  rw [PiLp.inner_apply]
  have hcoord (z : ρ.LevelFormsPiLp Γ c) :
      (fun p : DoubleCoset.Quotient (Γ : Set G) J × ι ↦ e (z p.1 : M) p.2) =
        ρ.levelFormsClassCoord Γ c e z :=
    funext fun p ↦ (levelFormsClassCoord_apply ρ Γ c e z p).symm
  simpa only [hcoord, Submodule.coe_inner] using
    TauCeti.sum_inner_eq_blockGram e Q (fun q ↦ (x q : M)) (fun q ↦ (y q : M))
      (fun q ↦ hinner q (x q) (y q))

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
  rw [Matrix.map_kronecker, Matrix.map_one _ (map_zero _) (map_one _)]
  have hcoord (z : ρ.levelForms Γ) :
      (fun p : DoubleCoset.Quotient (Γ : Set G) J × ι ↦ e ((z : G → M) (c p.1)) p.2) =
        ρ.levelFormsValueCoord Γ c e z := by
    funext ⟨q, i⟩
    exact (levelFormsValueCoord_apply ρ Γ c e z q i).symm
  simpa only [hcoord] using TauCeti.sum_inner_eq_blockGram e (Q.map (algebraMap ℚ ℂ))
    (fun q ↦ (f : G → M) (c q)) (fun q ↦ (g : G → M) (c q)) (fun _ ↦ hinner _ _)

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
  have hleft (γ : G) (hγ : γ ∈ Γ) (a : G) :
      ⟪(f : G → M) (γ * a), (g : G → M) (γ * a)⟫_ℂ = ⟪(f : G → M) a, (g : G → M) a⟫_ℂ := by
    rw [levelForms_apply_mul_left f hγ, levelForms_apply_mul_left g hγ]
  have hright (u : G) (hu : u ∈ J) (a : G) :
      ⟪(f : G → M) (a * u), (g : G → M) (a * u)⟫_ℂ = ⟪(f : G → M) a, (g : G → M) a⟫_ℂ := by
    rw [levelForms_apply_mul_right f ⟨u, hu⟩, levelForms_apply_mul_right g ⟨u, hu⟩, hρ]
  dsimp only
  rw [doubleCosetClassSum_eq_finsum hleft hright c hc, finsum_eq_sum_of_fintype]
  simpa only [hfree, Nat.cast_one, inv_one, one_smul] using
    ρ.levelForms_sum_inner_eq_star_levelFormsValueCoord_dotProduct_mulVec Γ c e Q hinner f g

end Representation
