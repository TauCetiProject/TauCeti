/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import TauCeti.RingTheory.TowerLimit

/-!
# The limit of a tower of rings as a limit of modules

If the limit `R` of a tower of rings `A₀ ← A₁ ← ⋯` is commutative and its projections are the
structure maps of `R`-algebras `Aₙ`, then the `Aₙ` form a tower of `R`-modules with limit `R`
(`TauCeti.IsRingTowerLimit.moduleTower`, `TauCeti.IsRingTowerLimit.limEquiv`).
-/

public section

namespace TauCeti.IsRingTowerLimit

open CategoryTheory

universe u v

variable {R : Type u} [CommRing R] {A : ℕ → Type v} [∀ n, Ring (A n)] [∀ n, Algebra R (A n)]
  {τ : ∀ n, A (n + 1) →+* A n} (h : IsRingTowerLimit τ fun n ↦ algebraMap R (A n))

/-- The tower `n ↦ Aₙ` as a tower of modules over its limit `R`. The body is exposed because
statements about the terms use that the `n`-th term is `Aₙ`. -/
@[expose]
def moduleTower : ModuleTower.{v} R :=
  Functor.ofOpSequence (X := fun n ↦ ModuleCat.of R (A n)) fun n ↦
    ModuleCat.ofHom ({ τ n with commutes' := h.τ_π n } : A (n + 1) →ₐ[R] A n).toLinearMap

/-- The transitions of `moduleTower` are the transitions of the tower of rings. -/
@[simp]
theorem moduleTower_transition_apply (n : ℕ) (x : A (n + 1)) :
    h.moduleTower.transition n x = (τ n x : A n) := by
  rw [ModuleTower.transition_def]
  delta moduleTower
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  exact AlgHom.toLinearMap_apply ({ τ n with commutes' := h.τ_π n } : A (n + 1) →ₐ[R] A n) x

/-- The limit ring is the limit of `moduleTower`. -/
noncomputable def limEquiv : R ≃ₗ[R] h.moduleTower.lim :=
  let f := h.moduleTower.limLift (fun n ↦ Algebra.linearMap R (A n)) fun n ↦
    LinearMap.ext fun r ↦ (h.moduleTower_transition_apply n _).trans (h.τ_π n r)
  have hf (r : R) (n : ℕ) : (f r).val n = algebraMap R (A n) r :=
    ModuleTower.coe_limLift_apply _ _ _ r n
  .ofBijective f <| by
    refine ⟨fun r s hrs ↦ h.ext fun n ↦ (hf r n).symm.trans (hrs ▸ hf s n), fun x ↦ ?_⟩
    have hx (n : ℕ) : τ n (x.val (n + 1)) = x.val n :=
      (h.moduleTower_transition_apply n _).symm.trans (h.moduleTower.transition_coe_lim_succ x n)
    exact ⟨h.lift x.val hx, Subtype.ext <| funext fun n ↦ (hf _ n).trans (h.π_lift x.val hx n)⟩

/-- The coordinates of `limEquiv` are the projections of the limit ring. -/
@[simp]
theorem coe_limEquiv_apply (r : R) (n : ℕ) :
    (h.limEquiv r : h.moduleTower.Product) n = algebraMap R (A n) r := by
  rw [limEquiv]
  exact (congr_fun (congr_arg Subtype.val (LinearEquiv.ofBijective_apply ..)) n).trans
    (ModuleTower.coe_limLift_apply _ _ _ r n)

/-- The projections of the element of the limit ring given by a point of the module limit are the
coordinates of that point. -/
@[simp]
theorem algebraMap_limEquiv_symm_apply (x : h.moduleTower.lim) (n : ℕ) :
    algebraMap R (A n) (h.limEquiv.symm x) = (x : h.moduleTower.Product) n := by
  rw [← h.coe_limEquiv_apply, LinearEquiv.apply_symm_apply]

end TauCeti.IsRingTowerLimit
