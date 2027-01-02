/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Cup
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The cup product of degree-one group cohomology classes

Explicit primitives in either argument descend the crossed homomorphism cup product
to cohomology with the diagonal tensor product action.
-/

public noncomputable section

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G] {M N : Rep k G}

lemma cocycles₁.cup_boundary_left (x : cocycles₁ M) (y : cocycles₁ N)
    (hx : H1π M x = 0) : H2π _ (cocycles₁.cup x y) = 0 := by
  obtain ⟨m, hm⟩ := (H1π_eq_zero_iff x).mp hx
  apply (H2π_eq_zero_iff _).mpr
  refine ⟨fun g ↦ m ⊗ₜ[k] y g, ?_⟩
  funext ⟨g, h⟩
  simp only [d₁₂_hom_apply, cocycles₁.cup_apply, ← hm, d₀₁_hom_apply,
    (mem_cocycles₁_iff y).mp y.property, Rep.tensor_ρ,
    TensorProduct.sub_tmul, TensorProduct.tmul_add]
  erw [TensorProduct.map_tmul (M.ρ g) (N.ρ g)]
  abel

lemma cocycles₁.cup_boundary_right (x : cocycles₁ M) (y : cocycles₁ N)
    (hy : H1π N y = 0) : H2π _ (cocycles₁.cup x y) = 0 := by
  obtain ⟨n, hn⟩ := (H1π_eq_zero_iff y).mp hy
  apply (H2π_eq_zero_iff _).mpr
  refine ⟨fun g ↦ -(x g ⊗ₜ[k] N.ρ g n), ?_⟩
  funext ⟨g, h⟩
  simp only [d₁₂_hom_apply, cocycles₁.cup_apply, ← hn, d₀₁_hom_apply,
    (mem_cocycles₁_iff x).mp x.property, Rep.tensor_ρ, map_neg, map_sub,
    map_mul, mul_apply_eq_comp, TensorProduct.add_tmul,
    TensorProduct.tmul_sub]
  erw [TensorProduct.map_tmul (M.ρ g) (N.ρ g)]
  abel

private lemma h1Surj (M : Rep k G) : Function.Surjective (H1π M).hom :=
  fun a ↦ H1_induction_on a fun b ↦ ⟨b, rfl⟩

private def cupLeft : H1 M →ₗ[k] cocycles₁ N →ₗ[k] H2 (M ⊗ N) :=
  LinearMap.liftOfSurjective (h1Surj M)
    ⟨cocycles₁.cup.compr₂ (H2π (M ⊗ N)).hom, by
      intro x hx
      apply LinearMap.ext
      exact fun y ↦ cocycles₁.cup_boundary_left x y hx⟩

private lemma cupLeft_apply (x : cocycles₁ M) (y : cocycles₁ N) :
    cupLeft (H1π M x) y = H2π _ (cocycles₁.cup x y) := by
  change cupLeft ((H1π M).hom x) y = _
  erw [cupLeft, LinearMap.equivOfSurjective_apply]
  rfl

/-- Cup product of two degree-one classes with tensor product coefficients. -/
def H1Cup : H1 M →ₗ[k] H1 N →ₗ[k] H2 (M ⊗ N) :=
  LinearMap.flip <| LinearMap.liftOfSurjective (h1Surj N)
    ⟨cupLeft.flip, by
      intro y hy
      apply LinearMap.ext
      intro a
      refine H1_induction_on a fun x ↦ ?_
      exact (cupLeft_apply x y).trans (cocycles₁.cup_boundary_right x y hy)⟩

@[simp]
theorem H1Cup_π (x : cocycles₁ M) (y : cocycles₁ N) :
    H1Cup (H1π M x) (H1π N y) = H2π _ (cocycles₁.cup x y) := by
  change H1Cup (H1π M x) ((H1π N).hom y) = _
  erw [H1Cup, LinearMap.flip_apply, LinearMap.equivOfSurjective_apply]
  exact cupLeft_apply x y

end groupCohomology
