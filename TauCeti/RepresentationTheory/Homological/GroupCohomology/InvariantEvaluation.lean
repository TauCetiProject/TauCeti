/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Evaluation

/-!
# Evaluation of first cohomology classes by an invariant functional

Let `A` be a representation of a group `G` over a commutative ring `k`, let `g : G`, and let
`ℓ : A → N` be a linear map that is invariant under `g`. Then `ℓ` vanishes on the values at `g` of
the coboundaries. So `c ↦ ℓ (c g)` is a linear map on `H¹(G, A)`. It does not change when `g` is
replaced by `σ * g * σ⁻¹` and `ℓ` by `ℓ ∘ ρ σ⁻¹`.

The second part treats `A = Hom(M, N)`. Suppose that `g` multiplies a vector `m : M` by a scalar
`x`, and multiplies all of `N` by the same `x`. Then evaluation at `m` is invariant under `g`, and
`c ↦ c g m` is a linear map from `H¹(G, Hom(M, N))` to `N`. Let `H` be a finite group of exponent
`d`, let `M = H^ab` and `N = μ_d`, and let `x` be the value at `g` of the cyclotomic character. Then
this map is the **conjugacy-power evaluation** at a class `h` with `g[h] = [h ^ x]`.

## Main definitions

* `groupCohomology.H1EvalInvariant`: the linear map `[c] ↦ ℓ (c g)` on `H¹(G, A)`.
* `groupCohomology.H1EvalEigenvector`: the linear map `[c] ↦ c g m` on `H¹(G, Hom(M, N))`.

## Main results

* `groupCohomology.H1EvalInvariant_conj`: the evaluation depends only on the conjugacy class of the
  pair `(g, ℓ)`.
* `Representation.linHom_apply_apply_eq_of_eq_smul`: evaluation at an eigenvector is invariant.

## References

* D. Harari and O. Wittenberg, *The Grunwald problem for supersolvable groups*, Section 3.
-/

public section

universe u

/-- If `g` multiplies `m` and all of `N` by the same scalar `x`, then evaluation at `m` is invariant
under the action of `g` on the linear maps from `M` to `N`. -/
theorem Representation.linHom_apply_apply_eq_of_eq_smul {k G M N : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N] {ρM : Representation k G M}
    {ρN : Representation k G N} {g : G} {x : k} {m : M} (hm : ρM g m = x • m)
    (hN : ∀ y, ρN g y = x • y) (f : M →ₗ[k] N) : linHom ρM ρN g f m = f m := by
  -- `x • ρM g⁻¹ m = ρM g⁻¹ (ρM g m) = m`.
  have h : x • ρM g⁻¹ m = m := by rw [← map_smul, ← hm, ρM.inv_self_apply]
  rw [linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, hN, ← map_smul, h]

namespace groupCohomology

section Invariant

variable {k G : Type u} [CommRing k] [Group G] {A : Rep k G} {N : Type*} [AddCommGroup N]
  [Module k N]

/-- The evaluation `[c] ↦ ℓ (c g)` on `H¹(G, A)`, for a linear map `ℓ` on `A` that is invariant
under `g`. -/
noncomputable def H1EvalInvariant (g : G) (l : A →ₗ[k] N) (hl : ∀ a, l (A.ρ g a) = l a) :
    H1 A →ₗ[k] N :=
  (LinearMap.range (A.ρ g - 1)).liftQ l (by rintro _ ⟨a, rfl⟩; simp [hl]) ∘ₗ H1Eval A g

/-- The evaluation of the class of a cocycle `c` is `ℓ (c g)`. -/
@[simp]
theorem H1EvalInvariant_H1π (g : G) (l : A →ₗ[k] N) (hl : ∀ a, l (A.ρ g a) = l a)
    (c : cocycles₁ A) : H1EvalInvariant g l hl (H1π A c) = l (c g) := by
  rw [H1EvalInvariant, LinearMap.comp_apply, H1Eval_H1π]
  exact Submodule.liftQ_apply ..

/-- The evaluation does not change when the pair `(g, ℓ)` is conjugated by `σ`. -/
theorem H1EvalInvariant_conj (σ g : G) (l : A →ₗ[k] N) (hl : ∀ a, l (A.ρ g a) = l a) :
    H1EvalInvariant (σ * g * σ⁻¹) (l ∘ₗ A.ρ σ⁻¹) (fun a ↦ by simp [hl]) =
      H1EvalInvariant g l hl := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using H1_induction_on with | h c => ?_
  -- `c (σ g σ⁻¹) = ρ σ (ρ g (c σ⁻¹) + c g) + c σ` and `ρ σ⁻¹ (c σ) + c σ⁻¹ = c 1 = 0`.
  have h1 : c (σ * g * σ⁻¹) = A.ρ σ (A.ρ g (c σ⁻¹) + c g) + c σ := by
    rw [mul_assoc, (mem_cocycles₁_iff c).1 c.property, (mem_cocycles₁_iff c).1 c.property]
  have h2 : A.ρ σ⁻¹ (c σ) + c σ⁻¹ = 0 := by
    rw [← (mem_cocycles₁_iff c).1 c.property, inv_mul_cancel, cocycles₁_map_one]
  rw [H1EvalInvariant_H1π, H1EvalInvariant_H1π, h1, LinearMap.comp_apply, map_add (A.ρ σ⁻¹),
    A.ρ.inv_self_apply, eq_neg_of_add_eq_zero_left h2]
  simp [hl]

end Invariant

section Eigenvector

variable {k G M N : Type u} [CommRing k] [Group G] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] {ρM : Representation k G M} {ρN : Representation k G N}

/-- The evaluation `[c] ↦ c g m` on `H¹(G, Hom(M, N))`, when `g` multiplies `m` and all of `N` by
the same scalar. It does not depend on the choice of the scalar. -/
noncomputable def H1EvalEigenvector (g : G) (m : M)
    (h : ∃ x : k, ρM g m = x • m ∧ ∀ y, ρN g y = x • y) :
    H1 (Rep.of (Representation.linHom ρM ρN)) →ₗ[k] N :=
  H1EvalInvariant g (LinearMap.applyₗ m) fun f ↦
    h.elim fun _ hx ↦ Representation.linHom_apply_apply_eq_of_eq_smul hx.1 hx.2 f

/-- The evaluation of the class of a cocycle `c` is `c g m`. -/
@[simp]
theorem H1EvalEigenvector_H1π (g : G) (m : M)
    (h : ∃ x : k, ρM g m = x • m ∧ ∀ y, ρN g y = x • y)
    (c : cocycles₁ (Rep.of (Representation.linHom ρM ρN))) :
    H1EvalEigenvector g m h (H1π _ c) = (c g : M →ₗ[k] N) m :=
  H1EvalInvariant_H1π ..

end Eigenvector

end groupCohomology
