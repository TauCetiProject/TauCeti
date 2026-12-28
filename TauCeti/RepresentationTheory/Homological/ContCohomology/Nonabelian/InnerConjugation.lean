/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Conjugation

/-!
# Inner automorphisms act trivially on nonabelian cohomology

Let `A` be a topological group with an action of the topological group `G`. For `g : G` the inner
automorphism `x ↦ g⁻¹ * x * g` of `G` and the action of `g` on `A` are a compatible pair. The map
that it induces on `H¹(G, A)` is the identity: a cocycle `f` satisfies

`g • f (g⁻¹ * x * g) = (f g)⁻¹ * f x * x • f g`,

so its image is the twist of `f` by the value `f g`. The abelian case, in every degree, is
`TauCeti.ContinuousCohomology.map_eq_id_of_inner`.

## Main results

* `TauCeti.NonabelianH1.Cocycle.smul_apply_conj`: the displayed identity.
* `TauCeti.NonabelianH1.map_eq_id_of_inner`: inner automorphisms act trivially on `H¹(G, A)`.

## References

* The comparison of compatible pairs is `TauCeti.NonabelianH1.map_eq_map_of_conj`.
* The cocycle identity is `TauCeti.CrossedCocycle.action_apply_inv_mul_mul`.
* J.-P. Serre, *Galois Cohomology*, Chapter I, §5.
-/

public section

namespace TauCeti.NonabelianH1

variable {G A : Type*} [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]
  [MulDistribMulAction G A]

/-- The conjugate `x ↦ g • f (g⁻¹ * x * g)` of a cocycle `f` is its twist by the value `f g`. -/
theorem Cocycle.smul_apply_conj (f : Cocycle G A) (g x : G) :
    g • f (g⁻¹ * x * g) = (f g)⁻¹ * f x * x • f g := by
  have hα : ∀ y a, MulDistribMulAction.toMulAut G A y a = y • a := fun _ _ ↦ rfl
  simpa only [coe_toCrossedCocycle, hα] using
    (f.toCrossedCocycle hα).action_apply_inv_mul_mul g x

/-- **Inner automorphisms act trivially on nonabelian cohomology.** The compatible pair of the inner
automorphism `x ↦ g⁻¹ * x * g` of `G` and the action of `g` on `A` induces the identity of
`H¹(G, A)`. The two maps are given by hypotheses on their values. -/
theorem map_eq_id_of_inner {ψ : G →ₜ* G} {φ : A →ₜ* A}
    (g : G) (hψ : ∀ x, ψ x = g⁻¹ * x * g) (hφ : ∀ a, φ a = g • a) :
    map ψ φ (fun x a ↦ by simp only [hφ, hψ, mul_smul, smul_inv_smul]) =
      (id : NonabelianH1 G A → NonabelianH1 G A) :=
  (map_eq_map_of_conj (ψ := .id G) (φ := .id A) (ψ' := ψ) (φ' := φ)
    (fun _ _ ↦ rfl) (fun x a ↦ by simp only [hφ, hψ, mul_smul, smul_inv_smul])
    g hψ hφ).trans map_id

end TauCeti.NonabelianH1
