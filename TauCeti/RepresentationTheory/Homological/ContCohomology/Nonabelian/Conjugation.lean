/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

/-!
# Conjugation acts trivially on nonabelian `H¹`

Two compatible pairs `(ψ, φ)` and `(ψ', φ')` that differ by an element `s` of the acting group, that
is `ψ' g = s⁻¹ * ψ g * s` and `φ' a = φ (s • a)`, induce the same map on nonabelian continuous `H¹`.

## Main results

* `TauCeti.NonabelianH1.Cocycle.smul_apply_conj`: conjugating a cocycle by an element twists it
  by its value at that element.
* `TauCeti.NonabelianH1.Cocycle.map_equiv_map_of_conj`: the images of a cocycle under the two pairs
  are cohomologous.
* `TauCeti.NonabelianH1.map_eq_map_of_conj`: the two pairs induce the same map on `H¹`.
* `TauCeti.NonabelianH1.map_eq_id_of_inner`: an inner automorphism induces the identity on `H¹`.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter I, §5.
-/

public section

namespace TauCeti.NonabelianH1

variable {G A G' A' : Type*} [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]
  [MulDistribMulAction G A] [Group G'] [TopologicalSpace G'] [Group A'] [TopologicalSpace A']
  [MulDistribMulAction G' A'] {ψ ψ' : G' →ₜ* G} {φ φ' : A →ₜ* A'}

/-- The conjugate `x ↦ g • f (g⁻¹ * x * g)` of a cocycle `f` is its twist by the value `f g`. -/
theorem Cocycle.smul_apply_conj (f : Cocycle G A) (g x : G) :
    g • f (g⁻¹ * x * g) = (f g)⁻¹ * f x * x • f g := by
  have hα : ∀ y a, MulDistribMulAction.toMulAut G A y a = y • a := fun _ _ ↦ rfl
  simpa only [coe_toCrossedCocycle, hα] using
    (f.toCrossedCocycle hα).action_apply_inv_mul_mul g x

/-- The images of a cocycle under two compatible pairs that differ by an element `s` of the acting
group are cohomologous. -/
theorem Cocycle.map_equiv_map_of_conj (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a)
    (h' : ∀ (g : G') (a : A), φ' (ψ' g • a) = g • φ' a) (s : G)
    (hψ : ∀ g, ψ' g = s⁻¹ * ψ g * s) (hφ : ∀ a, φ' a = φ (s • a)) (f : Cocycle G A) :
    f.map ψ φ h ≈ f.map ψ' φ' h' := by
  refine equiv_iff.2 ⟨φ (f s), fun g ↦ ?_⟩
  simpa only [map_apply, hψ, hφ, map_mul, map_inv, h] using
    congrArg φ (f.smul_apply_conj s (ψ g))

/-- **Conjugation acts trivially on nonabelian `H¹`**: two compatible pairs that differ by an
element `s` of the acting group induce the same map. -/
theorem map_eq_map_of_conj (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a)
    (h' : ∀ (g : G') (a : A), φ' (ψ' g • a) = g • φ' a) (s : G)
    (hψ : ∀ g, ψ' g = s⁻¹ * ψ g * s) (hφ : ∀ a, φ' a = φ (s • a)) :
    map ψ' φ' h' = map ψ φ h := by
  funext c
  induction c using induction_on with | mk f =>
  rw [map_mk, map_mk]
  exact (mk_eq_mk_iff.2 (f.map_equiv_map_of_conj h h' s hψ hφ)).symm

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
