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

* `TauCeti.NonabelianH1.Cocycle.map_equiv_map_of_conj`: the images of a cocycle under the two pairs
  are cohomologous.
* `TauCeti.NonabelianH1.map_eq_map_of_conj`: the two pairs induce the same map on `H¹`.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter I, §5.
-/

public section

namespace TauCeti.NonabelianH1

variable {G A G' A' : Type*} [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]
  [MulDistribMulAction G A] [Group G'] [TopologicalSpace G'] [Group A'] [TopologicalSpace A']
  [MulDistribMulAction G' A'] {ψ ψ' : G' →ₜ* G} {φ φ' : A →ₜ* A'}

/-- The images of a cocycle under two compatible pairs that differ by an element `s` of the acting
group are cohomologous. -/
theorem Cocycle.map_equiv_map_of_conj (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a)
    (h' : ∀ (g : G') (a : A), φ' (ψ' g • a) = g • φ' a) (s : G)
    (hψ : ∀ g, ψ' g = s⁻¹ * ψ g * s) (hφ : ∀ a, φ' a = φ (s • a)) (f : Cocycle G A) :
    f.map ψ φ h ≈ f.map ψ' φ' h' := by
  refine equiv_iff.2 ⟨φ (f s), fun g ↦ ?_⟩
  have hα : ∀ (t : G) (a : A), MulDistribMulAction.toMulAut G A t a = t • a := fun _ _ ↦ rfl
  let c := f.toCrossedCocycle hα
  simpa only [map_apply, hψ, hφ, hα, c, coe_toCrossedCocycle, map_mul, map_inv, h] using
    congrArg φ (c.action_apply_inv_mul_mul s (ψ g))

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

end TauCeti.NonabelianH1
