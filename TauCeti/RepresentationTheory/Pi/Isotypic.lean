/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Isotypic
public import TauCeti.RepresentationTheory.Pi.Basic

/-!
# Isotypic components of a product of representations

Let `τ i` be finitely many representations of a monoid `G` and let `σ` be another one. The
`σ`-isotypic component of the product representation `Representation.pi τ` is computed factor by
factor. Here `σ` can be any representation, not necessarily irreducible or semisimple.

## Main results

* `Representation.mem_isotypicComponent_pi_iff`: a vector of a finite product lies in the
  `σ`-isotypic component exactly when each of its components does.
-/

public section

namespace Representation

variable {k G W : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid W] [Module k W]
  (σ : Representation k G W)

/-- **The isotypic component of a finite product**: a vector lies in the `σ`-isotypic component of
a finite product of representations exactly when each of its components lies in that of the
corresponding factor. Nothing is assumed about `σ`. -/
@[simp]
theorem mem_isotypicComponent_pi_iff {ι : Type*} [Finite ι] {U : ι → Type*}
    [∀ i, AddCommMonoid (U i)] [∀ i, Module k (U i)] (τ : ∀ i, Representation k G (U i))
    {u : ∀ i, U i} :
    u ∈ (pi τ).isotypicComponent σ ↔ ∀ i, u i ∈ (τ i).isotypicComponent σ := by
  classical
  have := Fintype.ofFinite ι
  let p (i : ι) : IntertwiningMap (pi τ) (τ i) :=
    ⟨LinearMap.proj i, fun g ↦ LinearMap.ext fun x ↦ pi_apply τ g x i⟩
  let s (i : ι) : IntertwiningMap (τ i) (pi τ) :=
    ⟨LinearMap.single k U i, fun g ↦ LinearMap.ext fun x ↦ funext fun j ↦ by
      simpa using (Pi.apply_single (fun j ↦ τ j g) (fun j ↦ map_zero _) i x j).symm⟩
  refine ⟨fun h i ↦ (p i).map_mem_isotypicComponent σ h, fun h ↦ ?_⟩
  rw [← Finset.univ_sum_single u]
  exact Submodule.sum_mem _ fun i _ ↦ (s i).map_mem_isotypicComponent σ (h i)

end Representation
