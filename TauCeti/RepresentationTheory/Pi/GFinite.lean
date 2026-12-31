/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GFinite
public import TauCeti.RepresentationTheory.Pi.Basic

/-!
# Finite vectors in a product of representations

Let `ρ i` be finitely many representations of a monoid `G`. A vector of the product representation
`Representation.pi ρ` is `G`-finite exactly when each of its components is. The index type has to be
finite: in an infinite product of finite-dimensional representations every component of a vector is
`G`-finite, but the orbit of the vector can span an infinite-dimensional space.

## Main results

* `Representation.isGFinite_pi_iff`: a vector of a finite product is `G`-finite exactly when its
  components are.
* `Representation.gFiniteSubmodule_pi`: the `G`-finite vectors of a finite product are the product
  of the spaces of `G`-finite vectors.
-/

public section

namespace Representation

variable {k G ι : Type*} [Field k] [Monoid G] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))

/-- A vector of a finite product of representations is `G`-finite exactly when each of its
components is. -/
@[simp]
theorem isGFinite_pi_iff [Finite ι] {v : ∀ i, V i} :
    (pi ρ).IsGFinite v ↔ ∀ i, (ρ i).IsGFinite (v i) := by
  refine ⟨fun h i ↦ h.map ⟨LinearMap.proj i, fun g ↦ LinearMap.ext fun x ↦ pi_apply ρ g x i⟩,
    fun h ↦ ?_⟩
  let W := Submodule.pi Set.univ fun i ↦ Submodule.span k (Set.range fun g ↦ ρ i g (v i))
  have : FiniteDimensional k W := .of_fg <| Submodule.fg_pi fun i ↦
    Module.Finite.iff_fg.mp ((isGFinite_iff _ _).mp (h i))
  refine .of_forall_apply_mem (W := W) fun g i _ ↦ ?_
  rw [pi_apply]
  exact Submodule.subset_span ⟨g, rfl⟩

/-- The `G`-finite vectors of a finite product are the product of the spaces of `G`-finite
vectors. -/
theorem gFiniteSubmodule_pi [Finite ι] :
    (pi ρ).gFiniteSubmodule = Submodule.pi Set.univ fun i ↦ (ρ i).gFiniteSubmodule := by
  ext v
  simp [mem_gFiniteSubmodule]

end Representation
