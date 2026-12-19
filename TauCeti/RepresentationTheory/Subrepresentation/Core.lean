/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Subrepresentation

/-!
# The largest subrepresentation contained in a submodule

For a representation `ρ` of a monoid `G` on a module `W` and a submodule `N` of `W`, which need not
be stable under `G`, the vectors `v` with `ρ g v ∈ N` for all `g` form the largest subrepresentation
of `ρ` contained in `N`. This is the **core** of `N`. Taking for `N` the kernel of a covector `ξ`,
the core is the largest subrepresentation on which every translate `ξ ∘ ρ g` vanishes. It lets one
replace a representation by a subrepresentation on which a given coefficient function is zero.

## Main results

* `Subrepresentation.core`: the largest subrepresentation contained in a submodule.
* `Subrepresentation.mem_core`: membership in the core.
* `Subrepresentation.toSubmodule_core_le`: the core is contained in the submodule.
* `Subrepresentation.le_core_iff`: the universal property of the core.
* `Representation.IntertwiningMap.apply_mem_core`: an intertwining map with image in a submodule
  has image in its core.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.4.1.
-/

public section

namespace Subrepresentation

variable {A G W : Type*} [Semiring A] [Monoid G] [AddCommMonoid W] [Module A W]

/-- The **core** of a submodule `N` for a representation `ρ`: the largest subrepresentation of `ρ`
contained in `N`. Its vectors are the `v` with `ρ g v ∈ N` for every `g`. -/
def core (ρ : Representation A G W) (N : Submodule A W) : Subrepresentation ρ where
  toSubmodule := ⨅ g, N.comap (ρ g)
  apply_mem_toSubmodule g v hv := by
    simp only [Submodule.mem_iInf, Submodule.mem_comap] at hv ⊢
    intro h
    simpa [map_mul] using hv (h * g)

variable {ρ : Representation A G W} {N : Submodule A W} {v : W}

/-- A vector lies in the core of `N` exactly when all its translates lie in `N`. -/
@[simp]
theorem mem_core : v ∈ core ρ N ↔ ∀ g, ρ g v ∈ N := by
  rw [← Subrepresentation.mem_toSubmodule]
  simp [core, Submodule.mem_iInf]

/-- The core of a submodule is contained in it. -/
theorem toSubmodule_core_le : (core ρ N).toSubmodule ≤ N := fun _ hv ↦ by
  simpa using mem_core.1 hv 1

/-- **The universal property of the core.** A subrepresentation lies in the core of `N` exactly
when its underlying submodule lies in `N`. -/
theorem le_core_iff {S : Subrepresentation ρ} : S ≤ core ρ N ↔ S.toSubmodule ≤ N :=
  ⟨fun h _ hv ↦ toSubmodule_core_le (h hv),
    fun h _ hv ↦ mem_core.2 fun g ↦ h (S.apply_mem_toSubmodule g hv)⟩

end Subrepresentation

namespace Representation.IntertwiningMap

variable {A G V W : Type*} [Semiring A] [Monoid G] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W] {σ : Representation A G V} {ρ : Representation A G W}

/-- If an intertwining map takes all its values in a submodule `N`, then it takes all its values in
the core of `N`. -/
theorem apply_mem_core (f : IntertwiningMap σ ρ) {N : Submodule A W} (hf : ∀ v, f v ∈ N) (v : V) :
    f v ∈ Subrepresentation.core ρ N :=
  Subrepresentation.mem_core.2 fun g ↦ by
    have h : f (σ g v) = ρ g (f v) := LinearMap.congr_fun (f.isIntertwining' g) v
    exact h ▸ hf _

end Representation.IntertwiningMap
