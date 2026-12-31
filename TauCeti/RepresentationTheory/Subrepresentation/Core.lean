/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.Algebra.Module.Submodule.GroupAction
public import TauCeti.RepresentationTheory.Subrepresentation

import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# The largest subrepresentation contained in a submodule

For a representation `ρ` of a monoid `G` on a module `W` and a submodule `N` of `W`, which need not
be stable under `G`, the vectors `v` with `ρ g v ∈ N` for all `g` form the largest subrepresentation
of `ρ` contained in `N`. This is the **core** of `N`. Taking for `N` the kernel of a covector `ξ`,
the core is the largest subrepresentation on which every translate `ξ ∘ ρ g` vanishes. It lets one
replace a representation by a subrepresentation on which a given coefficient function is zero.

For a semisimple representation the core detects stable submodules through the irreducible
subrepresentations. If every irreducible subrepresentation lies in a member of a family of
submodules, then the cores of the members span. If moreover the family is independent, then each
member is its own core, so it is stable. The same argument applies to several families at once, such
as the decompositions of the space by the eigenvalues of several operators `ρ g`: if the members
containing an irreducible subrepresentation have the same index in every family, then the families
agree.

## Main results

* `Subrepresentation.core`: the largest subrepresentation contained in a submodule.
* `Subrepresentation.mem_core`: membership in the core.
* `Subrepresentation.toSubmodule_core_le`: the core is contained in the submodule.
* `Subrepresentation.le_core_iff`: the universal property of the core.
* `Subrepresentation.gc_toSubmodule_core`, `Subrepresentation.core_mono`: the core as an upper
  adjoint, and its monotonicity.
* `Subrepresentation.core_eq_self`, `Subrepresentation.core_eq_top_iff`: when the core is the given
  submodule or everything.
* `Subrepresentation.iSup_core_eq_top`: the cores of submodules which together contain all
  irreducible subrepresentations of a semisimple representation span.
* `Subrepresentation.toSubmodule_core_iInf_eq`: independent families of submodules whose members
  contain the irreducible subrepresentations with the same index are equal and stable.
* `Representation.IntertwiningMap.apply_mem_core`: if an intertwining map takes the translates of
  `v` into a submodule, then it takes `v` into the core.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.4.1.
-/

public section

namespace Subrepresentation

variable {A G W : Type*} [Semiring A] [Monoid G] [AddCommMonoid W] [Module A W]

/-- The operator `ρ g`, as an element of the monoid of operators of `ρ`, acts as `ρ g`. -/
private theorem mrange_smul (ρ : Representation A G W) (g : G) (v : W) :
    (⟨ρ g, g, rfl⟩ : MonoidHom.mrange ρ) • v = ρ g v := by
  rw [Submonoid.smul_def, Module.End.smul_def]

/-- The **core** of a submodule `N` for a representation `ρ`: the largest subrepresentation of `ρ`
contained in `N`. It is the invariant core of `N` under the operators `ρ g`, so its vectors are the
`v` with `ρ g v ∈ N` for every `g`. -/
def core (ρ : Representation A G W) (N : Submodule A W) : Subrepresentation ρ where
  toSubmodule := N.invariantCore (MonoidHom.mrange ρ)
  apply_mem_toSubmodule g v hv := by
    rw [← mrange_smul ρ g v]
    exact Submodule.smul_mem_invariantCore _ hv

variable {ρ : Representation A G W} {N : Submodule A W} {v : W}

/-- A vector lies in the core of `N` exactly when all its translates lie in `N`. -/
@[simp]
theorem mem_core : v ∈ core ρ N ↔ ∀ g, ρ g v ∈ N := by
  rw [← Subrepresentation.mem_toSubmodule]
  refine (Submodule.mem_invariantCore (Γ := MonoidHom.mrange ρ)).trans
    ⟨fun h g ↦ by simpa only [mrange_smul] using h ⟨ρ g, g, rfl⟩, ?_⟩
  rintro h ⟨_, g, rfl⟩
  simpa only [mrange_smul] using h g

/-- The core of a submodule is contained in it. -/
theorem toSubmodule_core_le : (core ρ N).toSubmodule ≤ N := fun _ hv ↦ by
  simpa using mem_core.1 hv 1

/-- **The universal property of the core.** A subrepresentation lies in the core of `N` exactly
when its underlying submodule lies in `N`. -/
theorem le_core_iff {S : Subrepresentation ρ} : S ≤ core ρ N ↔ S.toSubmodule ≤ N :=
  ⟨fun h _ hv ↦ toSubmodule_core_le (h hv),
    fun h _ hv ↦ mem_core.2 fun g ↦ h (S.apply_mem_toSubmodule g hv)⟩

variable (ρ) in
/-- The core is the upper adjoint of the map from subrepresentations to submodules. -/
theorem gc_toSubmodule_core :
    GaloisConnection (toSubmodule : Subrepresentation ρ → Submodule A W) (core ρ) :=
  fun _ _ ↦ le_core_iff.symm

variable (ρ) in
/-- The core is monotone in the submodule. -/
theorem core_mono : Monotone (core ρ) :=
  (gc_toSubmodule_core ρ).monotone_u

/-- The core of a subrepresentation is the subrepresentation. -/
@[simp]
theorem core_eq_self (S : Subrepresentation ρ) : core ρ S.toSubmodule = S :=
  le_antisymm (fun _ hv ↦ toSubmodule_core_le hv) (le_core_iff.2 le_rfl)

/-- The core of `N` is the whole representation exactly when `N` is the whole module. -/
@[simp]
theorem core_eq_top_iff : core ρ N = ⊤ ↔ N = ⊤ :=
  ⟨fun h ↦ eq_top_iff.2 fun _ _ ↦ toSubmodule_core_le (h.symm ▸ mem_top),
    fun h ↦ eq_top_iff.2 (le_core_iff.2 (h.symm ▸ le_top))⟩

section Semisimple

variable {k V I X : Type*} [Field k] [AddCommGroup V] [Module k V] {σ : Representation k G V}
  [σ.IsSemisimpleRepresentation]

/-- If every irreducible subrepresentation of a semisimple representation lies in one of the
submodules `N i`, then the cores of the `N i` span. -/
theorem iSup_core_eq_top {N : I → Submodule k V}
    (h : ∀ τ : Subrepresentation σ, τ.toRepresentation.IsIrreducible → ∃ i, τ.toSubmodule ≤ N i) :
    ⨆ i, (core σ (N i)).toSubmodule = ⊤ := by
  rw [eq_top_iff,
    ← (Representation.isSemisimpleRepresentation_iff_iSup_atoms_eq_top (ρ := σ)).1 ‹_›]
  refine iSup_le fun ⟨τ, hτ⟩ ↦ ?_
  obtain ⟨i, hi⟩ := h τ (Representation.isIrreducible_toRepresentation_of_isAtom hτ)
  exact le_iSup_of_le i (toSubmodule_le_toSubmodule.2 (le_core_iff.2 hi))

/-- **Independent families that contain the irreducible subrepresentations are stable and equal.**
Let `N x`, for `x` in `X`, be families of submodules with a common index set `I`. Suppose that every
irreducible subrepresentation of a semisimple representation lies, for some `i`, in `N x i` for all
`x`. If the family `N x` is independent, then each of its members `N x i` is the core of the
intersection of the `N y i`. So `N x i` is stable, and it does not depend on `x` as long as `N x` is
independent. -/
theorem toSubmodule_core_iInf_eq {N : X → I → Submodule k V} {x : X} (hN : iSupIndep (N x))
    (h : ∀ τ : Subrepresentation σ, τ.toRepresentation.IsIrreducible →
      ∃ i, ∀ y, τ.toSubmodule ≤ N y i) (i : I) :
    (core σ (⨅ y, N y i)).toSubmodule = N x i :=
  congrFun ((hN.le_iff_eq_of_iSup_eq_top
    (iSup_core_eq_top fun τ hτ ↦ (h τ hτ).imp fun _ ↦ le_iInf)).1
      fun _ ↦ toSubmodule_core_le.trans (iInf_le _ x)) i

end Semisimple

end Subrepresentation

namespace Representation.IntertwiningMap

variable {A G V W : Type*} [Semiring A] [Monoid G] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W] {σ : Representation A G V} {ρ : Representation A G W}

/-- If an intertwining map takes the `σ`-translates of `v` into `N`, then it takes `v` into the
core of `N`. -/
theorem apply_mem_core (f : IntertwiningMap σ ρ) {N : Submodule A W} {v : V}
    (hv : ∀ g, f (σ g v) ∈ N) : f v ∈ Subrepresentation.core ρ N :=
  Subrepresentation.mem_core.2 fun g ↦ by
    -- `f` intertwines `σ g` and `ρ g`.
    have h : f (σ g v) = ρ g (f v) := congr($(f.isIntertwining' g) v)
    rw [← h]
    exact hv g

end Representation.IntertwiningMap
