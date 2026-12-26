/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.GKModule.Irreducible.Basic

/-!
# Twisting a `(𝔤, K)`-module by a character of `K`

For a `(𝔤, K)`-module `M` and a character `χ : K →* kˣ`, rescaling the action of `K` by `χ` gives
a `(𝔤, K)`-module `M.charTwist χ` on the same `𝔤`-module: scalars commute with the action of `𝔤`,
so covariance is kept, and the orbit of a vector only acquires scalar factors, so local finiteness
is kept. For a real reductive group this is the twist by a character of `K` that is trivial on the
identity component, such as the determinant of `O(2)`, which changes the action of the component
group and leaves the differentiated action unchanged.

Since the values of `χ` are units, a Lie submodule is stable under the twisted action exactly when
it is stable under the original one, so the twist has the same `(𝔤, K)`-submodules
(`TauCeti.GKModule.gkSubmoduleCharTwistOrderIso`). Hence it is irreducible, admissible or a
Harish-Chandra module exactly when `M` is.

## Main definitions

* `TauCeti.GKModule.charTwist M χ`: the `(𝔤, K)`-module `M` with the action of `K` rescaled by `χ`.
* `TauCeti.GKModule.gkSubmoduleCharTwistOrderIso`: the twist has the same `(𝔤, K)`-submodules.

## Main results

* `TauCeti.GKModule.isIrreducible_charTwist_iff`: the twist is irreducible exactly when `M` is.
* `TauCeti.GKModule.hasFiniteMultiplicities_charTwist_iff`: the twist is admissible exactly when
  `M` is.
* `TauCeti.GKModule.isHarishChandraModule_charTwist_iff`: the twist is a Harish-Chandra module
  exactly when `M` is.
-/

public section

namespace TauCeti

namespace GKModule

open Representation

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule 𝔤 V] [LieModule k 𝔤 V] (M : GKModule Ad V) (χ : K →* kˣ)

/-- **The twist of a `(𝔤, K)`-module by a character `χ` of `K`**: the same `𝔤`-module, with `g ∈ K`
acting by `χ g • M.ρ g`. -/
def charTwist : GKModule Ad V where
  ρ := Representation.charTwist χ M.ρ
  map_lie g x v := by
    rw [charTwist_apply_apply, charTwist_apply_apply, M.map_lie, lie_smul]
  isGFinite v := by
    have := (isGFinite_iff _ _).1 (M.isGFinite v)
    exact IsGFinite.of_forall_apply_mem (W := Submodule.span k (Set.range fun g : K ↦ M.ρ g v))
      fun g ↦ by
        rw [charTwist_apply_apply]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

/-- The action of `K` on the twist is the twisted action. -/
@[simp]
theorem charTwist_ρ : (M.charTwist χ).ρ = Representation.charTwist χ M.ρ :=
  (rfl)

/-- **The twist has the same `(𝔤, K)`-submodules**, by the identity on Lie submodules: the values of
`χ` are units, so a Lie submodule is stable under `χ g • M.ρ g` exactly when it is stable under
`M.ρ g`. -/
def gkSubmoduleCharTwistOrderIso : GKSubmodule (M.charTwist χ) ≃o GKSubmodule M where
  toFun N := ⟨N.toLieSubmodule, fun g _ hv ↦
    apply_mem_of_charTwist_apply_mem (p := N.toLieSubmodule.toSubmodule)
      (fun g _ hv ↦ N.apply_mem g hv) g hv⟩
  invFun N := ⟨N.toLieSubmodule, fun g _ hv ↦
    charTwist_apply_mem_of_apply_mem (p := N.toLieSubmodule.toSubmodule)
      (fun g _ hv ↦ N.apply_mem g hv) g hv⟩
  left_inv _ := GKSubmodule.toLieSubmodule_injective rfl
  right_inv _ := GKSubmodule.toLieSubmodule_injective rfl
  map_rel_iff' := GKSubmodule.toLieSubmodule_le_toLieSubmodule.symm.trans
    GKSubmodule.toLieSubmodule_le_toLieSubmodule

/-- The order isomorphism keeps the underlying Lie submodule. -/
@[simp]
theorem toLieSubmodule_gkSubmoduleCharTwistOrderIso (N : GKSubmodule (M.charTwist χ)) :
    (M.gkSubmoduleCharTwistOrderIso χ N).toLieSubmodule = N.toLieSubmodule :=
  (rfl)

/-- The inverse order isomorphism keeps the underlying Lie submodule. -/
@[simp]
theorem toLieSubmodule_gkSubmoduleCharTwistOrderIso_symm (N : GKSubmodule M) :
    ((M.gkSubmoduleCharTwistOrderIso χ).symm N).toLieSubmodule = N.toLieSubmodule :=
  (rfl)

/-- **The twist is irreducible exactly when `M` is.** -/
@[simp]
theorem isIrreducible_charTwist_iff : (M.charTwist χ).IsIrreducible ↔ M.IsIrreducible :=
  (M.gkSubmoduleCharTwistOrderIso χ).isSimpleOrder_iff

/-- **The twist is admissible exactly when `M` is.** -/
theorem hasFiniteMultiplicities_charTwist_iff :
    (M.charTwist χ).ρ.HasFiniteMultiplicities ↔ M.ρ.HasFiniteMultiplicities := by
  rw [charTwist_ρ, Representation.hasFiniteMultiplicities_charTwist_iff]

/-- **The twist is a Harish-Chandra module exactly when `M` is**: the two have the same
`𝔤`-module, and the same multiplicities up to twisting the `K`-types. -/
@[simp]
theorem isHarishChandraModule_charTwist_iff :
    (M.charTwist χ).IsHarishChandraModule ↔ M.IsHarishChandraModule := by
  rw [isHarishChandraModule_iff, isHarishChandraModule_iff, hasFiniteMultiplicities_charTwist_iff]

end GKModule

end TauCeti
