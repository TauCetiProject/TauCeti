/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Basic

/-!
# Restriction of a `(𝔤, K)`-module along a morphism of pairs

A morphism of pairs `(𝔥, H) → (𝔤, K)` consists of homomorphisms `φ : H →* K` and
`ψ : 𝔥 →ₗ⁅k⁆ 𝔤` such that `ψ` is equivariant along `φ`. A `(𝔤, K)`-module becomes an
`(𝔥, H)`-module on the same space, with `𝔥` acting through `ψ` (`LieRingModule.compLieHom`) and `H`
acting through `φ`.

## Main definitions

* `TauCeti.GKModule.restrict`: the restriction.
-/

public section

namespace TauCeti.GKModule

variable {k 𝔤 𝔥 K H : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [LieRing 𝔥] [LieAlgebra k 𝔥]
  [Monoid K] [Monoid H] {Ad : Representation k K 𝔤} [Ad.IsLieAction] {β : Representation k H 𝔥}
  [β.IsLieAction] {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]

/-- **Restriction along a morphism of pairs**: the `(𝔤, K)`-module `M`, with `H` acting through
`φ : H →* K` and `𝔥` through `ψ : 𝔥 →ₗ⁅k⁆ 𝔤`. -/
def restrict (M : GKModule Ad V) (φ : H →* K) (ψ : 𝔥 →ₗ⁅k⁆ 𝔤)
    (h : ∀ g X, ψ (β g X) = Ad (φ g) (ψ X)) :
    letI := LieRingModule.compLieHom V ψ
    letI := LieModule.compLieHom (R := k) V ψ
    GKModule β V :=
  letI := LieRingModule.compLieHom V ψ
  letI := LieModule.compLieHom (R := k) V ψ
  { ρ := M.ρ.comp φ
    map_lie := fun g X v ↦ by
      rw [LieRingModule.compLieHom_apply, LieRingModule.compLieHom_apply, h]
      exact M.map_lie (φ g) (ψ X) v
    isGFinite := fun v ↦ (M.isGFinite v).comp φ }

/-- On the restriction, `H` acts through `φ`. -/
@[simp]
theorem restrict_ρ (M : GKModule Ad V) (φ : H →* K) (ψ : 𝔥 →ₗ⁅k⁆ 𝔤)
    (h : ∀ g X, ψ (β g X) = Ad (φ g) (ψ X)) :
    letI := LieRingModule.compLieHom V ψ
    letI := LieModule.compLieHom (R := k) V ψ
    (M.restrict φ ψ h).ρ = M.ρ.comp φ :=
  (rfl)

end TauCeti.GKModule
