/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Tensor.Pi.LinearCharacter
public import TauCeti.RepresentationTheory.Whittaker.Model

/-!
# Genericity for finite products of general linear groups

Let `k` be an integral domain. An external tensor product over `k` of representations of general
linear groups, possibly of different ranks and over different rings, has a nonzero Whittaker
functional for the product of the characters exactly when each factor is generic. All factors have
to be generic: a trivial representation of `GL₂`, which is not generic for a nontrivial character
(`Representation.not_isWhittakerGeneric_of_forall_apply_eq_self`), spoils the genericity of its
external tensor product with any representation.

## Main results

* `Representation.nontrivial_intertwiningMap_piExternalTensor_iff_isWhittakerGeneric`: genericity
  for a finite product of general linear groups, over an integral domain.
-/

public section

open TauCeti Matrix TauCeti.UpperUnitriangularGroup

namespace Representation

variable {ι : Type*}

/-- **Genericity for a finite product of general linear groups**: the external tensor product of
representations `ρ i` of `GL_{n i + 1}(R i)` over an integral domain `k` has a nonzero Whittaker
functional, for the product of the characters of the unitriangular groups given by the `ψ i`,
exactly when each `ρ i` is generic for `ψ i`. -/
theorem nontrivial_intertwiningMap_piExternalTensor_iff_isWhittakerGeneric [Fintype ι]
    {k : Type*} [CommRing k] [IsDomain k] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] {n : ι → ℕ} {R : ι → Type*} [∀ i, CommRing (R i)]
    (ρ : ∀ i, Representation k (GL (Fin (n i + 1)) (R i)) (V i)) (ψ : ∀ i, AddChar (R i) kˣ) :
    Nontrivial (IntertwiningMap
      ((piExternalTensor ρ).comp (MonoidHom.piMap fun i ↦
        (upperUnitriangularGroup (Fin (n i + 1)) (R i)).subtype))
      (ofLinearCharacter (∏ i, (adjacentChar (ψ i) 1).comp (Pi.evalMonoidHom _ i)))) ↔
      ∀ i, (ρ i).IsWhittakerGeneric (ψ i) := by
  simp only [Equiv.nontrivial_intertwiningMap_comp_piMap_iff (.refl _),
    isWhittakerGeneric_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot,
    (whittakerFunctionalsIntertwiningMapEquiv _ _).toEquiv.nontrivial_congr]

end Representation
