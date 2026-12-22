/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finiteness of the first factor of a finite composite

Let `f : A →+* B` and `g : B →+* C` be ring homomorphisms with `g ∘ f` finite and `g` injective.
If `A` is noetherian then `f` is finite: through `g`, the ring `B` is an `A`-submodule of the
finite, hence noetherian, `A`-module `C`. Mathlib's `RingHom.Finite.of_comp_finite` is the companion
statement for the second factor `g`, which needs neither hypothesis.

A typical use is a map of invariant rings `A → B` followed by an injective restriction map `B → C`
to a ring over which finiteness can be computed, for instance the coordinate ring of a torus.

Noetherianity of `A` cannot be dropped: if an ideal `I` of `A` is not finitely generated, the
subring `A ⊕ Iε` of the dual numbers `A[ε] = A ⊕ Aε` is not a finite `A`-module, although `A[ε]`
is.
-/

public section

namespace RingHom.Finite

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- If `g ∘ f` is finite, `g` is injective and `A` is noetherian, then `f` is finite. -/
theorem of_comp_finite_of_injective [IsNoetherianRing A] {f : A →+* B} {g : B →+* C}
    (hg : Function.Injective g) (h : (g.comp f).Finite) : f.Finite := by
  algebraize [f, g.comp f]
  have : IsNoetherian A C := isNoetherian_of_isNoetherianRing_of_finite A C
  let g' : B →ₐ[A] C := { g with commutes' := fun _ ↦ rfl }
  exact Module.Finite.of_injective g'.toLinearMap hg

end RingHom.Finite

namespace AlgHom.Finite

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [Algebra R A]
  [Algebra R B] [Algebra R C]

/-- If `g ∘ f` is finite, `g` is injective and `A` is noetherian, then `f` is finite. -/
theorem of_comp_finite_of_injective [IsNoetherianRing A] {f : A →ₐ[R] B} {g : B →ₐ[R] C}
    (hg : Function.Injective g) (h : (g.comp f).Finite) : f.Finite :=
  RingHom.Finite.of_comp_finite_of_injective (g := g.toRingHom) hg h

end AlgHom.Finite
