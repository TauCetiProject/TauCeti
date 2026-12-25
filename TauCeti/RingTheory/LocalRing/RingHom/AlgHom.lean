/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Group.Units.Hom

/-!
# Local algebra homomorphisms

Identities and composites of local algebra homomorphisms are local. These are the versions for
bundled algebra homomorphisms of Mathlib's `isLocalHom_id` and `RingHom.isLocalHom_comp`, which
instance search does not apply to `AlgHom.id` and `AlgHom.comp`.

## Main results

* `AlgHom.isLocalHom_id`: the identity algebra homomorphism is local.
* `AlgHom.isLocalHom_comp`: a composite of local algebra homomorphisms is local.
-/

public section

namespace AlgHom

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C]

variable (R A) in
/-- The identity algebra homomorphism is local. -/
instance isLocalHom_id : IsLocalHom (AlgHom.id R A) where
  map_nonunit _ := id

/-- A composite of local algebra homomorphisms is local. -/
instance isLocalHom_comp (ψ : B →ₐ[R] C) (φ : A →ₐ[R] B) [IsLocalHom ψ] [IsLocalHom φ] :
    IsLocalHom (ψ.comp φ) where
  map_nonunit a ha := .of_map φ a (.of_map ψ (φ a) (by rwa [AlgHom.comp_apply] at ha))

end AlgHom
