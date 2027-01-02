/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Transport of bases in a square of ring maps

A basis for restriction of scalars along a ring map transports across
isomorphisms of the source and the target. The module instances are
explicit to allow specializations to endomorphisms.
-/

public noncomputable section

namespace RingHom

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {R S R' S' ι : Type*} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
  {f : R →+* S} {g : R' →+* S'} (e : R ≃+* R') (d : S ≃+* S')
  (h : ∀ x, d (f x) = g (e x))

/-- Transfer a basis across a commutative square with invertible vertical maps. -/
def transportBasis (b : @Module.Basis ι R S _ _ f.toAlgebra.toModule) :
    @Module.Basis ι R' S' _ _ g.toAlgebra.toModule :=
  letI := f.toAlgebra
  letI := g.toAlgebra
  let l : S ≃ₛₗ[e] S' :=
    { d.toAddEquiv with
      map_smul' := fun r x ↦ (map_mul d (f r) x).trans (congrArg (· * d x) (h r)) }
  b.mapₛₗ l

@[simp]
theorem transportBasis_apply (b : @Module.Basis ι R S _ _ f.toAlgebra.toModule) (i : ι) :
    transportBasis e d h b i = d (b i) := by
  let := f.toAlgebra
  let := g.toAlgebra
  rw [transportBasis, Module.Basis.mapₛₗ_apply]
  rfl

end RingHom
