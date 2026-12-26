/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.RingTheory.RingHom.Etale

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.Perfect.IsPRadical.Basic
import TauCeti.RingTheory.Unramified.Epi

/-!
# Étale algebras with `p`-power radicial structure map

Let `p` be a prime and let `S` be an `R`-algebra in which `p` vanishes, such that every element of
`S` has a `p`-power that comes from `R`. If `S` is unramified over `R`, then `R → S` is surjective
(`Algebra.FormallyUnramified.surjective_algebraMap_of_forall_exists_pow_mem_range`). This file shows
that if `S` is étale over `R` and the kernel of `R → S` consists of nilpotent elements as well, that
is, if `R → S` is `p`-radical (Mathlib's `IsPRadical`), then `R → S` is bijective
(`Algebra.Etale.algebraMap_bijective_of_isPRadical`).

For schemes, the spectrum of a `p`-radical ring map to a ring in which `p` vanishes is a universal
homeomorphism (`TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.SpecMap_of_isPRadical`), and an
étale, universally injective and surjective morphism is an isomorphism
(`AlgebraicGeometry.isIso_of_etale_of_universallyInjective_of_surjective`). Together these give the
bijectivity statement for rings in one universe. The proof here stays within commutative algebra:
the rings may lie in different universes, and the surjectivity statement assumes neither flatness
nor a condition on the kernel.

Both conditions hold when the Frobenius of `R` and that of `S` factor through `f : R → S`, that is,
when there is a map `v : S → R` with `v (f r) = r ^ p` and `f (v s) = s ^ p`. For instance, the
relative Frobenius of an étale algebra is an isomorphism. The version for ring homomorphisms is
`RingHom.Etale.bijective_of_isPRadical`.

Unramifiedness is needed: `𝔽_p[t ^ p] → 𝔽_p[t]` is not surjective. So is the condition on the
kernel: the projection `𝔽_p × 𝔽_p → 𝔽_p` is étale and surjective.

## References

* [Stacks Project, Tag 0EBS](https://stacks.math.columbia.edu/tag/0EBS), for the relative Frobenius
  of an étale morphism.
* [Stacks Project, Tag 025G](https://stacks.math.columbia.edu/tag/025G), for étale universally
  injective morphisms.
-/

public section

namespace Algebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {p : ℕ} [Fact p.Prime]

/-- Let `S` be an étale `R`-algebra in which the prime `p` vanishes. If `R → S` is `p`-radical, that
is, every element of `S` has a `p`-power in the image of `R` and the kernel of `R → S` consists of
nilpotent elements, then `R → S` is bijective. -/
theorem Etale.algebraMap_bijective_of_isPRadical [Etale R S] (hp : (p : S) = 0)
    [IsPRadical (algebraMap R S) p] : Function.Bijective (algebraMap R S) := by
  have : Module.FaithfullyFlat R S :=
    .of_comap_surjective (IsPRadical.isHomeomorph_comap (algebraMap R S) p).surjective
  exact ⟨FaithfulSMul.algebraMap_injective R S,
    FormallyUnramified.surjective_algebraMap_of_forall_exists_pow_mem_range hp
      (IsPRadical.pow_mem _ p)⟩

end Algebra

/-- **An étale ring homomorphism which is `p`-radical is an isomorphism.** Let `p` be a prime which
vanishes in `S`, and let `f : R →+* S` be étale. If every element of `S` has a `p`-power in the
image of `f`, and the kernel of `f` consists of nilpotent elements, then `f` is bijective. This is
the ring-homomorphism form of `Algebra.Etale.algebraMap_bijective_of_isPRadical`. -/
theorem RingHom.Etale.bijective_of_isPRadical {R S : Type*} [CommRing R] [CommRing S] {p : ℕ}
    [Fact p.Prime] {f : R →+* S} (hf : f.Etale) (hp : (p : S) = 0) [IsPRadical f p] :
    Function.Bijective f := by
  algebraize [f]
  have : IsPRadical (algebraMap R S) p := by rwa [RingHom.algebraMap_toAlgebra]
  exact Algebra.Etale.algebraMap_bijective_of_isPRadical hp
