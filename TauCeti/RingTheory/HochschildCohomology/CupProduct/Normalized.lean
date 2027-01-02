/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildCohomology.CupProduct.Basic
public import TauCeti.RingTheory.HochschildCohomology.Normalized.Basic

/-!
# The cup product of normalized Hochschild cochains

Let `A` be an algebra over a commutative semiring `R`. A Hochschild cochain is normalized when it
vanishes as soon as one of its arguments is `1`. Each argument of the cup product `f ∪ g` is an
argument of `f` or of `g`, so the cup product of two normalized cochains is normalized. The unit
`1 ∈ C⁰(A, A)` is normalized too, as is every cochain of degree zero
(`TauCeti.hochschildBimoduleNormalizedCochains_zero`), so the normalized cochains form a subalgebra
of the Hochschild cochains under the cup product. Over a commutative ring every class in
`HH^•(A, A)` is the class of a normalized cocycle
(`TauCeti.hochschildBimoduleCohomology.exists_mem_hochschildBimoduleNormalizedCochains_mk_eq`), so
the product on Hochschild cohomology can be computed with normalized cocycles alone.

## Main results

* `TauCeti.hochschildCupProduct_mem_hochschildBimoduleNormalizedCochains`: the cup product of
  normalized cochains is normalized.

## References

* J.-L. Loday, *Cyclic Homology*, §1.5.
-/

public section

namespace TauCeti

/-- **The cup product of normalized Hochschild cochains is normalized.** -/
theorem hochschildCupProduct_mem_hochschildBimoduleNormalizedCochains {R A : Type*}
    [CommSemiring R] [Semiring A] [Algebra R A] {p q n : ℕ} (h : p + q = n)
    {f : (Fin p → A) →ₘₗ[R] A} {g : (Fin q → A) →ₘₗ[R] A}
    (hf : f ∈ hochschildBimoduleNormalizedCochains R A A p)
    (hg : g ∈ hochschildBimoduleNormalizedCochains R A A q) :
    hochschildCupProduct R A p q n h f g ∈ hochschildBimoduleNormalizedCochains R A A n := by
  subst h
  refine mem_hochschildBimoduleNormalizedCochains.2 fun a i hi ↦ ?_
  rw [hochschildCupProduct_apply]
  induction i using Fin.addCases with
  | left i => rw [mem_hochschildBimoduleNormalizedCochains.1 hf _ i hi, zero_mul]
  | right j => rw [mem_hochschildBimoduleNormalizedCochains.1 hg _ j hi, mul_zero]

end TauCeti
