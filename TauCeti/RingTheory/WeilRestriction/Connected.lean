/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.RingTheory.WeilRestriction.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RingTheory.Idempotents.Connected.Geometric
import TauCeti.RingTheory.Idempotents.Connected.ScalarExtension
import TauCeti.RingTheory.WeilRestriction.BaseChangeSplitting

/-!
# Geometric connectedness of Weil restrictions

Let `B` be a finite étale algebra over a field `k`, for instance a finite separable field extension,
and let `X = Spec C` be an affine scheme over `B` with geometrically connected fibres. Then the Weil
restriction `Res_{B/k} X` is geometrically connected. Indeed, over an algebraic closure `Ω` of `k`
it becomes the product of the base changes of `X` along the homomorphisms `B → Ω`
(`TauCeti.Algebra.WeilRestriction.baseChangeSplittingAlgEquiv`).

That `B` is étale cannot be dropped. For `B = k[ε]` with `ε² = 0` and `C = B[x] / (x² - ε)` the Weil
restriction is empty, because `(x₀ + x₁ ε)² = ε` means `x₀² = 0` and `2 * x₀ * x₁ = 1`.

## Main results

* `TauCeti.Algebra.WeilRestriction.connectedSpace_primeSpectrum_tensorProduct`: the Weil restriction
  is connected over every field extension of `k`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.i.
-/

public section

open PrimeSpectrum
open scoped TensorProduct

namespace TauCeti.Algebra.WeilRestriction

universe u

/-- **The Weil restriction of a geometrically connected affine scheme along a finite étale algebra
is geometrically connected.** Let `C` be an algebra over a finite étale `k`-algebra `B`, such that
the spectrum of `C ⊗[B] F` is connected for every field `F` over `B`. Then the spectrum of
`WeilRestriction k B C ⊗[k] K` is connected for every field `K` over `k`. -/
theorem connectedSpace_primeSpectrum_tensorProduct (k : Type u) {B C : Type*} [Field k]
    [CommRing B] [Algebra k B] [Module.Finite k B] [Algebra.FormallyEtale k B] [CommRing C]
    [Algebra B C]
    (hC : ∀ (F : Type u) [Field F] [Algebra B F], ConnectedSpace (PrimeSpectrum (C ⊗[B] F)))
    (K : Type*) [Field K] [Algebra k K] :
    ConnectedSpace (PrimeSpectrum (WeilRestriction k B C ⊗[k] K)) := by
  let Ω := AlgebraicClosure k
  have := Algebra.IsFiniteSplit.finite_algHom k Ω B
  have : ConnectedSpace (PrimeSpectrum (Ω ⊗[k] WeilRestriction k B C)) := by
    refine (homeomorphOfRingEquiv
      (baseChangeSplittingAlgEquiv k B Ω C).toRingEquiv).connectedSpace_iff.2 <|
        connectedSpace_primeSpectrum_piTensorProduct_of_forall_field fun τ F _ _ ↦ ?_
    let _ := τ.toRingHom.toAlgebra
    have : ConnectedSpace (PrimeSpectrum (Conjugate C τ)) :=
      (homeomorphOfRingEquiv ((conjugateTensorProductAlgEquiv C τ).toRingEquiv.trans
        (Algebra.TensorProduct.comm B Ω C).toRingEquiv)).connectedSpace_iff.2 (hC Ω)
    exact connectedSpace_primeSpectrum_tensorProduct_of_isAlgClosed Ω _ F
  exact connectedSpace_primeSpectrum_tensorProduct_of_isAlgClosed_tensorProduct k _ Ω K

end TauCeti.Algebra.WeilRestriction
