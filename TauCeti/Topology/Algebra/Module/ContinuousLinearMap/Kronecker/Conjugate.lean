/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Star.LinearMap
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Kronecker

/-!
# Kronecker products and conjugation of coordinate operators

Conjugating the entries of a Kronecker product conjugates the entries of both factors. For
continuous linear maps between finite coordinate spaces over a commutative star ring, conjugation
of the entries is Mathlib's intrinsic star `star (toConv f)`, the operator `v ↦ star (f (star v))`,
and `ContinuousLinearMap.intrinsicStar_kronecker` is the resulting identity. It is the identity of
transition matrices behind the isomorphism between the conjugate of a tensor product of complex
vector bundles and the tensor product of the conjugates.
-/

public section

open WithConv

namespace ContinuousLinearMap

variable {R : Type*} [CommSemiring R] [StarRing R] [TopologicalSpace R] [ContinuousStar R]
  {m n m' n' : ℕ}

/-- Conjugating a Kronecker product conjugates both factors. -/
@[simp] theorem intrinsicStar_kronecker (f : (Fin m → R) →L[R] (Fin m' → R))
    (g : (Fin n → R) →L[R] (Fin n' → R)) :
    star (toConv (f.kronecker g)) =
      toConv ((star (toConv f)).ofConv.kronecker (star (toConv g)).ofConv) := by
  ext v k
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp [Pi.star_def]

end ContinuousLinearMap
