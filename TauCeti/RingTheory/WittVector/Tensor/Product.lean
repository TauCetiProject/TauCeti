/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.WittVector.Basic
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.WittVector.Units

/-!
# Tensor products of Witt vectors over a reduced ring with the ideal `(p)`

The Witt vectors `W(S)` of a reduced ring `S` have no `p`-torsion. So for every algebra structure
of `W(S)` over `W(R)`, for instance the one of a ring map `R → S`, the map
`W(S) ⊗ (p) → W(S) ⊗ W(R)` is injective, that is, `Tor₁(W(S), W(R) ⧸ p) = 0`, although `W(S)` need
not be flat over `W(R)`. This is the hypothesis under which filtrations with projective graded
pieces over `W(R) ⧸ p` can be base changed to `W(S)` (`Ideal.DemazureFiltration.baseChange`).

## Main results

* `TauCeti.WittVector.lTensor_subtype_span_p_injective_of_isReduced`: the map
  `W(S) ⊗ (p) → W(S) ⊗ W(R)` is injective if `S` is reduced.
-/

public section

open Function

namespace TauCeti.WittVector

open _root_.WittVector

/-- For a reduced ring `S` and any algebra structure of `W(S)` over `W(R)`, the map
`W(S) ⊗ (p) → W(S) ⊗ W(R)` is injective. -/
theorem lTensor_subtype_span_p_injective_of_isReduced {p : ℕ} [Fact p.Prime] {R S : Type*}
    [CommRing R] [CommRing S] [IsReduced S]
    [Algebra (WittVector p R) (WittVector p S)] :
    Injective ((Ideal.span {(p : WittVector p R)}).subtype.lTensor (WittVector p S)) := by
  -- `W(S)` has no `p`-torsion.
  exact (LinearMap.lTensor_inj_iff_rTensor_inj _ _).2
    (isSMulRegular_p_of_isReduced _).span_singleton_subtype_rTensor_injective

end TauCeti.WittVector
