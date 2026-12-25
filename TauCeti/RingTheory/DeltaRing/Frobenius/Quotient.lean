/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.Ideal.Quotient.Frobenius

/-!
# The Frobenius lift modulo an ideal

Let `A` be a `δ`-ring and `I, J` ideals of `A` with `p ∈ J` such that the Frobenius lift `φ` maps
`I` into `J`. The map `A ⧸ I → A ⧸ J` induced by `φ` is the Frobenius map `Ideal.frobeniusQuot`,
which sends the class of `x` to that of `x ^ p`.

## Main results

* `TauCeti.DeltaRing.quotientMap_frobenius_eq_frobeniusQuot`: the map induced by `φ` is
  `Ideal.frobeniusQuot`.
-/

public section

namespace TauCeti.DeltaRing

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A] {I J : Ideal A}

/-- Modulo an ideal containing `p`, the Frobenius lift is the Frobenius map `Ideal.frobeniusQuot`,
which is `x ↦ x ^ p`. -/
theorem quotientMap_frobenius_eq_frobeniusQuot (hp : (p : A) ∈ J)
    (h : I ≤ J.comap (frobenius p A)) :
    Ideal.quotientMap J (frobenius p A) h =
      Ideal.frobeniusQuot I J p hp fun _ ↦ pow_mem_of_le_comap_frobenius hp h :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.quotientMap_mk, Ideal.frobeniusQuot_mk,
      Ideal.Quotient.eq, frobenius_sub_pow]
    exact J.mul_mem_right _ hp

end TauCeti.DeltaRing
