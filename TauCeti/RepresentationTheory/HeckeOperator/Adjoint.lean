/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeOperator.Basic

/-!
# Double coset operators and invariant sesquilinear forms

Let `ρ` be a representation of a group `G` on a module `W` over a commutative semiring `A`, `K` a
subgroup of `G` and `B` a form on `W`, sesquilinear for a ring endomorphism `σ` of `A` and invariant
under `ρ`: `B (g x) (g y) = B x y`. If `σ` is the conjugation of a star ring, this invariance is
`Representation.IsInvariantSesqForm`. On the `K`-invariant vectors `x`, `y`, pairing the double
coset operator `[K g K]` with `B` in either variable gives `[K : K ∩ g K g⁻¹]` times the pairing
with the translate by `g` (`Representation.sesqForm_doubleCosetOperator_left`,
`Representation.sesqForm_doubleCosetOperator_right`), as pairing with a `K`-invariant vector is a
`K`-invariant additive map (`Representation.map_doubleCosetOperator_apply`). Hence `[K g K]` and
`[K g⁻¹ K]` are adjoint on `W^K` when `[K : K ∩ g K g⁻¹]` and `[K : K ∩ g⁻¹ K g]` are equal: when
`K g K` and `K g⁻¹ K` are unions of the same finite number of left cosets of `K`, or both of
infinitely many (`Representation.sesqForm_doubleCosetOperator_left_eq_right_inv`). For a unitary
representation `B` is the inner product.

## Main results

* `Representation.sesqForm_doubleCosetOperator_left`,
  `Representation.sesqForm_doubleCosetOperator_right`: `B ([K g K] x) y` and `B x ([K g K] y)`.
* `Representation.sesqForm_doubleCosetOperator_left_eq_right_inv`: adjointness of `[K g K]` and
  `[K g⁻¹ K]`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press, 1971, ch. 3.

The statements follow grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic PBC), `Lib/Adelic/TraceFormula/LineStabiliser.lean` (`New.inner_lineRaise`).
-/

public section

open scoped Pointwise

namespace Representation

variable {A G W : Type*} [CommSemiring A] [Group G] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G W} {K : Subgroup G} {g : G} {σ : A →+* A} {B : W →ₛₗ[σ] W →ₗ[A] A}

/-- For a `ρ`-invariant sesquilinear form `B` and `K`-invariant vectors `x`, `y`, pairing the
double coset operator `[K g K]` in the first variable:
`B ([K g K] x) y = [K : K ∩ g K g⁻¹] • B (g x) y`. -/
theorem sesqForm_doubleCosetOperator_left (hB : ∀ g u v, B (ρ g u) (ρ g v) = B u v)
    {x y : W} (hx : x ∈ weightSpace (ρ.comp K.subtype) 1)
    (hy : y ∈ weightSpace (ρ.comp K.subtype) 1) :
    B (ρ.doubleCosetOperator K g x) y = (ConjAct.toConjAct g • K).relIndex K • B (ρ g x) y := by
  refine map_doubleCosetOperator_apply (B.flip y).toAddMonoidHom (fun k hk ↦ ?_) hx
  have hyk : ρ k y = y := by simpa using mem_weightSpace.1 hy ⟨k, hk⟩
  simpa [hyk] using hB k (ρ g x) y

/-- For a `ρ`-invariant sesquilinear form `B` and `K`-invariant vectors `x`, `y`, pairing the
double coset operator `[K g K]` in the second variable:
`B x ([K g K] y) = [K : K ∩ g K g⁻¹] • B x (g y)`. -/
theorem sesqForm_doubleCosetOperator_right (hB : ∀ g u v, B (ρ g u) (ρ g v) = B u v)
    {x y : W} (hx : x ∈ weightSpace (ρ.comp K.subtype) 1)
    (hy : y ∈ weightSpace (ρ.comp K.subtype) 1) :
    B x (ρ.doubleCosetOperator K g y) = (ConjAct.toConjAct g • K).relIndex K • B x (ρ g y) := by
  refine map_doubleCosetOperator_apply (B x).toAddMonoidHom (fun k hk ↦ ?_) hy
  have hxk : ρ k x = x := by simpa using mem_weightSpace.1 hx ⟨k, hk⟩
  simpa [hxk] using hB k x (ρ g y)

/-- **Adjointness of `[K g K]` and `[K g⁻¹ K]`.** If `[K : K ∩ g K g⁻¹]` and `[K : K ∩ g⁻¹ K g]` are
equal, that is `K g K` and `K g⁻¹ K` are unions of the same finite number of left cosets of `K` or
both of infinitely many (the index of infinite index being `0`), then for every `ρ`-invariant
sesquilinear form `B` the double coset operators `[K g K]` and `[K g⁻¹ K]` are adjoint on the
`K`-invariant vectors: `B ([K g K] x) y = B x ([K g⁻¹ K] y)`. For a unitary representation `B` is
the inner product. -/
theorem sesqForm_doubleCosetOperator_left_eq_right_inv
    (hB : ∀ g u v, B (ρ g u) (ρ g v) = B u v)
    (hdeg : (ConjAct.toConjAct g⁻¹ • K).relIndex K = (ConjAct.toConjAct g • K).relIndex K)
    {x y : W} (hx : x ∈ weightSpace (ρ.comp K.subtype) 1)
    (hy : y ∈ weightSpace (ρ.comp K.subtype) 1) :
    B (ρ.doubleCosetOperator K g x) y = B x (ρ.doubleCosetOperator K g⁻¹ y) := by
  rw [sesqForm_doubleCosetOperator_left hB hx hy, sesqForm_doubleCosetOperator_right hB hx hy,
    hdeg, ← hB g x, self_inv_apply]

end Representation
