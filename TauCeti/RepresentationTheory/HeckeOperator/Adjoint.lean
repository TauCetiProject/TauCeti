/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeOperator.Basic

/-!
# Double coset operators and invariant sesquilinear pairings

Let `ρ` and `ρ'` be representations of a group `G` on modules `W` and `W'` over a commutative
semiring `A`, `K` a subgroup of `G` and `B` an invariant pairing of `ρ` and `ρ'`: it is linear in
`W'` and semilinear in `W` along an endomorphism of `A`, and `B (ρ g x) (ρ' g y) = B x y`. Examples
are the bilinear pairing of a representation with its dual and, for an involution of `A`, a
`ρ`-invariant sesquilinear form on `W` (`Representation.IsInvariantSesqForm`). On the
`K`-invariant vectors `x`, `y`, pairing the double coset operator `[K g K]` with `B` in either
variable gives `[K : K ∩ g K g⁻¹]` times the pairing with the translate by `g`
(`Representation.sesqForm_doubleCosetOperator_left`,
`Representation.sesqForm_doubleCosetOperator_right`), as pairing with a `K`-invariant vector is a
`K`-invariant additive map (`Representation.map_doubleCosetOperator_apply`). Hence `[K g K]` and
`[K g⁻¹ K]` are adjoint on the `K`-invariant vectors when `[K : K ∩ g K g⁻¹]` and
`[K : K ∩ g⁻¹ K g]` are equal: when `K g K` and `K g⁻¹ K` are unions of the same finite number of
left cosets of `K`, or both of infinitely many
(`Representation.sesqForm_doubleCosetOperator_left_eq_right_inv`). For a unitary representation `B`
is the inner product.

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

variable {A G W W' Z : Type*} [CommSemiring A] [Group G] [AddCommMonoid W] [Module A W]
  [AddCommMonoid W'] [Module A W'] [AddCommMonoid Z] [Module A Z]
  {ρ : Representation A G W} {ρ' : Representation A G W'} {K : Subgroup G} {g : G}
  {σ : A →+* A} {B : W →ₛₗ[σ] W' →ₗ[A] Z}

/-- For an invariant sesquilinear pairing `B` of `ρ` and `ρ'` and `K`-invariant vectors `x`, `y`,
pairing the double coset operator `[K g K]` in the first variable:
`B ([K g K] x) y = [K : K ∩ g K g⁻¹] • B (g x) y`. -/
theorem sesqForm_doubleCosetOperator_left (hB : ∀ g x y, B (ρ g x) (ρ' g y) = B x y) {x : W}
    {y : W'} (hx : x ∈ weightSpace (ρ.comp K.subtype) 1)
    (hy : y ∈ weightSpace (ρ'.comp K.subtype) 1) :
    B (ρ.doubleCosetOperator K g x) y = (ConjAct.toConjAct g • K).relIndex K • B (ρ g x) y := by
  refine map_doubleCosetOperator_apply (B.flip y).toAddMonoidHom (fun k hk ↦ ?_) hx
  have hyk : ρ' k y = y := by simpa using mem_weightSpace.1 hy ⟨k, hk⟩
  simpa [hyk] using hB k (ρ g x) y

/-- For an invariant sesquilinear pairing `B` of `ρ` and `ρ'` and `K`-invariant vectors `x`, `y`,
pairing the double coset operator `[K g K]` in the second variable:
`B x ([K g K] y) = [K : K ∩ g K g⁻¹] • B x (g y)`. -/
theorem sesqForm_doubleCosetOperator_right (hB : ∀ g x y, B (ρ g x) (ρ' g y) = B x y) {x : W}
    {y : W'} (hx : x ∈ weightSpace (ρ.comp K.subtype) 1)
    (hy : y ∈ weightSpace (ρ'.comp K.subtype) 1) :
    B x (ρ'.doubleCosetOperator K g y) = (ConjAct.toConjAct g • K).relIndex K • B x (ρ' g y) := by
  refine map_doubleCosetOperator_apply (B x).toAddMonoidHom (fun k hk ↦ ?_) hy
  have hxk : ρ k x = x := by simpa using mem_weightSpace.1 hx ⟨k, hk⟩
  simpa [hxk] using hB k x (ρ' g y)

/-- **Adjointness of `[K g K]` and `[K g⁻¹ K]`.** If `[K : K ∩ g K g⁻¹]` and `[K : K ∩ g⁻¹ K g]` are
equal, that is `K g K` and `K g⁻¹ K` are unions of the same finite number of left cosets of `K` or
both of infinitely many (the index of infinite index being `0`), then for every invariant
sesquilinear pairing `B` of `ρ` and `ρ'` the double coset operators `[K g K]` and `[K g⁻¹ K]` are
adjoint on the `K`-invariant vectors: `B ([K g K] x) y = B x ([K g⁻¹ K] y)`. For a unitary
representation `ρ = ρ'` the pairing `B` is the inner product. -/
theorem sesqForm_doubleCosetOperator_left_eq_right_inv
    (hB : ∀ g x y, B (ρ g x) (ρ' g y) = B x y)
    (hdeg : (ConjAct.toConjAct g⁻¹ • K).relIndex K = (ConjAct.toConjAct g • K).relIndex K)
    {x : W} {y : W'} (hx : x ∈ weightSpace (ρ.comp K.subtype) 1)
    (hy : y ∈ weightSpace (ρ'.comp K.subtype) 1) :
    B (ρ.doubleCosetOperator K g x) y = B x (ρ'.doubleCosetOperator K g⁻¹ y) := by
  rw [sesqForm_doubleCosetOperator_left hB hx hy, sesqForm_doubleCosetOperator_right hB hx hy,
    hdeg, ← hB g x, self_inv_apply]

end Representation
