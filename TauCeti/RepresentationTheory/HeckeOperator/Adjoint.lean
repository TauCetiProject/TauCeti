/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeOperator.Basic
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian

/-!
# Double coset operators and invariant sesquilinear forms

Let `ρ` be a representation of a group `G` on a module `W` over a commutative semiring `A` with an
involution, `K` a subgroup of `G` and `B` a `ρ`-invariant sesquilinear form on `W`. On the
`K`-invariant vectors `x`, `y`, pairing the double coset operator `[K g K]` with `B` in either
variable gives `[K : K ∩ g K g⁻¹]` times the pairing with the translate by `g`
(`Representation.sesqForm_doubleCosetOperator_left`,
`Representation.sesqForm_doubleCosetOperator_right`). Hence `[K g K]` and `[K g⁻¹ K]` are adjoint
on `W^K` when `[K : K ∩ g K g⁻¹]` and `[K : K ∩ g⁻¹ K g]` are equal: when `K g K` and `K g⁻¹ K` are
unions of the same finite number of left cosets of `K`, or both of infinitely many
(`Representation.sesqForm_doubleCosetOperator_left_eq_right_inv`). For a unitary representation
`B` is the inner product.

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
  {ρ : Representation A G W} {K : Subgroup G} {g : G}

/-- For an additive map `φ` with `φ (ρ k w) = φ w` for `k ∈ K` and a `K`-invariant vector `x`,
`φ ([K g K] x) = [K : K ∩ g K g⁻¹] • φ (g x)`: each of the translates `ρ(q g) x`, `q ∈ K`, making up
`[K g K] x` has the same image `φ (g x)`, and when there are infinitely many both sides are `0`. -/
private theorem map_doubleCosetOperator_apply {M : Type*} [AddCommMonoid M] (φ : W →+ M)
    (hφ : ∀ k ∈ K, ∀ w, φ (ρ k w) = φ w) {x : W} (hx : x ∈ weightSpace (ρ.comp K.subtype) 1) :
    φ (ρ.doubleCosetOperator K g x) = (ConjAct.toConjAct g • K).relIndex K • φ (ρ g x) := by
  by_cases hfin : (ConjAct.toConjAct g • K).relIndex K = 0
  · simp [ρ.doubleCosetOperator_eq_zero_of_relIndex_eq_zero hfin, hfin]
  have hcard := (Subgroup.isCosetSystem_out_mul K K g).natCard_eq_relIndex
  have : Finite (DoubleCoset.DecompQuotient K K g) := Nat.finite_of_card_ne_zero (hcard ▸ hfin)
  have := Fintype.ofFinite (DoubleCoset.DecompQuotient K K g)
  rw [doubleCosetOperator_apply_eq_finsum g hx, finsum_eq_sum_of_fintype, map_sum, ← hcard,
    Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_mul, mul_apply_eq_comp, hφ _ q.out.property]

variable [StarRing A] {B : W →ₗ⋆[A] W →ₗ[A] A}

/-- For a `ρ`-invariant sesquilinear form `B` and `K`-invariant vectors `x`, `y`, pairing the
double coset operator `[K g K]` in the first variable:
`B ([K g K] x) y = [K : K ∩ g K g⁻¹] • B (g x) y`. -/
theorem sesqForm_doubleCosetOperator_left (hB : ρ.IsInvariantSesqForm B) {x y : W}
    (hx : x ∈ weightSpace (ρ.comp K.subtype) 1) (hy : y ∈ weightSpace (ρ.comp K.subtype) 1) :
    B (ρ.doubleCosetOperator K g x) y = (ConjAct.toConjAct g • K).relIndex K • B (ρ g x) y := by
  refine map_doubleCosetOperator_apply (B.flip y).toAddMonoidHom (fun k hk w ↦ ?_) hx
  have hyk : ρ k y = y := by simpa using mem_weightSpace.1 hy ⟨k, hk⟩
  simpa [hyk] using hB.apply k w y

/-- For a `ρ`-invariant sesquilinear form `B` and `K`-invariant vectors `x`, `y`, pairing the
double coset operator `[K g K]` in the second variable:
`B x ([K g K] y) = [K : K ∩ g K g⁻¹] • B x (g y)`. -/
theorem sesqForm_doubleCosetOperator_right (hB : ρ.IsInvariantSesqForm B) {x y : W}
    (hx : x ∈ weightSpace (ρ.comp K.subtype) 1) (hy : y ∈ weightSpace (ρ.comp K.subtype) 1) :
    B x (ρ.doubleCosetOperator K g y) = (ConjAct.toConjAct g • K).relIndex K • B x (ρ g y) := by
  refine map_doubleCosetOperator_apply (B x).toAddMonoidHom (fun k hk w ↦ ?_) hy
  have hxk : ρ k x = x := by simpa using mem_weightSpace.1 hx ⟨k, hk⟩
  simpa [hxk] using hB.apply k x w

/-- **Adjointness of `[K g K]` and `[K g⁻¹ K]`.** If `[K : K ∩ g K g⁻¹]` and `[K : K ∩ g⁻¹ K g]` are
equal, that is `K g K` and `K g⁻¹ K` are unions of the same finite number of left cosets of `K` or
both of infinitely many (the index of infinite index being `0`), then for every `ρ`-invariant
sesquilinear form `B` the double coset operators `[K g K]` and `[K g⁻¹ K]` are adjoint on the
`K`-invariant vectors: `B ([K g K] x) y = B x ([K g⁻¹ K] y)`. For a unitary representation `B` is
the inner product. -/
theorem sesqForm_doubleCosetOperator_left_eq_right_inv (hB : ρ.IsInvariantSesqForm B)
    (hdeg : (ConjAct.toConjAct g⁻¹ • K).relIndex K = (ConjAct.toConjAct g • K).relIndex K)
    {x y : W} (hx : x ∈ weightSpace (ρ.comp K.subtype) 1)
    (hy : y ∈ weightSpace (ρ.comp K.subtype) 1) :
    B (ρ.doubleCosetOperator K g x) y = B x (ρ.doubleCosetOperator K g⁻¹ y) := by
  rw [sesqForm_doubleCosetOperator_left hB hx hy, sesqForm_doubleCosetOperator_right hB hx hy,
    hdeg, ← hB.apply g x, self_inv_apply]

end Representation
