/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RepresentationTheory.Quiver.Preprojective.Deformed.Basic
public import TauCeti.RingTheory.Idempotents.Module

/-!
# The trace identity for modules over a deformed preprojective algebra

Let `M` be a module over the deformed preprojective algebra `Π^λ(Q)` of a finite quiver over a
field `k`, finite-dimensional over `k`, and write `e_v M` for the image of the action of the vertex
idempotent `e_v`. The preprojective relator `∑_a (a a* - a* a)` is a sum of commutators, so it acts
on `M` with trace zero; in `Π^λ(Q)` it equals `∑_v λ_v e_v`, and the idempotent `e_v` acts with
trace `dim (e_v M)`. Hence

```text
∑_v λ_v dim (e_v M) = 0  in k
```

(`TauCeti.sum_mul_finrank_range_lsmul_deformedPreprojectiveMk_doubledVertexIdempotent_eq_zero`).

Since the `e_v` are complete orthogonal idempotents, the dimensions `dim (e_v M)` add up to
`dim M`. So if `λ` is a constant `c ≠ 0` and `k` has characteristic zero, then `c dim M = 0` forces
`M = 0` (`TauCeti.subsingleton_of_deformedPreprojectiveAlgebra_of_forall_eq_of_ne_zero`). For the
one-vertex quiver with one loop `a` and `λ = 1` the algebra is the first Weyl algebra
`k⟨a, a*⟩/(a a* - a* a - 1)`, and this is the classical fact that it has no nonzero
finite-dimensional module in characteristic zero. In
characteristic `p` the identity, being an equation in `k`, only sees the dimensions modulo `p`, and
the Weyl algebra does have modules of dimension `p`.

The identity constrains the dimension vectors `(dim (e_v M))_v` of finite-dimensional modules,
which makes it a test for comparing deformed preprojective algebras with different weights through
their finite-dimensional modules.

## Main results

* `TauCeti.sum_mul_finrank_range_lsmul_deformedPreprojectiveMk_doubledVertexIdempotent_eq_zero`: the
  trace identity `∑_v λ_v dim (e_v M) = 0`.
* `TauCeti.sum_finrank_range_lsmul_deformedPreprojectiveMk_doubledVertexIdempotent`:
  `∑_v dim (e_v M) = dim M`.
* `TauCeti.subsingleton_of_deformedPreprojectiveAlgebra_of_forall_eq_of_ne_zero`: for a constant
  nonzero weight in characteristic zero, every finite-dimensional module is zero.

## References

* W. Crawley-Boevey and M. P. Holland, *Noncommutative deformations of Kleinian singularities*,
  Duke Math. J. 92 (1998), 605–635.
* W. Crawley-Boevey, *Geometry of the moment map for representations of quivers*, Compositio
  Math. 126 (2001), 257–293.
-/

public section

namespace TauCeti

open _root_.Quiver PathAlgebra Module Pointwise

universe u v w w'

variable {k : Type w} [Field k] {Q : Type u} [Quiver.{v} Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)] {l : Q → k}
  {M : Type w'} [AddCommGroup M] [Module k M] [Module (deformedPreprojectiveAlgebra k Q l) M]
  [IsScalarTower k (deformedPreprojectiveAlgebra k Q l) M] [FiniteDimensional k M]

omit [FiniteDimensional k M] in
/-- The class of the preprojective relator acts on a module with trace zero, being a sum of
commutators. -/
private theorem trace_lsmul_deformedPreprojectiveMk_preprojectiveRelator :
    LinearMap.trace k M (Algebra.lsmul k k M
      (deformedPreprojectiveMk k Q l (preprojectiveRelator k Q))) = 0 := by
  rw [preprojectiveRelator_def]
  simp only [map_sum]
  refine Finset.sum_eq_zero fun i _ =>
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => ?_
  rw [← ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem,
    ← ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem, map_sub, map_sub, map_mul, map_mul,
    map_mul, map_mul, map_sub, LinearMap.trace_mul_comm, sub_self]

/-- A vertex idempotent acts on a finite-dimensional module with trace the dimension of its image
`e_v M`. -/
private theorem trace_lsmul_deformedPreprojectiveMk_doubledVertexIdempotent (v : Q) :
    LinearMap.trace k M (Algebra.lsmul k k M
      (deformedPreprojectiveMk k Q l (doubledVertexIdempotent k v))) =
      finrank k (LinearMap.range (Algebra.lsmul k k M
        (deformedPreprojectiveMk k Q l (doubledVertexIdempotent k v)))) := by
  have h : IsIdempotentElem (Algebra.lsmul k k M
      (deformedPreprojectiveMk k Q l (doubledVertexIdempotent k v))) :=
    IsIdempotentElem.map (IsIdempotentElem.map (doubledVertexIdempotent_mul_self k v)
      (deformedPreprojectiveMk k Q l)) (Algebra.lsmul k k M)
  exact (LinearMap.IsIdempotentElem.isProj_range _ h).trace

/-- **The trace identity**: for a module `M` over the deformed preprojective algebra `Π^λ(Q)` over
a field, finite-dimensional over the field, `∑_v λ_v dim (e_v M) = 0`, where `e_v M` is the image of
the action of the vertex idempotent `e_v`. -/
theorem sum_mul_finrank_range_lsmul_deformedPreprojectiveMk_doubledVertexIdempotent_eq_zero :
    ∑ v : Q, l v * (finrank k (LinearMap.range (Algebra.lsmul k k M
      (deformedPreprojectiveMk k Q l (doubledVertexIdempotent k v)))) : k) = 0 := by
  have h := trace_lsmul_deformedPreprojectiveMk_preprojectiveRelator (l := l) (M := M)
  simpa only [deformedPreprojectiveMk_preprojectiveRelator, map_sum, map_smul, smul_eq_mul,
    trace_lsmul_deformedPreprojectiveMk_doubledVertexIdempotent] using h

/-- The dimensions of the pieces `e_v M` of a finite-dimensional module over `Π^λ(Q)` add up to
the dimension of `M`. This is the Peirce dimension count
`TauCeti.finrank_eq_sum_finrank_smul_top` for the vertex idempotents. -/
theorem sum_finrank_range_lsmul_deformedPreprojectiveMk_doubledVertexIdempotent :
    ∑ v : Q, finrank k (LinearMap.range (Algebra.lsmul k k M
      (deformedPreprojectiveMk k Q l (doubledVertexIdempotent k v)))) = finrank k M := by
  rw [finrank_eq_sum_finrank_smul_top (S := k) (M := M)
    ((completeOrthogonalIdempotents_doubledVertexIdempotent k).map
      (deformedPreprojectiveMk k Q l).toRingHom)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Submodule.pointwise_smul_def, Submodule.map_top]
  -- Both sides are the range of the action of the class of `e_v` on `M`.
  exact congrArg (fun f => finrank k (LinearMap.range f)) <| LinearMap.ext fun x => by
    rw [Algebra.lsmul_coe, DistribSMul.toLinearMap_apply, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- **A deformed preprojective algebra with a constant nonzero weight has no nonzero
finite-dimensional module in characteristic zero.** For the one-vertex quiver with one loop and
weight `1` this is the statement for the first Weyl algebra. -/
theorem subsingleton_of_deformedPreprojectiveAlgebra_of_forall_eq_of_ne_zero [CharZero k] {c : k}
    (hl : ∀ v, l v = c) (hc : c ≠ 0) : Subsingleton M := by
  have h := sum_mul_finrank_range_lsmul_deformedPreprojectiveMk_doubledVertexIdempotent_eq_zero
    (l := l) (M := M)
  simp only [hl, ← Finset.mul_sum, ← Nat.cast_sum,
    sum_finrank_range_lsmul_deformedPreprojectiveMk_doubledVertexIdempotent, mul_eq_zero, hc,
    false_or, Nat.cast_eq_zero] at h
  exact finrank_zero_iff.mp h

end TauCeti
