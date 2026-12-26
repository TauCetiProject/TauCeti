/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair.StronglyZariskiClosed.OpenMapping
public import TauCeti.RingTheory.Huber.TensorProduct.Quotient.BaseChange

/-!
# Base change of strongly Zariski closed morphisms

Strongly Zariski closed morphisms out of a complete Tate pair are stable under completed base
change. This is the algebraic form of the statement that the pullback of a strongly Zariski closed
subset of an affinoid space is strongly Zariski closed.

## Main results

* `TauCeti.Huber.Pair.completedTensor.isStronglyZariskiClosed_inr`,
  `TauCeti.Huber.Pair.completedTensor.isStronglyZariskiClosed_inl`: let
  `(A, A⁺) → (B, B⁺)` be strongly Zariski closed, with `A` a complete Tate ring and `B` a `T₀`
  Baire space, and let `(A, A⁺) → (C, C⁺)` be adic with `C` complete and Hausdorff. Then the
  coprojections from `(C, C⁺)` to the completed tensor products with `(B, B⁺)` over `A` are
  strongly Zariski closed.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Definition 5.7.
* The library `quantum-topology` (Copyright 2026 Anthropic PBC, Apache 2.0) was consulted for its
  treatment of closed subsets. No code of it is used.
-/

public section

namespace TauCeti.Huber.Pair.completedTensor

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
  [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
  [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] [T0Space B] [BaireSpace B]
  [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C] [IsHuberRing C]
  [CompleteSpace C] [T2Space C]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]
  {S : Pair A} {T : Pair B} (U : Pair C)

/-- **Strongly Zariski closed morphisms are stable under completed base change.** Let
`f : (A, A⁺) → (B, B⁺)` be strongly Zariski closed, with `A` a complete Tate ring and `B` a `T₀`
Baire space. If `C` is complete and Hausdorff, and `A → C` is adic and carries `A⁺` into `C⁺`,
then the right coprojection `(C, C⁺) → (B, B⁺) ⊗̂_A (C, C⁺)` is strongly Zariski closed. -/
theorem isStronglyZariskiClosed_inr (hplus : S.plus ≤ U.plus.comap (algebraMap A C))
    {f : Hom S T} (hf : f.IsStronglyZariskiClosed) (hfA : f.toRingHom = algebraMap A B) :
    (inr A T U).IsStronglyZariskiClosed :=
  (isQuotientMapping_inr U hplus hf.isQuotientMapping hfA).isStronglyZariskiClosed

/-- **Symmetric form of `isStronglyZariskiClosed_inr`**: under the same hypotheses, the left
coprojection `(C, C⁺) → (C, C⁺) ⊗̂_A (B, B⁺)` is strongly Zariski closed. -/
theorem isStronglyZariskiClosed_inl (hplus : S.plus ≤ U.plus.comap (algebraMap A C))
    {f : Hom S T} (hf : f.IsStronglyZariskiClosed) (hfA : f.toRingHom = algebraMap A B) :
    (inl A U T).IsStronglyZariskiClosed :=
  (isQuotientMapping_inl U hplus hf.isQuotientMapping hfA).isStronglyZariskiClosed

end TauCeti.Huber.Pair.completedTensor
