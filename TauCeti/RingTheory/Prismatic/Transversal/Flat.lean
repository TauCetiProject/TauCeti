/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Flat.Basic
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Invertible
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.RingTheory.Flat.CompletelyFlat.Regular

/-!
# Flat maps of prisms and transversality

A prism `(A, I)` is transversal when `A ⧸ I` has no `p`-torsion (`TauCeti.Prism.IsTransversal`).
This file shows that flat maps of prisms `(A, I) → (B, J)` preserve transversality and that
faithfully flat ones reflect it (Bhatt and Lurie, Remark 2.1.8, for the oriented case).

Write `B ⧸ J = A ⧸ I ⊗[A] B`, as `J = I B`. Since `p` kills `(A ⧸ I) ⧸ p`, and `p` and `I` kill
`(A ⧸ I)[p]`, both have vanishing higher `Tor` with the `(p, I)`-completely flat `A`-module `B`
(`TauCeti.DerivedDeRham.IsCompletelyFlatModule.isSMulRegular_tensorProduct`). For the converse one
uses moreover that `Tor₁^A(A ⧸ I, B) = 0`, as `I` and `J = I B` are invertible
(`Ideal.isZero_Tor_one_quotient_of_invertible_map`), and that a module killed by `p` and `I` is zero
once its tensor product with `B` is
(`TauCeti.DerivedDeRham.IsCompletelyFaithfullyFlatModule.isSMulRegular_of_tensorProduct`).

## Main results

* `TauCeti.Prism.Hom.IsFlat.isTransversal`: the target of a flat map out of a transversal prism is
  transversal.
* `TauCeti.Prism.Hom.IsFaithfullyFlat.isTransversal_iff`: along a faithfully flat map of prisms,
  the source is transversal exactly when the target is.

## References

* B. Bhatt and J. Lurie, *Absolute prismatic cohomology*, arXiv:2201.06120, Definition 2.1.3 and
  Remark 2.1.8.
-/

public section

universe u

namespace TauCeti.Prism

open DerivedDeRham TensorProduct

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B] [DeltaRing p A]
  [DeltaRing p B] {P : Prism p A} {Q : Prism p B}

/-- A prism `(A, I)` is transversal exactly when `p`, as an element of `A`, is a nonzerodivisor on
the `A`-module `A ⧸ I`. -/
private lemma isTransversal_iff_isSMulRegular (P : Prism p A) :
    P.IsTransversal ↔ IsSMulRegular (A ⧸ P.ideal) (p : A) := by
  rw [isTransversal_iff, ← isSMulRegular_algebraMap_iff (A ⧸ P.ideal), map_natCast]
  -- left regularity in a ring is regularity of its action on itself
  rfl

/-- The target `(B, J)` of a map of prisms `f : (A, I) → (B, J)` is transversal exactly when `p` is
a nonzerodivisor on `A ⧸ I ⊗[A] B`, with `B` an `A`-algebra through `f`. -/
private lemma isTransversal_iff_isSMulRegular_tensorProduct (f : Hom P Q) :
    letI := f.toRingHom.toAlgebra
    Q.IsTransversal ↔ IsSMulRegular ((A ⧸ P.ideal) ⊗[A] (ModuleCat.of A B)) (p : A) := by
  let := f.toRingHom.toAlgebra
  have h : P.ideal • (⊤ : Submodule A B) = Q.ideal.restrictScalars A := by
    rw [Ideal.smul_top_eq_map, RingHom.algebraMap_toAlgebra, f.map_ideal_eq]
  rw [LinearEquiv.isSMulRegular_congr (quotTensorEquivQuotSMul (ModuleCat.of A B) P.ideal),
    LinearEquiv.isSMulRegular_congr (Submodule.quotEquivOfEq _ _ h),
    LinearEquiv.isSMulRegular_congr (Submodule.Quotient.restrictScalarsEquiv A Q.ideal),
    ← isSMulRegular_algebraMap_iff B, map_natCast]
  exact isTransversal_iff_isSMulRegular Q

/-- **Flat maps of prisms preserve transversality** (Bhatt and Lurie, Remark 2.1.8). If
`(A, I) → (B, J)` is a flat map of prisms and `A ⧸ I` has no `p`-torsion, then neither has
`B ⧸ J`. -/
theorem Hom.IsFlat.isTransversal {f : Hom P Q} (hf : f.IsFlat) (hP : P.IsTransversal) :
    Q.IsTransversal := by
  let := f.toRingHom.toAlgebra
  exact (isTransversal_iff_isSMulRegular_tensorProduct f).2 <|
    ((f.isFlat_iff_of_toRingHom_eq_algebraMap rfl).1 hf).isSMulRegular_tensorProduct
      (P.ideal.isTorsionBySet_of_isScalarTower (A ⧸ P.ideal))
      ((isTransversal_iff_isSMulRegular P).1 hP)

/-- **Faithfully flat maps of prisms reflect transversality** (Bhatt and Lurie, Remark 2.1.8). If
`(A, I) → (B, J)` is a faithfully flat map of prisms, then `A ⧸ I` has no `p`-torsion exactly when
`B ⧸ J` has none. -/
theorem Hom.IsFaithfullyFlat.isTransversal_iff {f : Hom P Q} (hf : f.IsFaithfullyFlat) :
    P.IsTransversal ↔ Q.IsTransversal := by
  refine ⟨hf.isFlat.isTransversal, fun hQ ↦ ?_⟩
  let := f.toRingHom.toAlgebra
  have : Module.Invertible B (P.ideal.map (algebraMap A B)) := by
    rw [RingHom.algebraMap_toAlgebra, f.map_ideal_eq]
    infer_instance
  exact (isTransversal_iff_isSMulRegular P).2 <|
    ((f.isFaithfullyFlat_iff_of_toRingHom_eq_algebraMap rfl).1 hf).isSMulRegular_of_tensorProduct
      (P.ideal.isTorsionBySet_of_isScalarTower (A ⧸ P.ideal))
      (Ideal.isZero_Tor_one_quotient_of_invertible_map P.ideal)
      ((isTransversal_iff_isSMulRegular_tensorProduct f).1 hQ)

end TauCeti.Prism
