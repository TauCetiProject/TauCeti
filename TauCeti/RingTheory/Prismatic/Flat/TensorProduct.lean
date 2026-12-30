/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Flat.Basic
import TauCeti.RingTheory.Flat.CompletelyFlat.Quotient

/-!
# Base change of flat maps of prisms at finite levels

Let `(A, I) → (B, J)` and `(A, I) → (C, K)` be maps of prisms, the second of them flat. The tensor
product `B ⊗[A] C` need not be flat over `B`, but its reductions modulo the powers of `(p, J)` are:
they are base changes of the reductions of `C` modulo the powers of `(p, I)`.

## Main results

* `TauCeti.Prism.Hom.IsFlat.flat_quotient_tensorProduct`: flatness of `B ⊗[A] C` modulo
  `(p, J) ^ n`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §3,
  Definition 3.2 and Corollary 3.12.
-/

public section

universe u

open scoped TensorProduct

namespace TauCeti.Prism.Hom

open DerivedDeRham

variable {p : ℕ} [Fact p.Prime] {A C : Type u} {B : Type*} [CommRing A] [CommRing B] [CommRing C]
  [DeltaRing p A] [DeltaRing p B] [DeltaRing p C] {P : Prism p A} {Q : Prism p B} {R : Prism p C}

/-- Let `g : (A, I) → (C, K)` be a flat map of prisms and `f : (A, I) → (B, J)` any map of prisms.
Then `B ⊗[A] C` is flat over `B` modulo every power of `(p, J)`. -/
theorem IsFlat.flat_quotient_tensorProduct {g : Hom P R} (hg : g.IsFlat) (f : Hom P Q) (n : ℕ) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    Module.Flat (B ⧸ Q.idealOfDefinition ^ n) ((B ⧸ Q.idealOfDefinition ^ n) ⊗[B] (B ⊗[A] C)) := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  let I := P.idealOfDefinition ^ n
  have hC := (g.isFlat_iff_of_toRingHom_eq_algebraMap (RingHom.algebraMap_toAlgebra _).symm).1 hg
  have : Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[A] C) :=
    (isCompletelyFlatModule_iff.1 (hC.of_pow_le (le_refl I))).2
  rw [← f.map_idealOfDefinition_algebraMap (RingHom.algebraMap_toAlgebra _).symm, ← Ideal.map_pow]
  let S := B ⧸ I.map (algebraMap A B)
  exact Module.Flat.of_linearEquiv
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S C).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A (A ⧸ I) S S C).symm)

end TauCeti.Prism.Hom
