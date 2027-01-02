/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Flat.CompletelyFlat
public import TauCeti.RingTheory.Prismatic.NygaardGradedComplete

/-!
# Complete flatness of Nygaard layers

For the lifting and translated block calculations, the graded pieces satisfy the
complete flatness conclusion of Bhatt and Scholze, Theorem 12.2. The complete
faithful flatness statements use the derived reduction criterion, including
vanishing of all positive Tor groups. Completeness itself follows separately
for the block calculation in `NygaardGradedComplete`.
-/

public section

namespace TauCeti.Prismatic.Nygaard

open Ideal DerivedDeRham

variable {B : Type*} [CommRing B] (φ : B →+* B)

section Lifting

variable {d : B} (hd : IsRegular d)
local notation "S" => B ⧸ fil φ (span {(d : B)}) 1

include hd in
/-- Complete faithful flatness when constants and the degree-one variable lift.
In particular this holds for perfect Frobenius and any choice of reduction ideal. -/
theorem isCompletelyFaithfullyFlat_gr_of_lift
    (h₀ : Function.Surjective ((Ideal.Quotient.mk (span {d})).comp φ))
    (h₁ : ∃ e, φ e - d ∈ span {d} ^ 2) (n : ℕ) (J : Ideal S) :
    IsCompletelyFaithfullyFlatModule S J (ModuleCat.of S (gr φ (span {d}) n)) := by
  have := faithfullyFlat_gr φ n hd h₀ h₁
  exact isCompletelyFaithfullyFlatModule_of_faithfullyFlat _

end Lifting

open AdicBlock

variable {A ι κ : Type*} [CommRing A] [Algebra A B] {d : A} {I : Ideal A}
  [IsAdicComplete I B] [IsHausdorff I (B ⧸ span {algebraMap A B d})]

local notation "D" => algebraMap A B d
local notation "π" => Ideal.Quotient.mk (span {D})
local notation "S" => B ⧸ fil φ (span {D}) 1

/-- Complete faithful flatness of every layer of the translated block calculation,
in particular for `J = (p)`. -/
theorem isCompletelyFaithfullyFlat_gr_of_blocks
    (hd : IsRegular D) (c : AdicBasis κ I B) (e : (ℕ × ι) ≃ κ) (z : ℕ → B)
    (hγ : ∀ m, Set.range (grDividedFrobenius φ hd m) =
      ↑(step I (fun k j ↦ π (c.b (e (k, j)))) m))
    (hmul : ∀ m j, ∃ u : Aˣ, c.b (e (0, j)) * z m = (u : A) • c.b (e (m, j)))
    (n : ℕ) (J : Ideal S) :
    IsCompletelyFaithfullyFlatModule S J (ModuleCat.of S (gr φ (span {D}) n)) := by
  have := (finite_free_faithfullyFlat_gr_of_blocks φ hd c e z hγ hmul n).2.2
  exact isCompletelyFaithfullyFlatModule_of_faithfullyFlat _

end TauCeti.Prismatic.Nygaard
