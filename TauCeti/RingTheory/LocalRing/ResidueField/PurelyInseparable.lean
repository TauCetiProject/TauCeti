/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Purely inseparable residue field extensions

Let `B` be an `A`-algebra such that two ring homomorphisms from `B` to a field are equal as soon as
they agree on `A`. Then for every prime `Q` of `B` over a prime `q` of `A` the extension of residue
fields `κ(Q) / κ(q)` is purely inseparable. The hypothesis says that `Spec B ⟶ Spec A` is
universally injective (`AlgebraicGeometry.UniversallyInjective.SpecMap_iff`), so this is the
statement about rings behind one implication of `AlgebraicGeometry.tfae_universallyInjective`, for
use without schemes.

## Main results

* `Ideal.ResidueField.isPurelyInseparable_of_injective_comp`

## References

* [Stacks Project, Lemma 29.10.2](https://stacks.math.columbia.edu/tag/01S4), universally injective
  morphisms.
-/

public section

universe u

namespace Ideal.ResidueField

/-- If restriction along `A → B` is injective on ring homomorphisms from `B` to every field, then
the residue field extension `κ(Q) / κ(q)` is purely inseparable for every prime `Q` of `B` over a
prime `q` of `A`. -/
theorem isPurelyInseparable_of_injective_comp {A : Type*} {B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (q : Ideal A) [q.IsPrime] (Q : Ideal B) [Q.IsPrime]
    [Algebra q.ResidueField Q.ResidueField] [IsScalarTower A q.ResidueField Q.ResidueField]
    (h : ∀ (K : Type u) [Field K],
      Function.Injective fun g : B →+* K ↦ g.comp (algebraMap A B)) :
    IsPurelyInseparable q.ResidueField Q.ResidueField := by
  rw [isPurelyInseparable_iff_subsingleton_emb, subsingleton_iff]
  intro σ τ
  refine AlgHom.toRingHom_injective (ringHom_ext (h _ ?_))
  ext a
  have ha : algebraMap B Q.ResidueField (algebraMap A B a) =
      algebraMap q.ResidueField Q.ResidueField (algebraMap A q.ResidueField a) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  simp [ha]

end Ideal.ResidueField
