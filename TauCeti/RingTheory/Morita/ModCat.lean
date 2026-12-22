/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.RingTheory.Morita.Basic
public import TauCeti.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.Cover
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Basic

/-!
# Morita equivalence of rings from modules over preadditive categories

A ring `A` is a preadditive category with one object, `SingleObj Aᵐᵒᵖ`, whose modules are the
left `A`-modules (`TauCeti.moduleCatEquivModCat`). So a Morita equivalence of rings `A` and `B`
can be obtained from modules over a preadditive category `X` receiving both rings: if
restriction along `J : SingleObj Aᵐᵒᵖ ⥤ X` is an equivalence of modules, and
`Φ : SingleObj Bᵐᵒᵖ ⥤ X` is fully faithful with every object of `X` a retract of a finite sum of
objects in its image, then restriction along `Φ` is an equivalence of modules as well
(`CategoryTheory.Functor.FullyFaithful.isEquivalence_additiveWhiskeringLeft_op_of_retract_sum`),
and `A` and `B` are Morita equivalent (`TauCeti.isMoritaEquivalent_of_retract_sum`). When `J` and
`Φ` are `R`-linear, the Morita equivalence is `R`-linear.

For instance, `X` can be the matrix category or the Karoubi envelope of `SingleObj Aᵐᵒᵖ`, which
recovers the Morita equivalences of `A` with its matrix rings and with the corner rings of its
full idempotents (see `TauCeti/Examples/CategoryTheory/Preadditive/ModCat/Morita.lean`).

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §1, pp. 10–12.
-/

public section

open CategoryTheory

open scoped TauCeti.ModCat ModuleCat.Algebra

namespace TauCeti

universe u₁ u₂

variable {R : Type*} [CommRing R]

/-- Let `J : SingleObj Aᵐᵒᵖ ⥤ X` be `R`-linear with restriction along `J` an equivalence of
modules, and let `Φ : SingleObj Bᵐᵒᵖ ⥤ X` be fully faithful and `R`-linear, with every object of
`X` a retract of a finite sum of objects `Φ.obj (Z i)`. Then `A` and `B` are Morita equivalent
over `R`. -/
theorem isMoritaEquivalent_of_retract_sum {A : Type u₁} {B : Type u₂} [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {X : Type*} [Category* X] [Preadditive X] [Linear R X]
    (J : SingleObj Aᵐᵒᵖ ⥤ X) [J.Additive] [J.Linear R]
    [(J.op.additiveWhiskeringLeft AddCommGrpCat.{max u₁ u₂}).IsEquivalence]
    (Φ : SingleObj Bᵐᵒᵖ ⥤ X) [Φ.Additive] [Φ.Linear R] (hΦ : Φ.FullyFaithful)
    (h : ∀ Y : X, ∃ (ι : Type) (_ : Fintype ι) (Z : ι → SingleObj Bᵐᵒᵖ)
      (p : ∀ i, Y ⟶ Φ.obj (Z i)) (q : ∀ i, Φ.obj (Z i) ⟶ Y), ∑ i, p i ≫ q i = 𝟙 Y) :
    IsMoritaEquivalent R A B := by
  have := hΦ.isEquivalence_additiveWhiskeringLeft_op_of_retract_sum h AddCommGrpCat.{max u₁ u₂}
  let e₂ := (J.op.additiveWhiskeringLeft AddCommGrpCat.{max u₁ u₂}).asEquivalence
  let e₃ := (Φ.op.additiveWhiskeringLeft AddCommGrpCat.{max u₁ u₂}).asEquivalence
  have : e₂.functor.Linear R := inferInstanceAs ((J.op.additiveWhiskeringLeft _).Linear R)
  have : e₃.functor.Linear R := inferInstanceAs ((Φ.op.additiveWhiskeringLeft _).Linear R)
  exact ⟨⟨{ eqv := (moduleCatEquivModCat.{max u₁ u₂} A).trans
                (e₂.symm.trans (e₃.trans (moduleCatEquivModCat.{max u₁ u₂} B).symm))
            linear := inferInstanceAs ((_ ⋙ _ ⋙ _ ⋙ _).Linear R) }⟩⟩

end TauCeti
