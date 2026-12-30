/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Quasihereditary.Structure
import Mathlib.Order.Extension.Linear

/-!
# Linear presentations of quasihereditary structures

Each presenting order extends to a linear presentation. When injective envelopes are
given, its linear presentations are exactly the linear extensions of its essential order.
The presentation criterion in terms of standard filtrations requires no choice of envelopes.

## References

* M. Flores, Y. Kimura and B. Rognerud,
  [Combinatorics of quasi-hereditary structures](https://arxiv.org/abs/2004.04726),
  Proposition 2.9 and Lemma 2.18.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras.QuasihereditaryStructure

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I}
  {X Y : QuasihereditaryStructure D} {r s : PartialOrder I}

/-- A partial order presents a structure if it is quasihereditary and gives that structure. -/
def IsPresentation (X : QuasihereditaryStructure D) (r : PartialOrder I) : Prop :=
  ∃ h : letI := r; IsQuasihereditary D, ofOrder r h = X

/-- Unfold a presentation into quasiheredity and equality of structures. -/
theorem isPresentation_def :
    X.IsPresentation r ↔ ∃ h : letI := r; IsQuasihereditary D, ofOrder r h = X :=
  Iff.rfl

/-- An order presents a structure exactly when it is quasihereditary and its standards
generate the specified class of standard-filtered modules. -/
theorem isPresentation_iff_standardFiltered :
    X.IsPresentation r ↔ (letI := r; IsQuasihereditary D) ∧
      (ExactStructure.abelian _).hasFiniteFlag (letI := r; standardObjects D.P Set.univ) =
        X.standardFiltered := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, (standardFiltered_ofOrder r h).symm⟩
  · rintro ⟨h, he⟩
    exact ⟨h, QuasihereditaryStructure.ext ((standardFiltered_ofOrder r h).trans he)⟩

/-- A presenting order is quasihereditary. -/
theorem IsPresentation.isQuasihereditary (hx : X.IsPresentation r) :
    (letI := r; IsQuasihereditary D) :=
  (isPresentation_iff_standardFiltered.mp hx).1

/-- A presenting order recovers the standard-filtered class of the structure. -/
theorem IsPresentation.hasFiniteFlag_standardObjects_eq (hx : X.IsPresentation r) :
    (ExactStructure.abelian _).hasFiniteFlag (letI := r; standardObjects D.P Set.univ) =
      X.standardFiltered :=
  (isPresentation_iff_standardFiltered.mp hx).2

/-- An order presents the structure it defines. -/
@[simp]
theorem isPresentation_ofOrder {r : PartialOrder I} (h : letI := r; IsQuasihereditary D) :
    (ofOrder r h).IsPresentation r :=
  ⟨h, rfl⟩

/-- A common presentation determines the structure uniquely. -/
theorem IsPresentation.unique (hx : X.IsPresentation r) (hy : Y.IsPresentation r) : X = Y :=
  QuasihereditaryStructure.ext
    (hx.hasFiniteFlag_standardObjects_eq.symm.trans hy.hasFiniteFlag_standardObjects_eq)

/-- Refining the partial order preserves the structure, without choosing injective envelopes.

The inclusion matters. For the quiver `1 → 2` with `rad P₁ = S₂`, the order `1 < 2` gives
simple standards. The reverse order gives projective standards, so the nonprojective `S₁`
loses its standard filtration. -/
theorem IsPresentation.mono (hx : X.IsPresentation r) (hrs : r.le ≤ s.le) :
    X.IsPresentation s := by
  have h := hx.isQuasihereditary
  have ha := IsQuasihereditary.isAdapted (r := r) h
  have hlt : r.lt ≤ s.lt :=
    fun _ _ h ↦ (@Monotone.strictMono_of_injective I I r.toPreorder s id
      (fun {_ _} h ↦ hrs _ _ h) Function.injective_id) h
  have e (i : I) := (@IsAdapted.standardQuotientPreorderRefinementIso R _ I
    r.toPreorder D ha s.toPreorder hrs hlt i).symm
  have hs := IsQuasihereditary.of_isAdapted_of_nonempty_iso_standardQuotient
    (r := r) h s (IsAdapted.mono (r := r.toPreorder) ha s.toPreorder hrs)
    (fun i ↦ ⟨e i⟩)
  refine isPresentation_iff_standardFiltered.mpr ⟨hs, ?_⟩
  rw [← hx.hasFiniteFlag_standardObjects_eq]
  let := r
  have : Std.Refl s.toPreorder.toLE.le := ⟨s.le_refl⟩
  exact ((hasFiniteFlag_standardObjects_eq_iff (r := r.toPreorder.toLE) D
    (ExactStructure.abelian _) s.toPreorder.toLE).mpr (fun i _ ↦ ⟨e i⟩)).symm

/-- A specified presentation extends to a linear presentation of the same structure. -/
theorem IsPresentation.exists_linearOrder_extension (hx : X.IsPresentation r) :
    ∃ t : LinearOrder I, r.le ≤ t.le ∧ X.IsPresentation t.toPartialOrder := by
  let := r
  -- Pull the chosen extension back along the identity map into the type synonym.
  let t := LinearOrder.lift' (toLinearExtension : I → LinearExtension I) Function.injective_id
  have hrt : r.le ≤ t.le := fun _ _ h ↦ toLinearExtension.monotone h
  exact ⟨t, hrt, hx.mono (s := t.toPartialOrder) hrt⟩

/-- Every structure can be presented by a linear order on the same labels. -/
theorem exists_linearOrder_isPresentation (X : QuasihereditaryStructure D) :
    ∃ t : LinearOrder I, X.IsPresentation t.toPartialOrder := by
  obtain ⟨r, hr, rfl⟩ := X.exists_ofOrder_eq
  obtain ⟨t, -, ht⟩ := (isPresentation_ofOrder (r := r) hr).exists_linearOrder_extension
  exact ⟨t, ht⟩

/-- Equality of structures can be tested by a single common linear presentation. -/
theorem eq_iff_exists_linearOrder_isPresentation :
    X = Y ↔ ∃ t : LinearOrder I, X.IsPresentation t.toPartialOrder ∧
      Y.IsPresentation t.toPartialOrder := by
  constructor
  · rintro rfl
    obtain ⟨t, ht⟩ := X.exists_linearOrder_isPresentation
    exact ⟨t, ht, ht⟩
  · rintro ⟨_, hx, hy⟩
    exact hx.unique hy

section Essential

variable {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i}
  (hι : ∀ i, IsEssentialMono (ι i)) [∀ i, Injective (E i)]

include hι in
/-- The presentations of a structure are exactly the extensions of its least order.
In particular, its linear presentations are all the linear extensions of that order. -/
theorem isPresentation_iff (X : QuasihereditaryStructure D) (s : PartialOrder I) :
    X.IsPresentation s ↔ ((EssentialPresentation.orderIso hι).symm X).order.le ≤ s.le := by
  obtain ⟨r, hr, rfl⟩ := X.exists_ofOrder_eq
  rw [isPresentation_iff_standardFiltered, standardFiltered_ofOrder,
    EssentialPresentation.orderIso_symm_ofOrder, EssentialPresentation.order_ofOrder,
    essentialOrder_le,
    IsQuasihereditary.essentialLE_le_iff_isQuasihereditary_and_hasFiniteFlag_standardObjects_eq
      (r := r) hr hι (ExactStructure.abelian _) s]
  exact and_congr Iff.rfl eq_comm

end Essential

end TauCeti.StratifiedAlgebras.QuasihereditaryStructure
