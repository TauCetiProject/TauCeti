/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Quasihereditary.Structure
import TauCeti.Order.Extension.Separation
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Linear presentations of quasihereditary structures

Every quasihereditary structure has a linear presentation. When injective envelopes are
given, its linear presentations are exactly the linear extensions of its essential order.
Intersecting their relations therefore recovers that order. On a finite label set, sorting
one presentation per structure bounds the number of structures by the factorial of the
number of labels.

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

/-- An order presents the structure it defines. -/
@[simp]
theorem isPresentation_ofOrder (r : PartialOrder I) (h : letI := r; IsQuasihereditary D) :
    (ofOrder r h).IsPresentation r :=
  ⟨h, rfl⟩

/-- A common presentation determines the structure uniquely. -/
theorem IsPresentation.unique (hx : X.IsPresentation r) (hy : Y.IsPresentation r) : X = Y := by
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  rfl

/-- Refining the partial order preserves the structure, without choosing injective envelopes. -/
theorem IsPresentation.mono (hx : X.IsPresentation r) (hrs : r.le ≤ s.le) :
    X.IsPresentation s := by
  obtain ⟨h, rfl⟩ := hx
  have ha := IsQuasihereditary.isAdapted (r := r) h
  have hlt : r.lt ≤ s.lt := by
    intro i j hij
    obtain ⟨hij, hji⟩ := (r.lt_iff_le_not_ge i j).mp hij
    refine (s.lt_iff_le_not_ge i j).mpr ⟨hrs _ _ hij, fun h ↦ hji ?_⟩
    exact (s.le_antisymm _ _ h (hrs _ _ hij)) ▸ r.le_refl _
  have e (i : I) := (@IsAdapted.standardQuotientPreorderRefinementIso R _ I
    r.toPreorder D ha s.toPreorder hrs hlt i).symm
  have hs := IsQuasihereditary.of_isAdapted_of_nonempty_iso_standardQuotient
    (r := r) h s (IsAdapted.mono (r := r.toPreorder) ha s.toPreorder hrs)
    (fun i ↦ ⟨e i⟩)
  refine ⟨hs, QuasihereditaryStructure.ext ?_⟩
  rw [standardFiltered_ofOrder, standardFiltered_ofOrder]
  let := r
  have : Std.Refl s.toPreorder.toLE.le := ⟨s.le_refl⟩
  exact ((hasFiniteFlag_standardObjects_eq_iff (r := r.toPreorder.toLE) D
    (ExactStructure.abelian _) s.toPreorder.toLE).mpr (fun i _ ↦ ⟨e i⟩)).symm

/-- Every structure can be presented by a linear order on the same labels. -/
theorem exists_linearOrder (X : QuasihereditaryStructure D) :
    ∃ t : LinearOrder I, X.IsPresentation t.toPartialOrder := by
  obtain ⟨r, hr, rfl⟩ := X.exists_ofOrder_eq
  let := r
  exact ⟨inferInstanceAs (LinearOrder (LinearExtension I)),
    (isPresentation_ofOrder r hr).mono (fun _ _ h ↦ toLinearExtension.monotone h)⟩

/-- Equality of structures can be tested by a single common linear presentation. -/
theorem eq_iff_exists_linearOrder :
    X = Y ↔ ∃ t : LinearOrder I, X.IsPresentation t.toPartialOrder ∧
      Y.IsPresentation t.toPartialOrder := by
  constructor
  · rintro rfl
    obtain ⟨t, ht⟩ := X.exists_linearOrder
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
  constructor
  · rintro ⟨hs, rfl⟩
    rw [EssentialPresentation.orderIso_symm_ofOrder, EssentialPresentation.order_ofOrder,
      essentialOrder_le]
    exact essentialLE_le (r := s.toPreorder) hι
  · intro h
    let P := (EssentialPresentation.orderIso hι).symm X
    have hp : X.IsPresentation P.order := by
      refine ⟨P.quasihereditary, ?_⟩
      rw [← P.toStructure_eq_ofOrder, ← EssentialPresentation.orderIso_apply]
      exact (EssentialPresentation.orderIso hι).apply_symm_apply X
    exact hp.mono h

include hι in
/-- The essential order is the intersection of all linear presentations. -/
theorem essentialOrder_le_iff_forall_linearOrder (X : QuasihereditaryStructure D) (i j : I) :
    ((EssentialPresentation.orderIso hι).symm X).order.le i j ↔
      ∀ t : LinearOrder I, X.IsPresentation t.toPartialOrder → t.le i j := by
  rw [le_iff_forall_linearExtension]
  simp only [isPresentation_iff hι]

end Essential

section Finite

variable [Finite I]

-- Sorting a presentation gives an enumeration whose ranks recover its comparisons.
private theorem exists_injective_rank (D : LabelledCovers.{u, v} R I) :
    ∃ f : QuasihereditaryStructure D → (I ≃ Fin (Nat.card I)), Function.Injective f := by
  let := Fintype.ofFinite I
  choose t ht using (exists_linearOrder (D := D))
  let e (X : QuasihereditaryStructure D) :=
    let := t X
    (monoEquivOfFin I (Nat.card_eq_fintype_card (α := I)).symm).symm
  have he (X : QuasihereditaryStructure D) (i j : I) :
      (e X).toEquiv i ≤ (e X).toEquiv j ↔ (t X).le i j := by
    let := t X
    exact (e X).le_iff_le
  refine ⟨fun X ↦ (e X).toEquiv, ?_⟩
  intro X Y h
  refine (IsPresentation.mono (ht X) (s := (t Y).toPartialOrder) ?_).unique (ht Y)
  intro i j hij
  have hxy : (e X).toEquiv = (e Y).toEquiv := h
  rw [← he X, hxy, he Y] at hij
  exact hij

instance (D : LabelledCovers.{u, v} R I) : Finite (QuasihereditaryStructure D) :=
  Finite.of_injective _ (exists_injective_rank D).choose_spec

/-- On n simple labels there are at most n factorial quasihereditary structures. -/
theorem natCard_le_factorial (D : LabelledCovers.{u, v} R I) :
    Nat.card (QuasihereditaryStructure D) ≤ (Nat.card I).factorial := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite (QuasihereditaryStructure D)
  obtain ⟨f, hf⟩ := exists_injective_rank D
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm))] at h
  simpa only [Nat.card_eq_fintype_card] using h

end Finite

end TauCeti.StratifiedAlgebras.QuasihereditaryStructure
