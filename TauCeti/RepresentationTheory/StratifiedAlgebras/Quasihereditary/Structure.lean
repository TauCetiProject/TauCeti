/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Quasihereditary.Essential
public import Mathlib.Order.Hom.Basic

/-!
# The poset of quasihereditary structures

A structure is represented by its class of standard-filtered modules. It remembers
no choice of presenting order. Reverse inclusion orders these classes.

Given injective envelopes, each structure also has a canonical presentation by
its essential order. The order on these representatives compares their filtered
classes, independently of inclusion between the relations on labels.

## References

* M. Flores, Y. Kimura and B. Rognerud,
  [Combinatorics of quasi-hereditary structures](https://arxiv.org/abs/2004.04726),
  Definition 2.19 and the order following it.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)

/-- A quasihereditary structure on fixed labelled covers, represented by its
standard-filtered class. Presentations are required to exist but are not chosen. -/
@[ext]
structure QuasihereditaryStructure where
  /-- Modules with finite standard flags. -/
  standardFiltered : ObjectProperty (ModuleCat.{v} R)
  /-- A quasihereditary order realizes this class. -/
  presentation : ∃ r : PartialOrder I, (letI := r; IsQuasihereditary D) ∧
    (ExactStructure.abelian _).hasFiniteFlag (letI := r; standardObjects D.P Set.univ) =
      standardFiltered

variable {D}

namespace QuasihereditaryStructure

instance : PartialOrder (QuasihereditaryStructure D) :=
  PartialOrder.lift (fun X ↦ OrderDual.toDual X.standardFiltered)
    fun _ _ h ↦ QuasihereditaryStructure.ext h

/-- Smaller structures allow more standard-filtered modules. -/
theorem le_iff (X Y : QuasihereditaryStructure D) :
    X ≤ Y ↔ Y.standardFiltered ≤ X.standardFiltered :=
  Iff.rfl

/-- Pass from a presenting order to its structure. -/
def ofOrder (r : PartialOrder I) (h : letI := r; IsQuasihereditary D) :
    QuasihereditaryStructure D where
  standardFiltered := (ExactStructure.abelian _).hasFiniteFlag
    (letI := r; standardObjects D.P Set.univ)
  presentation := ⟨r, h, rfl⟩

@[simp]
theorem standardFiltered_ofOrder (r : PartialOrder I) (h : letI := r; IsQuasihereditary D) :
    (ofOrder r h).standardFiltered =
      (ExactStructure.abelian _).hasFiniteFlag (letI := r; standardObjects D.P Set.univ) :=
  (rfl)

/-- The map from quasihereditary orders onto structures is surjective. -/
theorem exists_ofOrder_eq (X : QuasihereditaryStructure D) :
    ∃ (r : PartialOrder I) (h : letI := r; IsQuasihereditary D), ofOrder r h = X := by
  obtain ⟨r, h, he⟩ := X.presentation
  exact ⟨r, h, QuasihereditaryStructure.ext he⟩

variable {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i} (hι : ∀ i, IsEssentialMono (ι i))
  [∀ i, Injective (E i)]

/-- Equality in the poset is precisely equality of the essential orders. -/
theorem ofOrder_eq_iff (r s : PartialOrder I) (hr : letI := r; IsQuasihereditary D)
    (hs : letI := s; IsQuasihereditary D) :
    ofOrder r hr = ofOrder s hs ↔ essentialOrder (r := r) hι = essentialOrder (r := s) hι := by
  have ha := IsQuasihereditary.isAdapted (r := r) hr
  have hb := IsQuasihereditary.isAdapted (r := s) hs
  rw [ha.essentialOrder_eq_iff_hasFiniteFlag_standardObjects_eq (r := r) hι
    (ExactStructure.abelian _) s hb]
  exact ⟨fun e ↦ congrArg standardFiltered e, fun e ↦ QuasihereditaryStructure.ext e⟩

/-- A canonical representative is a quasihereditary order fixed by passage
to its essential order. -/
@[ext]
structure EssentialPresentation where
  /-- The partial order on labels. -/
  order : PartialOrder I
  /-- The order satisfies the flag and division conditions. -/
  quasihereditary : letI := order; IsQuasihereditary D
  /-- The presenting order is already essential. -/
  essential : essentialOrder (r := order) hι = order

namespace EssentialPresentation

variable {hι}

/-- Forget the canonical presentation. -/
def toStructure (X : EssentialPresentation hι) : QuasihereditaryStructure D :=
  ofOrder X.order X.quasihereditary

/-- Forgetting the presentation gives the structure of its underlying order. -/
theorem toStructure_eq_ofOrder (X : EssentialPresentation hι) :
    X.toStructure = QuasihereditaryStructure.ofOrder X.order X.quasihereditary :=
  (rfl)

@[simp]
theorem standardFiltered_toStructure (X : EssentialPresentation hι) :
    X.toStructure.standardFiltered =
      (ExactStructure.abelian _).hasFiniteFlag (letI := X.order; standardObjects D.P Set.univ) :=
  (rfl)

/-- Essential presentations are determined by their filtered classes. -/
theorem toStructure_injective : Function.Injective (toStructure (hι := hι)) := by
  intro X Y e
  apply EssentialPresentation.ext
  exact X.essential.symm.trans (((ofOrder_eq_iff hι X.order Y.order
    X.quasihereditary Y.quasihereditary).mp e).trans Y.essential)

instance : PartialOrder (EssentialPresentation hι) :=
  PartialOrder.lift toStructure toStructure_injective

/-- Comparison of representatives uses reverse inclusion of their standard flags. -/
theorem le_iff (X Y : EssentialPresentation hι) :
    X ≤ Y ↔ Y.toStructure.standardFiltered ≤ X.toStructure.standardFiltered :=
  Iff.rfl

variable (hι)

/-- Normalize a quasihereditary order to its least presentation. -/
def ofOrder (r : PartialOrder I) (hr : letI := r; IsQuasihereditary D) :
    EssentialPresentation hι where
  order := essentialOrder (r := r) hι
  quasihereditary := IsQuasihereditary.isQuasihereditary_essentialOrder (r := r) hr hι
  essential := (IsQuasihereditary.isAdapted (r := r) hr).essentialOrder_essentialOrder
    (r := r) hι

@[simp]
theorem order_ofOrder (r : PartialOrder I) (hr : letI := r; IsQuasihereditary D) :
    (ofOrder hι r hr).order = essentialOrder (r := r) hι :=
  (rfl)

/-- Normalizing the presentation leaves the structure unchanged. -/
@[simp]
theorem toStructure_ofOrder (r : PartialOrder I) (hr : letI := r; IsQuasihereditary D) :
    (ofOrder hι r hr).toStructure = QuasihereditaryStructure.ofOrder r hr :=
  (ofOrder_eq_iff hι _ _ (ofOrder hι r hr).quasihereditary hr).mpr (ofOrder hι r hr).essential

/-- Every quasihereditary structure has an essential presentation. -/
theorem toStructure_surjective : Function.Surjective (toStructure (hι := hι)) := by
  intro X
  obtain ⟨r, hr, rfl⟩ := X.exists_ofOrder_eq
  exact ⟨ofOrder hι r hr, toStructure_ofOrder hι r hr⟩

/-- The poset of essential representatives is order-isomorphic to the poset
of quasihereditary structures. -/
noncomputable def orderIso : EssentialPresentation hι ≃o QuasihereditaryStructure D :=
  OrderIso.ofBijective toStructure ⟨toStructure_injective, toStructure_surjective hι⟩
    fun _ _ ↦ Iff.rfl

@[simp]
theorem orderIso_apply (X : EssentialPresentation hι) :
    orderIso hι X = X.toStructure :=
  (rfl)

@[simp]
theorem orderIso_symm_ofOrder (r : PartialOrder I) (hr : letI := r; IsQuasihereditary D) :
    (orderIso hι).symm (QuasihereditaryStructure.ofOrder r hr) = ofOrder hι r hr :=
  (orderIso hι).symm_apply_eq.mpr (toStructure_ofOrder hι r hr).symm

end EssentialPresentation

end QuasihereditaryStructure

end TauCeti.StratifiedAlgebras
