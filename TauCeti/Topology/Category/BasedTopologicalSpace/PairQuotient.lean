/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.BasedTopologicalSpace
public import TauCeti.Topology.Category.TopPair.Quotient

/-!
# The cofiber sequence of a based pair

Let `X` be a based space and `A` a subset of `X` containing its basepoint. This file supplies the
two based maps of the cofiber sequence `A → X → X/A`:

* the subspace `A`, based at the basepoint of `X`
  (`TauCeti.BasedTopologicalSpace.ofSubset`), with its inclusion into `X`
  (`TauCeti.BasedTopologicalSpace.ofSubsetι`) and into larger subspaces
  (`TauCeti.BasedTopologicalSpace.ofSubsetHomOfLE`);
* the pointed quotient `X/A` (`TauCeti.BasedTopologicalSpace.pairQuotient`), the quotient
  `TopPair.ordinaryPairQuotient` of the pair `(X, A)` based at the collapsed point, with the
  collapse map `X → X/A` (`TauCeti.BasedTopologicalSpace.pairQuotientπ`).

The composite `A → X → X/A` is the basepoint-constant map
(`TauCeti.BasedTopologicalSpace.ofSubsetι_comp_pairQuotientπ`). Reduced cohomology theories are
required to carry this sequence to an exact sequence when `(X, A)` is a CW pair.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (quotient spaces)
  and Section 4.E, p. 448 (the exactness axiom of reduced cohomology theories).
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti.BasedTopologicalSpace

variable (X : BasedTopologicalSpace.{u}) {A : Set X.carrier}

/-- A subspace `A` of a based space `X` containing its basepoint, based at that point. -/
@[expose, implicit_reducible]
def ofSubset (A : Set X.carrier) (hA : X.basepoint ∈ A) : BasedTopologicalSpace.{u} where
  carrier := A
  basepoint := ⟨X.basepoint, hA⟩

@[simp]
lemma ofSubset_basepoint (hA : X.basepoint ∈ A) :
    (ofSubset X A hA).basepoint = ⟨X.basepoint, hA⟩ :=
  (rfl)

/-- The inclusion `A ⟶ X` of a subspace containing the basepoint, a based map. -/
def ofSubsetι (hA : X.basepoint ∈ A) : ofSubset X A hA ⟶ X :=
  ⟨⟨Subtype.val, continuous_subtypeVal⟩, rfl⟩

@[simp]
lemma ofSubsetι_apply (hA : X.basepoint ∈ A) (a : A) :
    DFunLike.coe (F := Hom (ofSubset X A hA) X) (ofSubsetι X hA) a = a :=
  (rfl)

/-- The inclusion `A ⟶ B` of a subspace containing the basepoint into a larger one, a based map. -/
def ofSubsetHomOfLE {B : Set X.carrier} (hA : X.basepoint ∈ A) (h : A ⊆ B) :
    ofSubset X A hA ⟶ ofSubset X B (h hA) :=
  ⟨ContinuousMap.inclusion h, rfl⟩

@[simp]
lemma ofSubsetHomOfLE_apply {B : Set X.carrier} (hA : X.basepoint ∈ A) (h : A ⊆ B) (a : A) :
    DFunLike.coe (F := Hom (ofSubset X A hA) (ofSubset X B (h hA))) (ofSubsetHomOfLE X hA h) a =
      Set.inclusion h a :=
  (rfl)

/-- The inclusion of a subspace into itself is the identity. -/
@[simp]
lemma ofSubsetHomOfLE_refl (hA : X.basepoint ∈ A) :
    ofSubsetHomOfLE X hA subset_rfl = 𝟙 (ofSubset X A hA) :=
  Hom.ext <| ContinuousMap.ext fun a ↦ (Set.inclusion_self a).trans (Hom.id_apply a).symm

/-- Inclusions of subspaces compose. -/
@[reassoc]
lemma ofSubsetHomOfLE_comp {B C : Set X.carrier} (hA : X.basepoint ∈ A) (h : A ⊆ B) (h' : B ⊆ C) :
    ofSubsetHomOfLE X hA h ≫ ofSubsetHomOfLE X (h hA) h' = ofSubsetHomOfLE X hA (h.trans h') :=
  Hom.ext <| ContinuousMap.ext fun a ↦ (Hom.comp_apply _ _ a).trans <|
    DFunLike.congr_fun (ContinuousMap.inclusion_comp_inclusion h' h) a

/-- The inclusion of a subspace into a larger one, followed by the inclusion of the larger one into
the whole space, is the inclusion of the smaller one. -/
@[reassoc]
lemma ofSubsetHomOfLE_comp_ofSubsetι {B : Set X.carrier} (hA : X.basepoint ∈ A) (h : A ⊆ B) :
    ofSubsetHomOfLE X hA h ≫ ofSubsetι X (h hA) = ofSubsetι X hA :=
  Hom.ext <| ContinuousMap.ext fun a ↦ (Hom.comp_apply _ _ a).trans <|
    (ofSubsetι_apply X (h hA) _).trans <|
      (Set.coe_inclusion h a).trans (ofSubsetι_apply X hA a).symm

/-- The **pointed quotient** `X/A` of a based space by a subset, based at the collapsed point.
For `A` empty it is `X` with a disjoint basepoint added. -/
@[expose, implicit_reducible]
def pairQuotient (A : Set X.carrier) : BasedTopologicalSpace.{u} where
  carrier := (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotient
  basepoint := (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientBasepoint

@[simp]
lemma pairQuotient_basepoint :
    (pairQuotient X A).basepoint =
      (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientBasepoint :=
  (rfl)

/-- The collapse map `X ⟶ X/A`, a based map when `A` contains the basepoint. -/
def pairQuotientπ (hA : X.basepoint ∈ A) : X ⟶ pairQuotient X A :=
  ⟨(TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ.hom,
    (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ_map ⟨_, hA⟩⟩

@[simp]
lemma pairQuotientπ_apply (hA : X.basepoint ∈ A) (x : X.carrier) :
    DFunLike.coe (F := Hom X (pairQuotient X A)) (pairQuotientπ X hA) x =
      (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ x :=
  (rfl)

/-- The composite `A ⟶ X ⟶ X/A` of the cofiber sequence is the basepoint-constant map. -/
@[reassoc]
lemma ofSubsetι_comp_pairQuotientπ (hA : X.basepoint ∈ A) :
    ofSubsetι X hA ≫ pairQuotientπ X hA =
      ⟨ContinuousMap.const _ (pairQuotient X A).basepoint, rfl⟩ :=
  Hom.ext <| ContinuousMap.ext fun a ↦ by
    rw [comp_eq_hom_comp, Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
    exact (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ_map a

end TauCeti.BasedTopologicalSpace
