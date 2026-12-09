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
  (`TauCeti.BasedTopologicalSpace.ofSubsetι`);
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

variable {X} {Y Z : BasedTopologicalSpace.{u}} {B : Set Y.carrier}

/-- The ambient map in a commuting square of based subspace inclusions carries the source
subspace into the target subspace. -/
lemma _root_.CategoryTheory.Arrow.Hom.mapsTo_ofSubsetι_right
    {hA : X.basepoint ∈ A} {hB : Y.basepoint ∈ B}
    (s : Arrow.mk (ofSubsetι X hA) ⟶ Arrow.mk (ofSubsetι Y hB)) :
    Set.MapsTo (DFunLike.coe (F := Hom X Y) s.right) A B := by
  intro x hx
  let a : A := ⟨x, hx⟩
  let b : B := DFunLike.coe (F := Hom (ofSubset X A hA) (ofSubset Y B hB)) s.left a
  have hb : (b : Y.carrier) = DFunLike.coe (F := Hom X Y) s.right x := by
    have w : (ofSubsetι Y hB : Hom (ofSubset Y B hB) Y).comp s.left =
        (s.right : Hom X Y).comp (ofSubsetι X hA) := Arrow.w s
    have wa := DFunLike.congr_fun w a
    rwa [Hom.comp_apply, Hom.comp_apply, ofSubsetι_apply, ofSubsetι_apply] at wa
  exact hb ▸ b.property

local notation "pair(" S ", " T ")" =>
  TopPair.ofSubset (X := TopCat.of (BasedTopologicalSpace.carrier S)) T

/-- For a based subspace, every point of the quotient is represented by a point of `X`. -/
lemma pairQuotientπ_surjective (hA : X.basepoint ∈ A) :
    Function.Surjective (DFunLike.coe (F := Hom X (pairQuotient X A)) (pairQuotientπ X hA)) :=
  have : Nonempty pair(X, A).snd := ⟨⟨X.basepoint, hA⟩⟩
  pair(X, A).isQuotientMap_ordinaryPairQuotientπ.surjective

/-- Descend a based map constant at the basepoint on `A` to a based map out of `X/A`. -/
def pairQuotientDesc (f : Hom X Z) (hf : ∀ a : A, f a = Z.basepoint) :
    Hom (pairQuotient X A) Z :=
  ⟨(pair(X, A).ordinaryPairQuotientDesc
    (TopCat.ofHom f.toContinuousMap) Z.basepoint hf).hom,
    TopPair.ordinaryPairQuotientDesc_basepoint _ _ _ _⟩

/-- Evaluating a descended map on the image of `x` recovers its original value at `x`. -/
@[simp]
lemma pairQuotientDesc_π (f : Hom X Z) (hf : ∀ a : A, f a = Z.basepoint) (x : X.carrier) :
    pairQuotientDesc f hf (pair(X, A).ordinaryPairQuotientπ x) = f x :=
  TopPair.ordinaryPairQuotientπ_desc_apply pair(X, A) (TopCat.ofHom f.toContinuousMap)
    Z.basepoint hf x

/-- Based maps out of `X/A` are determined by their values on the image of `X`. -/
lemma pairQuotient_hom_ext {f g : Hom (pairQuotient X A) Z}
    (h : ∀ x : X.carrier, f (pair(X, A).ordinaryPairQuotientπ x) =
      g (pair(X, A).ordinaryPairQuotientπ x)) :
    f = g := by
  apply Hom.ext
  exact congrArg TopCat.Hom.hom <| TopPair.ordinaryPairQuotient_hom_ext
    (f := TopCat.ofHom f.toContinuousMap) (g := TopCat.ofHom g.toContinuousMap)
    (by ext x; exact h x) (f.map_basepoint.trans g.map_basepoint.symm)

private def subspacePairMap (f : Hom X Y) (hf : Set.MapsTo f A B) : pair(X, A) ⟶ pair(Y, B) :=
  TopPair.ofHom (TopCat.ofHom f.toContinuousMap)
    (TopCat.ofHom ⟨fun a : A ↦ ⟨f a, hf a.property⟩,
      (f.toContinuousMap.continuous.comp continuous_subtypeVal).subtype_mk _⟩) rfl

/-- A based map carrying `A` into `B` induces a based map `X/A ⟶ Y/B`. -/
def pairQuotientMap (f : Hom X Y) (hf : Set.MapsTo f A B) :
    Hom (pairQuotient X A) (pairQuotient Y B) :=
  ⟨(TopPair.ordinaryPairQuotientMap (subspacePairMap f hf)).hom,
    TopPair.ordinaryPairQuotientMap_basepoint _⟩

/-- The square of quotient projections commutes on points. -/
@[simp]
lemma pairQuotientMap_π (f : Hom X Y) (hf : Set.MapsTo f A B) (x : X.carrier) :
    pairQuotientMap f hf (pair(X, A).ordinaryPairQuotientπ x) =
      pair(Y, B).ordinaryPairQuotientπ (f x) :=
  TopPair.ordinaryPairQuotientπ_naturality_apply (subspacePairMap f hf) x

/-- The map on the quotients induced by the identity is the identity. -/
@[simp]
lemma pairQuotientMap_id :
    pairQuotientMap (Hom.id X) (A := A) (B := A)
      (by simpa only [Hom.coe_id] using Set.mapsTo_id A) = Hom.id (pairQuotient X A) := by
  apply pairQuotient_hom_ext
  intro x
  exact (pairQuotientMap_π _ _ x).trans (by simp)

/-- Maps of pointed quotients respect composition of based maps of pairs. -/
@[simp]
lemma pairQuotientMap_comp_pairQuotientMap {D : Set Z.carrier} (f : Hom X Y) (g : Hom Y Z)
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B D) :
    (pairQuotientMap g hg).comp (pairQuotientMap f hf) =
      pairQuotientMap (g.comp f) (by simpa only [Hom.coe_comp] using hg.comp hf) := by
  symm
  apply pairQuotient_hom_ext
  intro x
  rw [Hom.comp_apply, pairQuotientMap_π, pairQuotientMap_π f hf, pairQuotientMap_π g hg,
    Hom.comp_apply g f]

end TauCeti.BasedTopologicalSpace
