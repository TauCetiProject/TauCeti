/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Order.Hom.Set

/-!
# Open sets of a quotient space

For a relation `r` on a topological space `Y`, the open sets of `Quot r` are the open sets of `Y`
that are compatible with `r`. For a family of topological spaces `X i` and a relation `r` on the
disjoint union `Σ i, X i`, this file describes the open sets of `Quot r` by their traces on the
summands: an open set of `Quot r` is the same thing as a family of open sets
`U i ⊆ X i` that is compatible with `r`, meaning that `r a b` implies that `a.2 ∈ U a.1` holds
exactly when `b.2 ∈ U b.1`. The correspondence preserves and reflects the order.

## Main results

* `TauCeti.opensQuotEquiv`: the order isomorphism between the open sets of `Quot r` and the open
  sets of `Y` that are compatible with `r`, with `TauCeti.mem_opensQuotEquiv` and
  `TauCeti.mem_opensQuotEquiv_symm`.
* `TauCeti.opensSigmaEquiv`: the order isomorphism between the open sets of a disjoint union and the
  families of open sets of the summands.
* `TauCeti.opensQuotSigmaEquiv`: the order isomorphism between the open sets of `Quot r` and the
  families of open sets of the summands that are compatible with `r`.
* `TauCeti.mem_opensQuotSigmaEquiv`: a point of `X i` lies in the `i`-th open set of the family of
  `V` exactly when its class lies in `V`.
* `TauCeti.mem_opensQuotSigmaEquiv_symm`: the class of a point lies in the open set of a family
  exactly when the point lies in the `i`-th open set of the family.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343 (2017), §12: the underlying space of
  a small v-stack is such a quotient.
-/

public section

open TopologicalSpace

namespace TauCeti

section Quot

variable {Y : Type*} [TopologicalSpace Y] (r : Y → Y → Prop)

/-- The open sets of the quotient `Quot r` of a space `Y` correspond, in an order-preserving way,
to the open sets `U` of `Y` with `a ∈ U ↔ b ∈ U` whenever `r a b`. The open set of `Y` attached
to an open set of `Quot r` is its preimage. -/
def opensQuotEquiv : Opens (Quot r) ≃o {U : Opens Y // ∀ a b, r a b → (a ∈ U ↔ b ∈ U)} where
  toFun V := ⟨⟨Quot.mk r ⁻¹' V, V.isOpen.preimage continuous_quot_mk⟩,
    fun _ _ h => Iff.of_eq (congrArg (· ∈ V) (Quot.sound h))⟩
  invFun U := ⟨{q | Quot.lift (fun a => a ∈ U.val) (fun a b h => propext (U.property a b h)) q},
    isQuotientMap_quot_mk.isCoinducing.isOpen_preimage.mp U.val.isOpen⟩
  left_inv V := Opens.ext <| Set.ext fun q => by
    induction q using Quot.ind with
    | _ a => exact Iff.rfl
  right_inv U := Subtype.ext <| Opens.ext <| Set.ext fun x => Iff.rfl
  map_rel_iff' := by
    intro V W
    constructor
    · intro h q hq
      induction q using Quot.ind with
      | _ a => exact h hq
    · intro h x hx
      exact h hx

/-- A point lies in the open set of `Y` attached to `V` exactly when its class lies in `V`. -/
@[simp]
lemma mem_opensQuotEquiv (V : Opens (Quot r)) (x : Y) :
    x ∈ (opensQuotEquiv r V).val ↔ Quot.mk r x ∈ V :=
  Iff.rfl

/-- The class of a point lies in the open set attached to `U` exactly when the point lies
in `U`. -/
@[simp]
lemma mem_opensQuotEquiv_symm (U : {U : Opens Y // ∀ a b, r a b → (a ∈ U ↔ b ∈ U)}) (x : Y) :
    Quot.mk r x ∈ (opensQuotEquiv r).symm U ↔ x ∈ U.val :=
  Iff.rfl

end Quot

section Sigma

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- The open sets of a disjoint union correspond, in an order-preserving way, to the families of
open sets of the summands. The family attached to an open set is its trace on the summands. -/
def opensSigmaEquiv : Opens (Σ i, X i) ≃o ∀ i, Opens (X i) where
  toFun U i := ⟨Sigma.mk i ⁻¹' U, U.isOpen.preimage continuous_sigmaMk⟩
  invFun U := ⟨{a | a.2 ∈ U a.1}, isOpen_sigma_iff.2 fun i => (U i).isOpen⟩
  left_inv _ := Opens.ext <| Set.ext fun _ => Iff.rfl
  right_inv _ := funext fun _ => Opens.ext <| Set.ext fun _ => Iff.rfl
  map_rel_iff' := ⟨fun h a ha => h a.1 ha, fun h _ _ hx => h hx⟩

/-- A point of `X i` lies in the `i`-th trace of `U` exactly when it lies in `U`. -/
@[simp]
lemma mem_opensSigmaEquiv (U : Opens (Σ i, X i)) (i : ι) (x : X i) :
    x ∈ opensSigmaEquiv U i ↔ ⟨i, x⟩ ∈ U :=
  Iff.rfl

/-- A point lies in the open set attached to a family exactly when it lies in the open set of its
summand. -/
@[simp]
lemma mem_opensSigmaEquiv_symm (U : ∀ i, Opens (X i)) (a : Σ i, X i) :
    a ∈ opensSigmaEquiv.symm U ↔ a.2 ∈ U a.1 :=
  Iff.rfl

variable (r : (Σ i, X i) → (Σ i, X i) → Prop)

/-- The open sets of the quotient `Quot r` of a disjoint union correspond, in an order-preserving
way, to the families of open sets `U i ⊆ X i` with `a.2 ∈ U a.1 ↔ b.2 ∈ U b.1` whenever
`r a b`. The family attached to an open set is its trace on the summands. -/
def opensQuotSigmaEquiv :
    Opens (Quot r) ≃o
      {U : ∀ i, Opens (X i) // ∀ a b, r a b → (a.2 ∈ U a.1 ↔ b.2 ∈ U b.1)} :=
  (opensQuotEquiv r).trans (opensSigmaEquiv.subtypeEquiv fun _ => by simp)

/-- A point of `X i` lies in the `i`-th open set of the family of `V` exactly when its class lies
in `V`. -/
@[simp]
lemma mem_opensQuotSigmaEquiv (V : Opens (Quot r)) (i : ι) (x : X i) :
    x ∈ (opensQuotSigmaEquiv r V).val i ↔ Quot.mk r ⟨i, x⟩ ∈ V := by
  simp [opensQuotSigmaEquiv]

/-- The class of a point lies in the open set of a compatible family exactly when the point lies
in the corresponding open set of the family. -/
@[simp]
lemma mem_opensQuotSigmaEquiv_symm
    (U : {U : ∀ i, Opens (X i) // ∀ a b, r a b → (a.2 ∈ U a.1 ↔ b.2 ∈ U b.1)})
    (i : ι) (x : X i) :
    Quot.mk r ⟨i, x⟩ ∈ (opensQuotSigmaEquiv r).symm U ↔ x ∈ U.val i := by
  simp [opensQuotSigmaEquiv]

end Sigma

end TauCeti
