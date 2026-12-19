/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Sets.Opens

/-!
# Open sets of a quotient space

For a relation `r` on a topological space `Y`, the open sets of `Quot r` are the open sets of `Y`
that are compatible with `r`. For a family of topological spaces `X i` and a relation `r` on the
disjoint union `Σ i, X i`,
the quotient `Quot r` carries the quotient topology. This file describes its open sets by their
traces on the summands: an open set of `Quot r` is the same thing as a family of open sets
`U i ⊆ X i` that is compatible with `r`, meaning that `r a b` implies that `a.2 ∈ U a.1` holds
exactly when `b.2 ∈ U b.1`. The correspondence preserves and reflects the order.

## Main results

* `TauCeti.openQuotEquiv`: the order isomorphism between the open sets of `Quot r` and the open
  sets of `Y` that are compatible with `r`, with `TauCeti.mem_openQuotEquiv` and
  `TauCeti.mem_openQuotEquiv_symm`.
* `TauCeti.openQuotSigmaEquiv`: the order isomorphism between the open sets of `Quot r` and the
  families of open sets of the summands that are compatible with `r`.
* `TauCeti.mem_openQuotSigmaEquiv`: a point of `X i` lies in the `i`-th open set of the family of
  `V` exactly when its class lies in `V`.
* `TauCeti.mem_openQuotSigmaEquiv_symm`: the class of a point lies in the open set of a family
  exactly when the point lies in the `i`-th open set of the family.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section 12 (underlying spaces of small v-stacks).
-/

public section

open TopologicalSpace

namespace TauCeti

section Quot

variable {Y : Type*} [TopologicalSpace Y] (r : Y → Y → Prop)

/-- The open sets of the quotient `Quot r` of a space `Y` correspond, in an order-preserving way,
to the open sets `U` of `Y` with `a ∈ U ↔ b ∈ U` whenever `r a b`. The open set of `Y` attached
to an open set of `Quot r` is its preimage. -/
def openQuotEquiv : Opens (Quot r) ≃o {U : Opens Y // ∀ a b, r a b → (a ∈ U ↔ b ∈ U)} where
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
lemma mem_openQuotEquiv (V : Opens (Quot r)) (x : Y) :
    x ∈ (openQuotEquiv r V).val ↔ Quot.mk r x ∈ V :=
  Iff.rfl

/-- The class of a point lies in the open set attached to `U` exactly when the point lies
in `U`. -/
@[simp]
lemma mem_openQuotEquiv_symm (U : {U : Opens Y // ∀ a b, r a b → (a ∈ U ↔ b ∈ U)}) (x : Y) :
    Quot.mk r x ∈ (openQuotEquiv r).symm U ↔ x ∈ U.val :=
  Iff.rfl

end Quot

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  (r : (Σ i, X i) → (Σ i, X i) → Prop)

/-- The open sets of the quotient `Quot r` of a disjoint union correspond, in an order-preserving
way, to the families of open sets `U i ⊆ X i` with `a.2 ∈ U a.1 ↔ b.2 ∈ U b.1` whenever
`r a b`. The family attached to an open set is its trace on the summands. -/
def openQuotSigmaEquiv :
    Opens (Quot r) ≃o
      {U : ∀ i, Opens (X i) // ∀ a b, r a b → (a.2 ∈ U a.1 ↔ b.2 ∈ U b.1)} where
  toFun V :=
    ⟨fun i => ⟨Quot.mk r ∘ Sigma.mk i ⁻¹' V,
        V.isOpen.preimage (continuous_quot_mk.comp continuous_sigmaMk)⟩,
      fun _ _ h => Iff.of_eq (congrArg (· ∈ V) (Quot.sound h))⟩
  invFun U :=
    ⟨{q | Quot.lift (fun a : Σ i, X i => a.2 ∈ U.val a.1)
        (fun a b h => propext (U.property a b h)) q},
      isQuotientMap_quot_mk.isCoinducing.isOpen_preimage.mp
        (isOpen_sigma_iff.2 fun i => (U.val i).isOpen)⟩
  left_inv V := Opens.ext <| Set.ext fun q => by
    induction q using Quot.ind with
    | _ a => exact Iff.rfl
  right_inv U := Subtype.ext <| funext fun i => Opens.ext <| Set.ext fun x => Iff.rfl
  map_rel_iff' := by
    intro V W
    constructor
    · intro h q hq
      induction q using Quot.ind with
      | _ a => exact h a.1 hq
    · intro h i x hx
      exact h hx

/-- A point of `X i` lies in the `i`-th open set of the family of `V` exactly when its class lies
in `V`. -/
@[simp]
lemma mem_openQuotSigmaEquiv (V : Opens (Quot r)) (i : ι) (x : X i) :
    x ∈ (openQuotSigmaEquiv r V).val i ↔ Quot.mk r ⟨i, x⟩ ∈ V :=
  Iff.rfl

/-- The class of a point lies in the open set of a compatible family exactly when the point lies
in the corresponding open set of the family. -/
@[simp]
lemma mem_openQuotSigmaEquiv_symm
    (U : {U : ∀ i, Opens (X i) // ∀ a b, r a b → (a.2 ∈ U a.1 ↔ b.2 ∈ U b.1)})
    (i : ι) (x : X i) :
    Quot.mk r ⟨i, x⟩ ∈ (openQuotSigmaEquiv r).symm U ↔ x ∈ U.val i :=
  Iff.rfl

end TauCeti
