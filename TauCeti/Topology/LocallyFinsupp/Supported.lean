/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Topology.LocallyFinsupp
import TauCeti.Topology.LocallyFinsupp.Finsupp

/-!
# Functions with locally finite support in a given set

`Function.locallyFinsuppWithin.supported Y U s` is the group of the functions with locally finite
support within `U` whose support is contained in `s`. We record which functions with a single value
it contains, and that its elements are determined by their values on `s`. On a compact space the
group consists of the finitely supported functions on `s`
(`Function.locallyFinsuppWithin.supportedEquivFinsupp`).

For algebraic cycles these are the groups of cycles all of whose components belong to a given set,
for instance the components of a given dimension.
-/

public section

namespace Function.locallyFinsuppWithin

variable {X Y : Type*} [TopologicalSpace X] [AddGroup Y] {U s : Set X}

/-- The function with the single value `y` at `x` is supported in `s` exactly when `y` vanishes or
`x` belongs to `s`. -/
lemma single_mem_supported_iff [DecidableEq X] {x : X} {y : Y} :
    single x y ∈ supported Y Set.univ s ↔ y = 0 ∨ x ∈ s := by
  by_cases hy : y = 0
  · simp [hy]
  · simp [mem_supported, support, Pi.support_single_of_ne hy, hy]

/-- Two functions supported in `s` agree if they agree on `s`. -/
lemma supported_ext {f g : supported Y U s} (h : ∀ x ∈ s, f.val x = g.val x) : f = g := by
  refine Subtype.ext (locallyFinsuppWithin.ext fun x ↦ ?_)
  by_cases hx : x ∈ s
  · exact h x hx
  · have hz (f : supported Y U s) : f.val x = 0 :=
      notMem_support.mp fun hy ↦ hx (mem_supported.mp f.property hy)
    rw [hz, hz]

/-- On a compact space, the functions with locally finite support contained in `s` are the finitely
supported functions on `s`: a function corresponds to its values on `s`. -/
noncomputable def supportedEquivFinsupp [CompactSpace X] (Y : Type*) [AddGroup Y] (s : Set X) :
    supported Y Set.univ s ≃+ (s →₀ Y) where
  toFun f := Finsupp.ofSupportFinite (fun x ↦ f.val x)
    ((Function.locallyFinsupp.finite_support f.val).preimage Subtype.val_injective.injOn)
  invFun g := ⟨Function.locallyFinsupp.ofFinsupp (g.embDomain (.subtype _)),
    mem_supported.mpr fun x hx ↦ by
      by_contra h
      exact hx <| (Function.locallyFinsupp.ofFinsupp_apply _ _).trans <|
        Finsupp.embDomain_of_notMem_range _ _ _ (by simpa using h)⟩
  left_inv _ := supported_ext fun x hx ↦
    (Function.locallyFinsupp.ofFinsupp_apply _ _).trans
      (Finsupp.embDomain_apply_self (.subtype _) _ (⟨x, hx⟩ : s))
  right_inv g := Finsupp.ext fun x ↦
    (Function.locallyFinsupp.ofFinsupp_apply _ _).trans (Finsupp.embDomain_apply_self _ g x)
  map_add' _ _ := Finsupp.ext fun _ ↦ rfl

/-- The finitely supported function on `s` has the values of the given function. -/
@[simp]
lemma supportedEquivFinsupp_apply [CompactSpace X] (f : supported Y Set.univ s) (x : s) :
    supportedEquivFinsupp Y s f x = f.val x :=
  (rfl)

/-- The function with locally finite support has the given values on `s`. -/
@[simp]
lemma supportedEquivFinsupp_symm_apply [CompactSpace X] (g : s →₀ Y) (x : s) :
    ((supportedEquivFinsupp Y s).symm g).val x = g x := by
  rw [← supportedEquivFinsupp_apply, AddEquiv.apply_symm_apply]

end Function.locallyFinsuppWithin
