/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Products of open sets

The product `U ×ˢ V` of open sets `U` of `X` and `V` of `Y` is open in `X × Y`
(`IsOpen.prod`). This file bundles it as an element of `Opens (X × Y)` through an `SProd`
instance, as Mathlib does for `Closeds`, `Clopens`, `Compacts` and `CompactOpens`.

## Main declarations

* `TopologicalSpace.Opens.instSProd`: the open set `U ×ˢ V` of `X × Y`, with `coe_prod` and
  `mem_prod`.
* `TopologicalSpace.Opens.diagonalCompl`: the complement of the diagonal of a Hausdorff space `X`,
  as an open set of `X × X`, with `coe_diagonalCompl` and `mem_diagonalCompl`.
* `TopologicalSpace.Opens.coe_top_prod`: the whole open set of `X × Y` is the product of the
  whole open sets.
* `TauCeti.prodIooOpens` and `TauCeti.prodIoiOpens`: products with an open interval or ray.
-/

@[expose] public section

namespace TopologicalSpace.Opens

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The product `U ×ˢ V` of open sets `U` of `X` and `V` of `Y`, as an open set of `X × Y`. -/
instance instSProd : SProd (Opens X) (Opens Y) (Opens (X × Y)) where
  sprod U V := ⟨(U : Set X) ×ˢ (V : Set Y), U.isOpen.prod V.isOpen⟩

@[simp, norm_cast]
theorem coe_prod (U : Opens X) (V : Opens Y) :
    (U ×ˢ V : Opens (X × Y)) = (U : Set X) ×ˢ (V : Set Y) :=
  rfl

@[simp]
theorem mem_prod {U : Opens X} {V : Opens Y} {p : X × Y} : p ∈ U ×ˢ V ↔ p.1 ∈ U ∧ p.2 ∈ V :=
  Iff.rfl

/-- The complement of the diagonal of a Hausdorff space `X`, the pairs `(x, y)` with `x ≠ y`, as
an open set of `X × X`. -/
def diagonalCompl (X : Type*) [TopologicalSpace X] [T2Space X] : Opens (X × X) :=
  ⟨(Set.diagonal X)ᶜ, isClosed_diagonal.isOpen_compl⟩

@[simp, norm_cast]
theorem coe_diagonalCompl (X : Type*) [TopologicalSpace X] [T2Space X] :
    (diagonalCompl X : Set (X × X)) = (Set.diagonal X)ᶜ :=
  rfl

@[simp]
theorem mem_diagonalCompl [T2Space X] {p : X × X} : p ∈ diagonalCompl X ↔ p.1 ≠ p.2 :=
  Iff.rfl

/-- The whole open set of `X × Y` is the product of the whole open sets of `X` and `Y`. This is
the hypothesis `hV` of the Schwartz kernel API for distributions on the whole product space. -/
theorem coe_top_prod :
    ((⊤ : Opens (X × Y)) : Set (X × Y)) = ((⊤ : Opens X) : Set X) ×ˢ ((⊤ : Opens Y) : Set Y) := by
  simp

end TopologicalSpace.Opens

namespace TauCeti

open Set

/-- The product of a space with an open real interval, as an open subset of the product. -/
def prodIooOpens (M : Type*) [TopologicalSpace M] (a b : ℝ) : TopologicalSpace.Opens (M × ℝ) :=
  ⟨univ ×ˢ Ioo a b, isOpen_univ.prod isOpen_Ioo⟩

/-- Membership in a product strip depends only on the real coordinate. -/
@[simp]
theorem mem_prodIooOpens {M : Type*} [TopologicalSpace M] {a b : ℝ} {p : M × ℝ} :
    p ∈ prodIooOpens M a b ↔ a < p.2 ∧ p.2 < b := by
  simp [prodIooOpens]

end TauCeti

end

public section

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [LinearOrder X] [ClosedIicTopology X]

/-- The product of a space `M` with the open ray above `a`. -/
def prodIoiOpens (M : Type*) [TopologicalSpace M] (a : X) : TopologicalSpace.Opens (M × X) :=
  ⟨Set.univ ×ˢ Set.Ioi a, isOpen_univ.prod isOpen_Ioi⟩

@[simp]
theorem mem_prodIoiOpens {M : Type*} [TopologicalSpace M] {a : X} {p : M × X} :
    p ∈ prodIoiOpens M a ↔ a < p.2 := by
  simp [prodIoiOpens]

end TauCeti
