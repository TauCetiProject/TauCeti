/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.CompactlyGenerated.Quotient

/-!
# The compactly generated product of two spaces

The compactly generated product `k(X × Y)` of two topological spaces (`TauCeti.KelleyProd`) is the
product `X × Y` with the topology detected by maps from compact Hausdorff spaces. It is the carrier
of the product of `X` and `Y` in Mathlib's category `CompactlyGenerated`, here for spaces that need
not be bundled or compactly generated. Its projections are continuous, a map into it from a
compactly generated space is continuous when its coordinates are, and multiplying with a fixed
space preserves quotient maps out of compactly generated spaces, which fails for the ordinary
product topology.

## Main declarations

* `TauCeti.KelleyProd`: the space `k(X × Y)`, with the point `TauCeti.KelleyProd.mk x y`.
* `TauCeti.KelleyProd.continuous_mk`: continuity of maps into `k(X × Y)`.
* `TauCeti.KelleyProd.isQuotientMap_map_left`, `TauCeti.KelleyProd.isQuotientMap_map_right`:
  `q × id` and `id × q` are quotient maps if `q` is one.

## References

* N. E. Steenrod, *A convenient category of topological spaces*, Michigan Math. J. 14 (1967),
  133–152.
-/

public section

noncomputable section

universe u

open Topology

namespace TauCeti

/-- The **compactly generated product** `k(X × Y)`: the product `X × Y` with the compactly
generated topology, the carrier of the value of `TopCat.toCompactlyGenerated` on `X × Y`. -/
abbrev KelleyProd (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] : Type u :=
  TopCat.toCompactlyGenerated.{u, u}.obj (TopCat.of (X × Y))

namespace KelleyProd

variable {A B X Y : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace Y]

/-- The point `(x, y)` of `k(X × Y)`. -/
@[expose] def mk (x : X) (y : Y) : KelleyProd X Y := (x, y)

@[simp] lemma mk_fst (x : X) (y : Y) : (mk x y).1 = x := rfl

@[simp] lemma mk_snd (x : X) (y : Y) : (mk x y).2 = y := rfl

@[simp] lemma mk_eta (p : KelleyProd X Y) : mk p.1 p.2 = p := rfl

lemma mk_inj {x x' : X} {y y' : Y} : mk x y = mk x' y' ↔ x = x' ∧ y = y' := Prod.mk_inj

/-- The first projection of `k(X × Y)` is continuous. -/
lemma continuous_fst : Continuous fun p : KelleyProd X Y ↦ p.1 :=
  continuous_le_dom (TopologicalSpace.compactlyGenerated_le.{u} (X × Y)) _root_.continuous_fst

/-- The second projection of `k(X × Y)` is continuous. -/
lemma continuous_snd : Continuous fun p : KelleyProd X Y ↦ p.2 :=
  continuous_le_dom (TopologicalSpace.compactlyGenerated_le.{u} (X × Y)) _root_.continuous_snd

/-- A map from a compactly generated space to `k(X × Y)` is continuous if its coordinates are. -/
lemma continuous_mk [UCompactlyGeneratedSpace.{u} A] {f : A → X} {g : A → Y} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun a ↦ mk (f a) (g a) :=
  TopologicalSpace.continuous_to_compactlyGenerated_of_uCompactlyGeneratedSpace.{u}
    (Y := X × Y) (hf.prodMk hg)

/-- The product `k(A × X)` depends only on the compactly generated topology of `X`. -/
private def homeomorphRight (A X : Type u) [TopologicalSpace A] [TopologicalSpace X] :
    KelleyProd A (TopCat.toCompactlyGenerated.{u, u}.obj (TopCat.of X)) ≃ₜ KelleyProd A X where
  toFun p := mk p.1 p.2
  invFun p := mk p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    have h : @Continuous X X (TopologicalSpace.compactlyGenerated.{u} X) _ id :=
      continuous_le_dom (TopologicalSpace.compactlyGenerated_le.{u} X) continuous_id
    continuous_mk continuous_fst (@Continuous.comp _ _ _ _ (.compactlyGenerated.{u} X) _ _ _ h
      (continuous_snd (Y := TopCat.toCompactlyGenerated.{u, u}.obj (TopCat.of X))))
  continuous_invFun := continuous_mk continuous_fst
    (TopologicalSpace.continuous_to_compactlyGenerated_of_uCompactlyGeneratedSpace.{u} (Y := X)
      continuous_snd)

/-- The compactly generated product with a fixed space on the right preserves quotient maps out of
a compactly generated space. -/
lemma isQuotientMap_map_left [UCompactlyGeneratedSpace.{u} A] {q : A → B}
    (hq : IsQuotientMap q) : IsQuotientMap fun p : KelleyProd A X ↦ mk (q p.1) p.2 := by
  have : UCompactlyGeneratedSpace.{u} B :=
    uCompactlyGeneratedSpace_of_coinduced hq.continuous hq.eq_coinduced
  -- `KelleyProd A X'` is by definition the carrier of the product of `A` and `X'` in
  -- `CompactlyGenerated`, and the map is `q ▷ X'`, for `X'` the space `X` with its compactly
  -- generated topology.
  let X' := TopCat.toCompactlyGenerated.{u, u}.obj (TopCat.of X)
  have h : IsQuotientMap fun p : KelleyProd A X' ↦ mk (q p.1) p.2 :=
    IsQuotientMap.whiskerRight (X := .of A) (Y := .of B)
      (q := CompactlyGenerated.ofHom ⟨q, hq.continuous⟩) hq X'
  exact (homeomorphRight B X).isQuotientMap.comp (h.comp (homeomorphRight A X).symm.isQuotientMap)

/-- The exchange of the factors of the compactly generated product. -/
private def swapHomeomorph (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    KelleyProd X Y ≃ₜ KelleyProd Y X where
  toFun p := mk p.2 p.1
  invFun p := mk p.2 p.1
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_mk continuous_snd continuous_fst
  continuous_invFun := continuous_mk continuous_snd continuous_fst

/-- The compactly generated product with a fixed space on the left preserves quotient maps out of
a compactly generated space. -/
lemma isQuotientMap_map_right [UCompactlyGeneratedSpace.{u} A] {q : A → B}
    (hq : IsQuotientMap q) : IsQuotientMap fun p : KelleyProd X A ↦ mk p.1 (q p.2) :=
  (swapHomeomorph B X).isQuotientMap.comp
    ((isQuotientMap_map_left hq).comp (swapHomeomorph X A).isQuotientMap)

end KelleyProd

end TauCeti
