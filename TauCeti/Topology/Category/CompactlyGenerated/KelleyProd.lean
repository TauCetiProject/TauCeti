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
of the product of `k(X)` and `k(Y)`, the two spaces with their compactly generated topologies, in
Mathlib's category `CompactlyGenerated`; here `X` and `Y` need not be bundled or compactly
generated. Its projections are continuous, a map into it from a compactly generated space is
continuous when its coordinates are, and multiplying with a fixed space preserves quotient maps out
of compactly generated spaces, which fails for the ordinary product topology.

As for `CompactlyGenerated.{u, w}`, the compact test spaces lie in a universe `u` of their own. It
is not determined by `X` and `Y` and is given explicitly: `KelleyProd.{u} X Y`.

## Main declarations

* `TauCeti.KelleyProd`: the space `k(X × Y)`, with the point `TauCeti.KelleyProd.mk x y`.
* `Continuous.kelleyProdMk`: continuity of maps into `k(X × Y)`.
* `TauCeti.KelleyProd.homeomorphRight`, `TauCeti.KelleyProd.swapHomeomorph`: the product depends
  only on the compactly generated topology of a factor, and the factors can be exchanged.
* `Topology.IsQuotientMap.kelleyProdMap_left`, `Topology.IsQuotientMap.kelleyProdMap_right`:
  `q × id` and `id × q` are quotient maps if `q` is one and its source is compactly generated.

## References

* N. E. Steenrod, *A convenient category of topological spaces*, Michigan Math. J. 14 (1967),
  133–152.
-/

public section

noncomputable section

universe u w

open Topology

namespace TauCeti

/-- The **compactly generated product** `k(X × Y)`: the product `X × Y` with the compactly
generated topology, the carrier of the value of `TopCat.toCompactlyGenerated` on `X × Y`. -/
abbrev KelleyProd (X Y : Type w) [TopologicalSpace X] [TopologicalSpace Y] : Type w :=
  TopCat.toCompactlyGenerated.{u, w}.obj (TopCat.of (X × Y))

namespace KelleyProd

variable {A B X Y : Type w} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace Y]

/-- The point `(x, y)` of `k(X × Y)`. -/
def mk (x : X) (y : Y) : KelleyProd.{u} X Y := (x, y)

@[simp] lemma mk_fst (x : X) (y : Y) : (mk.{u} x y).1 = x := (rfl)

@[simp] lemma mk_snd (x : X) (y : Y) : (mk.{u} x y).2 = y := (rfl)

@[simp] lemma mk_eta (p : KelleyProd.{u} X Y) : mk.{u} p.1 p.2 = p := (rfl)

@[simp] lemma mk_inj {x x' : X} {y y' : Y} : mk.{u} x y = mk.{u} x' y' ↔ x = x' ∧ y = y' :=
  Prod.mk_inj

/-- The first projection of `k(X × Y)` is continuous. -/
lemma continuous_fst : Continuous fun p : KelleyProd.{u} X Y ↦ p.1 :=
  continuous_le_dom (TopologicalSpace.compactlyGenerated_le.{u} (X × Y)) _root_.continuous_fst

/-- The second projection of `k(X × Y)` is continuous. -/
lemma continuous_snd : Continuous fun p : KelleyProd.{u} X Y ↦ p.2 :=
  continuous_le_dom (TopologicalSpace.compactlyGenerated_le.{u} (X × Y)) _root_.continuous_snd

/-- A map from a compactly generated space to `k(X × Y)` is continuous if its coordinates are. -/
lemma _root_.Continuous.kelleyProdMk {A : Type*} [TopologicalSpace A]
    [UCompactlyGeneratedSpace.{u} A] {f : A → X} {g : A → Y} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun a ↦ mk.{u} (f a) (g a) :=
  TopologicalSpace.continuous_to_compactlyGenerated_of_uCompactlyGeneratedSpace.{u}
    (Y := X × Y) (hf.prodMk hg)

/-- The product `k(A × X)` depends only on the compactly generated topology of `X`. -/
def homeomorphRight (A X : Type w) [TopologicalSpace A] [TopologicalSpace X] :
    KelleyProd.{u} A (TopCat.toCompactlyGenerated.{u, w}.obj (TopCat.of X)) ≃ₜ
      KelleyProd.{u} A X where
  toFun p := mk.{u} p.1 p.2
  invFun p := mk.{u} p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    have h : @Continuous X X (TopologicalSpace.compactlyGenerated.{u} X) _ id :=
      continuous_le_dom (TopologicalSpace.compactlyGenerated_le.{u} X) continuous_id
    continuous_fst.kelleyProdMk (@Continuous.comp _ _ _ _ (.compactlyGenerated.{u} X) _ _ _ h
      (continuous_snd (Y := TopCat.toCompactlyGenerated.{u, w}.obj (TopCat.of X))))
  continuous_invFun := continuous_fst.kelleyProdMk
    (TopologicalSpace.continuous_to_compactlyGenerated_of_uCompactlyGeneratedSpace.{u} (Y := X)
      continuous_snd)

@[simp] lemma homeomorphRight_apply
    (p : KelleyProd.{u} A (TopCat.toCompactlyGenerated.{u, w}.obj (TopCat.of X))) :
    homeomorphRight.{u} A X p = mk.{u} p.1 p.2 := (rfl)

@[simp] lemma homeomorphRight_symm_apply (p : KelleyProd.{u} A X) :
    (homeomorphRight.{u} A X).symm p = mk.{u} p.1 p.2 := (rfl)

/-- The compactly generated product with a fixed space on the right preserves quotient maps out of
a compactly generated space. -/
lemma _root_.Topology.IsQuotientMap.kelleyProdMap_left [UCompactlyGeneratedSpace.{u} A] {q : A → B}
    (hq : IsQuotientMap q) :
    IsQuotientMap fun p : KelleyProd.{u} A X ↦ mk.{u} (q p.1) p.2 := by
  have : UCompactlyGeneratedSpace.{u} B :=
    uCompactlyGeneratedSpace_of_coinduced hq.continuous hq.eq_coinduced
  -- `KelleyProd.{u} A X'` is by definition the carrier of the product of `A` and `X'` in
  -- `CompactlyGenerated`, and the map is `q ▷ X'`, for `X'` the space `X` with its compactly
  -- generated topology.
  let X' := TopCat.toCompactlyGenerated.{u, w}.obj (TopCat.of X)
  have h : IsQuotientMap fun p : KelleyProd.{u} A X' ↦ mk.{u} (q p.1) p.2 :=
    IsQuotientMap.whiskerRight (X := .of A) (Y := .of B)
      (q := CompactlyGenerated.ofHom ⟨q, hq.continuous⟩) hq X'
  exact (homeomorphRight B X).isQuotientMap.comp (h.comp (homeomorphRight A X).symm.isQuotientMap)

/-- The exchange of the factors of the compactly generated product. -/
def swapHomeomorph (X Y : Type w) [TopologicalSpace X] [TopologicalSpace Y] :
    KelleyProd.{u} X Y ≃ₜ KelleyProd.{u} Y X where
  toFun p := mk.{u} p.2 p.1
  invFun p := mk.{u} p.2 p.1
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd.kelleyProdMk continuous_fst
  continuous_invFun := continuous_snd.kelleyProdMk continuous_fst

@[simp] lemma swapHomeomorph_apply (p : KelleyProd.{u} X Y) :
    swapHomeomorph.{u} X Y p = mk.{u} p.2 p.1 := (rfl)

@[simp] lemma swapHomeomorph_symm : (swapHomeomorph.{u} X Y).symm = swapHomeomorph Y X := (rfl)

/-- The compactly generated product with a fixed space on the left preserves quotient maps out of
a compactly generated space. -/
lemma _root_.Topology.IsQuotientMap.kelleyProdMap_right [UCompactlyGeneratedSpace.{u} A] {q : A → B}
    (hq : IsQuotientMap q) :
    IsQuotientMap fun p : KelleyProd.{u} X A ↦ mk.{u} p.1 (q p.2) :=
  (swapHomeomorph B X).isQuotientMap.comp
    (hq.kelleyProdMap_left.comp (swapHomeomorph X A).isQuotientMap)

end KelleyProd

end TauCeti
