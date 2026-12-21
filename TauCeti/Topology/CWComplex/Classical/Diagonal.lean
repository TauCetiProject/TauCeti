/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.CellularApproximation
public import TauCeti.Topology.Category.CompactlyGenerated.CWComplex

/-!
# Cellular approximation of the diagonal

Let `C` be a CW complex in a Hausdorff space `X`. Its product with itself is a CW complex in the
compactly generated product `k(X × X)` (`TauCeti.kelleyProd`, with the product cells of
`TauCeti.cwComplexKelleyProd`), and the diagonal `x ↦ (x, x)` is a continuous map
`Δ : C → k(C × C)` (`TauCeti.kelleyProdDiag`), since `C` is compactly generated. In general the
diagonal is not cellular: it carries an open `n`-cell `e` with `n ≥ 1` into the open `2n`-cell
`e × e` of the product, which does not meet the `n`-skeleton. This file shows that `Δ` is homotopic
to a cellular map (`TauCeti.exists_isCellular_homotopic_kelleyProdDiag`), by the cellular
approximation theorem.

Such a cellular approximation `D` sends the `(< n)`-skeleton of `C` into the `(< n)`-skeleton of
the product, which is the product-cell filtration `⋃_{p + q < n} skeleton C p ×ˢ skeleton C q`
(`TauCeti.IsCellular.mapsTo_iUnion_kelleyProd_skeleton`). This is the form in which the diagonal
enters the cup product on cellular cochains and the products on spectral sequences filtered by
skeleta, such as the multiplicative structure of the cohomological Serre spectral sequence: there
`D` replaces `Δ`, which does not preserve the skeletal filtrations.

The product is taken in `k(X × X)` and not in the ordinary product `X × X`: the topology of
`k(X × X)` is the weak topology of the product cells, while the ordinary product topology can be
strictly coarser when `C` is not locally compact.

## Main declarations

* `TauCeti.kelleyProdDiag`: the diagonal of `C` as a map into the Kelley product `k(C × C)`.
* `TauCeti.exists_isCellular_homotopic_kelleyProdDiag`: the diagonal is homotopic to a cellular
  map.
* `TauCeti.IsCellular.mapsTo_iUnion_kelleyProd_skeleton`: a cellular map into a Kelley product
  sends the `(< n)`-skeleton into the union of the products of skeleta of dimensions summing to
  less than `n`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 4.8 (cellular approximation) and Appendix, Theorem A.6 (the product CW structure).
-/

public section

noncomputable section

open Set Topology Topology.RelCWComplex

universe u w

namespace TauCeti

variable {X : Type w} [TopologicalSpace X]

/-- The diagonal `x ↦ (x, x)` of a subset `C` of `X`, as a map into the product `C ×ˢ C` in the
compactly generated product `k(X × X)` (`TauCeti.kelleyProd`). It is continuous for the finer
topology of `k(X × X)` because `C` is compactly generated, as every Hausdorff CW complex is. -/
def kelleyProdDiag (C : Set X) [UCompactlyGeneratedSpace.{u} C] : C(C, kelleyProd.{u} C C) where
  toFun x := ⟨((x : X), (x : X)), mem_kelleyProd.2 ⟨x.property, x.property⟩⟩
  continuous_toFun := by
    -- The carrier of `k(X × X)` is `X × X` with the topology `compactlyGenerated (X × X)`.
    have h : Continuous[_, TopologicalSpace.compactlyGenerated.{u} (X × X)]
        fun x : C ↦ ((x : X), (x : X)) :=
      TopologicalSpace.continuous_to_compactlyGenerated_of_uCompactlyGeneratedSpace.{u}
        (by fun_prop)
    exact continuous_induced_rng.2 h

/-- The diagonal sends `x` to `(x, x)`. -/
@[simp]
theorem coe_kelleyProdDiag_apply (C : Set X) [UCompactlyGeneratedSpace.{u} C] (x : C) :
    (kelleyProdDiag.{u} C x).val = ((x : X), (x : X)) :=
  (rfl)

variable [T2Space X]

/-- **Cellular approximation of the diagonal.** For a CW complex `C` in a Hausdorff space `X`, the
diagonal `C → k(C × C)` into the Kelley product, with its product CW structure, is homotopic to a
cellular map. -/
theorem exists_isCellular_homotopic_kelleyProdDiag (C : Set X) [CWComplex C] :
    ∃ g : TopCat.of C ⟶ TopCat.of (kelleyProd.{u} C C), IsCellular C (kelleyProd.{u} C C) g ∧
      (kelleyProdDiag.{u} C).Homotopic g.hom :=
  exists_isCellular_homotopic (TopCat.ofHom (kelleyProdDiag.{u} C))

/-- **A cellular map into a Kelley product respects the product-cell filtration.** Let `g` be a
cellular map from a relative CW complex `C` to the Kelley product `k(C₁ × C₂)` of two CW complexes,
with its product CW structure. Then `g` sends the `(< n)`-skeleton of `C` into the union of the
products `skeleton C₁ p ×ˢ skeleton C₂ q` with `p + q < n`. -/
theorem IsCellular.mapsTo_iUnion_kelleyProd_skeleton {D C : Set X} [RelCWComplex C D] {Y Z : Type w}
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z] {C₁ : Set Y} {C₂ : Set Z}
    [CWComplex C₁] [CWComplex C₂] {g : TopCat.of C ⟶ TopCat.of (kelleyProd.{u} C₁ C₂)}
    (hg : IsCellular C (kelleyProd.{u} C₁ C₂) g) (n : ℕ) :
    MapsTo g {x : C | (x : X) ∈ skeletonLT C n}
      {y : kelleyProd.{u} C₁ C₂ | y.val ∈ ⋃ (p : ℕ) (q : ℕ) (_ : p + q < n),
        kelleyProd.{u} (skeleton C₁ p : Set Y) (skeleton C₂ q : Set Z)} := by
  intro x hx
  have h : (g x).val ∈ (skeletonLT (kelleyProd.{u} C₁ C₂) n : Set _) := hg n hx
  rw [skeletonLT_cwComplexKelleyProd] at h
  simp only [Nat.cast_lt] at h
  exact h

end TauCeti
