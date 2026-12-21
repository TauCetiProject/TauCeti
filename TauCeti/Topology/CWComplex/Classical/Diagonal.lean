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

* `TauCeti.exists_isCellular_homotopic_kelleyProdDiag`: the diagonal is homotopic to a cellular
  map.

The diagonal `TauCeti.kelleyProdDiag` and the filtration lemma
`TauCeti.IsCellular.mapsTo_iUnion_kelleyProd_skeleton` are stated with the Kelley product, in
`TauCeti.Topology.Category.CompactlyGenerated.CWComplex`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 4.8 (cellular approximation) and Appendix, Theorem A.6 (the product CW structure).
-/

public section

noncomputable section

open Set Topology Topology.RelCWComplex

universe u w

namespace TauCeti

variable {X : Type w} [TopologicalSpace X] [T2Space X]

/-- **Cellular approximation of the diagonal.** For a CW complex `C` in a Hausdorff space `X`, the
diagonal `C → k(C × C)` into the Kelley product, with its product CW structure, is homotopic to a
cellular map. -/
theorem exists_isCellular_homotopic_kelleyProdDiag (C : Set X) [CWComplex C] :
    ∃ g : TopCat.of C ⟶ TopCat.of (kelleyProd.{u} C C), IsCellular C (kelleyProd.{u} C C) g ∧
      (kelleyProdDiag.{u} C).Homotopic g.hom :=
  exists_isCellular_homotopic (TopCat.ofHom (kelleyProdDiag.{u} C))

end TauCeti
