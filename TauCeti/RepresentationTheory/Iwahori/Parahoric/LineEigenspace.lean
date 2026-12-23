/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.LineParahoric.Basic

/-!
# Eigenvectors of the stabiliser of a line

Let `O` be a local ring and `K` a field that is an `O`-algebra, and let `σ` be a representation of
`GL_{n+1}(K)`. The vectors of `σ` that are fixed by the pro-`p` Iwahori subgroup and on which the
stabiliser `J` of the first coordinate line modulo the maximal ideal of `O`
(`HeckeRing.GLn.lineParahoric`) acts through scalars `c k` form the line-parahoric eigenspace of
`c`. Local-global compatibility at a split place `w ∤ ℓ` is stated for the forms in this space.

## Main definitions

* `TauCeti.proIwahori O K n`: the pro-`p` Iwahori subgroup of `GL_n(K)`, the image of
  `TauCeti.iwahoriOne (Fin n) O`.
* `Representation.lineParahoricEigenspace O σ c`: the vectors fixed by `TauCeti.proIwahori` on
  which every `k ∈ J` acts by `c k`.

## References

Adapted from `New.proIwahori` in `src/Lib/LocalGL/Iwahori/ParahoricStructure.lean` and
`New.Patching.parahoricEigenspace` in `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
stabiliser of the line is `blockParahoric (min 1)` over the valuation ring of a local field; here
it is `HeckeRing.GLn.lineParahoric O K 0` for any local ring `O`.
-/

public section

noncomputable section

namespace TauCeti

variable (O K : Type*) [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] (n : ℕ)

/-- The **pro-`p` Iwahori subgroup** of `GL_n(K)`: the image of the invertible matrices over `O`
that are upper unitriangular modulo the maximal ideal. -/
def proIwahori : Subgroup (GL (Fin n) K) :=
  (iwahoriOne (Fin n) O).map (Matrix.GeneralLinearGroup.map (algebraMap O K))

end TauCeti

namespace Representation

variable (O : Type*) {K : Type*} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] {n : ℕ}
  {A W : Type*} [CommRing A] [AddCommGroup W] [Module A W]

/-- The **line-parahoric eigenspace** of `c`: the vectors fixed by the pro-`p` Iwahori subgroup on
which every `k` in the stabiliser of the first coordinate line modulo the maximal ideal
(`HeckeRing.GLn.lineParahoric`) acts by the scalar `c k`. -/
def lineParahoricEigenspace (σ : Representation A (GL (Fin (n + 1)) K) W)
    (c : GL (Fin (n + 1)) K → A) : Submodule A W :=
  (⨅ k ∈ TauCeti.proIwahori O K (n + 1), Module.End.eigenspace (σ k) 1) ⊓
    ⨅ k ∈ HeckeRing.GLn.lineParahoric O K 0, Module.End.eigenspace (σ k) (c k)

variable {O} in
/-- A vector lies in the line-parahoric eigenspace of `c` exactly when the pro-`p` Iwahori subgroup
fixes it and every `k` in the stabiliser of the first line acts on it by `c k`. -/
@[simp]
theorem mem_lineParahoricEigenspace_iff {σ : Representation A (GL (Fin (n + 1)) K) W}
    {c : GL (Fin (n + 1)) K → A} {v : W} :
    v ∈ σ.lineParahoricEigenspace O c ↔
      (∀ k ∈ TauCeti.proIwahori O K (n + 1), σ k v = v) ∧
        ∀ k ∈ HeckeRing.GLn.lineParahoric O K 0, σ k v = c k • v := by
  simp [lineParahoricEigenspace]

end Representation
