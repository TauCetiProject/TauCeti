/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Subgroup
public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import TauCeti.RepresentationTheory.Langlands.LGroup.Semisimple
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Topology
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent

/-!
# Crossed cocycles with unipotent values in an L-group

Let a group `W` act trivially on an affine group `G`, let `𝔾ₐ → G` be a homomorphism and let
`ν : W → K` be a homomorphism to the additive group of a commutative ring. The composite
`W → K → G(K)` is a crossed cocycle `a` with unipotent values. If `K` is a field and `𝔾ₐ → G` is a
closed immersion, then the element `(a(w), w)` of the L-group is semisimple only if `ν w = 0`. For
`G = GL₂` and the upper triangular root group, this element is `(!![1, ν w; 0, 1], w)`.

So a nonzero continuous `ν` gives a continuous crossed cocycle `a` for which `(a(w), w)` is not
always semisimple. Over `ℂ` there is no such `ν` if `W` is profinite, and then all continuous
crossed cocycles have semisimple values, by `TauCeti.CrossedCocycle.isSemisimple_lGroup_mk`. Over
`ℚ_p` there is one for the absolute Galois group of a number field and for that of `ℚ_p`: see
`TauCeti.Langlands.LHom.not_isAdmissible_ofUnipotent_localCyclotomicCharacter_of_numberField` and
`TauCeti.Langlands.LHom.not_isAdmissible_ofUnipotent_localCyclotomicCharacter_of_padicField`.

## Main definitions

* `TauCeti.Langlands.LGroup.unipotentCocycle`: the crossed cocycle of `ν` and `𝔾ₐ → G`.

## Main results

* `TauCeti.Langlands.LGroup.isSemisimple_unipotentCocycle_iff`: its value at `w` is semisimple in
  the L-group exactly when `ν w = 0`.
* `TauCeti.Langlands.LGroup.pointsMulEquiv_unipotentCocycle`: for a root group of `GLₙ`, its values
  are transvections.

## References

* A. Borel, *Automorphic L-functions*, §8.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra

namespace TauCeti.Langlands.LGroup

universe u w

section Cocycle

variable {k : Type u} [CommRing k] {K : Type w} [CommRing K] [Algebra k K]
  {H : _root_.CommHopfAlgCat.{u} k} {W : Type*} [Group W] {σ : W →* Aut H}

/-- **The crossed cocycle with unipotent values** of a homomorphism `ν` from `W` to the additive
group of `K` and a homomorphism `φ` from `𝔾ₐ` to an affine group `G` on which `W` acts trivially. It
sends `w` to `φ(ν w)`. -/
def unipotentCocycle (hσ : σ = 1) (φ : H ⟶ AdditiveGroup.coordinateHopfAlgebra k)
    (ν : W →* Multiplicative K) : CrossedCocycle (pointsAction σ K) :=
  .ofMonoidHom (((BialgHom.mapDomain φ.hom).comp
    (AdditiveGroup.gaPointsMulEquiv (R := k)).symm.toMonoidHom).comp ν) fun γ δ ↦ by simp [hσ]

/-- The value of the crossed cocycle at `w` is the image of `ν w` under `𝔾ₐ → G`. -/
@[simp]
theorem unipotentCocycle_apply (hσ : σ = 1) (φ : H ⟶ AdditiveGroup.coordinateHopfAlgebra k)
    (ν : W →* Multiplicative K) (w : W) :
    unipotentCocycle hσ φ ν w =
      BialgHom.mapDomain φ.hom (AdditiveGroup.gaPointsMulEquiv.symm (ν w)) := by
  simp [unipotentCocycle]

/-- The values of the crossed cocycle are unipotent points of `G`. -/
theorem isUnipotentPoint_unipotentCocycle (hσ : σ = 1)
    (φ : H ⟶ AdditiveGroup.coordinateHopfAlgebra k) (ν : W →* Multiplicative K) (w : W) :
    IsUnipotentPoint (unipotentCocycle hσ φ ν w) := by
  rw [unipotentCocycle_apply]
  exact (AdditiveGroup.isUnipotentPoint k _).mapDomain _

/-- The crossed cocycle of a continuous homomorphism `ν` is continuous. -/
theorem continuous_unipotentCocycle [TopologicalSpace W] [TopologicalSpace K]
    [IsTopologicalSemiring K] (hσ : σ = 1) (φ : H ⟶ AdditiveGroup.coordinateHopfAlgebra k)
    {ν : W →* Multiplicative K} (hν : Continuous ν) : Continuous (unipotentCocycle hσ φ ν) :=
  (((BialgHom.continuous_mapDomain φ.hom).comp
    (AdditiveGroup.gaPointsContinuousMulEquiv k K).symm.continuous).comp hν).congr fun w ↦
      by simp

/-- For `G = GLₙ` and the root group of a pair `i ≠ j`, the value of the crossed cocycle at `w` is
the transvection with `(i, j)`-entry `ν w`. For `n = 2` and `(i, j) = (0, 1)` this is the matrix
`!![1, ν w; 0, 1]`. -/
theorem pointsMulEquiv_unipotentCocycle {n : ℕ}
    {σ : W →* Aut (GeneralLinear.coordinateHopfAlgebra k n)} (hσ : σ = 1) {i j : Fin n}
    (hij : i ≠ j) (ν : W →* Multiplicative K) (w : W) :
    GeneralLinear.pointsMulEquiv n
        (unipotentCocycle hσ (GeneralLinear.rootSubgroupCoordinateMap hij) ν w) =
      transvectionUnit hij (ν w).toAdd := by
  rw [unipotentCocycle_apply, GeneralLinear.mapDomain_rootSubgroupCoordinateMap,
    GeneralLinear.pointsMulEquiv_rootSubgroupPoints, MulEquiv.apply_symm_apply]

end Cocycle

section Semisimple

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {H : _root_.CommHopfAlgCat.{u} k}
  {W : Type*} [Group W] {σ : W →* Aut H}

/-- **The value of the crossed cocycle at `w` is semisimple only if `ν w` is trivial.** If `𝔾ₐ → G`
is a closed immersion, then `(a(w), w)` is semisimple in the L-group exactly when `ν w` is
trivial, where `a` is the crossed cocycle of `ν`. -/
theorem isSemisimple_unipotentCocycle_iff [Finite σ.range] (hσ : σ = 1)
    {φ : H ⟶ AdditiveGroup.coordinateHopfAlgebra k} (hφ : Function.Surjective φ.hom)
    (ν : W →* Multiplicative K) (w : W) :
    IsSemisimple (⟨unipotentCocycle hσ φ ν w, w⟩ : LGroup σ K) ↔ ν w = 1 := by
  have h1 : unipotentCocycle hσ φ ν w = 1 ↔ ν w = 1 := by
    rw [unipotentCocycle_apply, map_eq_one_iff _ (BialgHom.mapDomain_injective_of_surjective _ hφ),
      EmbeddingLike.map_eq_one_iff]
  rw [← h1]
  refine ⟨fun h ↦ h.left_eq_one_of_isUnipotentPoint (by simp [hσ])
    (isUnipotentPoint_unipotentCocycle hσ φ ν w), fun h ↦ ?_⟩
  rw [h, mk_eq_inl_mul_inr, map_one, one_mul, isSemisimple_inr_iff]
  simp [hσ]

end Semisimple

end TauCeti.Langlands.LGroup
