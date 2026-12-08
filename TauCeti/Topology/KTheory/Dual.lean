/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Ring
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Dual

/-!
# Duality on topological `K⁰`

Over a complete nontrivially normed field `𝕜`, such as `ℝ` or `ℂ`, taking the dual bundle
`E ↦ Eᵛ` descends to an involutive ring automorphism `TauCeti.TopologicalKZero.dual` of
`TauCeti.TopologicalKZero 𝕜 X`, with `dual [E] = [Eᵛ]` (`TauCeti.TopologicalKZero.dual_of`).
It is well defined and additive because the dual of a Whitney sum is the Whitney sum of the duals,
duality being an additive contravariant functor. It is multiplicative and unital because
`(E ⊗ F)ᵛ ≅ Eᵛ ⊗ Fᵛ` (`TauCeti.FiniteRankAtlas.dualTensorIso`) and the dual of the trivial line
bundle is trivial, and it is involutive because `Eᵛᵛ ≅ E`
(`TauCeti.FiniteRankAtlas.dualDualIso`).

Duality preserves ranks, fixes the classes of trivial bundles and commutes with pullback along
every continuous map. The base is an arbitrary topological space and ranks need not be bounded.

Over a paracompact Hausdorff base a Hermitian metric identifies the dual of a complex bundle with
its complex conjugate, and a Riemannian metric identifies a real bundle with its dual; neither
identification is used or proved here.

## Main definitions

* `TauCeti.TopologicalKZero.dual`: the duality involution `[E] ↦ [Eᵛ]` of the ring `K⁰`.

## Main results

* `TauCeti.TopologicalKZero.dual_of`: the dual of the class of a bundle.
* `TauCeti.TopologicalKZero.dual_dual` and `TauCeti.TopologicalKZero.dual_symm`: duality is an
  involution.
* `TauCeti.TopologicalKZero.rankHom_dual`, `TauCeti.TopologicalKZero.dual_trivialHom` and
  `TauCeti.TopologicalKZero.pullback_dual`: compatibility with rank, trivial bundles and pullback.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.2, for the dual bundle and its
  compatibility with Whitney sums and tensor products, and §2.1, for the ring `K(X)`.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Princeton (1974), §3, for the
  transition functions of the dual bundle.
-/

public section

namespace TauCeti.TopologicalKZero

open CategoryTheory CategoryTheory.Limits MonoidalCategory FiniteRankAtlas Opposite

universe u v w

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

variable (𝕜 X) in
/-- The class of the dual bundle, as a Whitney-additive isomorphism invariant of bundles. -/
private noncomputable def dualInvariant :
    SplitK0.AdditiveInvariant (FiniteRankAtlas 𝕜 X) (TopologicalKZero 𝕜 X) where
  obj A := SplitK0.of A.dual
  map_iso _ _ e := (SplitK0.of_congr ((dualFunctor 𝕜 X).mapIso e.op)).symm
  map_biprod A D := by
    have := preservesBinaryBiproducts_of_preservesBiproducts (dualFunctor 𝕜 X)
    rw [← SplitK0.of_biprod]
    exact SplitK0.of_congr
      ((dualFunctor 𝕜 X).mapIso (biprod.opIso A D) ≪≫ (dualFunctor 𝕜 X).mapBiprod (op A) (op D))

private theorem dualInvariant_obj (A : FiniteRankAtlas 𝕜 X) :
    (dualInvariant 𝕜 X).obj A = SplitK0.of A.dual :=
  (rfl)

variable (𝕜 X) in
/-- Duality `[E] ↦ [Eᵛ]` on `K⁰`, as a ring endomorphism: `(E ⊗ F)ᵛ ≅ Eᵛ ⊗ Fᵛ` and the trivial
line bundle is self-dual. -/
private noncomputable def dualRingHom : TopologicalKZero 𝕜 X →+* TopologicalKZero 𝕜 X :=
  SplitK0.liftRingHom (dualInvariant 𝕜 X)
    (by rw [dualInvariant_obj, dual_tensorUnit, SplitK0.one_def])
    fun A D ↦ by
      rw [dualInvariant_obj, dualInvariant_obj, dualInvariant_obj, SplitK0.of_mul_of]
      exact SplitK0.of_congr (dualTensorIso A D)

private theorem dualRingHom_of (A : FiniteRankAtlas 𝕜 X) :
    dualRingHom 𝕜 X (SplitK0.of A) = SplitK0.of A.dual :=
  SplitK0.liftRingHom_of _ _ _ A

private theorem dualRingHom_comp_dualRingHom :
    (dualRingHom 𝕜 X).comp (dualRingHom 𝕜 X) = RingHom.id _ :=
  SplitK0.ringHom_ext fun A ↦ by
    rw [RingHom.comp_apply, dualRingHom_of, dualRingHom_of, RingHom.id_apply]
    exact SplitK0.of_congr (dualDualIso A)

variable (𝕜 X) in
/-- **Duality on `K⁰`.** The involutive ring automorphism of `K⁰(X)` sending the class of a bundle
to the class of its dual bundle (`TauCeti.TopologicalKZero.dual_of`). -/
noncomputable def dual : TopologicalKZero 𝕜 X ≃+* TopologicalKZero 𝕜 X :=
  RingEquiv.ofRingHom (dualRingHom 𝕜 X) (dualRingHom 𝕜 X) dualRingHom_comp_dualRingHom
    dualRingHom_comp_dualRingHom

/-- The dual of the class of a bundle is the class of the dual bundle. -/
@[simp]
theorem dual_of (A : FiniteRankAtlas 𝕜 X) :
    dual 𝕜 X (SplitK0.of A) = SplitK0.of A.dual :=
  dualRingHom_of A

/-- Duality on `K⁰` is its own inverse. -/
@[simp]
theorem dual_symm : (dual 𝕜 X).symm = dual 𝕜 X :=
  (rfl)

/-- Duality on `K⁰` is an involution. -/
@[simp]
theorem dual_dual (a : TopologicalKZero 𝕜 X) : dual 𝕜 X (dual 𝕜 X a) = a := by
  conv_lhs => rw [← dual_symm]
  exact (dual 𝕜 X).symm_apply_apply a

/-- Duality on `K⁰` preserves ranks. -/
@[simp]
theorem rankHom_dual (a : TopologicalKZero 𝕜 X) : rankHom 𝕜 X (dual 𝕜 X a) = rankHom 𝕜 X a := by
  induction a using SplitK0.induction_on with
  | zero => rw [map_zero, map_zero]
  | of A => rw [dual_of, rankHom_of, rankHom_of, rank_dual]
  | add a b ha hb => simp only [map_add, ha, hb]
  | neg a ha => simp only [map_neg, ha]

/-- Duality on `K⁰` fixes the differences of trivial bundles. -/
@[simp]
theorem dual_trivialHom (r : LocallyConstant X ℤ) :
    dual 𝕜 X (trivialHom 𝕜 X r) = trivialHom 𝕜 X r := by
  rw [trivialHom_apply, map_sub, dual_of, dual_of, FiniteRankAtlas.dual_trivial,
    FiniteRankAtlas.dual_trivial]

/-- Duality on `K⁰` commutes with pullback along a continuous map. -/
@[simp]
theorem pullback_dual (f : C(Y, X)) (a : TopologicalKZero 𝕜 X) :
    pullback 𝕜 f (dual 𝕜 X a) = dual 𝕜 Y (pullback 𝕜 f a) := by
  induction a using SplitK0.induction_on with
  | zero => simp only [map_zero]
  | of A => rw [dual_of, pullback_of, pullback_of, dual_of, FiniteRankAtlas.pullback_dual]
  | add a b ha hb => simp only [map_add, ha, hb]
  | neg a ha => simp only [map_neg, ha]

end TauCeti.TopologicalKZero
