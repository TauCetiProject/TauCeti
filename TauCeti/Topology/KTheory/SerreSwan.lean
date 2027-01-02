/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.CommRing
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Map
public import TauCeti.Topology.KTheory.Pullback
public import TauCeti.Topology.VectorBundle.ContinuousSection.FiniteProjective
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.SerreSwan
public import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.Atlas
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Naturality
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.Bundle
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.Pullback

/-!
# Topological `K⁰` as the projective `K₀` of the ring of continuous functions

Let `X` be a compact normal space, for instance a compact Hausdorff space, and let `𝕜` be `ℝ` or
`ℂ`. By Swan's theorem (`TauCeti.FiniteRankAtlas.serreSwanEquivalence`), taking continuous sections
is an equivalence from the finite-rank `𝕜`-vector bundles over `X` to the finitely generated
projective modules over `C(X, 𝕜)`. On split Grothendieck groups it gives an isomorphism

`TauCeti.TopologicalKZero.kZeroEquiv 𝕜 X : K⁰(X) ≃+ K₀(C(X, 𝕜))`, `[A] ↦ [Γ(X, A)]`,

of the topological `K⁰` with the algebraic `K₀` of the ring of continuous functions. It is natural
in `X`: for `f : X → Y` it carries the pullback of bundles along `f` to extension of scalars along
`C(Y, 𝕜) → C(X, 𝕜)`.

The group `TauCeti.KZero R` is built from right modules. The formulas for classes are stated through
`TauCeti.KZero.splitK0Equiv`, which reads it by left modules.

## Main definitions

* `TauCeti.TopologicalKZero.kZeroEquiv`: the isomorphism `K⁰(X) ≃+ K₀(C(X, 𝕜))`.

## Main results

* `TauCeti.TopologicalKZero.splitK0Equiv_kZeroEquiv_of`: the class of a bundle goes to the class of
  its module of sections.
* `TauCeti.TopologicalKZero.kZeroEquiv_pullback`: naturality in the base.
* `TauCeti.TopologicalKZero.kZeroEquiv_of_trivial`: the class of the trivial bundle of rank `n` goes
  to `n [C(X, 𝕜)]`.
* `TauCeti.TopologicalKZero.kZeroEquiv_ofBundle_sub_trivial`: for a vector bundle `E` of rank `n`,
  the class `[E] - n` goes to `[Γ(X, E)] - n [C(X, 𝕜)]`.

## References

* R. G. Swan, *Vector bundles and projective modules*, Trans. Amer. Math. Soc. 105 (1962), 264–277.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter II, §2.
* J. Rosenberg, *Algebraic K-Theory and Its Applications*, Springer GTM 147 (1994), Chapter 1,
  §6, "An application: Swan's Theorem and topological K-theory".
-/

public section

open Bundle CategoryTheory

namespace TauCeti.TopologicalKZero

open FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [RCLike 𝕜] {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
  [NormalSpace X] [TopologicalSpace Y] [CompactSpace Y] [NormalSpace Y]

variable (𝕜 X) in
/-- Over a compact normal base, topological `K⁰` is the projective `K₀` of the ring of continuous
functions: the isomorphism induced by Swan's theorem, sending the class of a bundle to the class of
its module of continuous sections. -/
noncomputable def kZeroEquiv : TopologicalKZero 𝕜 X ≃+ KZero C(X, 𝕜) :=
  (SplitK0.mapEquiv.{max u v, max u v} (serreSwanEquivalence 𝕜 X)).trans
    (KZero.splitK0Equiv C(X, 𝕜)).symm

/-- Read in left modules, `TauCeti.TopologicalKZero.kZeroEquiv` sends the class of a bundle to the
class of its module of continuous sections. -/
@[simp]
theorem splitK0Equiv_kZeroEquiv_of (A : FiniteRankAtlas 𝕜 X) :
    KZero.splitK0Equiv C(X, 𝕜) (kZeroEquiv 𝕜 X (SplitK0.of A)) =
      SplitK0.of.{max u v} ((finiteProjectiveSectionFunctor 𝕜 X).obj A) := by
  rw [kZeroEquiv, AddEquiv.trans_apply, AddEquiv.apply_symm_apply, SplitK0.mapEquiv_of,
    serreSwanEquivalence_functor]

/-- `TauCeti.TopologicalKZero.kZeroEquiv` sends the class of a bundle to the class of its module of
continuous sections, regarded as a right module. -/
theorem kZeroEquiv_of (A : FiniteRankAtlas 𝕜 X) :
    kZeroEquiv 𝕜 X (SplitK0.of A) = (KZero.splitK0Equiv C(X, 𝕜)).symm
      (SplitK0.of.{max u v} ((finiteProjectiveSectionFunctor 𝕜 X).obj A)) := by
  rw [← splitK0Equiv_kZeroEquiv_of, AddEquiv.symm_apply_apply]

/-- The class of a bundle goes to the class of any module isomorphic to its sections. -/
theorem kZeroEquiv_of_eq_of_linearEquiv {A : FiniteRankAtlas 𝕜 X}
    {P : (finiteProjectiveModules C(X, 𝕜)).FullSubcategory} (e : A.Section ≃ₗ[C(X, 𝕜)] P.obj) :
    kZeroEquiv 𝕜 X (SplitK0.of A) =
      (KZero.splitK0Equiv C(X, 𝕜)).symm (SplitK0.of.{max u v} P) := by
  rw [kZeroEquiv_of]
  exact congrArg _ (SplitK0.of_congr (ObjectProperty.isoMk _ e.toModuleIso))

/-- The inverse of `TauCeti.TopologicalKZero.kZeroEquiv` sends the class of a finitely generated
projective right module to the class of the bundle attached by Swan's theorem to the same module,
regarded as a left module. -/
@[simp]
theorem kZeroEquiv_symm_of (P : FiniteProjectiveRight C(X, 𝕜)) :
    (kZeroEquiv 𝕜 X).symm (SplitK0.of.{max u v} P) =
      SplitK0.of ((serreSwanEquivalence 𝕜 X).inverse.obj
        ((KZero.finiteProjectiveRightEquivalence C(X, 𝕜)).inverse.obj P)) := by
  rw [kZeroEquiv, AddEquiv.symm_trans_apply, AddEquiv.symm_symm, KZero.splitK0Equiv_of,
    SplitK0.mapEquiv_symm_of]

/-- The inverse of `TauCeti.TopologicalKZero.kZeroEquiv` sends the class of a finitely generated
projective left module to the class of the bundle attached to it by Swan's theorem.
Not `@[simp]`: `simp` first rewrites the argument by `TauCeti.KZero.splitK0Equiv_symm_of`. -/
theorem kZeroEquiv_symm_splitK0Equiv_symm_of
    (P : (finiteProjectiveModules C(X, 𝕜)).FullSubcategory) :
    (kZeroEquiv 𝕜 X).symm ((KZero.splitK0Equiv C(X, 𝕜)).symm (SplitK0.of.{max u v} P)) =
      SplitK0.of ((serreSwanEquivalence 𝕜 X).inverse.obj P) := by
  rw [kZeroEquiv, AddEquiv.symm_trans_apply, AddEquiv.symm_symm, AddEquiv.apply_symm_apply,
    SplitK0.mapEquiv_symm_of]

/-- **Naturality in the base.** Pulling bundles back along `f : X → Y` corresponds to extending
scalars along the ring homomorphism `C(Y, 𝕜) → C(X, 𝕜)` given by precomposition with `f`. -/
theorem kZeroEquiv_pullback (f : C(X, Y)) (a : TopologicalKZero 𝕜 Y) :
    kZeroEquiv 𝕜 X (pullback 𝕜 f a) =
      KZero.map (ContinuousMap.compRightAlgHom 𝕜 𝕜 f : C(Y, 𝕜) →+* C(X, 𝕜)) (kZeroEquiv 𝕜 Y a) := by
  apply (KZero.splitK0Equiv C(X, 𝕜)).injective
  rw [KZero.splitK0Equiv_map]
  induction a using SplitK0.induction_on with
  | zero => simp only [map_zero]
  | of A =>
    rw [pullback_of, splitK0Equiv_kZeroEquiv_of, splitK0Equiv_kZeroEquiv_of, SplitK0.map_of]
    exact (SplitK0.of_extendScalars_obj (Section.baseChangeEquiv A f)).symm
  | add a b ha hb => simp only [map_add, ha, hb]
  | neg a ha => simp only [map_neg, ha]

/-- The class of the trivial bundle of rank `n` goes to `n` times the class of the free module of
rank one.
Not `@[simp]`: `simp` rewrites the class to `n` by `TauCeti.TopologicalKZero.of_trivial_const`. -/
theorem kZeroEquiv_of_trivial (n : ℕ) :
    kZeroEquiv 𝕜 X (SplitK0.of (trivial 𝕜 X (.const X n))) =
      n • SplitK0.of.{max u v} (finiteProjectiveModulesRegular C(X, 𝕜)ᵐᵒᵖ) := by
  rw [kZeroEquiv_of, ← KZero.splitK0Equiv_symm_of_finiteProjectiveModulesRegular, ← map_nsmul]
  exact congrArg _
    (SplitK0.of_eq_nsmul_of_linearEquiv_fin (trivialConstSectionEquiv n) (.refl _ _))

section VectorBundle

variable {n : ℕ} (E : X → Type v) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace (Fin n → 𝕜) E)] [FiberBundle (Fin n → 𝕜) E]
  [VectorBundle 𝕜 (Fin n → 𝕜) E]

/-- The class of a vector bundle `E` with model fibre `Fin n → 𝕜` goes to the class of its module
of continuous sections. -/
theorem kZeroEquiv_ofBundle :
    kZeroEquiv 𝕜 X (SplitK0.of (FiniteRankBundle.ofBundle 𝕜 n E).toAtlas) =
      (KZero.splitK0Equiv C(X, 𝕜)).symm (SplitK0.of.{max u v}
        (FiniteProjectiveModules.of C(X, 𝕜) (ContinuousSection 𝕜 (Fin n → 𝕜) E))) :=
  kZeroEquiv_of_eq_of_linearEquiv (ContinuousSection.equivAtlasSection 𝕜 n E).symm

/-- For a vector bundle `E` of rank `n`, the class `[E] - n` in `K⁰(X)` goes to the class
`[Γ(X, E)] - n [C(X, 𝕜)]`. For a clutched bundle the latter is the Milnor boundary of the clutching
function (`TauCeti.ClutchingFrames.map_milnorBoundary_mk`). -/
theorem kZeroEquiv_ofBundle_sub_trivial :
    kZeroEquiv 𝕜 X (SplitK0.of (FiniteRankBundle.ofBundle 𝕜 n E).toAtlas -
        SplitK0.of (trivial 𝕜 X (.const X n))) =
      (KZero.splitK0Equiv C(X, 𝕜)).symm
        (FiniteProjectiveModules.classOf C(X, 𝕜) (ContinuousSection 𝕜 (Fin n → 𝕜) E) n) := by
  rw [map_sub, kZeroEquiv_ofBundle, kZeroEquiv_of_trivial, KZero.splitK0Equiv_symm_classOf,
    KZero.splitK0Equiv_symm_of]

end VectorBundle

end TauCeti.TopologicalKZero
