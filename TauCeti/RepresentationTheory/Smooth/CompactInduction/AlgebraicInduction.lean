/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius

/-!
# Compact induction from an open subgroup is algebraic induction

Let `H` be an open subgroup of a topological group `G` and `σ` a smooth representation of `H`
over a commutative ring `A`. Mathlib's algebraic induction `Representation.ind H.subtype σ` is the
coinvariants `(A[G] ⊗ σ)_H`. This file identifies it with the compact induction
`σ.compactInduction`, which consists of the smooth functions `f` on `G` with `f (h g) = σ h (f g)`
whose support is compact modulo `H`. The map from compact induction is the extension
`Representation.IntertwiningMap.compactInductionLift` of `w ↦ ⟦1 ⊗ w⟧`, which sums over the
finitely many cosets `H x` in the support of a function.

Both sides are characterized by Frobenius reciprocity: the map out of the algebraic induction is
the adjoint of the identity-coset embedding of `σ`, and the map out of compact induction is its
extension `Representation.IntertwiningMap.compactInductionLift` of the class `⟦1 ⊗ w⟧`.

## Main definitions

* `Representation.indToCompactInduction`: the intertwining map `⟦x ⊗ w⟧ ↦ x⁻¹ • 1_H w`, where
  `1_H w` is the identity-coset vector of `w`.
* `Representation.compactInductionToInd`: the intertwining map out of compact induction that
  sends the identity-coset vector of `w` to `⟦1 ⊗ w⟧`.
* `Representation.compactInductionEquivInd`: the equivalence of representations of `G`
  between compact induction and algebraic induction.

## Main results

* `Representation.indToCompactInduction_mk`: the value of `indToCompactInduction` on a class.
* `Representation.compactInductionToInd_compactInductionOfSmooth`,
  `Representation.compactInductionToInd_compactInductionUnit`: the value of
  `compactInductionToInd` on an identity-coset vector.
* `Representation.compactInductionToInd_eq_sum`: the explicit formula for `compactInductionToInd`
  as a finite sum over cosets.
* `Representation.compactInductionToInd_natural`: `compactInductionToInd` is natural in `σ`.
* `Representation.indToCompactInduction_comp_compactInductionToInd`,
  `Representation.compactInductionToInd_comp_indToCompactInduction`: the two comparison maps are
  inverse to each other.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups* (unpublished notes, 1995), §2.4, Theorem 2.4.1(d).
* C. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften **335**, Springer (2006), §2.5.
-/

public section

namespace Representation

variable {A G V W : Type*} [CommRing A] [Group G]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] {H : Subgroup G}
  {σ : Representation A H V} {τ : Representation A H W}

variable [TopologicalSpace G] [SeparatelyContinuousMul G] [IsSmooth σ]

/-- The comparison map from algebraic induction `(A[G] ⊗ σ)_H` to compact induction. It is the
extension `IndV.lift` to algebraic induction of the identity-coset embedding `compactInductionUnit`
of `σ`, and sends `⟦x ⊗ w⟧` to the translate of the identity-coset vector of `w` by `x⁻¹`. -/
noncomputable def indToCompactInduction (hH : IsOpen (H : Set G)) :
    (σ.ind H.subtype).IntertwiningMap σ.compactInduction.toRepresentation where
  toLinearMap := IndV.lift (B := σ.compactInduction.toSubmodule)
    (τ := σ.compactInduction.toRepresentation) H.subtype
    (compactInductionUnit (τ := σ) hH).toLinearMap
    fun g ↦ (compactInductionUnit (τ := σ) hH).isIntertwining' g
  isIntertwining' := IndV.lift_comp_ind (B := σ.compactInduction.toSubmodule)
    (τ := σ.compactInduction.toRepresentation) H.subtype
    (compactInductionUnit (τ := σ) hH).toLinearMap
    fun g ↦ (compactInductionUnit (τ := σ) hH).isIntertwining' g

/-- The comparison map from algebraic induction sends `⟦x ⊗ w⟧` to the translate by `x⁻¹` of the
identity-coset vector of `w`. -/
theorem indToCompactInduction_mk (hH : IsOpen (H : Set G)) (x : G) (w : V) :
    indToCompactInduction hH (IndV.mk H.subtype σ x w) =
      σ.compactInduction.toRepresentation x⁻¹ (compactInductionUnit hH w) := by
  rw [indToCompactInduction, IntertwiningMap.coe_mk]
  exact IndV.lift_mk (B := σ.compactInduction.toSubmodule) (ρ := σ)
    (τ := σ.compactInduction.toRepresentation) H.subtype
    (compactInductionUnit (τ := σ) hH).toLinearMap
    (fun g ↦ (compactInductionUnit (τ := σ) hH).isIntertwining' g) x w

/-- The comparison map on a generator of algebraic induction, in the form that `simp` uses:
`IndV.mk` is an abbreviation that `simp` unfolds to the class of a pure tensor. -/
@[simp]
theorem indToCompactInduction_coinvariantsMk (hH : IsOpen (H : Set G)) (x : G) (w : V) :
    indToCompactInduction hH (Coinvariants.mk
        (Representation.tprod (MonoidHom.comp (leftRegular A G) H.subtype) σ)
        (MonoidAlgebra.single x 1 ⊗ₜ[A] w)) =
      σ.compactInduction.toRepresentation x⁻¹ (compactInductionUnit hH w) :=
  indToCompactInduction_mk hH x w

/-- The comparison map from compact induction to algebraic induction. It is the extension
`compactInductionLift` to compact induction of the embedding `w ↦ ⟦1 ⊗ w⟧`. -/
noncomputable def compactInductionToInd (hH : IsOpen (H : Set G)) :
    σ.compactInduction.toRepresentation.IntertwiningMap (σ.ind H.subtype) :=
  IntertwiningMap.compactInductionLift (τ := σ) (ρ := σ.ind H.subtype)
    { toLinearMap := IndV.mk H.subtype σ 1
      isIntertwining' g := LinearMap.ext fun w ↦ (ind_apply_map_mk_one H.subtype σ g w).symm } hH

omit [IsSmooth σ] in
/-- The comparison map from compact induction sends the identity-coset vector of a vector `w` with
open stabilizer to `⟦1 ⊗ w⟧`. The representation `σ` need not be smooth. -/
@[simp]
theorem compactInductionToInd_compactInductionOfSmooth (hH : IsOpen (H : Set G)) {w : V}
    (hw : IsOpen (σ.stabilizer w : Set H)) :
    compactInductionToInd hH (compactInductionOfSmooth hH hw) = IndV.mk H.subtype σ 1 w := by
  rw [compactInductionToInd, IntertwiningMap.compactInductionLift_apply_compactInductionOfSmooth,
    IntertwiningMap.coe_mk]

/-- The comparison map from compact induction sends the identity-coset vector of `w` to
`⟦1 ⊗ w⟧`. -/
@[simp]
theorem compactInductionToInd_compactInductionUnit (hH : IsOpen (H : Set G)) (w : V) :
    compactInductionToInd hH (compactInductionUnit hH w) = IndV.mk H.subtype σ 1 w := by
  rw [compactInductionUnit_apply hH w (IsSmooth.isOpen_stabilizer w),
    compactInductionToInd_compactInductionOfSmooth]

omit [IsSmooth σ] in
/-- **The explicit formula.** The comparison map from compact induction sends a function `v` to the
finite sum `∑ ⟦x⁻¹ ⊗ v (x⁻¹)⟧` over representatives `x` of the cosets `x H` with `v (x⁻¹) ≠ 0`. In
Mathlib's convention `⟦x⁻¹ ⊗ w⟧` is the class that is written `x ⊗ w` in `A[G] ⊗_{A[H]} σ`. -/
theorem compactInductionToInd_eq_sum (hH : IsOpen (H : Set G))
    (v : σ.compactInduction.toSubmodule) :
    compactInductionToInd hH v = ∑ q ∈ (finite_coindSupport_of_isOpen hH v).toFinset,
      IndV.mk H.subtype σ q.out⁻¹ (v.val.val q.out⁻¹) := by
  conv_lhs => rw [compactInduction_eq_sum_translate_compactInductionOfSmooth hH v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [IntertwiningMap.isIntertwining, compactInductionToInd_compactInductionOfSmooth, ind_mk,
    one_mul]

/-- The comparison map to algebraic induction followed by the comparison map back is the identity of
compact induction. -/
@[simp]
theorem indToCompactInduction_comp_compactInductionToInd (hH : IsOpen (H : Set G)) :
    (indToCompactInduction hH).comp (compactInductionToInd hH) =
      IntertwiningMap.id σ.compactInduction.toRepresentation := by
  refine IntertwiningMap.compactInduction_ext hH fun w hw ↦ ?_
  rw [← compactInductionUnit_apply hH w hw, IntertwiningMap.comp_apply,
    compactInductionToInd_compactInductionUnit, indToCompactInduction_mk]
  simp

/-- The comparison map to compact induction followed by the comparison map back is the identity of
algebraic induction. -/
@[simp]
theorem compactInductionToInd_comp_indToCompactInduction (hH : IsOpen (H : Set G)) :
    (compactInductionToInd hH).comp (indToCompactInduction hH) =
      IntertwiningMap.id (σ.ind H.subtype) := by
  -- Algebraic induction is spanned by the classes `⟦x ⊗ w⟧`.
  refine IntertwiningMap.ext (IndV.hom_ext H.subtype σ fun x ↦ LinearMap.ext fun w ↦ ?_)
  have h : compactInductionToInd hH (indToCompactInduction hH (IndV.mk H.subtype σ x w)) =
      IndV.mk H.subtype σ x w := by
    rw [indToCompactInduction_mk, IntertwiningMap.isIntertwining,
      compactInductionToInd_compactInductionUnit, ind_mk, one_mul, inv_inv]
  simpa using h

/-- The comparison map from algebraic induction is a left inverse of the one from compact
induction. -/
@[simp]
theorem indToCompactInduction_compactInductionToInd (hH : IsOpen (H : Set G))
    (f : σ.compactInduction.toSubmodule) :
    indToCompactInduction hH (compactInductionToInd hH f) = f :=
  DFunLike.congr_fun (indToCompactInduction_comp_compactInductionToInd hH) f

/-- The comparison map from compact induction is a left inverse of the one from algebraic
induction. -/
@[simp]
theorem compactInductionToInd_indToCompactInduction (hH : IsOpen (H : Set G))
    (z : IndV H.subtype σ) :
    compactInductionToInd hH (indToCompactInduction hH z) = z :=
  DFunLike.congr_fun (compactInductionToInd_comp_indToCompactInduction hH) z

/-- **Compact induction from an open subgroup is algebraic induction.** For an open subgroup `H`
of `G` and a smooth representation `σ` of `H` over a commutative ring, compact induction
`c-Ind_H^G σ` is equivalent, as a representation of `G`, to Mathlib's algebraic induction
`(A[G] ⊗ σ)_H` along `H.subtype`. The forward map is `compactInductionToInd`. -/
noncomputable def compactInductionEquivInd (hH : IsOpen (H : Set G)) :
    σ.compactInduction.toRepresentation.Equiv (σ.ind H.subtype) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (compactInductionToInd hH).toLinearMap
      (indToCompactInduction hH).toLinearMap
      (congrArg IntertwiningMap.toLinearMap (compactInductionToInd_comp_indToCompactInduction hH))
      (congrArg IntertwiningMap.toLinearMap
        (indToCompactInduction_comp_compactInductionToInd hH)))
    fun g ↦ (compactInductionToInd hH).isIntertwining' g

/-- The equivalence is the comparison map `compactInductionToInd`. -/
@[simp]
theorem coe_compactInductionEquivInd (hH : IsOpen (H : Set G)) :
    ⇑(compactInductionEquivInd (σ := σ) hH) = compactInductionToInd hH :=
  (rfl)

/-- The inverse of the equivalence is the comparison map `indToCompactInduction`. -/
@[simp]
theorem coe_compactInductionEquivInd_symm (hH : IsOpen (H : Set G)) :
    ⇑(compactInductionEquivInd (σ := σ) hH).symm = indToCompactInduction hH :=
  (rfl)

/-- As an intertwining map, the equivalence is the comparison map `compactInductionToInd`. -/
@[simp]
theorem toIntertwiningMap_compactInductionEquivInd (hH : IsOpen (H : Set G)) :
    (compactInductionEquivInd (σ := σ) hH).toIntertwiningMap = compactInductionToInd hH :=
  (rfl)

/-- As an intertwining map, the inverse of the equivalence is the comparison map
`indToCompactInduction`. -/
@[simp]
theorem toIntertwiningMap_compactInductionEquivInd_symm (hH : IsOpen (H : Set G)) :
    (compactInductionEquivInd (σ := σ) hH).symm.toIntertwiningMap = indToCompactInduction hH :=
  (rfl)

omit [IsSmooth σ] in
/-- **Naturality in `σ`.** The comparison map from compact induction to algebraic induction
commutes with an intertwining map `φ : σ → τ`, acting by `compactInductionMap φ` on compact
induction and by `IntertwiningMap.ind` on algebraic induction. The representations `σ` and `τ`
need not be smooth. -/
theorem compactInductionToInd_natural (hH : IsOpen (H : Set G)) (φ : σ.IntertwiningMap τ) :
    (compactInductionToInd hH).comp (compactInductionMap φ) =
      (φ.ind H.subtype).comp (compactInductionToInd hH) := by
  refine IntertwiningMap.compactInduction_ext hH fun w hw ↦ ?_
  have hw' : IsOpen (τ.stabilizer (φ w) : Set H) := Subgroup.isOpen_mono (φ.stabilizer_le w) hw
  rw [IntertwiningMap.comp_apply, IntertwiningMap.comp_apply,
    compactInductionMap_compactInductionOfSmooth hH φ hw hw',
    compactInductionToInd_compactInductionOfSmooth, compactInductionToInd_compactInductionOfSmooth]
  exact (IntertwiningMap.ind_mk H.subtype φ 1 w).symm

end Representation
