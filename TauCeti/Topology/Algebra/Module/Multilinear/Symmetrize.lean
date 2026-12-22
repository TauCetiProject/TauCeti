/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import TauCeti.Topology.Algebra.Module.Multilinear.Symmetric
import TauCeti.LinearAlgebra.Multilinear.Polarization

/-!
# Symmetrization of continuous multilinear maps

For a finite index type `ι`, the symmetrization of a continuous multilinear map
`A : (ι → F) → G` is

`symmetrize A v = (1 / |Perm ι|) ∑_σ A (v ∘ σ)`,

the average of `A` over all permutations of its arguments when `|Perm ι|` is invertible in `𝕜`,
as in characteristic zero.

It is a continuous linear map on the space of continuous multilinear maps. Its values are
symmetric, that is, invariant under permuting the arguments, and over a field of characteristic
zero it fixes every symmetric map. So it is a continuous linear projection onto the symmetric
continuous multilinear maps `ContinuousMultilinearMap.symmetric`, and it does not change the values
on the diagonal. It commutes with postcomposition by a continuous linear map and with
precomposition by the same continuous linear map in every variable. Componentwise,
it is the symmetrization of finite jets `TauCeti.symmetrizeJets`
(`TauCeti.toJets_symmetrizeJets_apply`).

## Main declarations

* `ContinuousMultilinearMap.symmetrize`: the symmetrization, as a continuous linear map.
* `ContinuousMultilinearMap.symmetrize_apply`: its value is `(1 / |Perm ι|)` times the sum over
  permutations.
* `ContinuousMultilinearMap.symmetrize_eq_smul_sum_domDomCongr`: it is `(1 / |Perm ι|)` times the
  sum of the maps obtained by permuting the arguments.
* `ContinuousMultilinearMap.symmetrize_apply_comp_perm`: its values are symmetric.
* `ContinuousMultilinearMap.symmetrize_eq_self`: it fixes symmetric maps in characteristic zero.
  Over any field it fixes every map of at most one argument
  (`ContinuousMultilinearMap.symmetrize_eq_self_of_subsingleton`).
* `ContinuousMultilinearMap.symmetrize_apply_const`: it keeps the values on the diagonal in
  characteristic zero.
* `ContinuousMultilinearMap.range_symmetrize`: in characteristic zero its range is the submodule
  of symmetric maps.
* `ContinuousMultilinearMap.eq_of_mem_symmetric_of_apply_const_eq`: in characteristic zero, a
  symmetric map is determined by its values on the diagonal (polarization).
* `ContinuousMultilinearMap.symmetrize_domDomCongr`: permuting the arguments of a map does not
  change its symmetrization.
* `ContinuousMultilinearMap.map_symmetrize_of_forall_domDomCongr`: in characteristic zero, a
  linear map invariant under permuting the arguments takes the same value on a map and on its
  symmetrization.
* `ContinuousMultilinearMap.comp_symmetrize_eq_comp_symmetrize_iff`: in characteristic zero, two
  linear maps agree after the symmetrization exactly when they agree on the symmetric maps.
* `ContinuousMultilinearMap.symmetrize_compContinuousMultilinearMap`,
  `ContinuousMultilinearMap.symmetrize_compContinuousLinearMap`: it commutes with postcomposition
  and with precomposition by one map in every variable.
-/

public section

noncomputable section

open Equiv

namespace ContinuousMultilinearMap

variable (𝕜 : Type*) [NormedField 𝕜] (ι : Type*) [Fintype ι] [DecidableEq ι]
  (F : Type*) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  (G : Type*) [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousConstSMul 𝕜 G]

/-- The **symmetrization** of continuous multilinear maps: a map `A` is sent to
`(1 / |Perm ι|) ∑_σ A (v ∘ σ)`. When `|Perm ι|` is invertible in `𝕜`, as in characteristic zero,
this is the average of `A` over all permutations of its arguments. -/
def symmetrize :
    ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G →L[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G :=
  (Fintype.card (Perm ι) : 𝕜)⁻¹ • ∑ σ : Perm ι, domDomCongrL σ

variable {𝕜 ι F G}

/-- The value of the symmetrization of `A` is `(1 / |Perm ι|)` times the sum of the values of `A`
on the permuted arguments. -/
theorem symmetrize_apply (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) (v : ι → F) :
    symmetrize 𝕜 ι F G A v = (Fintype.card (Perm ι) : 𝕜)⁻¹ • ∑ σ : Perm ι, A (v ∘ σ) := by
  simp only [symmetrize, _root_.smul_apply, _root_.sum_apply]
  -- `domDomCongrL σ A v` unfolds to `A (v ∘ σ)`; Mathlib states no apply lemma for `domDomCongrL`.
  rfl

/-- The symmetrization of `A` is `(1 / |Perm ι|)` times the sum of the maps obtained from `A` by
permuting its arguments. -/
theorem symmetrize_eq_smul_sum_domDomCongr (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) :
    symmetrize 𝕜 ι F G A = (Fintype.card (Perm ι) : 𝕜)⁻¹ • ∑ σ : Perm ι, A.domDomCongr σ := by
  ext v
  simp [symmetrize_apply, Function.comp_def]

/-- **The symmetrization is symmetric**: permuting the arguments does not change its value. -/
theorem symmetrize_apply_comp_perm (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
    (v : ι → F) (τ : Perm ι) : symmetrize 𝕜 ι F G A (v ∘ τ) = symmetrize 𝕜 ι F G A v := by
  rw [symmetrize_apply, symmetrize_apply]
  congr 1
  -- Reindex the sum by `σ ↦ τ * σ`.
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ rfl

/-- **The symmetrization fixes symmetric maps** over a field of characteristic zero. -/
theorem symmetrize_eq_self [CharZero 𝕜] {A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G}
    (hA : ∀ (v : ι → F) (σ : Perm ι), A (v ∘ σ) = A v) : symmetrize 𝕜 ι F G A = A := by
  ext v
  have hcard : (Fintype.card (Perm ι) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [symmetrize_apply, Finset.sum_congr rfl fun σ _ ↦ hA v σ, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- The symmetrization fixes every map of at most one argument, over any field: there is only
one permutation, and permuting at most one argument does nothing. -/
@[simp]
theorem symmetrize_eq_self_of_subsingleton [Subsingleton ι]
    (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) : symmetrize 𝕜 ι F G A = A := by
  ext v
  have hcard : Fintype.card (Perm ι) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨1, fun σ ↦ Subsingleton.elim σ 1⟩
  rw [symmetrize_apply, Finset.sum_congr rfl (g := fun _ ↦ A v) fun σ _ ↦ by
      rw [Subsingleton.elim σ 1, Perm.coe_one, Function.comp_id],
    Finset.sum_const, Finset.card_univ, hcard, Nat.cast_one, inv_one, one_smul, one_smul]

/-- **The symmetrization keeps the values on the diagonal** over a field of characteristic
zero. -/
@[simp]
theorem symmetrize_apply_const [CharZero 𝕜] (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
    (x : F) : symmetrize 𝕜 ι F G A (fun _ ↦ x) = A (fun _ ↦ x) := by
  have hcard : (Fintype.card (Perm ι) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- Permuting the arguments of a constant tuple does not change it.
  rw [symmetrize_apply]
  change (Fintype.card (Perm ι) : 𝕜)⁻¹ • ∑ _σ : Perm ι, A (fun _ ↦ x) = _
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

/-- The symmetrization is idempotent over a field of characteristic zero. -/
@[simp]
theorem symmetrize_symmetrize [CharZero 𝕜] (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) :
    symmetrize 𝕜 ι F G (symmetrize 𝕜 ι F G A) = symmetrize 𝕜 ι F G A :=
  symmetrize_eq_self (symmetrize_apply_comp_perm A)

/-- The symmetrization of a map is a symmetric map. -/
@[simp]
theorem symmetrize_mem_symmetric (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) :
    symmetrize 𝕜 ι F G A ∈ symmetric 𝕜 F G ι :=
  mem_symmetric.2 (symmetrize_apply_comp_perm A)

/-- Permuting the arguments of a map does not change its symmetrization. -/
@[simp]
theorem symmetrize_domDomCongr (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
    (τ : Perm ι) : symmetrize 𝕜 ι F G (A.domDomCongr τ) = symmetrize 𝕜 ι F G A := by
  ext v
  rw [symmetrize_apply, symmetrize_apply]
  congr 1
  -- Reindex the sum by `σ ↦ σ * τ`.
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ by simp [Function.comp_def]

/-- **A linear map invariant under permuting arguments only sees the symmetrization.** Over a
field of characteristic zero, if `L (A.domDomCongr τ) = L A` for every permutation `τ`, then
`L (symmetrize A) = L A`. -/
theorem map_symmetrize_of_forall_domDomCongr [CharZero 𝕜] {G' : Type*} [AddCommGroup G']
    [Module 𝕜 G'] (L : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G →ₗ[𝕜] G')
    (hL : ∀ (τ : Perm ι) (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G),
      L (A.domDomCongr τ) = L A)
    (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) : L (symmetrize 𝕜 ι F G A) = L A := by
  have hcard : (Fintype.card (Perm ι) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [symmetrize_eq_smul_sum_domDomCongr, map_smul, _root_.map_sum]
  simp [hL, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, hcard]

/-- Over a field of characteristic zero, two linear maps agree after the symmetrization exactly
when they agree on the symmetric maps. -/
theorem comp_symmetrize_eq_comp_symmetrize_iff [CharZero 𝕜] {G' : Type*} [AddCommGroup G']
    [Module 𝕜 G'] {L L' : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G →ₗ[𝕜] G'} :
    L ∘ₗ (symmetrize 𝕜 ι F G).toLinearMap = L' ∘ₗ (symmetrize 𝕜 ι F G).toLinearMap ↔
      ∀ A ∈ symmetric 𝕜 F G ι, L A = L' A := by
  refine ⟨fun h A hA ↦ ?_, fun h ↦ LinearMap.ext fun A ↦ h _ (symmetrize_mem_symmetric A)⟩
  simpa [symmetrize_eq_self (mem_symmetric.1 hA)] using LinearMap.congr_fun h A

/-- Over a field of characteristic zero, a map is symmetric exactly when its symmetrization is the
map itself. -/
theorem symmetrize_eq_self_iff [CharZero 𝕜] {A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G} :
    symmetrize 𝕜 ι F G A = A ↔ A ∈ symmetric 𝕜 F G ι :=
  ⟨fun h ↦ h ▸ symmetrize_mem_symmetric A, fun h ↦ symmetrize_eq_self (mem_symmetric.1 h)⟩

omit [Fintype ι] [DecidableEq ι] in
/-- **Polarization**: over a field of characteristic zero, two symmetric maps with the same values
on the diagonal are equal. -/
theorem eq_of_mem_symmetric_of_apply_const_eq [Finite ι] [CharZero 𝕜]
    {A A' : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G} (hA : A ∈ symmetric 𝕜 F G ι)
    (hA' : A' ∈ symmetric 𝕜 F G ι) (h : ∀ x : F, A (fun _ ↦ x) = A' fun _ ↦ x) : A = A' := by
  have : HasUniqueDiv G := .of_isTorsionFree 𝕜 G
  have h0 := MultilinearMap.eq_zero_of_apply_const_eq_zero
    (f := A.toMultilinearMap - A'.toMultilinearMap)
    (fun v σ ↦ congrArg₂ (· - ·) (mem_symmetric.1 hA v σ) (mem_symmetric.1 hA' v σ))
    fun x ↦ sub_eq_zero.2 (h x)
  exact toMultilinearMap_injective (sub_eq_zero.1 h0)

/-- **The range of the symmetrization** is the submodule of symmetric maps, over a field of
characteristic zero. -/
theorem range_symmetrize [CharZero 𝕜] :
    LinearMap.range (symmetrize 𝕜 ι F G).toLinearMap = symmetric 𝕜 F G ι :=
  le_antisymm (LinearMap.range_le_iff_comap.2 (eq_top_iff.2 fun A _ ↦ symmetrize_mem_symmetric A))
    fun A hA ↦ ⟨A, symmetrize_eq_self_iff.2 hA⟩

/-- Symmetrization commutes with postcomposition by a continuous linear map. -/
theorem symmetrize_compContinuousMultilinearMap {G' : Type*} [AddCommGroup G'] [Module 𝕜 G']
    [TopologicalSpace G'] [IsTopologicalAddGroup G'] [ContinuousConstSMul 𝕜 G'] (g : G →L[𝕜] G')
    (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) :
    symmetrize 𝕜 ι F G' (g.compContinuousMultilinearMap A) =
      g.compContinuousMultilinearMap (symmetrize 𝕜 ι F G A) := by
  ext v
  simp [symmetrize_apply, map_smul]

/-- Symmetrization commutes with precomposition by the same continuous linear map in every
variable. -/
theorem symmetrize_compContinuousLinearMap {F' : Type*} [AddCommGroup F'] [Module 𝕜 F']
    [TopologicalSpace F'] (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) (f : F' →L[𝕜] F) :
    symmetrize 𝕜 ι F' G (A.compContinuousLinearMap fun _ ↦ f) =
      (symmetrize 𝕜 ι F G A).compContinuousLinearMap fun _ ↦ f := by
  ext v
  simp only [symmetrize_apply, compContinuousLinearMap_apply]
  -- Both sums are over `A (fun i ↦ f (v (σ i)))`, written as `(f ∘ v) ∘ σ` and `f ∘ (v ∘ σ)`.
  rfl

end ContinuousMultilinearMap
