/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import TauCeti.Data.Set.PowersetCard
public import TauCeti.RingTheory.KoszulComplex.Basis

/-!
# Graded free terms of the Koszul complex

The free module in homological degree `n` has one generator of internal degree `n` for each
`n`-element subset of the variables. The differential deletes one index at a time with the
ordered exterior sign and multiplies by the corresponding degree-one element. These factors
make the differential preserve internal degree. Through the exterior basis, it is the
ordinary Koszul differential.

The generator lemmas normalize carrier projections so that they match after simplification.
-/

public noncomputable section

namespace TauCeti.GradedKoszul

open CategoryTheory GradedModuleCat
open scoped _root_.DirectSum

universe uk uA

section Ring

variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] {d : ℕ}
    (x : Fin d → A) (hx : ∀ i, x i ∈ 𝒜 1)

/-- Basis vectors indexed by subsets of cardinality `n` all have internal weight `n`. -/
abbrev term (d n : ℕ) : GradedModuleCat.{uA} 𝒜 :=
  free 𝒜 (fun _ : Set.powersetCard (Fin d) n => (n : ℤ))

private abbrev erase {n : ℕ} {i : Fin d} {s : Set.powersetCard (Fin d) (n + 1)}
    (h : i ∈ s.val) : Set.powersetCard (Fin d) n :=
  Set.powersetCard.ofCard (s := s.val.erase i)
    (by simp [Finset.card_erase_of_mem h, Set.powersetCard.card_eq])

/-- The differential column, with the ordered exterior-basis sign for each erased index. -/
def column {n : ℕ} (s : Set.powersetCard (Fin d) (n + 1)) : term 𝒜 d n :=
  ∑ i : Fin d, if h : i ∈ s.val then x i •
    ((TauCeti.ExteriorAlgebra.basisEraseSign i s.val : ℤˣ) • (freeGenerator (erase h) : term 𝒜 d n))
  else 0

include hx in
/-- Each differential column has the same internal degree as its source generator. -/
theorem column_mem {n : ℕ} (s : Set.powersetCard (Fin d) (n + 1)) :
    column 𝒜 x s ∈ (term 𝒜 d n).grading.piece (↑(n + 1 : ℕ)) := by
  let : SetLike.GradedSMul 𝒜 (term 𝒜 d n).grading.piece := (term 𝒜 d n).gradedSMul
  unfold column
  apply Submodule.sum_mem
  intro i _
  split
  next h =>
    have hz := zsmul_mem
      (freeGenerator_mem_free_piece (𝒜 := 𝒜) (d := fun _ => (n : ℤ)) (erase h))
      (TauCeti.ExteriorAlgebra.basisEraseSign i s.val : ℤ)
    simpa only [Nat.cast_add, Nat.cast_one, vadd_eq_add, add_comm (1 : ℤ), Units.smul_def] using
      (SetLike.GradedSMul.smul_mem (B := (term 𝒜 d n).grading.piece) (hx i) hz)
  next => exact Submodule.zero_mem _

/-- The exterior differential is an actual morphism of internally graded modules. -/
def differential (n : ℕ) : term 𝒜 d (n + 1) ⟶ term 𝒜 d n :=
  freeLift fun s => ⟨column 𝒜 x s, column_mem 𝒜 x hx s⟩

/-- The differential on a homogeneous generator is the corresponding signed column. -/
@[simp]
theorem differential_generator (n : ℕ) (s : Set.powersetCard (Fin d) (n + 1)) :
    dsimp% only ((differential 𝒜 x hx n).hom (freeGenerator s)) = column 𝒜 x s :=
  freeLift_generator _ _

/-- In degree one the generator indexed by a singleton maps to its entry times the empty
generator. -/
theorem differential_zero_generator (i : Fin d) :
    (differential 𝒜 x hx 0).hom (freeGenerator (Set.powersetCard.ofSingleton i)) =
      x i • (freeGenerator default : term 𝒜 d 0) := by
  classical
  rw [differential_generator, column, Finset.sum_eq_single i]
  · have hi : i ∈ (Set.powersetCard.ofSingleton i).val := by simp [Set.powersetCard.ofSingleton]
    rw [dite_eq_left hi, Unique.eq_default (erase hi)]
    simp [Set.powersetCard.ofSingleton, Finset.filter_singleton]
  · intro j _ hji
    simp [Set.powersetCard.ofSingleton, hji]
  · simp

end Ring

section CommRing

variable {k : Type uk} {A : Type uA} [CommRing k] [CommRing A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] {d : ℕ}
    (x : Fin d → A) (hx : ∀ i, x i ∈ 𝒜 1)

/-- Basis coordinates identify the shifted free term with the ordinary exterior power. -/
def exteriorCoordinates (d n : ℕ) : term 𝒜 d n ≃ₗ[A] ⋀[A]^n (Fin d → A) := by
  classical
  exact (DirectSum.linearEquivFunOnFintype A (Set.powersetCard (Fin d) n) (fun _ => A)).trans
    ((Pi.basisFun A (Fin d)).exteriorPower n).equivFun.symm

/-- The basis vector in weight `n` is the ordinary wedge indexed by the same subset. -/
@[simp]
theorem exteriorCoordinates_generator (n : ℕ) (s : Set.powersetCard (Fin d) n) :
    dsimp% only (exteriorCoordinates 𝒜 d n (freeGenerator s)) =
      (Pi.basisFun A (Fin d)).exteriorPower n s := by
  classical
  apply ((Pi.basisFun A (Fin d)).exteriorPower n).equivFun.injective
  rw [exteriorCoordinates, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  ext j
  rw [Module.Basis.equivFun_self]
  exact freeGenerator_apply s j

/-- In exterior coordinates the signed column is contraction with the row of the variables. -/
theorem exteriorCoordinates_column {n : ℕ} (s : Set.powersetCard (Fin d) (n + 1)) :
    exteriorCoordinates 𝒜 d n (column 𝒜 x s) =
      koszulDifferential (Fintype.linearCombination A x) n
        ((Pi.basisFun A (Fin d)).exteriorPower (n + 1) s) := by
  classical
  rw [(Pi.basisFun A (Fin d)).koszulDifferential_eq_sum]
  unfold column
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hrow : Fintype.linearCombination A x ((Pi.basisFun A (Fin d)) i) = x i := by
    rw [Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]
  rw [hrow]
  by_cases h : i ∈ s.val
  · rw [dite_eq_left h,
      (Pi.basisFun A (Fin d)).koszulDifferential_coord_exteriorPower_basis_of_mem h,
      map_smul, map_zsmul_unit, exteriorCoordinates_generator, erase]
  · rw [dite_eq_right h,
      (Pi.basisFun A (Fin d)).koszulDifferential_coord_exteriorPower_basis_of_notMem h,
      map_zero, smul_zero]

/-- The ordinary Koszul differential intertwines the coordinate equivalences on all inputs. -/
theorem exteriorCoordinates_differential (n : ℕ) (z : term 𝒜 d (n + 1)) :
    exteriorCoordinates 𝒜 d n ((differential 𝒜 x hx n).hom z) =
      koszulDifferential (Fintype.linearCombination A x) n (exteriorCoordinates 𝒜 d (n + 1) z) := by
  suffices he : (exteriorCoordinates 𝒜 d n).toLinearMap.comp (differential 𝒜 x hx n).hom =
      (koszulDifferential (Fintype.linearCombination A x) n).comp
        (exteriorCoordinates 𝒜 d (n + 1)).toLinearMap from LinearMap.congr_fun he z
  classical
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← freeGenerator_eq_lof (𝒜 := 𝒜) (d := fun _ => (↑(n + 1 : ℕ) : ℤ)) i,
    differential_generator, exteriorCoordinates_column, exteriorCoordinates_generator]

/-- Consecutive graded differentials compose to zero. -/
theorem differential_comp_differential (n : ℕ) :
    differential 𝒜 x hx (n + 1) ≫ differential 𝒜 x hx n = 0 := by
  apply GradedModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply (exteriorCoordinates 𝒜 d n).injective
  rw [GradedModuleCat.hom_comp, GradedModuleCat.hom_zero, LinearMap.comp_apply,
    LinearMap.zero_apply, exteriorCoordinates_differential, exteriorCoordinates_differential,
    koszulDifferential_koszulDifferential, map_zero]

end CommRing

end TauCeti.GradedKoszul
