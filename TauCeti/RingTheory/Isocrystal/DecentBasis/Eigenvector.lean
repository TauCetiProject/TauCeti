/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.Algebra.Order.GroupWithZero.Pow
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.LinearAlgebra.LinearIndependent.Iterate
import TauCeti.LinearAlgebra.Matrix.Companion.Basic
import TauCeti.LinearAlgebra.Matrix.SemilinearMap
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.SemilinearFixedPoints
import TauCeti.RingTheory.DiscreteValuationRing.Valuation

/-!
# Eigenvectors of semilinear maps over a complete discretely valued field

Let `O` be a complete discrete valuation ring with uniformizer `π`, fraction field `L`, and
algebraically closed residue field of characteristic `p`. Let `φ` be an endomorphism of `O` which
fixes `π` and lifts the `p ^ f`-power Frobenius of the residue field, with `f ≠ 0`, and let `σ` be
its extension to `L`. Let `Φ` be a `σ`-semilinear endomorphism of a finite-dimensional `L`-vector
space `V`. This file shows that if some vector `w` is not killed by any iterate of `Φ`, then `Φ`
has an *eigenvector*: a vector `x ≠ 0` with `Φ ^ r x = π ^ c • x` for some `r > 0` and `c ∈ ℤ`.
This is the first step of the Dieudonné–Manin classification, and `c / r` is a slope of `Φ`.

The proof works over `L` itself, without adjoining a root of `π`.

* Let `w, Φ w, …, Φ ^ n w` be linearly independent with `Φ ^ (n + 1) w = ∑ aᵢ Φ ^ i w`. In these
  coordinates `Φ` is the semilinear endomorphism `C : x ↦ A σ(x)` of `L ^ (n + 1)`, where `A` is
  the companion matrix with last column `a` (`Matrix.companion`).
* Choose the smallest index `i₀` for which `|a i₀| ^ (1 / (n + 1 - i₀))` is largest. Put
  `r = n + 1 - i₀` and let `c` be the order of `a i₀`; the slope will be `c / r`. For the norm
  `max |xᵢ| |a i₀| ^ (i / r)` on `L ^ (n + 1)`, the map `C` increases lengths by at most the factor
  `|a i₀| ^ (1 / r)`.
* By the choice of `i₀`, this factor is attained at each iterate of `C` on the basis vector `e i₀`.
  To avoid roots, the proof uses the `r`-th power of the norm, whose terms are called weights, and
  follows the class of *extremal* vectors, which `C` preserves. The largest weight of the
  coordinates of a vector is thus the `r`-th power of its norm.
* So `Ψ = π ^ (-c) C ^ r` maps the unit ball `Λ` of the norm into itself, and the iterates of `Ψ` on
  a suitable multiple of `e i₀` stay in `Λ` and outside `π Λ`. As `Λ` is a finite `O`-module, `Ψ`
  has a nonzero fixed vector in it by `LinearMap.exists_isFixedPt_mem_notMem_of_mapsTo`.

## Main results

* `LinearMap.exists_ne_zero_iterate_eq_zpow_smul`: the existence of an eigenvector.

## References

* M. Demazure, *Lectures on p-divisible groups*, Lecture Notes in Math. 302, Springer, 1972,
  Chapter IV, for the classification of isocrystals by slopes.
* K. S. Kedlaya, *p-adic Differential Equations*, Cambridge Studies in Advanced Mathematics 125,
  2010, Chapter 14, for difference modules over a complete discretely valued field and the slopes
  read off from a cyclic vector.
-/

public section

open Finset Function IsLocalRing Module
open Matrix (mulVecSemilinear_apply companion_mulVec_apply_zero companion_mulVec_apply_succ)
open scoped WithZero

namespace LinearMap

section Valuation

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}
  {σ : L →+* L} {n : ℕ} {a : Fin (n + 1) → L}

/-- The weight of the scalar `y` in the coordinate `i`, for the index `i₀` and the value `α`. With
`r = n + 1 - i₀`, it is the `r`-th power of `|y| * α ^ (i / r)`. -/
private def weight (v : Valuation L Γ₀) (i₀ : Fin (n + 1)) (α : Γ₀) (i : Fin (n + 1)) (y : L) :
    Γ₀ :=
  v y ^ (n + 1 - i₀ : ℕ) * α ^ (i : ℕ)

section Weight

variable {i₀ i : Fin (n + 1)} {α γ : Γ₀} {y z : L}

private theorem weight_zero : weight v i₀ α i 0 = 0 := by
  rw [weight, map_zero, zero_pow (by omega), zero_mul]

private theorem weight_mul (c : L) :
    weight v i₀ α i (c * y) = v c ^ (n + 1 - i₀ : ℕ) * weight v i₀ α i y := by
  rw [weight, weight, map_mul, mul_pow, mul_assoc]

private theorem weight_lt_weight_iff (hα : α ≠ 0) :
    weight v i₀ α i y < weight v i₀ α i z ↔ v y < v z := by
  rw [weight, weight, mul_lt_mul_iff_left₀ (pow_pos (pos_iff_ne_zero.2 hα) _),
    pow_lt_pow_iff_left₀ zero_le zero_le (by omega)]

private theorem weight_add_le_max :
    weight v i₀ α i (y + z) ≤ max (weight v i₀ α i y) (weight v i₀ α i z) := by
  rcases le_max_iff.1 (v.map_add y z) with h | h
  · exact le_max_of_le_left (mul_le_mul_left (pow_le_pow_left₀ zero_le h _) _)
  · exact le_max_of_le_right (mul_le_mul_left (pow_le_pow_left₀ zero_le h _) _)

private theorem weight_add_eq_of_lt (hα : α ≠ 0) (h : weight v i₀ α i z < weight v i₀ α i y) :
    weight v i₀ α i (y + z) = weight v i₀ α i y := by
  rw [weight, v.map_add_eq_of_lt_left ((weight_lt_weight_iff hα).1 h), weight]

end Weight

/-- A vector is *extremal* of weight `γ` for the slope selected by `i₀` and `α` if `γ` is the
largest weight of its coordinates, and is attained only from the coordinate `i₀` on. With
`r = n + 1 - i₀`, the weight `γ` is the `r`-th power of the norm of the vector. -/
private structure IsExtremal (v : Valuation L Γ₀) (i₀ : Fin (n + 1)) (α γ : Γ₀)
    (x : Fin (n + 1) → L) : Prop where
  le (i : Fin (n + 1)) : weight v i₀ α i (x i) ≤ γ
  lt (i : Fin (n + 1)) (hi : i < i₀) : weight v i₀ α i (x i) < γ
  eq : ∃ i, i₀ ≤ i ∧ weight v i₀ α i (x i) = γ

section Companion

variable {i₀ : Fin (n + 1)} {γ : Γ₀} {x : Fin (n + 1) → L}

private theorem weight_succ_map (hσ : ∀ x, v (σ x) = v x) {α : Γ₀} (i : Fin n) (y : L) :
    weight v i₀ α i.succ (σ y) = α * weight v i₀ α i.castSucc y := by
  rw [weight, weight, hσ, Fin.val_succ, pow_succ', Fin.val_castSucc, mul_left_comm]

private theorem weight_map_mul (hσ : ∀ x, v (σ x) = v x) (i : Fin (n + 1)) (y : L) :
    weight v i₀ (v (a i₀)) i (a i * σ y) =
      v y ^ (n + 1 - i₀ : ℕ) * (v (a i) ^ (n + 1 - i₀ : ℕ) * v (a i₀) ^ (i : ℕ)) := by
  rw [mul_comm (a i), weight_mul, hσ, weight]

private theorem mul_weight_last {α : Γ₀} (i : Fin (n + 1)) (y : L) :
    α * weight v i₀ α (Fin.last n) y =
      v y ^ (n + 1 - i₀ : ℕ) * (α ^ (n + 1 - i : ℕ) * α ^ (i : ℕ)) := by
  rw [weight, ← pow_add, mul_left_comm, ← pow_succ', Fin.val_last]
  congr 2
  omega

private theorem weight_map_mul_le (hσ : ∀ x, v (σ x) = v x)
    (hle : ∀ i, v (a i) ^ (n + 1 - i₀ : ℕ) ≤ v (a i₀) ^ (n + 1 - i : ℕ)) (i : Fin (n + 1)) (y : L) :
    weight v i₀ (v (a i₀)) i (a i * σ y) ≤ v (a i₀) * weight v i₀ (v (a i₀)) (Fin.last n) y := by
  rw [weight_map_mul hσ, mul_weight_last i]
  exact mul_le_mul_right (mul_le_mul_left (hle i) _) _

private theorem weight_map_mul_lt (hσ : ∀ x, v (σ x) = v x) (hα : a i₀ ≠ 0)
    (hlt : ∀ i < i₀, v (a i) ^ (n + 1 - i₀ : ℕ) < v (a i₀) ^ (n + 1 - i : ℕ)) {i : Fin (n + 1)}
    (hi : i < i₀) {y : L} (hy : y ≠ 0) :
    weight v i₀ (v (a i₀)) i (a i * σ y) < v (a i₀) * weight v i₀ (v (a i₀)) (Fin.last n) y := by
  have hpos {c : L} (hc : c ≠ 0) (m : ℕ) : 0 < v c ^ m :=
    pow_pos (pos_iff_ne_zero.2 (v.ne_zero_iff.2 hc)) m
  rw [weight_map_mul hσ, mul_weight_last i, mul_lt_mul_iff_right₀ (hpos hy _),
    mul_lt_mul_iff_left₀ (hpos hα _)]
  exact hlt i hi

private theorem weight_map_mul_eq (hσ : ∀ x, v (σ x) = v x) (y : L) :
    weight v i₀ (v (a i₀)) i₀ (a i₀ * σ y) = v (a i₀) * weight v i₀ (v (a i₀)) (Fin.last n) y := by
  rw [weight_map_mul hσ, mul_weight_last i₀]

private theorem weight_companion_le (hσ : ∀ x, v (σ x) = v x)
    (hle : ∀ i, v (a i) ^ (n + 1 - i₀ : ℕ) ≤ v (a i₀) ^ (n + 1 - i : ℕ))
    (hx : ∀ i, weight v i₀ (v (a i₀)) i (x i) ≤ γ) (i : Fin (n + 1)) :
    weight v i₀ (v (a i₀)) i ((Matrix.companion a).mulVecSemilinear σ x i) ≤ v (a i₀) * γ := by
  have hlast := (weight_map_mul_le hσ hle i (x (Fin.last n))).trans (mul_le_mul_right (hx _) _)
  cases i using Fin.cases with
  | zero => rwa [mulVecSemilinear_apply, companion_mulVec_apply_zero, Function.comp_apply]
  | succ i =>
    simp only [mulVecSemilinear_apply, companion_mulVec_apply_succ, Function.comp_apply]
    refine weight_add_le_max.trans (max_le ?_ hlast)
    rw [weight_succ_map hσ]
    exact mul_le_mul_right (hx _) _

/-- The image of an extremal vector of weight `γ` under `x ↦ A σ(x)`, for the companion matrix
`A` with last column `a`, is extremal of weight `v (a i₀) * γ`. -/
private theorem IsExtremal.companion (hσ : ∀ x, v (σ x) = v x) (hα : a i₀ ≠ 0)
    (hle : ∀ i, v (a i) ^ (n + 1 - i₀ : ℕ) ≤ v (a i₀) ^ (n + 1 - i : ℕ))
    (hlt : ∀ i < i₀, v (a i) ^ (n + 1 - i₀ : ℕ) < v (a i₀) ^ (n + 1 - i : ℕ))
    (hx : IsExtremal v i₀ (v (a i₀)) γ x) :
    IsExtremal v i₀ (v (a i₀)) (v (a i₀) * γ) ((Matrix.companion a).mulVecSemilinear σ x) := by
  have hα' : v (a i₀) ≠ 0 := v.ne_zero_iff.2 hα
  have hmul {b c : Γ₀} (h : b < c) : v (a i₀) * b < v (a i₀) * c :=
    (mul_lt_mul_iff_right₀ (pos_iff_ne_zero.2 hα')).2 h
  -- the coordinates before `i₀` have weight strictly below the largest one
  have hshift (i : Fin n) (hi : i.castSucc < i₀) :
      weight v i₀ (v (a i₀)) i.succ (σ (x i.castSucc)) < v (a i₀) * γ := by
    rw [weight_succ_map hσ]
    exact hmul (hx.lt _ hi)
  have hlast (i : Fin (n + 1)) (hi : i < i₀) :
      weight v i₀ (v (a i₀)) i (a i * σ (x (Fin.last n))) < v (a i₀) * γ := by
    rcases eq_or_ne (x (Fin.last n)) 0 with h | h
    · rw [h, map_zero, mul_zero, weight_zero]
      exact pos_iff_ne_zero.2 (mul_ne_zero hα' (zero_le.trans_lt (hx.lt i hi)).ne')
    · exact (weight_map_mul_lt hσ hα hlt hi h).trans_le (mul_le_mul_right (hx.le _) _)
  refine ⟨weight_companion_le hσ hle hx.le, fun i hi => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero =>
      simpa only [mulVecSemilinear_apply, companion_mulVec_apply_zero, Function.comp_apply]
        using hlast 0 hi
    | succ i =>
      simp only [mulVecSemilinear_apply, companion_mulVec_apply_succ, Function.comp_apply]
      exact weight_add_le_max.trans_lt
        (max_lt (hshift i (i.castSucc_lt_succ.trans hi)) (hlast _ hi))
  · rcases (hx.le (Fin.last n)).eq_or_lt with h | h
    · -- the last coordinate has the largest weight, and so has the coordinate `i₀` of the image
      have key (i : Fin (n + 1)) (hi : i ≤ i₀)
          (h : weight v i₀ (v (a i₀)) i (a i * σ (x (Fin.last n))) = v (a i₀) * γ) :
          weight v i₀ (v (a i₀)) i ((Matrix.companion a).mulVecSemilinear σ x i) =
            v (a i₀) * γ := by
        cases i using Fin.cases with
        | zero => rwa [mulVecSemilinear_apply, companion_mulVec_apply_zero, Function.comp_apply]
        | succ i =>
          simp only [mulVecSemilinear_apply, companion_mulVec_apply_succ, Function.comp_apply]
          rwa [add_comm, weight_add_eq_of_lt hα']
          rw [h]
          exact hshift i (i.castSucc_lt_succ.trans_le hi)
      exact ⟨i₀, le_rfl, key i₀ le_rfl (by rw [weight_map_mul_eq hσ, h])⟩
    · -- otherwise some coordinate `i ≥ i₀` before the last has it, and `i + 1` has it
      obtain ⟨i, hi, hiγ⟩ := hx.eq
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (show i ≠ Fin.last n by
        rintro rfl
        exact h.ne hiγ)
      refine ⟨i.succ, hi.trans i.castSucc_lt_succ.le, ?_⟩
      have h₁ : weight v i₀ (v (a i₀)) i.succ (σ (x i.castSucc)) = v (a i₀) * γ := by
        rw [weight_succ_map hσ, hiγ]
      simp only [mulVecSemilinear_apply, companion_mulVec_apply_succ, Function.comp_apply]
      rw [weight_add_eq_of_lt hα', h₁]
      rw [h₁]
      exact (weight_map_mul_le hσ hle _ _).trans_lt (hmul h)

private theorem weight_iterate_companion_le (hσ : ∀ x, v (σ x) = v x)
    (hle : ∀ i, v (a i) ^ (n + 1 - i₀ : ℕ) ≤ v (a i₀) ^ (n + 1 - i : ℕ))
    (hx : ∀ i, weight v i₀ (v (a i₀)) i (x i) ≤ γ) (m : ℕ) (i : Fin (n + 1)) :
    weight v i₀ (v (a i₀)) i (((Matrix.companion a).mulVecSemilinear σ)^[m] x i) ≤
      v (a i₀) ^ m * γ := by
  induction m generalizing i with
  | zero => simpa using hx i
  | succ m ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    exact weight_companion_le hσ hle ih i

private theorem IsExtremal.iterate_companion (hσ : ∀ x, v (σ x) = v x) (hα : a i₀ ≠ 0)
    (hle : ∀ i, v (a i) ^ (n + 1 - i₀ : ℕ) ≤ v (a i₀) ^ (n + 1 - i : ℕ))
    (hlt : ∀ i < i₀, v (a i) ^ (n + 1 - i₀ : ℕ) < v (a i₀) ^ (n + 1 - i : ℕ))
    (hx : IsExtremal v i₀ (v (a i₀)) γ x) (m : ℕ) :
    IsExtremal v i₀ (v (a i₀)) (v (a i₀) ^ m * γ)
      (((Matrix.companion a).mulVecSemilinear σ)^[m] x) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    exact ih.companion hσ hα hle hlt

private theorem IsExtremal.smul {α : Γ₀} (hx : IsExtremal v i₀ α γ x) {c : L} (hc : c ≠ 0) :
    IsExtremal v i₀ α (v c ^ (n + 1 - i₀ : ℕ) * γ) (c • x) where
  le i := by
    rw [Pi.smul_apply, smul_eq_mul, weight_mul]
    exact mul_le_mul_right (hx.le i) _
  lt i hi := by
    rw [Pi.smul_apply, smul_eq_mul, weight_mul,
      mul_lt_mul_iff_right₀ (pow_pos (pos_iff_ne_zero.2 (v.ne_zero_iff.2 hc)) _)]
    exact hx.lt i hi
  eq := hx.eq.imp fun i hi => ⟨hi.1, by rw [Pi.smul_apply, smul_eq_mul, weight_mul, hi.2]⟩

private theorem isExtremal_single {α : Γ₀} (hα : α ≠ 0) {c : L} (hc : c ≠ 0) :
    IsExtremal v i₀ α (weight v i₀ α i₀ c) (Pi.single i₀ c) := by
  have hpos : 0 < weight v i₀ α i₀ c :=
    mul_pos (pow_pos (pos_iff_ne_zero.2 (v.ne_zero_iff.2 hc)) _)
      (pow_pos (pos_iff_ne_zero.2 hα) _)
  refine ⟨fun i => ?_, fun i hi => ?_, i₀, le_rfl, by rw [Pi.single_eq_same]⟩
  · rcases eq_or_ne i i₀ with rfl | h
    · rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, weight_zero]
      exact zero_le
  · rwa [Pi.single_eq_of_ne hi.ne, weight_zero]

end Companion

end Valuation

section Eigenvector

open TauCeti.IsDiscreteValuationRing (valuation_algebraMap_zpow_of_irreducible
  valuation_map_eq_of_irreducible)

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {L : Type*} [Field L]
  [Algebra O L] [IsFractionRing O L]

/-- The vectors all of whose coordinates have weight at most `1`, as an `O`-submodule. -/
private def unitBall (n : ℕ) (i₀ : Fin (n + 1)) (α : ℤᵐ⁰) : Submodule O (Fin (n + 1) → L) where
  carrier :=
    {x | ∀ i, weight ((IsDiscreteValuationRing.maximalIdeal O).valuation L) i₀ α i (x i) ≤ 1}
  zero_mem' i := by simp [weight_zero]
  add_mem' hx hy i := weight_add_le_max.trans (max_le (hx i) (hy i))
  smul_mem' c x hx i := by
    rw [Pi.smul_apply, Algebra.smul_def, weight_mul]
    exact mul_le_one (pow_le_one (IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ c) _)
      (hx i)

private theorem fg_unitBall {n : ℕ} {i₀ : Fin (n + 1)} {b : L} (hb : b ≠ 0) :
    (unitBall (O := O) (L := L) n i₀
      ((IsDiscreteValuationRing.maximalIdeal O).valuation L b)).FG := by
  set v := (IsDiscreteValuationRing.maximalIdeal O).valuation L
  -- in each coordinate the unit ball lies in some `c • O`
  have hc (i : Fin (n + 1)) : ∃ c : L, c ≠ 0 ∧ ∀ y, weight v i₀ (v b) i y ≤ 1 → v y ≤ v c := by
    have hi : 0 < v b ^ (i : ℕ) := pow_pos (pos_iff_ne_zero.2 (v.ne_zero_iff.2 hb)) _
    have hy {y : L} (h : weight v i₀ (v b) i y ≤ 1) :
        v y ^ (n + 1 - i₀ : ℕ) ≤ v (b ^ (i : ℕ))⁻¹ := by
      rwa [map_inv₀, map_pow, ← one_div, le_div_iff₀ hi]
    rcases le_total (v (b ^ (i : ℕ))⁻¹) 1 with h | h
    · refine ⟨1, one_ne_zero, fun y h' => ?_⟩
      rw [map_one]
      exact (pow_le_one_iff_of_nonneg zero_le (by omega)).1 ((hy h').trans h)
    · refine ⟨(b ^ (i : ℕ))⁻¹, by simp [hb], fun y h' => ?_⟩
      exact (pow_le_pow_iff_left₀ zero_le zero_le (by omega : n + 1 - (i₀ : ℕ) ≠ 0)).1
        ((hy h').trans (le_self_pow₀ h (by omega)))
  choose c hc0 hc using hc
  let T : (Fin (n + 1) → O) →ₗ[O] (Fin (n + 1) → L) :=
    LinearMap.pi fun i => (toSpanSingleton O L (c i)).comp (proj i)
  have hle : unitBall (O := O) (L := L) n i₀ (v b) ≤ range T := fun x hx => by
    have hx' (i : Fin (n + 1)) : ∃ o : O, algebraMap O L o = x i / c i :=
      IsDiscreteValuationRing.exists_lift_of_le_one (K := L) <| by
        rw [map_div₀]
        exact div_le_one_of_le₀ (hc i _ (hx i)) zero_le
    choose o ho using hx'
    refine ⟨o, funext fun i => ?_⟩
    simp [T, Algebra.smul_def, ho, hc0]
  have := isNoetherian_of_le hle
  exact Module.Finite.iff_fg.1 inferInstance

/-- An extremal vector of weight greater than `|π| ^ r`, where `r = n + 1 - i₀`, lies outside the
product of the maximal ideal and the unit ball. Its norm is the `r`-th root of the weight, so it is
greater than `|π|`. -/
private theorem IsExtremal.notMem_smul_unitBall {π : O} (hπ : Irreducible π) {n : ℕ}
    {i₀ : Fin (n + 1)} {α γ : ℤᵐ⁰} {x : Fin (n + 1) → L}
    (hx : IsExtremal ((IsDiscreteValuationRing.maximalIdeal O).valuation L) i₀ α γ x)
    (hγ : WithZero.exp (-(n + 1 - i₀ : ℕ) : ℤ) < γ) :
    x ∉ maximalIdeal O • unitBall (O := O) n i₀ α := fun h => by
  rw [hπ.maximalIdeal_eq, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at h
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨i, -, hi⟩ := hx.eq
  rw [Pi.smul_apply, Algebra.smul_def, weight_mul, ← map_pow, ← zpow_natCast,
    valuation_algebraMap_zpow_of_irreducible L hπ] at hi
  exact hγ.not_ge (hi ▸ mul_le_of_le_one_right zero_le (hy i))

/-- A multiple of the basis vector `e i₀` is extremal of weight in `(|π| ^ r, 1]`, where
`r = n + 1 - i₀`. -/
private theorem exists_isExtremal {π : O} (hπ : Irreducible π) {n : ℕ} (i₀ : Fin (n + 1)) (c : ℤ) :
    ∃ (γ : ℤᵐ⁰) (w : Fin (n + 1) → L), WithZero.exp (-(n + 1 - i₀ : ℕ) : ℤ) < γ ∧ γ ≤ 1 ∧
      IsExtremal ((IsDiscreteValuationRing.maximalIdeal O).valuation L) i₀
        (WithZero.exp (-c)) γ w := by
  have hr : (0 : ℤ) < (n + 1 - i₀ : ℕ) := by omega
  have hϖ : algebraMap O L π ≠ 0 := by simpa using hπ.ne_zero
  have hγ : weight ((IsDiscreteValuationRing.maximalIdeal O).valuation L) i₀ (WithZero.exp (-c)) i₀
      (algebraMap O L π ^ (-(c * i₀ / (n + 1 - i₀ : ℕ)))) =
        WithZero.exp (-(c * i₀ % (n + 1 - i₀ : ℕ))) := by
    rw [weight, valuation_algebraMap_zpow_of_irreducible L hπ,
      ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, Int.emod_def]
    congr 1
    simp only [nsmul_eq_mul]
    ring
  refine ⟨_, _, ?_, ?_, hγ ▸ isExtremal_single WithZero.exp_ne_zero (zpow_ne_zero _ hϖ)⟩
  · rw [WithZero.exp_lt_exp, neg_lt_neg_iff]
    exact Int.emod_lt_of_pos _ hr
  · rw [← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]
    exact Int.emod_nonneg _ hr.ne'

variable {p f : ℕ} [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {σ : L →+* L} {π : O}

/-- Let `i₀` select the slope `c / r`, with `r = n + 1 - i₀` and `c` the order of `a i₀`. Then
`π ^ (-c) C ^ r` has a nonzero fixed vector, for the map `C : x ↦ A σ(x)` given by the companion
matrix `A` with last column `a`. -/
private theorem exists_iterate_companion_eq_of_slope
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
    {n : ℕ} {a : Fin (n + 1) → L} {i₀ : Fin (n + 1)}
    (hle : ∀ i, (IsDiscreteValuationRing.maximalIdeal O).valuation L (a i) ^ (n + 1 - i₀ : ℕ) ≤
      (IsDiscreteValuationRing.maximalIdeal O).valuation L (a i₀) ^ (n + 1 - i : ℕ))
    (hlt : ∀ i < i₀, (IsDiscreteValuationRing.maximalIdeal O).valuation L (a i) ^ (n + 1 - i₀ : ℕ) <
      (IsDiscreteValuationRing.maximalIdeal O).valuation L (a i₀) ^ (n + 1 - i : ℕ)) {c : ℤ}
    (hc : (IsDiscreteValuationRing.maximalIdeal O).valuation L (a i₀) = WithZero.exp (-c)) :
    ∃ x ≠ 0, ((Matrix.companion a).mulVecSemilinear σ)^[n + 1 - i₀] x =
      algebraMap O L π ^ c • x := by
  set v := (IsDiscreteValuationRing.maximalIdeal O).valuation L
  have hα : a i₀ ≠ 0 := v.ne_zero_iff.1 (hc ▸ WithZero.exp_ne_zero)
  have hσv (x : L) : v (σ x) = v x :=
    valuation_map_eq_of_irreducible hσ (hφπ.symm ▸ hπ : Irreducible (φ π)) x
  have hϖ : algebraMap O L π ≠ 0 := by simpa using hπ.ne_zero
  -- the map `x ↦ A σ(x)`, as a `φ`-semilinear map of `O`-modules
  let C : (Fin (n + 1) → L) →ₛₗ[φ] (Fin (n + 1) → L) :=
    { toFun := (Matrix.companion a).mulVecSemilinear σ
      map_add' := map_add _
      map_smul' := map_smulₛₗ_of_tower_of_map_algebraMap hσ _ }
  let Ψ := algebraMap O L π ^ (-c) • C.semilinearIterate (RingHom.coe_pow φ (n + 1 - i₀)).symm
  have hΨ (x : Fin (n + 1) → L) :
      Ψ x = algebraMap O L π ^ (-c) • ((Matrix.companion a).mulVecSemilinear σ)^[n + 1 - i₀] x := by
    rw [LinearMap.smul_apply, semilinearIterate_apply, LinearMap.coe_mk, AddHom.coe_mk]
  -- `Ψ` preserves the weights of extremal vectors, and does not increase the largest weight of the
  -- coordinates of any vector
  have hscale (γ : ℤᵐ⁰) : v (algebraMap O L π ^ (-c)) ^ (n + 1 - i₀ : ℕ) *
      (v (a i₀) ^ (n + 1 - i₀ : ℕ) * γ) = γ := by
    rw [← mul_assoc, ← mul_pow, hc, valuation_algebraMap_zpow_of_irreducible L hπ,
      ← WithZero.exp_add]
    simp
  obtain ⟨γ, w, hγr, hγ1, hw⟩ := exists_isExtremal (O := O) (L := L) hπ i₀ c
  replace hw (m : ℕ) : IsExtremal v i₀ (v (a i₀)) γ (Ψ^[m] w) := by
    induction m with
    | zero => exact hc ▸ hw
    | succ m ih =>
      rw [iterate_succ_apply', hΨ, ← hscale γ]
      exact (ih.iterate_companion hσv hα hle hlt _).smul (zpow_ne_zero _ hϖ)
  -- the unit ball is a lattice, stable under `Ψ`, and no `Ψ ^ m w` lies in `𝔪` times it
  let Λ : Submodule O (Fin (n + 1) → L) := unitBall n i₀ (v (a i₀))
  have hΛ : Λ.FG := fg_unitBall hα
  have : Module.Finite O Λ := Module.Finite.iff_fg.2 hΛ
  have : IsAdicComplete (maximalIdeal O) Λ := .of_finite _ _
  obtain ⟨x, -, hx0, hx⟩ := exists_isFixedPt_mem_notMem_of_mapsTo (p := p)
    (f := f * (n + 1 - i₀)) (IsNoetherian.noetherian _) (mul_ne_zero hf (by omega))
    (fun x => by rw [(residue O).map_pow_endomorphism_apply hφ, ← pow_mul]) Ψ hΛ
    (fun x hx i => by
      rw [hΨ, Pi.smul_apply, smul_eq_mul, weight_mul, ← hscale 1]
      exact mul_le_mul_right (weight_iterate_companion_le hσv hle hx _ i) _)
    (w := w) (fun i => ((hw 0).le i).trans hγ1) fun m =>
      (hw m).notMem_smul_unitBall hπ hγr
  refine ⟨x, fun h => hx0 (h ▸ zero_mem _), ?_⟩
  rw [IsFixedPt, hΨ, zpow_neg, inv_smul_eq_iff₀ (zpow_ne_zero _ hϖ)] at hx
  exact hx

private theorem exists_iterate_companion_eq
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
    {n : ℕ} {a : Fin (n + 1) → L} (ha : ∃ i, a i ≠ 0) :
    ∃ x ≠ 0, ∃ (r : ℕ) (c : ℤ), 0 < r ∧
      ((Matrix.companion a).mulVecSemilinear σ)^[r] x = algebraMap O L π ^ c • x := by
  let v := (IsDiscreteValuationRing.maximalIdeal O).valuation L
  obtain ⟨i₀, hle, hlt⟩ := TauCeti.exists_forall_pow_le_pow_and_forall_lt_pow_lt_pow
    (c := fun i => v (a i)) (fun _ => zero_le) (d := fun i => n + 1 - i) (fun i => by omega)
  have hi₀ : v (a i₀) ≠ 0 := fun h => by
    obtain ⟨i, hi⟩ := ha
    have := hle i
    rw [h, zero_pow (by omega), nonpos_iff_eq_zero] at this
    exact hi (v.zero_iff.1 (eq_zero_of_pow_eq_zero this))
  obtain ⟨x, hx0, hx⟩ := exists_iterate_companion_eq_of_slope hσ hf hφ hπ hφπ hle hlt
    (c := -WithZero.log (v (a i₀))) (by rw [neg_neg, WithZero.exp_log hi₀])
  exact ⟨x, hx0, _, _, by omega, hx⟩

/-- **Existence of an eigenvector.** Let `O` be a complete discrete valuation ring with
algebraically closed residue field of characteristic `p`, let `φ` be an endomorphism of `O` which
fixes a uniformizer `π` and lifts the `p ^ f`-power Frobenius, with `f ≠ 0`, and let `σ` be its
extension to the fraction field `L`. Let `Φ` be a `σ`-semilinear endomorphism of a
finite-dimensional `L`-vector space. If some vector `w` is not killed by any iterate of `Φ`, for
instance if `w ≠ 0` and `Φ` is injective, then there are `x ≠ 0`, `r > 0` and `c ∈ ℤ` with
`Φ ^ r x = π ^ c • x`. -/
theorem exists_ne_zero_iterate_eq_zpow_smul
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
    {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V] (Φ : V →ₛₗ[σ] V) {w : V}
    (hw : ∀ m, Φ^[m] w ≠ 0) :
    ∃ x ≠ 0, ∃ (r : ℕ) (c : ℤ), 0 < r ∧ Φ^[r] x = algebraMap O L π ^ c • x := by
  obtain ⟨n, hli, hspan⟩ := exists_linearIndependent_iterate_mem_span (K := L) (v := w) Φ (hw 0)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 hspan
  have ha0 : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact hw (n + 1) (by simp [← ha, h])
  obtain ⟨x, hx0, r, c, hr, hx⟩ := exists_iterate_companion_eq hσ hf hφ hπ hφπ ha0
  -- the coordinates `x` give the vector `T x` of `V`
  let T : (Fin (n + 1) → L) →ₗ[L] V := Fintype.linearCombination L fun i => Φ^[i] w
  have hT (x : Fin (n + 1) → L) : T x = ∑ i, x i • Φ^[i] w := Fintype.linearCombination_apply ..
  have hsemi : Semiconj T ((Matrix.companion a).mulVecSemilinear σ) Φ := fun x => by
    rw [hT, hT, mulVecSemilinear_apply, sum_companion_mulVec_smul Φ ha]
  refine ⟨T x, fun h => hx0 ?_, r, c, hr, ?_⟩
  · exact funext (Fintype.linearIndependent_iff.1 hli x (by rw [← hT, h]))
  · rw [← hsemi.iterate_right r x, hx, map_smul]

end Eigenvector

end LinearMap
