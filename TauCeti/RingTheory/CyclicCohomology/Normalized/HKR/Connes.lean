/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Antisymmetrization
public import TauCeti.RingTheory.DeRham.Differential
import Mathlib.GroupTheory.Perm.Fin

/-!
# Connes' operator is the de Rham differential under HKR

Connes' boundary `B` on normalized Hochschild chains induces Connes' operator
`homologyB : HH_n(A/R) → HH_{n+1}(A/R)` on normalized Hochschild homology, and on antisymmetrized
chains it inserts the coefficient as a new first entry (`B_antisymmetrizedChain`).

For a commutative algebra this gives `B ∘ ε_n = ε_{n+1} ∘ d` on Hochschild homology, where
`ε` is the antisymmetrization map and `d` the de Rham differential. Dually, on chains,
`π_{n+1} ∘ B = (n + 1) • d ∘ π_n` for the HKR projection `π`.

## Main results

* `TauCeti.normalizedHochschildChains.homologyB_antisymmetrizedClass`: Connes' operator sends
  `ε(a₀; a₁, …, aₙ)` to `ε(1; a₀, a₁, …, aₙ)`.
* `TauCeti.normalizedHochschildChains.homologyB_hkrAntisymmetrization`: `B ∘ ε_n = ε_{n+1} ∘ d`.
* `TauCeti.normalizedHochschildChains.hkrProjection_B`: `π_{n+1} ∘ B = (n + 1) • d ∘ π_n`.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984) 565–591, Proposition 2.2 and its proof, pp. 572–573.
-/
public section

open Equiv
open scoped KaehlerDifferential

noncomputable section

namespace TauCeti.normalizedHochschildChains

section Commutative

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- Connes' operator sends the antisymmetrized class `ε(a₀; a₁, …, aₙ)` to
`ε(1; a₀, a₁, …, aₙ)`. -/
@[simp]
theorem homologyB_antisymmetrizedClass (n : ℕ) (a₀ : A) (a : Fin n → A) :
    homologyB R A n (antisymmetrizedClass R A n a₀ a) =
      antisymmetrizedClass R A (n + 1) 1 (Fin.cons a₀ a) := by
  rw [antisymmetrizedClass_apply, antisymmetrizedClass_apply]
  refine homologyB_homologyπ_of_chain R A ?_
  rw [iCycles_antisymmetrizedCycle, iCycles_antisymmetrizedCycle, B_antisymmetrizedChain]

/-- **Connes' operator is the de Rham differential under HKR**: `B ∘ ε_n = ε_{n+1} ∘ d` on
Hochschild homology, for the antisymmetrization map `ε` and the de Rham differential `d`. -/
@[simp]
theorem homologyB_hkrAntisymmetrization (n : ℕ) (ω : ⋀[A]^n (Ω[A⁄R])) :
    homologyB R A n (hkrAntisymmetrization R A n ω) =
      hkrAntisymmetrization R A (n + 1) (TauCeti.DeRham.d R A n ω) := by
  induction ω using TauCeti.DeRham.induction_elementary with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add ω η hω hη => rw [map_add, map_add, hω, hη, map_add, map_add]
  | elem a₀ a =>
    have hcons : (Fin.cons (KaehlerDifferential.D R A a₀) fun i ↦ KaehlerDifferential.D R A (a i)) =
        fun i ↦ KaehlerDifferential.D R A ((Fin.cons a₀ a : Fin (n + 1) → A) i) :=
      (Fin.comp_cons (KaehlerDifferential.D R A) a₀ a).symm
    rw [TauCeti.DeRham.d_elementary, hcons, hkrAntisymmetrization_ιMulti,
      TauCeti.DeRham.elementary_def, hkrAntisymmetrization_smul_ιMulti,
      homologyB_antisymmetrizedClass]

/-- **The HKR projection intertwines `B` with `(n + 1) • d`**: on normalized chains,
`π_{n+1} ∘ B = (n + 1) • d ∘ π_n`. -/
theorem hkrProjection_B (n : ℕ) (x : normalizedHochschildChains R A n) :
    hkrProjection R A (n + 1) (B R A n x) =
      (n + 1) • TauCeti.DeRham.d R A n (hkrProjection R A n x) := by
  have h : hkrProjection R A (n + 1) ∘ₗ B R A n =
      (n + 1) • (TauCeti.DeRham.d R A n ∘ₗ hkrProjection R A n) := by
    apply hom_ext
    intro a
    have hrot (k : ℕ) : hkrProjection R A (n + 1)
        (tensor R A (n + 1) (Fin.cons 1 (a ∘ (finRotate (n + 1) ^ k).symm))) =
          (-1 : ℤ) ^ (n * k) •
            exteriorPower.ιMulti A (n + 1) (fun i ↦ KaehlerDifferential.D R A (a i)) := by
      rw [hkrProjection_tensor]
      simp only [Fin.cons_zero, Fin.cons_succ, one_smul]
      rw [show (fun i ↦ KaehlerDifferential.D R A ((a ∘ (finRotate (n + 1) ^ k).symm) i)) =
          (fun i ↦ KaehlerDifferential.D R A (a i)) ∘ ⇑(finRotate (n + 1) ^ k).symm from rfl,
        AlternatingMap.map_perm, Perm.sign_symm, map_pow, sign_finRotate]
      simp [Units.smul_def, pow_mul]
    have hd : TauCeti.DeRham.d R A n (hkrProjection R A n (tensor R A n a)) =
        exteriorPower.ιMulti A (n + 1) (fun i ↦ KaehlerDifferential.D R A (a i)) := by
      rw [hkrProjection_tensor, ← TauCeti.DeRham.elementary_def, TauCeti.DeRham.d_elementary]
      congr 1
      exact ((Fin.comp_cons (KaehlerDifferential.D R A) (a 0) (Fin.tail a)).symm.trans
        (congrArg (KaehlerDifferential.D R A ∘ ·) (Fin.cons_self_tail a)))
    rw [LinearMap.comp_apply, B_tensor, map_sum, LinearMap.smul_apply, LinearMap.comp_apply, hd]
    simp only [map_zsmul, hrot, ← mul_zsmul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_zsmul, Finset.sum_const, Finset.card_range]
  exact LinearMap.congr_fun h x

end Commutative

end TauCeti.normalizedHochschildChains
