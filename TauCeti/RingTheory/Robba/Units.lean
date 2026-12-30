/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Group.Basic
public import TauCeti.RingTheory.Robba.LaurentOn
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.RingTheory.Robba.ClosedAnnulus

/-!
# Units of the ring of series converging on a circle

Let `K` be a complete ultrametric field. A Laurent series `f` converging on the circle `|t| = ρ`
whose term `aⱼ tʲ` is strictly larger there than all the others is a unit of the ring
`TauCeti.LaurentOn K {ρ}`: it is close to the unit `aⱼ tʲ` of the Banach algebra
`TauCeti.ClosedAnnulusRing K ρ ρ`, so the geometric series inverts it.

As an application, a scalar `u` of norm one gives the substitution `R : t ↦ u t` on the series
converging on a set `I` of radii containing two distinct positive radii. If `f ≠ 0` and
`R f · g - f · R g = c · (f · R f)`, then `c = 0`: on a circle between these radii where `f` has a
strictly dominant term (`TauCeti.exists_mem_Ioo_forall_ne_norm_mul_zpow_lt`), `f` is a unit, so
`Q = g / f` satisfies `Q - R Q = c`, while `R` does not change the constant term of `Q`. This is
the step that shows that a branch of the logarithm is transcendental over the functions on an
annulus (`TauCeti.IsLogBranch.eq_zero_of_forall_eval₂_eq_zero`).

## Main results

* `TauCeti.LaurentOn.isUnit_of_forall_ne_norm_mul_zpow_lt`: a series with a strictly dominant term
  on its circle of convergence is a unit of the ring of series converging on that circle.
* `TauCeti.LaurentOn.eq_zero_of_rescale_mul_sub_mul_rescale_eq`: if `f ≠ 0` and
  `R f · g - f · R g = c · (f · R f)` for the substitution `R : t ↦ u t` with `‖u‖ = 1`, then
  `c = 0`.
-/

public section

namespace TauCeti

namespace LaurentOn

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- **A series with a strictly dominant term is a unit on its circle.** If a Laurent series `f`
converging on the circle `|t| = ρ` has a term `aⱼ tʲ` strictly larger than all the others there,
then `f` is invertible in the ring of series converging on that circle: `f = aⱼ tʲ (1 - h)` with
`|h|_ρ < 1`. -/
theorem isUnit_of_forall_ne_norm_mul_zpow_lt {ρ : ℝ}
    [hI : Fact (({ρ} : Set ℝ) ∩ Set.Ioi 0).Nonempty] {f : LaurentOn K {ρ}} {j : ℤ}
    (hf : ∀ i ≠ j, ‖(f : ℤ → K) i‖ * ρ ^ i < ‖(f : ℤ → K) j‖ * ρ ^ j) : IsUnit f := by
  have hρ : 0 < ρ := by
    obtain ⟨_, hx, hx₀⟩ := hI.out
    rwa [Set.mem_singleton_iff.1 hx] at hx₀
  have : Fact (0 < ρ) := ⟨hρ⟩
  have hconv : LaurentConvergesAt ρ (f : ℤ → K) := mem_laurentOnCoeff.1 f.property ρ rfl hρ
  set c := (f : ℤ → K) j
  have hc : c ≠ 0 := fun h ↦ by
    simpa [c, h] using (mul_nonneg (norm_nonneg _) (zpow_pos hρ _).le).trans_lt
      (hf (j + 1) (by omega))
  -- `f` is close to the unit `c tʲ` of the Banach algebra of series converging on the circle
  let x := (ClosedAnnulusRing.isUnit_monomial (r := ρ) (s := ρ) j (isUnit_iff_ne_zero.2 hc)).unit
  have hxinv : ((x⁻¹ : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ) =
      ClosedAnnulusRing.monomial (-j) c⁻¹ :=
    Units.inv_eq_of_mul_eq_one_right <| by simp [x, mul_inv_cancel₀ hc]
  let F : ClosedAnnulusRing K ρ ρ := .ofCoeffs f (mem_closedAnnulusCoeff.2 ⟨hconv, hconv⟩)
  have hnear : ‖F - x‖ < ‖((x⁻¹ : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ)‖⁻¹ := by
    have hcoe : ((F - x : ClosedAnnulusRing K ρ ρ) : ℤ → K) = (f : ℤ → K) - Pi.single j c := by
      simp [F, x]
    obtain ⟨k, hk⟩ :=
      (hconv.sub (laurentConvergesAt_single ρ j c)).exists_norm_mul_zpow_eq_laurentGaussNorm
    rw [hxinv, ClosedAnnulusRing.norm_def, hcoe, ← hk]
    simp only [ClosedAnnulusRing.norm_monomial, max_self, norm_inv, zpow_neg, mul_inv, inv_inv]
    by_cases hkj : k = j
    · subst hkj
      simpa [c] using mul_pos (norm_pos_iff.2 hc) (zpow_pos hρ k)
    · simpa [Pi.single_apply, hkj] using hf k hkj
  -- transport an inverse of `F` back to the series converging on the circle
  have hFu : IsUnit F := ⟨_, Units.val_ofNearby x F hnear⟩
  obtain ⟨y, hy⟩ := hFu.exists_right_inv
  refine IsUnit.of_mul_eq_one
    (⟨(y : ℤ → K), mem_laurentOnCoeff.2 fun ρ' hρ' _ ↦ ?_⟩ : LaurentOn K {ρ}) ?_
  · rw [Set.mem_singleton_iff.1 hρ']
    exact (mem_closedAnnulusCoeff.1 y.coeff_mem).1
  · ext n
    simpa [F] using congrArg (fun g : ClosedAnnulusRing K ρ ρ ↦ (g : ℤ → K) n) hy

variable {I : Set ℝ} [Fact (I ∩ Set.Ioi 0).Nonempty]

/-- **The substitution `t ↦ u t` has no logarithmic derivative eigenvalue.** Let `R` be the
substitution `t ↦ u t` by a scalar of norm one, acting on the series converging on a set `I` of
radii containing two distinct positive radii. If `f ≠ 0` and `g` satisfy
`R f · g - f · R g = c · (f · R f)`, then `c = 0`: on a circle between these radii where `f` is a
unit, `Q = g / f` satisfies `Q - R Q = c`, and `R` does not change the constant term of `Q`. -/
theorem eq_zero_of_rescale_mul_sub_mul_rescale_eq (hI : (I ∩ Set.Ioi 0).Nontrivial)
    {u : Kˣ} (hu : ‖(u : K)‖ = 1) {f g : LaurentOn K I} (hf : f ≠ 0) {c : K}
    (h : rescale u (norm_mul_mem_of_norm_eq_one hu) f * g -
      f * rescale u (norm_mul_mem_of_norm_eq_one hu) g =
      c • (f * rescale u (norm_mul_mem_of_norm_eq_one hu) f)) : c = 0 := by
  -- a circle between two radii of `I` on which `f` has a strictly dominant term
  obtain ⟨α, ⟨hαI, hα₀⟩, β, ⟨hβI, -⟩, hαβ⟩ := hI.exists_lt
  have hconv {a : ℤ → K} (ha : a ∈ laurentOnCoeff K I) {ρ : ℝ} (hρ : ρ ∈ Set.Icc α β) :
      LaurentConvergesAt ρ a :=
    (mem_laurentOnCoeff.1 ha α hαI hα₀).of_endpoints
      (mem_laurentOnCoeff.1 ha β hβI (hα₀.trans hαβ)) hα₀ hρ.1 hρ.2
  have hfa : (f : ℤ → K) ≠ 0 := fun h0 ↦ hf (Subtype.ext h0)
  obtain ⟨ρ, hρ, j, hj⟩ := exists_mem_Ioo_forall_ne_norm_mul_zpow_lt hfa hα₀ hαβ
    (hconv f.property ⟨le_rfl, hαβ.le⟩) (hconv f.property ⟨hαβ.le, le_rfl⟩)
  have : Fact (({ρ} : Set ℝ) ∩ Set.Ioi 0).Nonempty := ⟨⟨ρ, rfl, hα₀.trans hρ.1⟩⟩
  -- pass the identity to that circle, which converges there although it need not lie in `I`
  have hle : laurentOnCoeff K I ≤ laurentOnCoeff K {ρ} := fun a ha ↦
    mem_laurentOnCoeff.2 fun ρ' hρ' _ ↦ by
      rw [Set.mem_singleton_iff.1 hρ']
      exact hconv ha (Set.Ioo_subset_Icc_self hρ)
  let ι : LaurentOn K I →ₐ[K] LaurentOn K {ρ} :=
    { toFun := Submodule.inclusion hle
      map_one' := Subtype.ext <| IsConvolutionRing.coe_one.trans IsConvolutionRing.coe_one.symm
      map_mul' f g := Subtype.ext <|
        (IsConvolutionRing.coe_mul f g).trans (IsConvolutionRing.coe_mul _ _).symm
      map_zero' := map_zero _
      map_add' := map_add _
      commutes' c := Subtype.ext <| by simp [IsConvolutionRing.coe_algebraMap] }
  let R := rescale (J := {ρ}) u (norm_mul_mem_of_norm_eq_one hu)
  have hι (x : LaurentOn K I) : ι (rescale u (norm_mul_mem_of_norm_eq_one hu) x) = R (ι x) :=
    Subtype.ext <| funext fun n ↦
      (coe_rescale_apply u _ x n).trans (coe_rescale_apply (J := {ρ}) u _ (ι x) n).symm
  have h' : R (ι f) * ι g - ι f * R (ι g) = c • (ι f * R (ι f)) := by
    simpa only [map_sub, map_mul, map_smul, hι] using congrArg ι h
  have hF : IsUnit (ι f) := isUnit_of_forall_ne_norm_mul_zpow_lt (j := j) hj
  obtain ⟨Fi, hFi⟩ := hF.exists_right_inv
  have hFi' : R (ι f) * R Fi = 1 := by rw [← map_mul, hFi, map_one]
  -- `Q = g / f` satisfies `Q - R Q = c`
  have hQ : ι g * Fi - R (ι g * Fi) - c • 1 = 0 := by
    refine ((hF.mul (hF.map R)).mul_left_eq_zero).1 ?_
    rw [map_mul]
    rw [← smul_one_mul] at h'
    linear_combination h' + (ι g * R (ι f)) * hFi - (R (ι g) * ι f) * hFi'
  generalize ι g * Fi = Q at hQ
  simpa [R] using congrArg (fun x : LaurentOn K {ρ} ↦ (x : ℤ → K) 0) hQ

end LaurentOn

end TauCeti
