/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Coordinate.Cutoff
public import TauCeti.RingTheory.KoszulComplex.Coordinate.LinearSystem
public import TauCeti.RingTheory.KoszulComplex.Coordinate.Transfer

/-!
# Koszul contraction on open neighbourhoods

Let an open subset of a real normed space contain the common kernel of a finite
split family of linear forms. Extend smooth coefficients with a cutoff, apply the
ambient contraction and restrict the result. The difference between one and the
cutoff is in the coordinate ideal. Its degree-one primitive supplies the correction
to the transferred homotopy. No segment or coordinate projection has to stay inside
the open set.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.koszulComplex.Smooth

open CoordinateDivision

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  (L : ι → E →L[ℝ] ℝ) (U : TopologicalSpace.Opens E)

local notation "A" => C^∞⟮𝓘(ℝ, E), E; ℝ⟯
local notation "B" => C^∞⟮𝓘(ℝ, E), U; ℝ⟯

/-- The linear equations restricted to an open domain. -/
def equationsOn : Module.Dual B (ι → B) :=
  Fintype.linearCombination B (fun i ↦ restrictTo U (coordinate (L i)))

theorem equationsOn_apply (w : ι → B) :
    equationsOn L U w = ∑ i, w i * restrictTo U (coordinate (L i)) := by
  rw [equationsOn, Fintype.linearCombination_apply]
  rfl

@[simp] theorem equationsOn_basis (i : ι) :
    equationsOn L U (Pi.basisFun B ι i) = restrictTo U (coordinate (L i)) := by
  classical
  rw [equationsOn, Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]

theorem restrictTo_equations (w : ι → A) :
    restrictTo U (equations L w) = equationsOn L U (fun i ↦ restrictTo U (w i)) := by
  rw [equationsOn_apply, equations_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_mul _ _ _

namespace Cutoff

variable {L U} (ρ : Cutoff L U) (v : ι → E) (hv : ∀ i, L i (v i) = 1)
  (hoff : ∀ i j, j ≠ i → L j (v i) = 0)

local notation "D" => division L v hv hoff
local notation "G" => RingHom.toAddMonoidHom (AlgHom.toRingHom (restrictTo U))
local notation "b" => Pi.basisFun A ι
local notation "c" => Pi.basisFun B ι

/-- Restrict the ambient primitive of one minus the cutoff to the domain. -/
def correction : ι → B :=
  let x := (exteriorPower.zeroEquiv A (ι → A)).symm (1 - ρ.val)
  let w := exteriorPower.oneEquiv A (ι → A) (homotopyList D 0 Finset.univ.toList x)
  fun i ↦ restrictTo U (w i)

theorem equationsOn_correction :
    equationsOn L U (ρ.correction v hv hoff) = 1 - restrictTo U ρ.val := by
  have h : 1 - ρ.val ∈ LinearMap.range (equations L) := by
    rw [Smooth.mem_range_iff L v hv hoff]
    intro x hx
    simp [ρ.one x hx]
  rw [range_eq_ker_restrictList D Finset.univ.toList (by simp), RingHom.mem_ker] at h
  unfold correction
  dsimp only
  rw [← restrictTo_equations, ← zeroEquiv_koszulDifferential_zero,
    differential_homotopyList_zero, map_sub, zeroEquiv_projectList]
  simp only [LinearEquiv.apply_symm_apply, h, sub_zero, map_sub, map_one]

private theorem extend_equation_mul (i : ι) (f : B) :
    ρ.extend (equationsOn L U (c i) * f) = equations L (b i) * ρ.extend f := by
  rw [equationsOn_basis, equations_basis, extend_mul]

private theorem restrict_mul (i : ι) (a : A) :
    G (equations L (b i) * a) = equationsOn L U (c i) * G a := by
  rw [equations_basis, equationsOn_basis]
  exact map_mul (restrictTo U) _ _

private theorem restrict_extend_mul (f : B) :
    G (ρ.extend f) = (1 - equationsOn L U (ρ.correction v hv hoff)) * f := by
  rw [equationsOn_correction, sub_sub_cancel]
  exact ρ.restrictTo_extend f

variable [LinearOrder ι]

/-- The open-set homotopy for a chosen cutoff and order of substitutions. -/
def homotopy (n : ℕ) (l : List ι) : ⋀[B]^n (ι → B) →+ ⋀[B]^(n + 1) (ι → B) :=
  transferHomotopy c D ρ.extend G (ρ.correction v hv hoff) n l

theorem homotopy_smul (n : ℕ) (l : List ι) {a : A} (ha : ∀ i ∈ l, (D i).subst a = a)
    (x : ⋀[B]^n (ι → B)) :
    ρ.homotopy v hv hoff n l (restrictTo U a • x) =
      restrictTo U a • ρ.homotopy v hv hoff n l x :=
  transferHomotopy_smul c D ρ.extend G _ n l (ρ.extend_mul a)
    (fun r ↦ map_mul (restrictTo U) a r) ha x

theorem differential_homotopy_zero (l : List ι) (x : ⋀[B]^0 (ι → B)) :
    exteriorPower.zeroEquiv B (ι → B)
      (koszulDifferential (equationsOn L U) 0 (ρ.homotopy v hv hoff 0 l x)) =
    exteriorPower.zeroEquiv B (ι → B) x -
      restrictTo U (restrictList D l (ρ.extend (exteriorPower.zeroEquiv B (ι → B) x))) :=
  differential_transferHomotopy_zero c D ρ.extend G _ (equationsOn L U)
    (restrict_mul (L := L) (U := U)) (ρ.restrict_extend_mul v hv hoff) l x

theorem homotopy_identity (l : List ι) (hl : ∀ i, i ∈ l) (n : ℕ) (x : ⋀[B]^(n + 1) (ι → B)) :
    ρ.homotopy v hv hoff n l (koszulDifferential (equationsOn L U) n x) +
      koszulDifferential (equationsOn L U) (n + 1) (ρ.homotopy v hv hoff (n + 1) l x) = x := by
  exact transferHomotopy_identity c D ρ.extend G _ (equationsOn L U) ρ.extend_equation_mul
    (restrict_mul (L := L) (U := U)) (ρ.restrict_extend_mul v hv hoff) l hl n x

end Cutoff

variable (v : ι → E) (hv : ∀ i, L i (v i) = 1)
  (hoff : ∀ i j, j ≠ i → L j (v i) = 0)

include hv hoff in
/-- Exactness on every open neighbourhood of the full kernel in finite dimensions. -/
theorem exactAt_succ_on [FiniteDimensional ℝ E] (hU : ∀ x, (∀ i, L i x = 0) → x ∈ U)
    (n : ℕ) : (koszulComplex (equationsOn L U)).ExactAt (n + 1) := by
  classical
  obtain ⟨ρ⟩ := nonempty_cutoff L U hU
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  exact exactAt_succ_of_transfer (Pi.basisFun B ι) (division L v hv hoff) ρ.extend
    (restrictTo U).toRingHom.toAddMonoidHom (ρ.correction v hv hoff) (equationsOn L U)
    ρ.extend_equation_mul (Cutoff.restrict_mul (L := L) (U := U))
    (ρ.restrict_extend_mul v hv hoff) n

end TauCeti.koszulComplex.Smooth
