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

The homotopy takes a cutoff as input. In finite dimensions `nonempty_cutoff` supplies
one whenever the open set contains the kernel. Exactness on arbitrary open sets
is proved separately by gluing local primitives.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.koszulComplex.Smooth

open ContMDiffMap.Hyperplane CoordinateDivision CoordinateProjection

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  (L : ι → E →L[ℝ] ℝ) (U : TopologicalSpace.Opens E)

local notation "res" => ContMDiffMap.restrictAlgHom (I := 𝓘(ℝ, E)) (n := ∞) (A := ℝ) U
local notation "A" => C^∞⟮𝓘(ℝ, E), E; ℝ⟯
local notation "B" => C^∞⟮𝓘(ℝ, E), U; ℝ⟯

/-- The linear equations restricted to an open domain. -/
def equationsOn : Module.Dual B (ι → B) :=
  Fintype.linearCombination B (fun i ↦ res (coordinate (L i)))

theorem equationsOn_apply (w : ι → B) :
    equationsOn L U w = ∑ i, w i * res (coordinate (L i)) := by
  rw [equationsOn, Fintype.linearCombination_apply]
  rfl

@[simp] theorem equationsOn_basis (i : ι) :
    equationsOn L U (Pi.basisFun B ι i) = res (coordinate (L i)) := by
  classical
  rw [equationsOn, Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]

theorem restrictAlgHom_equations (w : ι → A) :
    res (equations L w) = equationsOn L U (fun i ↦ res (w i)) := by
  rw [equationsOn_apply, equations_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_mul _ _ _

namespace Cutoff

variable {L U} (ρ : Cutoff L U) (v : ι → E) (hv : ∀ i, L i (v i) = 1)
  (hoff : ∀ i j, j ≠ i → L j (v i) = 0)

local notation "D" => division L v hv hoff
local notation "extρ" => ContMDiffMap.cutoffExtendAddHom ρ.val ρ.tsupport_subset
local notation "G" => RingHom.toAddMonoidHom (AlgHom.toRingHom res)
local notation "b" => Pi.basisFun A ι
local notation "c" => Pi.basisFun B ι

/-- Restrict the ambient primitive of one minus the cutoff to the domain. -/
def correction : ι → B :=
  let x := (exteriorPower.zeroEquiv A (ι → A)).symm (1 - ρ.val)
  let w := exteriorPower.oneEquiv A (ι → A) (homotopyList D 0 Finset.univ.toList x)
  fun i ↦ res (w i)

/-- For a split family the correction compensates for the missing factor one minus
the cutoff on the open set. -/
theorem equationsOn_correction :
    equationsOn L U (ρ.correction v hv hoff) = 1 - res ρ.val := by
  have h : 1 - ρ.val ∈ LinearMap.range (equations L) := by
    rw [Smooth.mem_range_iff L v hv hoff]
    intro x hx
    simp [ρ.eq_one x hx]
  rw [range_eq_ker_restrictList (projections D) (fun i ↦ (D i).dvd_sub) Finset.univ.toList
    (by simp), RingHom.mem_ker] at h
  unfold correction
  dsimp only
  rw [← restrictAlgHom_equations, ← zeroEquiv_koszulDifferential_zero,
    koszulDifferential_homotopyList_zero, map_sub, zeroEquiv_projectList]
  simp only [LinearEquiv.apply_symm_apply, h, sub_zero, map_sub, map_one]

private theorem extend_equation_mul (i : ι) (f : B) :
    extρ (equationsOn L U (c i) * f) = equations L (b i) * extρ f := by
  rw [equationsOn_basis, equations_basis, ContMDiffMap.cutoffExtendAddHom_restrictAlgHom_mul]

private theorem restrict_mul (i : ι) (a : A) :
    G (equations L (b i) * a) = equationsOn L U (c i) * G a := by
  rw [equations_basis, equationsOn_basis]
  exact map_mul res _ _

private theorem restrict_extend_mul (f : B) :
    G (extρ f) = (1 - equationsOn L U (ρ.correction v hv hoff)) * f := by
  rw [equationsOn_correction, sub_sub_cancel]
  exact ContMDiffMap.restrictAlgHom_cutoffExtendAddHom ρ.val ρ.tsupport_subset f

variable [LinearOrder ι]

/-- The open-set homotopy for a chosen cutoff and order of substitutions. -/
def homotopy (n : ℕ) (l : List ι) : ⋀[B]^n (ι → B) →+ ⋀[B]^(n + 1) (ι → B) :=
  transferHomotopy c D extρ G (ρ.correction v hv hoff) n l

/-- The corrected homotopy transports the ambient operator and adds a wedge term. -/
theorem homotopy_apply (n : ℕ) (l : List ι) (x : ⋀[B]^n (ι → B)) :
    ρ.homotopy v hv hoff n l x =
      TauCeti.exteriorPower.mapCoefficients b c G (n + 1)
        (homotopyList D n l (TauCeti.exteriorPower.mapCoefficients c b extρ n x)) +
      ExteriorAlgebra.wedgeLeft (ρ.correction v hv hoff) n x :=
  transferHomotopy_apply _ _ _ _ _ _ _ _

/-- The corrected homotopy commutes with ambient coefficients fixed by the listed
substitutions, restricted to the open set. -/
theorem homotopy_smul (n : ℕ) (l : List ι) {a : A} (ha : ∀ i ∈ l, (D i).subst a = a)
    (x : ⋀[B]^n (ι → B)) :
    ρ.homotopy v hv hoff n l (res a • x) =
      res a • ρ.homotopy v hv hoff n l x :=
  transferHomotopy_smul c D extρ G _ n l
    (ContMDiffMap.cutoffExtendAddHom_restrictAlgHom_mul ρ.val ρ.tsupport_subset a)
    (fun r ↦ map_mul res a r) ha x

/-- In degree zero the remainder is the restricted sequence of substitutions
applied to the extended coefficient. -/
theorem koszulDifferential_homotopy_zero (l : List ι) (x : ⋀[B]^0 (ι → B)) :
    exteriorPower.zeroEquiv B (ι → B)
      (koszulDifferential (equationsOn L U) 0 (ρ.homotopy v hv hoff 0 l x)) =
    exteriorPower.zeroEquiv B (ι → B) x -
      res (restrictList (projections D) l
        (extρ (exteriorPower.zeroEquiv B (ι → B) x))) :=
  koszulDifferential_transferHomotopy_zero c D extρ G _ (equationsOn L U)
    (restrict_mul (L := L) (U := U)) (ρ.restrict_extend_mul v hv hoff) l x

/-- In positive degrees every list covering the split family gives a contraction. -/
theorem homotopy_koszulDifferential_add (l : List ι) (hl : ∀ i, i ∈ l) (n : ℕ)
    (x : ⋀[B]^(n + 1) (ι → B)) :
    ρ.homotopy v hv hoff n l (koszulDifferential (equationsOn L U) n x) +
      koszulDifferential (equationsOn L U) (n + 1) (ρ.homotopy v hv hoff (n + 1) l x) = x := by
  exact transferHomotopy_koszulDifferential_add c D extρ G _ (equationsOn L U) ρ.extend_equation_mul
    (restrict_mul (L := L) (U := U)) (ρ.restrict_extend_mul v hv hoff) l hl n x

end Cutoff

variable (v : ι → E) (hv : ∀ i, L i (v i) = 1)
  (hoff : ∀ i j, j ≠ i → L j (v i) = 0)

include hv hoff in
/-- A cutoff suffices for exactness in positive degree, in any ambient dimension. -/
theorem exactAt_succ_of_cutoff (ρ : Cutoff L U)
    (n : ℕ) : (koszulComplex (equationsOn L U)).ExactAt (n + 1) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  exact exactAt_succ_of_transfer (Pi.basisFun B ι) (division L v hv hoff)
    (ContMDiffMap.cutoffExtendAddHom ρ.val ρ.tsupport_subset)
    (res).toRingHom.toAddMonoidHom (ρ.correction v hv hoff) (equationsOn L U)
    ρ.extend_equation_mul (Cutoff.restrict_mul (L := L) (U := U))
    (ρ.restrict_extend_mul v hv hoff) n

end TauCeti.koszulComplex.Smooth
