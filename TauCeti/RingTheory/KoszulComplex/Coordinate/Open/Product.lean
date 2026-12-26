/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Coordinate.Open.Basic
public import TauCeti.RingTheory.KoszulComplex.Coordinate.Product

/-!
# Smooth functions on a neighbourhood of the zero section

For an open subset of a coordinate product containing the zero section,
the remainder of the degree-zero homotopy is pullback of evaluation at zero.
The homotopy is linear over smooth parameter functions and in finite dimensions
the stationary quotient is their algebra.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.koszulComplex.Smooth.Product

variable (Y ι : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]

local notation "E" => Y × (ι → ℝ)

variable (U : TopologicalSpace.Opens (Y × (ι → ℝ))) (hU : ∀ y : Y, (y, (0 : ι → ℝ)) ∈ U)

local notation "A" => C^∞⟮𝓘(ℝ, E), U; ℝ⟯
local notation "B" => C^∞⟮𝓘(ℝ, Y), Y; ℝ⟯

private def sectionOn : C^∞⟮𝓘(ℝ, Y), Y; 𝓘(ℝ, E), U⟯ :=
  ⟨fun y ↦ ⟨(y, 0), hU y⟩, (ContMDiff.subtypeVal_comp_iff U _).mp
    (contDiff_id.prodMk contDiff_const).contMDiff⟩

/-- Evaluation on the zero section inside the open domain. -/
def evaluateOn : A →ₐ[ℝ] B :=
  ContMDiffMap.compRightAlgHom ℝ ℝ (sectionOn Y ι U hU)

@[simp] theorem evaluateOn_apply (f : A) (y : Y) :
    evaluateOn Y ι U hU f y = f ⟨(y, 0), hU y⟩ := by
  rw [evaluateOn, ContMDiffMap.compRightAlgHom_apply]
  rfl

@[simp] theorem evaluateOn_extend (g : B) :
    evaluateOn Y ι U hU (restrictTo U (extend Y ι g)) = g := by
  ext y
  simp

theorem evaluateOn_surjective : Function.Surjective (evaluateOn Y ι U hU) :=
  fun g ↦ ⟨_, evaluateOn_extend Y ι U hU g⟩

variable (ρ : Cutoff (form Y ι) U)

theorem evaluate_cutoffExtend (f : A) :
    evaluate Y ι (ρ.extend f) = evaluateOn Y ι U hU f := by
  ext y
  rw [evaluate_apply, evaluateOn_apply]
  have h := ρ.extend_apply_val f ⟨(y, 0), hU y⟩
  rw [ρ.one _ (fun i ↦ by simp), one_mul] at h
  exact h

section Contraction

variable [LinearOrder ι]

local notation "H" => Cutoff.homotopy ρ (axis Y ι) (form_axis Y ι) (form_axis_ne Y ι)

/-- Parameter coefficients pass through every step, including cutoff and correction. -/
theorem homotopy_smul (n : ℕ) (l : List ι) (g : B) (x : ⋀[A]^n (ι → A)) :
    H n l (restrictTo U (extend Y ι g) • x) = restrictTo U (extend Y ι g) • H n l x :=
  ρ.homotopy_smul _ _ _ n l (fun i _ ↦ subst_extend Y ι i g) x

/-- The degree-zero remainder is independent of the cutoff and the substitution order. -/
theorem differential_homotopy_zero (l : List ι) (hl : ∀ i, i ∈ l) (x : ⋀[A]^0 (ι → A)) :
    exteriorPower.zeroEquiv A (ι → A)
      (koszulDifferential (equationsOn (form Y ι) U) 0 (H 0 l x)) =
    exteriorPower.zeroEquiv A (ι → A) x -
      restrictTo U (extend Y ι (evaluateOn Y ι U hU (exteriorPower.zeroEquiv A (ι → A) x))) := by
  rw [Cutoff.differential_homotopy_zero, restrictList_eq Y ι l hl,
    evaluate_cutoffExtend Y ι U hU]

end Contraction

omit [Fintype ι] in
include hU in
private theorem mem_of_zero (x : E) (hx : ∀ i, form Y ι i x = 0) : x ∈ U := by
  have he : x.2 = 0 := funext fun i ↦ (form_apply Y ι i x).symm.trans (hx i)
  simpa only [← he, Prod.mk.eta] using hU x.1

variable [FiniteDimensional ℝ Y]

include hU in
/-- Positive-degree exactness holds even for a neighbourhood that is not star-shaped. -/
theorem exactAt_succ_on (n : ℕ) : (koszulComplex (equationsOn (form Y ι) U)).ExactAt (n + 1) :=
  Smooth.exactAt_succ_on _ U _ (form_axis Y ι) (form_axis_ne Y ι) (mem_of_zero Y ι U hU) n

theorem range_eq_ker_on :
    LinearMap.range (equationsOn (form Y ι) U) = RingHom.ker (evaluateOn Y ι U hU).toRingHom := by
  classical
  ext f
  rw [RingHom.mem_ker]
  change _ ↔ evaluateOn Y ι U hU f = 0
  constructor
  · rintro ⟨w, rfl⟩
    rw [equationsOn_apply, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    ext y
    simp
  · intro hf
    obtain ⟨σ⟩ := nonempty_cutoff _ U (mem_of_zero Y ι U hU)
    let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
    let x := (exteriorPower.zeroEquiv A (ι → A)).symm f
    let l := (Finset.univ : Finset ι).toList
    refine ⟨exteriorPower.oneEquiv A (ι → A)
      (σ.homotopy (axis Y ι) (form_axis Y ι) (form_axis_ne Y ι) 0 l x), ?_⟩
    rw [← zeroEquiv_koszulDifferential_zero, differential_homotopy_zero Y ι U hU σ l (by simp [l])]
    simp [x, hf]

/-- The stationary algebra on the neighbourhood is the parameter algebra. -/
def quotientEquivOn : (A ⧸ LinearMap.range (equationsOn (form Y ι) U)) ≃ₐ[ℝ] B :=
  (Ideal.quotientEquivAlgOfEq ℝ (range_eq_ker_on Y ι U hU)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (evaluateOn_surjective Y ι U hU))

@[simp] theorem quotientEquivOn_mk (f : A) :
    quotientEquivOn Y ι U hU (Ideal.Quotient.mk _ f) = evaluateOn Y ι U hU f := by
  rw [quotientEquivOn]
  exact Ideal.quotientKerAlgEquivOfSurjective_mk (evaluateOn_surjective Y ι U hU) f

end TauCeti.koszulComplex.Smooth.Product
