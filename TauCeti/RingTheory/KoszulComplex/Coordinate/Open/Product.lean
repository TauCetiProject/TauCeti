/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Coordinate.Open.Exact
public import TauCeti.RingTheory.KoszulComplex.Coordinate.Product

/-!
# Smooth functions on a neighbourhood of the zero section

For an open subset of a coordinate product containing the zero section,
the remainder of the degree-zero homotopy is pullback of evaluation at zero.
The homotopy is linear over smooth parameter functions and in finite dimensions
the stationary quotient is their algebra. A product neighbourhood needs only a cutoff
in the finite-dimensional equation variables, even for an infinite-dimensional parameter.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.koszulComplex.Smooth.Product

variable (Y ι : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]

local notation "E" => Y × (ι → ℝ)

variable (U : TopologicalSpace.Opens (Y × (ι → ℝ))) (hU : ∀ y : Y, (y, (0 : ι → ℝ)) ∈ U)

local notation "res" => ContMDiffMap.restrictAlgHom (I := 𝓘(ℝ, E)) (n := ∞) (A := ℝ) U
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

@[simp] theorem evaluateOn_restrictTo_extend (g : B) :
    evaluateOn Y ι U hU ((extend Y ι g).restrict U) = g := by
  ext y
  simp

/-- Every smooth parameter function is the zero-section value of a smooth function on U. -/
theorem evaluateOn_surjective : Function.Surjective (evaluateOn Y ι U hU) :=
  fun g ↦ ⟨_, evaluateOn_restrictTo_extend Y ι U hU g⟩

variable (ρ : Cutoff (form Y ι) U)

local notation "extρ" => ContMDiffMap.cutoffExtendAddHom ρ.val ρ.tsupport_subset

/-- Cutoff extension preserves evaluation on the zero section. -/
theorem evaluate_cutoffExtend (f : A) :
    evaluate Y ι (extρ f) = evaluateOn Y ι U hU f := by
  ext y
  rw [evaluate_apply, evaluateOn_apply]
  have h := ContMDiffMap.cutoffExtendAddHom_apply_val ρ.val ρ.tsupport_subset f ⟨(y, 0), hU y⟩
  rw [ρ.eq_one _ (fun i ↦ by simp), one_mul] at h
  exact h

section Contraction

variable [LinearOrder ι]

local notation "H" => Cutoff.homotopy ρ (axis Y ι) (form_axis Y ι) (form_axis_of_ne Y ι)

/-- Parameter coefficients pass through every step, including cutoff and correction. -/
theorem homotopy_smul (n : ℕ) (l : List ι) (g : B) (x : ⋀[A]^n (ι → A)) :
    H n l (res (extend Y ι g) • x) = res (extend Y ι g) • H n l x :=
  ρ.homotopy_smul _ _ _ n l (fun i _ ↦ subst_extend Y ι i g) x

/-- The degree-zero remainder is independent of the cutoff and the substitution order. -/
theorem koszulDifferential_homotopy_zero (l : List ι) (hl : ∀ i, i ∈ l) (x : ⋀[A]^0 (ι → A)) :
    exteriorPower.zeroEquiv A (ι → A)
      (koszulDifferential (equationsOn (form Y ι) U) 0 (H 0 l x)) =
    exteriorPower.zeroEquiv A (ι → A) x -
      res (extend Y ι (evaluateOn Y ι U hU (exteriorPower.zeroEquiv A (ι → A) x))) := by
  rw [Cutoff.koszulDifferential_homotopy_zero, restrictList_eq Y ι l hl,
    evaluate_cutoffExtend Y ι U hU]

end Contraction

/-- A neighbourhood containing a fixed open tube about the zero section admits a
cutoff depending only on the equation variables. The parameter space need not be
finite-dimensional and the tube need not be star-shaped. -/
theorem nonempty_cutoff_of_tube (W : TopologicalSpace.Opens (ι → ℝ)) (hW : (0 : ι → ℝ) ∈ W)
    (h : ∀ y : Y, ∀ t ∈ W, (y, t) ∈ U) : Nonempty (Cutoff (form Y ι) U) := by
  let L : ι → (ι → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj i
  obtain ⟨σ⟩ := nonempty_cutoff L W (by
    intro t ht
    have he : t = 0 := funext fun i ↦ ht i
    rwa [he])
  refine ⟨⟨⟨fun x : E ↦ σ.val x.2, σ.val.contMDiff.comp contDiff_snd.contMDiff⟩, ?_, ?_⟩⟩
  · have hs : tsupport (fun x : E ↦ σ.val x.2) ⊆ Prod.snd ⁻¹' tsupport (⇑σ.val) :=
      closure_minimal (fun _ hx ↦ subset_closure hx)
        ((isClosed_tsupport _).preimage continuous_snd)
    exact fun x hx ↦ h x.1 x.2 (σ.tsupport_subset (hs hx))
  · exact fun x hx ↦ σ.eq_one x.2 fun i ↦ (form_apply Y ι i x).symm.trans (hx i)

/-- In finite dimensions positive-degree exactness holds on every open set. -/
theorem exactAt_succ_on [FiniteDimensional ℝ Y] (n : ℕ) :
    (koszulComplex (equationsOn (form Y ι) U)).ExactAt (n + 1) :=
  Smooth.exactAt_succ_on _ U _ (form_axis Y ι) (form_axis_of_ne Y ι) n

include ρ in
/-- With a cutoff the kernel of zero-section evaluation is the coordinate ideal. -/
theorem range_eq_ker_on_of_cutoff :
    LinearMap.range (equationsOn (form Y ι) U) = RingHom.ker (evaluateOn Y ι U hU).toRingHom := by
  classical
  ext f
  rw [RingHom.mem_ker]
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  constructor
  · rintro ⟨w, rfl⟩
    rw [equationsOn_apply, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    ext y
    simp
  · intro hf
    let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
    let x := (exteriorPower.zeroEquiv A (ι → A)).symm f
    let l := (Finset.univ : Finset ι).toList
    refine ⟨exteriorPower.oneEquiv A (ι → A)
      (ρ.homotopy (axis Y ι) (form_axis Y ι) (form_axis_of_ne Y ι) 0 l x), ?_⟩
    rw [← zeroEquiv_koszulDifferential_zero,
      koszulDifferential_homotopy_zero Y ι U hU ρ l (by simp [l])]
    simp [x, hf]

variable [FiniteDimensional ℝ Y]

/-- On a neighbourhood in finite dimensions the coordinate ideal is precisely
the kernel of evaluation on the zero section. -/
theorem range_eq_ker_on :
    LinearMap.range (equationsOn (form Y ι) U) = RingHom.ker (evaluateOn Y ι U hU).toRingHom := by
  ext f
  rw [mem_range_equationsOn_iff _ U _ (form_axis Y ι) (form_axis_of_ne Y ι), RingHom.mem_ker,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  constructor
  · intro hf
    ext y
    rw [evaluateOn_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
    exact hf ⟨(y, 0), hU y⟩ fun _ ↦ by simp
  · intro hf x hx
    have he : x.val.2 = 0 := funext fun i ↦ (form_apply Y ι i x).symm.trans (hx i)
    have hzero : (⟨(x.val.1, 0), hU _⟩ : U) = x := Subtype.ext (Prod.ext rfl he.symm)
    have hy := congrArg (fun g : B ↦ g x.val.1) hf
    simpa only [evaluateOn_apply, hzero, ContMDiffMap.coe_zero, Pi.zero_apply] using hy

/-- The stationary algebra on the neighbourhood is the parameter algebra. -/
def quotientEquivOn : (A ⧸ LinearMap.range (equationsOn (form Y ι) U)) ≃ₐ[ℝ] B :=
  (Ideal.quotientEquivAlgOfEq ℝ (range_eq_ker_on Y ι U hU)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (evaluateOn_surjective Y ι U hU))

@[simp] theorem quotientEquivOn_mk (f : A) :
    quotientEquivOn Y ι U hU (Ideal.Quotient.mk _ f) = evaluateOn Y ι U hU f := by
  rw [quotientEquivOn]
  exact Ideal.quotientKerAlgEquivOfSurjective_mk (evaluateOn_surjective Y ι U hU) f

@[simp] theorem quotientEquivOn_symm_apply (g : B) :
    (quotientEquivOn Y ι U hU).symm g = Ideal.Quotient.mk _ (res (extend Y ι g)) := by
  apply (quotientEquivOn Y ι U hU).injective
  rw [AlgEquiv.apply_symm_apply, quotientEquivOn_mk, ContMDiffMap.restrictAlgHom_apply,
    evaluateOn_restrictTo_extend]

end TauCeti.koszulComplex.Smooth.Product
