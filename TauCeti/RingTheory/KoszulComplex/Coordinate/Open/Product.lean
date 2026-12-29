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
The homotopy is linear over smooth parameter functions and, given a cutoff,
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

@[simp] theorem evaluateOn_restrict_extend (g : B) :
    evaluateOn Y ι U hU ((extend Y ι g).restrict U) = g := by
  ext y
  simp

/-- Every smooth parameter function is the zero-section value of a smooth function on U. -/
theorem evaluateOn_surjective : Function.Surjective (evaluateOn Y ι U hU) :=
  fun g ↦ ⟨_, evaluateOn_restrict_extend Y ι U hU g⟩

variable (ρ : Cutoff (form Y ι) U)

local notation "extρ" => ContMDiffMap.cutoffExtendAddHom ρ.val ρ.tsupport_subset

/-- Cutoff extension preserves evaluation on the zero section. -/
theorem evaluate_cutoffExtendAddHom (f : A) :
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

/-- For a list containing every index, the differential of the homotopy in degree
zero is the input minus the restriction of the constant extension of its zero-section
value. Hence the remainder is independent of the cutoff and the substitution order. -/
theorem koszulDifferential_homotopy_zero (l : List ι) (hl : ∀ i, i ∈ l) (x : ⋀[A]^0 (ι → A)) :
    exteriorPower.zeroEquiv A (ι → A)
      (koszulDifferential (equationsOn (form Y ι) U) 0 (H 0 l x)) =
    exteriorPower.zeroEquiv A (ι → A) x -
      res (extend Y ι (evaluateOn Y ι U hU (exteriorPower.zeroEquiv A (ι → A) x))) := by
  rw [Cutoff.koszulDifferential_homotopy_zero, restrictList_eq Y ι l hl,
    evaluate_cutoffExtendAddHom Y ι U hU]

end Contraction

/-- A neighbourhood containing a fixed open tube about the zero section admits a
cutoff for any normed parameter space. The tube need not be star-shaped. -/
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

/-- Positive-degree exactness on a Lindelöf open subset of a product with smooth bumps. -/
theorem exactAt_succ_on [HasContDiffBump (Y × (ι → ℝ))] [LindelofSpace U] (n : ℕ) :
    (koszulComplex (equationsOn (form Y ι) U)).ExactAt (n + 1) :=
  Smooth.exactAt_succ_on _ U _ (form_axis Y ι) (form_axis_of_ne Y ι) n

include ρ in
/-- With a cutoff the kernel of zero-section evaluation is the coordinate ideal. -/
theorem range_eq_ker_on_of_cutoff :
    LinearMap.range (equationsOn (form Y ι) U) = RingHom.ker (evaluateOn Y ι U hU).toRingHom := by
  ext f
  rw [mem_range_equationsOn_iff_of_cutoff _ U _ (form_axis Y ι) (form_axis_of_ne Y ι) ρ,
    RingHom.mem_ker,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  constructor
  · intro hf
    ext y
    rw [evaluateOn_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
    exact hf ⟨(y, 0), hU y⟩ fun _ ↦ by simp
  · intro hf x hx
    have he := (forall_form_eq_zero_iff Y ι x).mp hx
    have hzero : (⟨(x.val.1, 0), hU _⟩ : U) = x := Subtype.ext (Prod.ext rfl he.symm)
    have hy := congrArg (fun g : B ↦ g x.val.1) hf
    simpa only [evaluateOn_apply, hzero, ContMDiffMap.coe_zero, Pi.zero_apply] using hy

/-- With smooth bumps and a countable subcover, the coordinate ideal on a neighbourhood
of the zero section is the kernel of evaluation on that section. -/
theorem range_eq_ker_on [HasContDiffBump E] [LindelofSpace E] :
    LinearMap.range (equationsOn (form Y ι) U) = RingHom.ker (evaluateOn Y ι U hU).toRingHom := by
  obtain ⟨σ⟩ := nonempty_cutoff (form Y ι) U (by
    intro x hx
    have he := (forall_form_eq_zero_iff Y ι x).mp hx
    change (x.1, x.2) ∈ U
    rw [he]
    exact hU x.1)
  exact range_eq_ker_on_of_cutoff Y ι U hU σ

variable (hρ : Nonempty (Cutoff (form Y ι) U))

/-- With a cutoff, the stationary algebra on the neighbourhood is the parameter algebra. -/
def quotientEquivOn : (A ⧸ LinearMap.range (equationsOn (form Y ι) U)) ≃ₐ[ℝ] B :=
  (Ideal.quotientEquivAlgOfEq ℝ (range_eq_ker_on_of_cutoff Y ι U hU hρ.some)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (evaluateOn_surjective Y ι U hU))

@[simp] theorem quotientEquivOn_mk (f : A) :
    quotientEquivOn Y ι U hU hρ (Ideal.Quotient.mk _ f) = evaluateOn Y ι U hU f := by
  rw [quotientEquivOn]
  exact Ideal.quotientKerAlgEquivOfSurjective_mk (evaluateOn_surjective Y ι U hU) f

@[simp] theorem quotientEquivOn_symm_apply (g : B) :
    (quotientEquivOn Y ι U hU hρ).symm g = Ideal.Quotient.mk _ (res (extend Y ι g)) := by
  apply (quotientEquivOn Y ι U hU hρ).injective
  rw [AlgEquiv.apply_symm_apply, quotientEquivOn_mk, ContMDiffMap.restrictAlgHom_apply,
    evaluateOn_restrict_extend]

end TauCeti.koszulComplex.Smooth.Product
