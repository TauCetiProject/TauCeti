/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Instances.AddCircle.MobiusModule.Complex
import TauCeti.Topology.Instances.AddCircle.Coe
import TauCeti.Topology.Separation.Hausdorff

/-!
# Antiperiodic coordinates on the Möbius module

A continuous function on the real line changing sign under translation by one
is a section of the sign line on the circle. Its norm and the pointwise Hermitian
pairing of two sections descend to the circle. We use bounded continuous functions
so the module inherits the uniform norm, computable on any closed unit interval.

* `antiperiodicSections.mobiusEquiv` identifies the real module with
  `mobiusSections ℝ`, with inverse given by `mobiusSectionCoeff`.
  Thus real sections are finite projective.
* `antiperiodicSections.complexEquiv` is an isometric trivialization by the half-turn phase,
  making complex sections finite free.
* `antiperiodicSections.complexifyEquiv` transports `mobiusSectionsComplexTrivializationEquiv`
  to the antiperiodic model and acts by pointwise multiplication on pure tensors.

See C. A. Weibel, *The K-book*, Chapter I, (4.9.1) for the Möbius line.
-/

public section

noncomputable section

open scoped BoundedContinuousFunction
open Real

namespace TauCeti

local notation "𝕋" => AddCircle (1 : ℝ)

variable (𝕜 : Type*) [SeminormedRing 𝕜]

/-- Continuous coefficients changing sign after one turn of the circle. -/
def antiperiodicSections : Submodule 𝕜 (ℝ →ᵇ 𝕜) where
  carrier := {f | Function.Antiperiodic f 1}
  zero_mem' := fun t ↦ by simp
  add_mem' {f g} hf hg t := by
    simp only [add_apply, hf t, hg t, neg_add]
  smul_mem' a _ hf := Function.Antiperiodic.smul hf a

variable {𝕜}

@[simp]
theorem mem_antiperiodicSections_iff {f : ℝ →ᵇ 𝕜} :
    f ∈ antiperiodicSections 𝕜 ↔ Function.Antiperiodic f 1 :=
  (Iff.rfl)

namespace antiperiodicSections

/-- Bundle any continuous antiperiodic function, with boundedness automatic. -/
def ofFun (f : ℝ → 𝕜) (h : Continuous f ∧ Function.Antiperiodic f 1) :
    antiperiodicSections 𝕜 :=
  ⟨⟨⟨f, h.1⟩, Metric.isBounded_range_iff.mp
    (h.2.periodic_two_mul.isBounded_of_continuous (by norm_num) h.1)⟩,
    mem_antiperiodicSections_iff.mpr h.2⟩

@[simp]
theorem ofFun_apply (f : ℝ → 𝕜) (h : Continuous f ∧ Function.Antiperiodic f 1) (t : ℝ) :
    (ofFun f h).val t = f t :=
  (rfl)

/-- Translation through one turn acts by negation. -/
theorem antiperiodic (v : antiperiodicSections 𝕜) : Function.Antiperiodic v.val 1 :=
  mem_antiperiodicSections_iff.mp v.property

@[simp]
theorem apply_add_one (v : antiperiodicSections 𝕜) (t : ℝ) : v.val (t + 1) = -v.val t :=
  antiperiodic v t

/-- The antiperiodicity condition is closed under uniform limits. -/
theorem isClosed (𝕜 : Type*) [NormedRing 𝕜] :
    IsClosed (antiperiodicSections 𝕜 : Set (ℝ →ᵇ 𝕜)) := by
  exact isClosed_forall_eq (f := fun t (v : ℝ →ᵇ 𝕜) ↦ v (t + 1))
    (g := fun t v ↦ -v t) (fun _ ↦ continuous_eval_const _)
    (fun _ ↦ (continuous_eval_const _).neg)

instance {𝕜 : Type*} [NormedRing 𝕜] [CompleteSpace 𝕜] : CompleteSpace (antiperiodicSections 𝕜) :=
  (isClosed 𝕜).completeSpace_coe

/-- The uniform norm can be computed on any closed interval of length one. -/
theorem norm_eq_sSup (v : antiperiodicSections 𝕜) (a : ℝ) :
    ‖v‖ = sSup ((fun t ↦ ‖v.val t‖) '' Set.Icc a (a + 1)) := by
  have hp : Function.Periodic (fun t ↦ ‖v.val t‖) 1 := fun t ↦ by simp
  rw [← Submodule.norm_coe, hp.image_Icc zero_lt_one, sSup_range]
  exact BoundedContinuousFunction.norm_eq_iSup_norm v.val

/-- Circle functions act by pointwise multiplication after pullback to the real line. -/
instance : SMul C(𝕋, 𝕜) (antiperiodicSections 𝕜) where
  smul g v := ofFun (fun t ↦ g t * v.val t)
    ⟨by exact (AddCircle.continuous_comp_coe g).mul v.val.continuous, fun t ↦ by simp⟩

@[simp]
theorem smul_apply (g : C(𝕋, 𝕜)) (v : antiperiodicSections 𝕜) (t : ℝ) :
    (g • v).val t = g t * v.val t :=
  (rfl)

instance : Module C(𝕋, 𝕜) (antiperiodicSections 𝕜) :=
  Module.ofMinimalAxioms
    (fun g v w ↦ by ext t; simp [mul_add])
    (fun f g v ↦ by ext t; simp [add_mul])
    (fun f g v ↦ by ext t; simp [mul_assoc])
    (fun v ↦ by ext t; simp)

/-- The Hermitian pairing of `v` and `w` is the continuous function on the circle with value
`star (v.val t) * w.val t` at the class of `t`. It conjugates the first argument. -/
def pairing [StarRing 𝕜] [ContinuousStar 𝕜] (v w : antiperiodicSections 𝕜) : C(𝕋, 𝕜) :=
  let f := fun t ↦ star (v.val t) * w.val t
  have hp : Function.Periodic f 1 := fun t ↦ by simp [f]
  ⟨hp.lift, continuous_coinduced_dom.mpr (v.val.continuous.star.mul w.val.continuous)⟩

@[simp]
theorem pairing_apply [StarRing 𝕜] [ContinuousStar 𝕜] (v w : antiperiodicSections 𝕜) (t : ℝ) :
    pairing v w t = star (v.val t) * w.val t :=
  (rfl)

section
variable [StarRing 𝕜] [ContinuousStar 𝕜]

theorem pairing_add_left (u v w : antiperiodicSections 𝕜) :
    pairing (u + v) w = pairing u w + pairing v w := by
  apply AddCircle.continuousMap_ext_coe
  intro t
  simp [add_mul]

theorem pairing_add_right (u v w : antiperiodicSections 𝕜) :
    pairing u (v + w) = pairing u v + pairing u w := by
  apply AddCircle.continuousMap_ext_coe
  intro t
  simp [mul_add]

@[simp]
theorem star_pairing (v w : antiperiodicSections 𝕜) :
    star (pairing v w) = pairing w v := by
  apply AddCircle.continuousMap_ext_coe
  intro t
  simp [star_mul]

end

section
variable {A : Type*} [SeminormedCommRing A] [StarRing A] [ContinuousStar A]

theorem pairing_smul_left (g : C(𝕋, A)) (v w : antiperiodicSections A) :
    pairing (g • v) w = star g * pairing v w := by
  apply AddCircle.continuousMap_ext_coe
  intro t
  simp [star_mul, mul_assoc, mul_left_comm]

theorem pairing_smul_right (g : C(𝕋, A)) (v w : antiperiodicSections A) :
    pairing v (g • w) = g * pairing v w := by
  apply AddCircle.continuousMap_ext_coe
  intro t
  simp [mul_left_comm]

end

local notation "R" => C(𝕋, ℝ)

private def toSection (v : antiperiodicSections ℝ) : mobiusSections ℝ :=
  let c := ofFun (fun t ↦ cos (π * t)) ⟨by fun_prop, fun t ↦ by simp [mul_add]⟩
  let s := ofFun (fun t ↦ sin (π * t)) ⟨by fun_prop, fun t ↦ by simp [mul_add]⟩
  ⟨![pairing c v, pairing s v], mem_mobiusSections_iff.mpr fun t ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pairing_apply, c, s, ofFun_apply,
      star_trivial, smul_eq_mul, mul_assoc (2 : ℝ) π t, cos_two_mul, sin_two_mul]
    have h := cos_sq_add_sin_sq (π * t)
    constructor
    · linear_combination 2 * cos (π * t) * v.val t * h
    · ring⟩

private theorem toSection_apply (v : antiperiodicSections ℝ) (i : Fin 2) (t : ℝ) :
    (toSection v).val i t = ![cos (π * t), sin (π * t)] i * v.val t := by
  fin_cases i <;> simp [toSection]

/-- Continuous real antiperiodic functions identify with the projection model of
the Möbius module by multiplying by the rotating unit vector. -/
def mobiusEquiv : antiperiodicSections ℝ ≃ₗ[R] mobiusSections ℝ where
  toFun := toSection
  invFun w := ofFun (mobiusSectionCoeff w.val)
    ⟨continuous_mobiusSectionCoeff _, antiperiodic_mobiusSectionCoeff _⟩
  map_add' v w := by
    refine Subtype.ext (funext fun i ↦ AddCircle.continuousMap_ext_coe fun t ↦ ?_)
    simp [toSection_apply, mul_add]
  map_smul' g v := by
    refine Subtype.ext (funext fun i ↦ AddCircle.continuousMap_ext_coe fun t ↦ ?_)
    simp [toSection_apply, mul_left_comm]
  left_inv v := by
    ext t
    simp only [ofFun_apply, mobiusSectionCoeff_apply, toSection_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination v.val t * cos_sq_add_sin_sq (π * t)
  right_inv w := by
    refine Subtype.ext (funext fun i ↦ AddCircle.continuousMap_ext_coe fun t ↦ ?_)
    obtain ⟨h₀, h₁⟩ := apply_eq_mobiusSectionCoeff_mul w.property t
    rw [toSection_apply, ofFun_apply, mul_comm]
    fin_cases i
    · exact h₀.symm
    · exact h₁.symm

instance : Module.Finite R (antiperiodicSections ℝ) :=
  Module.Finite.equiv mobiusEquiv.symm

instance : Module.Projective R (antiperiodicSections ℝ) :=
  Module.Projective.of_equiv mobiusEquiv.symm

@[simp]
theorem mobiusEquiv_apply (v : antiperiodicSections ℝ) (i : Fin 2) (t : ℝ) :
    (mobiusEquiv v).val i t = ![cos (π * t), sin (π * t)] i * v.val t :=
  toSection_apply v i t

@[simp]
theorem mobiusEquiv_symm_apply (w : mobiusSections ℝ) (t : ℝ) :
    (mobiusEquiv.symm w).val t = mobiusSectionCoeff w.val t :=
  (rfl)

/-- The descended pairing is the pointwise Euclidean product of the two sections. -/
theorem pairing_eq_dotProduct (v w : antiperiodicSections ℝ) :
    pairing v w = (mobiusEquiv v).val ⬝ᵥ (mobiusEquiv w).val := by
  refine AddCircle.continuousMap_ext_coe fun t ↦ ?_
  simp only [pairing_apply, star_trivial, dotProduct, Fin.sum_univ_two, add_apply, mul_apply,
    mobiusEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination -v.val t * w.val t * cos_sq_add_sin_sq (π * t)

local notation "S" => C(𝕋, ℂ)

/-- The unit antiperiodic phase which trivializes the complex line. -/
def phase : antiperiodicSections ℂ :=
  ofFun (fun t ↦ Complex.exp (↑(π * t) * Complex.I)) ⟨by fun_prop,
    fun t ↦ by
      simp only [mul_add, mul_one, Complex.ofReal_add, add_mul]
      exact Complex.exp_antiperiodic _⟩

@[simp]
theorem phase_apply (t : ℝ) : phase.val t = Complex.exp (↑(π * t) * Complex.I) :=
  (rfl)

private theorem phase_mul_star (t : ℝ) : phase.val t * star (phase.val t) = 1 := by
  rw [phase_apply, Complex.star_def, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
  simp

/-- Complex antiperiodic functions form a free line with unit frame
`t ↦ exp (π t i)`. Its coordinate map is pairing against the frame. -/
def complexEquiv : S ≃ₗᵢ[S] antiperiodicSections ℂ where
  toFun g := g • phase
  invFun v := pairing phase v
  map_add' g h := add_smul g h phase
  map_smul' g h := mul_smul g h phase
  left_inv g := by
    refine AddCircle.continuousMap_ext_coe fun t ↦ ?_
    rw [pairing_apply, smul_apply, mul_comm, mul_assoc, phase_mul_star, mul_one]
  right_inv v := by
    ext t
    rw [smul_apply, pairing_apply, mul_comm, ← mul_assoc, phase_mul_star, one_mul]
  norm_map' g := by
    have h (t : ℝ) : ‖(g • phase).val t‖ = ‖g (t : 𝕋)‖ := by
      rw [smul_apply, phase_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [← Submodule.norm_coe]
    rw [BoundedContinuousFunction.norm_eq_iSup_norm, ContinuousMap.norm_eq_iSup_norm]
    exact Function.Surjective.iSup_congr _ QuotientAddGroup.mk_surjective fun t ↦ (h t).symm

instance : Module.Finite S (antiperiodicSections ℂ) :=
  Module.Finite.equiv complexEquiv.toLinearEquiv

instance : Module.Free S (antiperiodicSections ℂ) :=
  Module.Free.of_equiv complexEquiv.toLinearEquiv

@[simp]
theorem complexEquiv_apply (g : S) (t : ℝ) :
    (complexEquiv g).val t = g t * Complex.exp (↑(π * t) * Complex.I) := by
  rw [← phase_apply]
  exact smul_apply g phase t

/-- The inverse takes the Hermitian product with the unit frame. -/
theorem complexEquiv_symm_apply (v : antiperiodicSections ℂ) :
    complexEquiv.symm v = pairing phase v :=
  (rfl)

@[simp]
theorem complexEquiv_symm_apply_mk (v : antiperiodicSections ℂ) (t : ℝ) :
    complexEquiv.symm v t = star (phase.val t) * v.val t := by
  rw [complexEquiv_symm_apply, pairing_apply]

local notation "ι" => RingHom.compLeftContinuous 𝕋 (algebraMap ℝ ℂ) Complex.continuous_ofReal

/-- Extension along pointwise real inclusion gives exactly the complex antiperiodic
functions. The comparison uses the real projection model and the complex unit frame. -/
def complexifyEquiv :
    BalancedExtension ι (antiperiodicSections ℝ) ≃ₗ[S] antiperiodicSections ℂ :=
  (BalancedExtension.congr ι mobiusEquiv).trans
    (mobiusSectionsComplexTrivializationEquiv.trans complexEquiv.toLinearEquiv)

/-- On pure tensors scalar extension multiplies the coefficient by the pulled-back scalar. -/
@[simp]
theorem complexifyEquiv_tmul (g : S) (v : antiperiodicSections ℝ) (t : ℝ) :
    (complexifyEquiv (BalancedExtension.tmul ι g v)).val t = g t * ↑(v.val t) := by
  simp only [complexifyEquiv, LinearEquiv.trans_apply, BalancedExtension.congr_tmul,
    mobiusSectionsComplexTrivializationEquiv_tmul, LinearIsometryEquiv.coe_toLinearEquiv,
    complexEquiv_apply]
  calc
    _ = g t * ↑(v.val t) * (star mobiusComplexFrame ⬝ᵥ mobiusComplexFrame) t := by
      simp only [dotProduct, Fin.sum_univ_two, add_apply, mul_apply,
        RingHom.compLeftContinuous_apply_apply, Complex.coe_algebraMap, mobiusEquiv_apply,
        Complex.ofReal_mul, mobiusComplexFrame_apply_mk]
      ring
    _ = _ := by rw [star_mobiusComplexFrame_dotProduct_self, one_apply, mul_one]

/-- The inverse pairs `v` with the phase and undoes the trivialization of the complexified
projection module. It then applies `mobiusEquiv.symm` under scalar extension to obtain an
element of `BalancedExtension ι (antiperiodicSections ℝ)`. -/
theorem complexifyEquiv_symm_apply (v : antiperiodicSections ℂ) :
    complexifyEquiv.symm v = BalancedExtension.congr ι mobiusEquiv.symm
      (mobiusSectionsComplexTrivializationEquiv.symm (pairing phase v)) := by
  rw [← complexEquiv_symm_apply, ← BalancedExtension.congr_symm]
  simp only [complexifyEquiv, LinearEquiv.symm_trans_apply,
    LinearIsometryEquiv.coe_symm_toLinearEquiv]

end antiperiodicSections

end TauCeti
