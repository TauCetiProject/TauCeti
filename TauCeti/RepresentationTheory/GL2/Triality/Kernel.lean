/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Mirabolic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.RepresentationTheory.Smooth.CompactSupport

import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.Topology.Algebra.AddChar
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# The triality kernel: its outer actions and its middle mirabolic action

Let `F` be a nonarchimedean local field, `G = GL₂(F)` and `e` a continuous additive character of
`F`. Dor's triality kernel is the space `Y = S(M₂(F) × Fˣ)` of locally constant compactly supported
complex functions `Ψ(m, y)` of a matrix `m` and a unit `y`, with three commuting actions of `G`.
This file constructs the space, its two outer actions, the action of the mirabolic subgroup of the
middle copy of `G`, and the transpose symmetry, with the commutation relations between them.

* The **outer actions** form one representation of `G × G`:
  `(g₁, g₃) · Ψ (m, y) = Ψ (g₁⁻¹ m g₃⁻ᵀ, y det (g₁ g₃))`. It is the translation representation of
  `TauCeti.compactlySupportedRep` for the action `(m, y) ↦ (g₁ m g₃ᵀ, y det (g₁ g₃)⁻¹)` of `G × G`
  on `M₂(F) × Fˣ`, so it is smooth. It is defined over every commutative topological ring.
* The **middle mirabolic action** of `P = {!![a, b; 0, 1]}` is
  `!![a, b; 0, 1] · Ψ (m, y) = |a| e (b y det m) Ψ (m, a y)`, for the normalized absolute value
  `|·|` of `F`. It is a smooth representation of `P`: on the compact support of `Ψ` the phase
  `e (b y det m)` is trivial for `b` near `0`, and `|a| = 1` for `a` near `1`.
* The **transpose** `Ψ ↦ Ψ (mᵀ, y)` is the operator of the transposition `(1 3)` of the three
  copies of `G`. It is an involution, it exchanges the two outer actions, and it commutes with the
  middle mirabolic action.

The outer and middle mirabolic actions commute, since the phase `e (b y det m)` only sees
`y det m`, which the outer actions preserve.

The remaining structure of the kernel, the action of the middle Weyl element by the negative
Fourier transform for the determinant pairing `Matrix.detFinTwoBilin` and the permutation action of
the whole symmetric group, comes from the Weil representation and is not constructed here.

## Main definitions

* `TauCeti.GL2Triality.KernelSpace R`: the space `S(M₂(R) × Rˣ)` of locally constant compactly
  supported complex functions.
* `TauCeti.GL2Triality.outerRep R`: the representation of `GL₂(R) × GL₂(R)` by the outer actions.
* `TauCeti.GL2Triality.mirabolicRep e`: the representation of the mirabolic subgroup
  `TauCeti.GL2Mirabolic F` by the middle action.
* `TauCeti.GL2Triality.kernelTranspose R`: the transpose symmetry, as a linear equivalence.

## Main results

* `TauCeti.GL2Triality.outerRep_apply_apply`: the formula for the outer actions.
* `TauCeti.GL2Triality.mirabolicRep_apply_apply`: the formula for the middle mirabolic action.
* `TauCeti.GL2Triality.isSmooth_outerRep`, `TauCeti.GL2Triality.isSmooth_mirabolicRep`: both
  representations are smooth.
* `TauCeti.GL2Triality.mirabolicRep_upperRightHom_apply_apply`,
  `TauCeti.GL2Triality.mirabolicRep_mk_apply_apply`: the middle unipotent `!![1, b; 0, 1]` acts by
  the phase `e (b y det m)`, and the middle diagonal element `!![a, 0; 0, 1]` by
  `Ψ ↦ |a| Ψ (m, a y)`.
* `TauCeti.GL2Triality.commute_outerRep_mirabolicRep`: the outer and middle mirabolic actions
  commute.
* `TauCeti.GL2Triality.kernelTranspose_outerRep_apply`: the transpose exchanges the two outer
  actions.
* `TauCeti.GL2Triality.kernelTranspose_mirabolicRep_apply`: the transpose commutes with the middle
  mirabolic action.

## References

* Gal Dor, *Exotic Monoidal Structures and Abstractly Automorphic Representations for GL(2)*,
  Forum of Mathematics, Pi 11 (2023), e20, Construction 2.13 and Examples 2.14–2.15.
-/

public section

noncomputable section

namespace TauCeti.GL2Triality

open Matrix Function Topology Filter

section Ring

variable (R : Type*) [CommRing R] [TopologicalSpace R]

/-- The space `S(M₂(R) × Rˣ)` of locally constant compactly supported complex functions `Ψ(m, y)`
of a two-by-two matrix `m` and a unit `y`. For a nonarchimedean local field this is the underlying
space of Dor's triality kernel. -/
abbrev KernelSpace : Type _ :=
  LocallyConstant.compactlySupported ℂ (Matrix (Fin 2) (Fin 2) R × Rˣ) ℂ

/-! ### The transpose symmetry -/

/-- The homeomorphism `(m, y) ↦ (mᵀ, y)` of `M₂(R) × Rˣ`. -/
private def transposeHomeomorph :
    (Matrix (Fin 2) (Fin 2) R × Rˣ) ≃ₜ (Matrix (Fin 2) (Fin 2) R × Rˣ) where
  toFun x := (x.1ᵀ, x.2)
  invFun x := (x.1ᵀ, x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_fst.matrix_transpose.prodMk continuous_snd
  continuous_invFun := continuous_fst.matrix_transpose.prodMk continuous_snd

/-- The **transpose symmetry** `Ψ (m, y) ↦ Ψ (mᵀ, y)` of the triality kernel, the operator of the
transposition `(1 3)` of the three copies of `GL₂`. It is its own inverse
(`kernelTranspose_symm`). -/
def kernelTranspose : KernelSpace R ≃ₗ[ℂ] KernelSpace R :=
  LocallyConstant.compactlySupported.comapHomeomorph ℂ ℂ (transposeHomeomorph R)

variable {R}

/-- The transpose symmetry: `Ψ (m, y) ↦ Ψ (mᵀ, y)`. -/
@[simp]
theorem kernelTranspose_apply_apply (Ψ : KernelSpace R) (m : Matrix (Fin 2) (Fin 2) R) (y : Rˣ) :
    (kernelTranspose R Ψ : LocallyConstant _ ℂ) (m, y) = (Ψ : LocallyConstant _ ℂ) (mᵀ, y) := by
  rw [kernelTranspose, LocallyConstant.compactlySupported.comapHomeomorph_apply]
  rfl

/-- Applying the transpose symmetry twice gives back the function. -/
@[simp]
theorem kernelTranspose_kernelTranspose (Ψ : KernelSpace R) :
    kernelTranspose R (kernelTranspose R Ψ) = Ψ :=
  LocallyConstant.compactlySupported.ext fun ⟨m, y⟩ ↦ by
    simp only [kernelTranspose_apply_apply, Matrix.transpose_transpose]

variable (R) in
/-- The transpose symmetry is an involution. -/
@[simp]
theorem kernelTranspose_symm : (kernelTranspose R).symm = kernelTranspose R :=
  LinearEquiv.ext fun Ψ ↦
    (kernelTranspose R).symm_apply_eq.2 (kernelTranspose_kernelTranspose Ψ).symm

variable (R) [IsTopologicalRing R]

/-! ### The outer actions -/

/-- The map `(g₁, g₃), (m, y) ↦ (g₁ m g₃ᵀ, y det (g₁ g₃)⁻¹)`. -/
private def outerSMul (g : GL (Fin 2) R × GL (Fin 2) R) (x : Matrix (Fin 2) (Fin 2) R × Rˣ) :
    Matrix (Fin 2) (Fin 2) R × Rˣ :=
  ((g.1 : Matrix (Fin 2) (Fin 2) R) * x.1 * (g.2 : Matrix (Fin 2) (Fin 2) R)ᵀ,
    x.2 * (GeneralLinearGroup.det g.1 * GeneralLinearGroup.det g.2)⁻¹)

/-- The action `(g₁, g₃) • (m, y) = (g₁ m g₃ᵀ, y det (g₁ g₃)⁻¹)` of `GL₂(R) × GL₂(R)` on
`M₂(R) × Rˣ`, through which the outer actions of the triality kernel are translations. -/
@[instance_reducible]
private def outerMulAction :
    MulAction (GL (Fin 2) R × GL (Fin 2) R) (Matrix (Fin 2) (Fin 2) R × Rˣ) where
  smul := outerSMul R
  one_smul x := by
    change outerSMul R 1 x = x
    ext : 1 <;> simp [outerSMul]
  mul_smul g h x := by
    change outerSMul R (g * h) x = outerSMul R g (outerSMul R h x)
    ext : 1
    · simp [outerSMul, Matrix.mul_assoc]
    · simp only [outerSMul, Prod.fst_mul, Prod.snd_mul, map_mul, mul_inv]
      ac_rfl

private theorem continuousSMul_outerMulAction :
    @ContinuousSMul _ _ (outerMulAction R).toSMul _ _ := by
  let := outerMulAction R
  refine ⟨Continuous.prodMk ?_ ?_⟩
  · exact ((Units.continuous_val.comp (continuous_fst.comp continuous_fst)).matrix_mul
      (continuous_fst.comp continuous_snd)).matrix_mul
      (Units.continuous_val.comp (continuous_snd.comp continuous_fst)).matrix_transpose
  · exact (continuous_snd.comp continuous_snd).mul
      ((GeneralLinearGroup.continuous_det.comp (continuous_fst.comp continuous_fst)).mul
        (GeneralLinearGroup.continuous_det.comp (continuous_snd.comp continuous_fst))).inv

/-- The **outer actions** of the triality kernel, as one representation of `GL₂(R) × GL₂(R)`:
`(g₁, g₃) · Ψ (m, y) = Ψ (g₁⁻¹ m g₃⁻ᵀ, y det (g₁ g₃))` (`outerRep_apply_apply`). -/
def outerRep : Representation ℂ (GL (Fin 2) R × GL (Fin 2) R) (KernelSpace R) :=
  letI := outerMulAction R
  letI := continuousSMul_outerMulAction R
  compactlySupportedRep ℂ _ _ ℂ

variable {R}

/-- The outer actions: `(g₁, g₃) · Ψ (m, y) = Ψ (g₁⁻¹ m g₃⁻ᵀ, y det (g₁ g₃))`. -/
@[simp]
theorem outerRep_apply_apply (g : GL (Fin 2) R × GL (Fin 2) R) (Ψ : KernelSpace R)
    (m : Matrix (Fin 2) (Fin 2) R) (y : Rˣ) :
    (outerRep R g Ψ : LocallyConstant _ ℂ) (m, y) =
      (Ψ : LocallyConstant _ ℂ)
        (((g.1⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * m *
          ((g.2⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ,
          y * (GeneralLinearGroup.det g.1 * GeneralLinearGroup.det g.2)) := by
  let := outerMulAction R
  let := continuousSMul_outerMulAction R
  refine (compactlySupportedRep_apply_coe g Ψ (m, y)).trans (congrArg _ ?_)
  change outerSMul R g⁻¹ (m, y) = _
  simp [outerSMul, mul_comm]

/-- The outer actions are smooth. -/
instance isSmooth_outerRep : (outerRep R).IsSmooth :=
  let := outerMulAction R
  let := continuousSMul_outerMulAction R
  isSmooth_compactlySupportedRep

/-! ### The transpose and the outer actions -/

/-- **The transpose exchanges the two outer actions**: conjugating the action of `(g₁, g₃)` by
the transpose gives the action of `(g₃, g₁)`. -/
theorem kernelTranspose_outerRep_apply (g : GL (Fin 2) R × GL (Fin 2) R) (Ψ : KernelSpace R) :
    kernelTranspose R (outerRep R g Ψ) = outerRep R g.swap (kernelTranspose R Ψ) :=
  LocallyConstant.compactlySupported.ext fun ⟨m, y⟩ ↦ by
    simp [Matrix.transpose_mul, Matrix.mul_assoc, mul_comm (GeneralLinearGroup.det g.1)]

end Ring

section Mirabolic

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (e : AddChar K Circle)

/-- The normalized absolute value of a unit, as a complex number. -/
private abbrev absUnit (a : Kˣ) : ℂ :=
  ((normalizedAbsoluteValue K (a : K) : ℚ≥0) : ℂ)

/-- The phase function `(m, y) ↦ |a| e (b y det m)` of the middle mirabolic action of
`!![a, b; 0, 1]`, as a locally constant function. -/
private def mirabolicPhase (he : Continuous e) (a : Kˣ) (b : K) :
    LocallyConstant (Matrix (Fin 2) (Fin 2) K × Kˣ) ℂ where
  toFun x := absUnit a * (e (b * x.2 * x.1.det) : ℂ)
  isLocallyConstant := by
    refine IsLocallyConstant.comp (f := fun x : Matrix (Fin 2) (Fin 2) K × Kˣ ↦
      e (b * x.2 * x.1.det)) ?_ (absUnit a * ((↑) : Circle → ℂ) ·)
    exact (AddChar.isLocallyConstant_of_setOf_eq_one_mem_nhds_zero
      (AddChar.setOf_eq_one_mem_nhds_zero he)).comp_continuous
      ((continuous_const.mul (Units.continuous_val.comp continuous_snd)).mul
        continuous_fst.matrix_det)

/-- The operator `Ψ ↦ |a| e (b y det m) Ψ (m, a y)` of the middle mirabolic element
`!![a, b; 0, 1]`, before the group structure is checked. -/
private def mirabolicOp (he : Continuous e) (a : Kˣ) (b : K) :
    KernelSpace K →ₗ[ℂ] KernelSpace K where
  toFun Ψ := LocallyConstant.compactlySupported.smulLocallyConstant
    (LocallyConstant.compactlySupported.comapHomeomorph ℂ ℂ
      ((Homeomorph.refl _).prodCongr (Homeomorph.mulLeft a)) Ψ) (mirabolicPhase e he a b)
  map_add' Ψ Φ := LocallyConstant.compactlySupported.ext fun x ↦ by
    simp [add_mul]
  map_smul' c Ψ := LocallyConstant.compactlySupported.ext fun x ↦ by
    simp [mul_assoc]

private theorem mirabolicOp_apply_apply (he : Continuous e) (a : Kˣ) (b : K) (Ψ : KernelSpace K)
    (m : Matrix (Fin 2) (Fin 2) K) (y : Kˣ) :
    (mirabolicOp e he a b Ψ : LocallyConstant _ ℂ) (m, y) =
      absUnit a * (e (b * y * m.det) : ℂ) * (Ψ : LocallyConstant _ ℂ) (m, a * y) := by
  simp [mirabolicOp, mirabolicPhase, mul_comm]

/-- The **middle mirabolic action** of the triality kernel: the element `!![a, b; 0, 1]` of the
mirabolic subgroup of the middle copy of `GL₂(K)` acts by `Ψ ↦ |a| e (b y det m) Ψ (m, a y)`
(`mirabolicRep_apply_apply`), for the normalized absolute value `|·|` of `K`. -/
def mirabolicRep (he : Continuous e) : Representation ℂ (GL2Mirabolic K) (KernelSpace K) where
  toFun p := mirabolicOp e he (GeneralLinearGroup.det (p : GL (Fin 2) K))
    (((p : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1)
  map_one' := LinearMap.ext fun Ψ ↦ LocallyConstant.compactlySupported.ext fun ⟨m, y⟩ ↦ by
    rw [mirabolicOp_apply_apply]
    simp [absUnit]
  map_mul' p q := LinearMap.ext fun Ψ ↦ LocallyConstant.compactlySupported.ext fun ⟨m, y⟩ ↦ by
    set a := GeneralLinearGroup.det (p : GL (Fin 2) K)
    set c := GeneralLinearGroup.det (q : GL (Fin 2) K)
    -- For `p = !![a, b; 0, 1]` and `q = !![c, d; 0, 1]`, `p q` has upper right entry `a d + b`.
    have h01 : ((((p * q : GL2Mirabolic K) : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1) =
        a * ((q : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1 +
          ((p : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1 := by
      rw [GeneralLinearGroup.val_det_apply, GL2Mirabolic.det_eq p.property]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [mul_apply_eq_comp, mirabolicOp_apply_apply, mirabolicOp_apply_apply,
      mirabolicOp_apply_apply, h01, Subgroup.coe_mul, map_mul]
    have hphase : e ((a * ((q : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1 +
          ((p : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1) * (y : K) * m.det) =
        e (((p : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1 * y * m.det) *
          e (((q : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1 * ((a * y : Kˣ) : K) * m.det) := by
      rw [← AddChar.map_add_eq_mul, Units.val_mul]
      ring_nf
    rw [hphase, Circle.coe_mul, absUnit, absUnit, absUnit, Units.val_mul, map_mul, NNRat.cast_mul,
      mul_comm a c, mul_assoc c]
    ring

/-- The middle mirabolic action: `!![a, b; 0, 1] · Ψ (m, y) = |a| e (b y det m) Ψ (m, a y)`, where
`a = det p` and `b` is the upper right entry of `p`. -/
@[simp]
theorem mirabolicRep_apply_apply (he : Continuous e) (p : GL2Mirabolic K) (Ψ : KernelSpace K)
    (m : Matrix (Fin 2) (Fin 2) K) (y : Kˣ) :
    (mirabolicRep e he p Ψ : LocallyConstant _ ℂ) (m, y) =
      ((normalizedAbsoluteValue K (GeneralLinearGroup.det (p : GL (Fin 2) K) : K) : ℚ≥0) : ℂ) *
        (e (((p : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1 * y * m.det) : ℂ) *
        (Ψ : LocallyConstant _ ℂ) (m, GeneralLinearGroup.det (p : GL (Fin 2) K) * y) :=
  mirabolicOp_apply_apply e he _ _ Ψ m y

/-- The middle upper unipotent `!![1, b; 0, 1]` acts by the phase `e (b y det m)`. At `m = 1` this
is the character `y ↦ e (b y)`, which is nontrivial for suitable `b`, while at `m = 0` it is
trivial. -/
theorem mirabolicRep_upperRightHom_apply_apply (he : Continuous e) (b : K) (Ψ : KernelSpace K)
    (m : Matrix (Fin 2) (Fin 2) K) (y : Kˣ) :
    (mirabolicRep e he ⟨GeneralLinearGroup.upperRightHom b, GL2Mirabolic.upperRightHom_mem K b⟩ Ψ :
        LocallyConstant _ ℂ) (m, y) =
      (e (b * y * m.det) : ℂ) * (Ψ : LocallyConstant _ ℂ) (m, y) := by
  have h : GeneralLinearGroup.det (GeneralLinearGroup.upperRightHom b) = 1 := by
    ext
    simp [GeneralLinearGroup.upperRightHom, det_fin_two]
  rw [mirabolicRep_apply_apply, h, one_mul]
  simp [GeneralLinearGroup.upperRightHom]

/-- The middle diagonal element `!![a, 0; 0, 1]` acts by `Ψ ↦ |a| Ψ (m, a y)`. -/
theorem mirabolicRep_mk_apply_apply (he : Continuous e) (a : Kˣ) (Ψ : KernelSpace K)
    (m : Matrix (Fin 2) (Fin 2) K) (y : Kˣ) :
    (mirabolicRep e he ⟨GL2Borel.mk a 1 0, (GL2Mirabolic.mk_mem_iff a 1 0).2 rfl⟩ Ψ :
        LocallyConstant _ ℂ) (m, y) =
      ((normalizedAbsoluteValue K (a : K) : ℚ≥0) : ℂ) * (Ψ : LocallyConstant _ ℂ) (m, a * y) := by
  have h : GeneralLinearGroup.det (GL2Borel.mk a 1 0) = a := by
    ext
    simp
  rw [mirabolicRep_apply_apply, h]
  simp [GL2Borel.coe_mk]

/-- The middle mirabolic action is smooth. -/
instance isSmooth_mirabolicRep (he : Continuous e) : (mirabolicRep e he).IsSmooth where
  isOpen_stabilizer Ψ := by
    -- `Ψ` is fixed by every `!![a, b; 0, 1]` near `1`, by the three conditions below.
    have hΨ := LocallyConstant.mem_compactlySupported.1 Ψ.property
    have hdet : Continuous fun p : GL2Mirabolic K ↦ GeneralLinearGroup.det (p : GL (Fin 2) K) :=
      GeneralLinearGroup.continuous_det.comp continuous_subtypeVal
    have hb : Continuous fun p : GL2Mirabolic K ↦
        ((p : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1 :=
      (Units.continuous_val.comp continuous_subtypeVal).matrix_elem 0 1
    -- Near `1`, the translation `(m, y) ↦ (m, a y)` fixes `Ψ`.
    have h₁ := eventually_forall_apply_act_eq_of_hasCompactSupport Ψ.val.isLocallyConstant hΨ
      (act := fun (x : Matrix (Fin 2) (Fin 2) K × Kˣ) (p : GL2Mirabolic K) ↦
        (x.1, GeneralLinearGroup.det (p : GL (Fin 2) K) * x.2))
      (continuous_fst.comp continuous_fst |>.prodMk <|
        (hdet.comp continuous_snd).mul (continuous_snd.comp continuous_fst))
      (fun x ↦ by simp) (fun x p ↦ by simp)
    -- Near `1`, the normalized valuation of `a` vanishes, so `|a| = 1`.
    have h₂ : ∀ᶠ p : GL2Mirabolic K in 𝓝 1,
        normalizedValuation K (GeneralLinearGroup.det (p : GL (Fin 2) K)) = 1 := by
      have h := ((continuous_normalizedValuation K).comp hdet).continuousAt (x := 1)
      simpa using h.eventually (isOpen_discrete {(1 : Multiplicative ℤ)} |>.mem_nhds (by simp))
    -- Near `1`, the phase `e (b y det m)` is trivial on the compact support of `Ψ`.
    have h₃ : ∀ᶠ p : GL2Mirabolic K in 𝓝 1, ∀ x ∈ tsupport Ψ.val,
        e (((p : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1 * x.2 * x.1.det) = 1 := by
      refine hΨ.isCompact.eventually_forall_of_forall_eventually fun x _ ↦ ?_
      have hc : Continuous fun z : GL2Mirabolic K × (Matrix (Fin 2) (Fin 2) K × Kˣ) ↦
          ((z.1 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1 * z.2.2 * z.2.1.det :=
        ((hb.comp continuous_fst).mul
          (Units.continuous_val.comp (continuous_snd.comp continuous_snd))).mul
          (continuous_fst.comp continuous_snd).matrix_det
      exact (hc.continuousAt (x := ((1 : GL2Mirabolic K), x))).preimage_mem_nhds (by
        simpa using AddChar.setOf_eq_one_mem_nhds_zero he)
    refine Subgroup.isOpen_of_mem_nhds _ ((h₁.and (h₂.and h₃)).mono fun p ⟨hp₁, hp₂, hp₃⟩ ↦ ?_)
    refine Representation.mem_stabilizer.2 <| LocallyConstant.compactlySupported.ext
      fun ⟨m, y⟩ ↦ ?_
    have hy := hp₁ (m, y)
    simp only [LocallyConstant.toFun_eq_coe] at hy
    rw [mirabolicRep_apply_apply, hy, normalizedAbsoluteValue_coe, hp₂]
    by_cases hx : (m, y) ∈ tsupport Ψ.val
    · simp [hp₃ _ hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **The outer and middle mirabolic actions commute.** The phase `e (b y det m)` only sees
`y det m`, which the outer actions preserve. -/
theorem commute_outerRep_mirabolicRep (he : Continuous e) (g : GL (Fin 2) K × GL (Fin 2) K)
    (p : GL2Mirabolic K) : Commute (outerRep K g) (mirabolicRep e he p) := by
  refine LinearMap.ext fun Ψ ↦ LocallyConstant.compactlySupported.ext fun ⟨m, y⟩ ↦ ?_
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, outerRep_apply_apply,
    mirabolicRep_apply_apply, det_mul, Units.val_mul, GeneralLinearGroup.val_det_apply,
    det_transpose]
  -- The outer actions multiply `y` by `det (g₁ g₃)` and `det m` by its inverse.
  have h₁ : ((g.1⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det *
      (g.1 : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    rw [← det_mul, Units.inv_mul, det_one]
  have h₂ : ((g.2⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det *
      (g.2 : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    rw [← det_mul, Units.inv_mul, det_one]
  have harg : ((p : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1 *
      (y * ((g.1 : Matrix (Fin 2) (Fin 2) K).det * (g.2 : Matrix (Fin 2) (Fin 2) K).det)) *
      (((g.1⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det * m.det *
        ((g.2⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det) =
      ((p : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1 * y * m.det := by
    linear_combination (((p : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1 * y * m.det *
      ((g.2⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det *
        (g.2 : Matrix (Fin 2) (Fin 2) K).det) * h₁ +
      (((p : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1 * y * m.det) * h₂
  rw [harg, mul_assoc (GeneralLinearGroup.det (p : GL (Fin 2) K)) y]

/-- **The transpose commutes with the middle mirabolic action**, since `det mᵀ = det m`. -/
theorem kernelTranspose_mirabolicRep_apply (he : Continuous e) (p : GL2Mirabolic K)
    (Ψ : KernelSpace K) :
    kernelTranspose K (mirabolicRep e he p Ψ) = mirabolicRep e he p (kernelTranspose K Ψ) :=
  LocallyConstant.compactlySupported.ext fun ⟨m, y⟩ ↦ by simp

end Mirabolic

end TauCeti.GL2Triality
