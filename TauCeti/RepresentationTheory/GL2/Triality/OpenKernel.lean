/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsOpenUnits
public import TauCeti.RepresentationTheory.GL2.Triality.Kernel
public import TauCeti.Topology.LocallyConstant.CompactSupport.OpenClosed

import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.RepresentationTheory.Smooth.CompactSupport.Units
import TauCeti.Topology.Algebra.Group.Shear
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.LocallyConstant.CompactSupport.Dirac

/-!
# The open triality kernel

Let `F` be a nonarchimedean local field, `G = GL₂(F)` and `Y = S(M₂(F) × Fˣ)` Dor's triality
kernel (`TauCeti.GL2Triality.KernelSpace`). Its **open part** is the space `Y° = S(G × Fˣ)` of
locally constant compactly supported functions `Φ(g, t)` of an invertible matrix `g` and a unit `t`,
embedded in `Y` by extension by zero in the coordinates `t = y det m`:

`ι Φ (m, y) = Φ (m, det m · y)` for invertible `m`, and `ι Φ (m, y) = 0` for singular `m`.

In these coordinates the actions of the kernel separate. The two outer actions
`Ψ(m, y) ↦ Ψ(g₁⁻¹ m g₃⁻ᵀ, y det (g₁ g₃))` preserve `y det m`, so on `Y°` they become the regular
bimodule action on the first variable, `Φ(g, t) ↦ Φ(g₁⁻¹ g g₃⁻ᵀ, t)`, and leave `t` alone. The
middle mirabolic element `!![a, b; 0, 1]`, acting by `Ψ(m, y) ↦ |a| e(b y det m) Ψ(m, a y)`, only
sees `t`: on `Y°` it is `Φ(g, t) ↦ |a| e(b t) Φ(g, a t)`. This is the form in which the open part
enters the spectral integral `Φ ↦ ∫_G β(g) Φ(g, t) dg` against a matrix coefficient `β` of a
generic representation.

The image of `ι` is the space of functions vanishing on the singular locus `{det m = 0}`, so it is
stable under the outer actions and the middle mirabolic action, and restriction to the singular
locus is a cokernel of `ι`. Over a local field the image is a proper subspace. It is not claimed
to be stable under the middle Weyl operator `TauCeti.GL2Triality.middleWeyl`, a Fourier transform
in `m`, which does not preserve vanishing on the singular locus.

## Main definitions

* `TauCeti.GL2Triality.OpenKernelSpace R`: the space `S(GL₂(R) × Rˣ)`.
* `TauCeti.GL2Triality.openKernelInclusion R`: extension by zero `Y° → Y` in the coordinates
  `t = y det m`.
* `TauCeti.GL2Triality.openOuterRep R`: the outer actions on `Y°`, by the regular bimodule action
  on the first variable.
* `TauCeti.GL2Triality.openMirabolicRep e`: the middle mirabolic action on `Y°`.
* `TauCeti.GL2Triality.singularLocus R`: the closed set of pairs `(m, y)` with `m` singular.

## Main results

* `TauCeti.GL2Triality.openKernelInclusion_apply_val`,
  `TauCeti.GL2Triality.openKernelInclusion_apply_of_not_isUnit`: the values of `ι Φ`.
* `TauCeti.GL2Triality.openKernelInclusion_injective`: extension by zero is injective.
* `TauCeti.GL2Triality.exact_openKernelInclusion_restrict`: the image of `ι` is the kernel of
  restriction to the singular locus, which is surjective
  (`LocallyConstant.compactlySupported.restrict_surjective`) for a locally compact totally
  disconnected ring.
* `TauCeti.GL2Triality.range_openKernelInclusion_ne_top`: over a nonarchimedean local field, `Y°`
  is a proper subspace of `Y`.
* `TauCeti.GL2Triality.openKernelInclusion_openOuterRep_apply`: `ι` intertwines the outer actions.
* `TauCeti.GL2Triality.openKernelInclusion_openMirabolicRep_apply`,
  `TauCeti.GL2Triality.openMirabolicRep_apply_apply`: `ι` intertwines the middle mirabolic
  actions; on `Y°` the element `!![a, b; 0, 1]` acts by `Φ(g, t) ↦ |a| e(b t) Φ(g, a t)`.
* `TauCeti.GL2Triality.commute_openOuterRep_openMirabolicRep`: the outer and middle mirabolic
  actions on `Y°` commute.

## References

* Gal Dor, *Exotic Monoidal Structures and Abstractly Automorphic Representations for GL(2)*,
  Forum of Mathematics, Pi 11 (2023), e20, §2.1, equations (2.1)–(2.2), p. 8.
-/

public section

noncomputable section

namespace TauCeti.GL2Triality

open Matrix Function LocallyConstant Topology

section Ring

variable {R : Type*} [CommRing R]

variable (R) in
/-- The **singular locus** `{(m, y) | m singular}` of `M₂(R) × Rˣ`, the complement of the support of
the open part of the triality kernel. -/
def singularLocus : Set (Matrix (Fin 2) (Fin 2) R × Rˣ) :=
  {x | ¬IsUnit x.1}

@[simp]
theorem mem_singularLocus {x : Matrix (Fin 2) (Fin 2) R × Rˣ} :
    x ∈ singularLocus R ↔ ¬IsUnit x.1 :=
  Iff.rfl

variable [TopologicalSpace R]

variable (R) in
/-- The space `S(GL₂(R) × Rˣ)` of locally constant compactly supported complex functions
`Φ(g, t)` of an invertible matrix `g` and a unit `t`. For a nonarchimedean local field this is the
open part of Dor's triality kernel, with `t = y det m` (`openKernelInclusion`). -/
abbrev OpenKernelSpace : Type _ :=
  LocallyConstant.compactlySupported ℂ (GL (Fin 2) R × Rˣ) ℂ

variable [IsTopologicalRing R]

variable (R) in
/-- The coordinates `(g, t) ↦ (g, det g⁻¹ t)` of the invertible locus, as a homeomorphism of
`GL₂(R) × Rˣ` with the units of the monoid `M₂(R) × Rˣ`. -/
private def openCoord : GL (Fin 2) R × Rˣ ≃ₜ (Matrix (Fin 2) (Fin 2) R × Rˣ)ˣ :=
  (prodSMulHomeomorph (fun g : GL (Fin 2) R ↦ (GeneralLinearGroup.det g)⁻¹)
    GeneralLinearGroup.continuous_det.inv).trans <|
    ((Homeomorph.refl _).prodCongr toUnits_homeomorph).trans
      (ContinuousMulEquiv.prodUnits _ _).toHomeomorph.symm

private theorem val_openCoord (g : GL (Fin 2) R) (t : Rˣ) :
    ((openCoord R (g, t) : (Matrix (Fin 2) (Fin 2) R × Rˣ)ˣ) : Matrix (Fin 2) (Fin 2) R × Rˣ) =
      ((g : Matrix (Fin 2) (Fin 2) R), (GeneralLinearGroup.det g)⁻¹ * t) := by
  ext
  · simp [openCoord, Homeomorph.prodUnits, MulEquiv.prodUnits]
  · simp [openCoord, Homeomorph.prodUnits, MulEquiv.prodUnits, toUnits_homeomorph]

/-! ### The outer actions on the open part -/

/-- The action `(g₁, g₃) • (g, t) = (g₁ g g₃ᵀ, t)` of `GL₂(R) × GL₂(R)` on `GL₂(R) × Rˣ`, through
which the outer actions of the open triality kernel are translations. -/
@[instance_reducible]
private def openOuterMulAction : MulAction (GL (Fin 2) R × GL (Fin 2) R) (GL (Fin 2) R × Rˣ) where
  smul g x := (g.1 * x.1 * (GeneralLinearGroup.transposeMulEquiv (Fin 2) g.2).unop, x.2)
  one_smul x := by
    -- `•` for the `smul` field being defined unfolds to the formula above by definition.
    change (1 * x.1 * (GeneralLinearGroup.transposeMulEquiv (Fin 2) 1).unop, x.2) = x
    simp
  mul_smul g h x := by
    -- `•` for the `smul` field being defined unfolds to the formula above by definition.
    change ((g * h).1 * x.1 * (GeneralLinearGroup.transposeMulEquiv (Fin 2) (g * h).2).unop, x.2) =
      (g.1 * (h.1 * x.1 * (GeneralLinearGroup.transposeMulEquiv (Fin 2) h.2).unop) *
        (GeneralLinearGroup.transposeMulEquiv (Fin 2) g.2).unop, x.2)
    simp [mul_assoc]

omit [TopologicalSpace R] [IsTopologicalRing R] in
/-- The defining formula `(g₁, g₃) • (g, t) = (g₁ g g₃ᵀ, t)` of `openOuterMulAction`. -/
private theorem openOuterMulAction_smul_def (g : GL (Fin 2) R × GL (Fin 2) R)
    (x : GL (Fin 2) R × Rˣ) :
    letI := openOuterMulAction (R := R)
    g • x = (g.1 * x.1 * (GeneralLinearGroup.transposeMulEquiv (Fin 2) g.2).unop, x.2) :=
  rfl

private theorem continuousSMul_openOuterMulAction :
    @ContinuousSMul _ _ (openOuterMulAction (R := R)).toSMul _ _ := by
  let := openOuterMulAction (R := R)
  exact ⟨((continuous_fst.comp continuous_fst).mul (continuous_fst.comp continuous_snd)).mul
    ((GeneralLinearGroup.continuous_unop_transposeMulEquiv (Fin 2)).comp
      (continuous_snd.comp continuous_fst)) |>.prodMk (continuous_snd.comp continuous_snd)⟩

variable (R) in
/-- The **outer actions on the open part** of the triality kernel, as one representation of
`GL₂(R) × GL₂(R)`: the regular bimodule action `(g₁, g₃) · Φ (g, t) = Φ (g₁⁻¹ g g₃⁻ᵀ, t)` on the
first variable (`openOuterRep_apply_apply`). -/
def openOuterRep : Representation ℂ (GL (Fin 2) R × GL (Fin 2) R) (OpenKernelSpace R) :=
  letI := openOuterMulAction (R := R)
  letI := continuousSMul_openOuterMulAction (R := R)
  compactlySupportedRep ℂ _ _ ℂ

/-- The outer actions on the open part: `(g₁, g₃) · Φ (g, t) = Φ (g₁⁻¹ g g₃⁻ᵀ, t)`. -/
@[simp]
theorem openOuterRep_apply_apply (g : GL (Fin 2) R × GL (Fin 2) R) (Φ : OpenKernelSpace R)
    (h : GL (Fin 2) R) (t : Rˣ) :
    (openOuterRep R g Φ : LocallyConstant _ ℂ) (h, t) =
      (Φ : LocallyConstant _ ℂ)
        (g.1⁻¹ * h * (GeneralLinearGroup.transposeMulEquiv (Fin 2) g.2⁻¹).unop, t) := by
  let := openOuterMulAction (R := R)
  let := continuousSMul_openOuterMulAction (R := R)
  rw [openOuterRep, compactlySupportedRep_apply_coe, openOuterMulAction_smul_def, Prod.fst_inv,
    Prod.snd_inv]

/-- The outer actions on the open part are smooth. -/
instance isSmooth_openOuterRep : (openOuterRep R).IsSmooth :=
  let := openOuterMulAction (R := R)
  let := continuousSMul_openOuterMulAction (R := R)
  isSmooth_compactlySupportedRep

variable [IsOpenUnits R]

variable (R) in
/-- The singular locus is closed, since the invertible matrices form an open set. -/
theorem isClosed_singularLocus : IsClosed (singularLocus R) := by
  have h : singularLocus R = (Prod.fst ⁻¹' Set.range (Units.val : GL (Fin 2) R → _))ᶜ := by
    ext
    simp [singularLocus, IsUnit]
  rw [h]
  exact (IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.preimage continuous_fst).isClosed_compl

variable [T2Space R]

variable (R) in
/-- **The open part of the triality kernel**: extension by zero `S(GL₂(R) × Rˣ) → S(M₂(R) × Rˣ)`
in the coordinates `t = y det m`, so that `openKernelInclusion R Φ (m, y) = Φ (m, det m y)` for
invertible `m` (`openKernelInclusion_apply_val`) and `0` for singular `m`
(`openKernelInclusion_apply_of_not_isUnit`). -/
def openKernelInclusion : OpenKernelSpace R →ₗ[ℂ] KernelSpace R :=
  (extendByZeroUnits ℂ (Matrix (Fin 2) (Fin 2) R × Rˣ) ℂ).toLinearMap ∘ₗ
    (compactlySupported.congrLeftₗ ℂ ℂ (openCoord R)).toLinearMap

/-- On invertible matrices, the open part is `Φ (g, y) ↦ Φ (g, det g y)`. -/
@[simp]
theorem openKernelInclusion_apply_val (Φ : OpenKernelSpace R) (g : GL (Fin 2) R) (y : Rˣ) :
    (openKernelInclusion R Φ : LocallyConstant _ ℂ) ((g : Matrix (Fin 2) (Fin 2) R), y) =
      (Φ : LocallyConstant _ ℂ) (g, GeneralLinearGroup.det g * y) := by
  have h := extendByZeroUnits_apply_val
    (compactlySupported.congrLeftₗ ℂ ℂ (openCoord R) Φ)
    (openCoord R (g, GeneralLinearGroup.det g * y))
  rw [val_openCoord, inv_mul_cancel_left] at h
  simpa [openKernelInclusion] using h

/-- On singular matrices, the open part vanishes. -/
@[simp]
theorem openKernelInclusion_apply_of_not_isUnit (Φ : OpenKernelSpace R)
    {m : Matrix (Fin 2) (Fin 2) R} (hm : ¬IsUnit m) (y : Rˣ) :
    (openKernelInclusion R Φ : LocallyConstant _ ℂ) (m, y) = 0 :=
  extendByZeroUnits_apply_of_not_isUnit _ fun h ↦ hm (Prod.isUnit_iff.1 h).1

/-- Extension by zero from the open part is injective. -/
theorem openKernelInclusion_injective : Injective (openKernelInclusion R) :=
  (extendByZeroUnits_injective (R := ℂ)).comp (compactlySupported.congrLeftₗ ℂ ℂ _).injective

/-- **The image of the open part**: a function on `M₂(R) × Rˣ` lies in the open part exactly when
it vanishes at every singular matrix. -/
theorem mem_range_openKernelInclusion_iff {Ψ : KernelSpace R} :
    Ψ ∈ LinearMap.range (openKernelInclusion R) ↔
      ∀ (m : Matrix (Fin 2) (Fin 2) R) (y : Rˣ), ¬IsUnit m →
        (Ψ : LocallyConstant _ ℂ) (m, y) = 0 := by
  rw [openKernelInclusion, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    mem_range_extendByZeroUnits_iff]
  -- A pair `(m, y)` with `y` a unit is a unit of `M₂(R) × Rˣ` exactly when `m` is a unit.
  simp only [Prod.forall, Prod.isUnit_iff, Group.isUnit, and_true]

/-- **The open-singular exact sequence** of the triality kernel, exactness in the middle: a function
on `M₂(R) × Rˣ` vanishes on the singular locus exactly when it lies in the open part. Restriction
to the singular locus is surjective when `R` is locally compact and totally disconnected
(`LocallyConstant.compactlySupported.restrict_surjective`), so it identifies `Y / Y°` with
`S(singularLocus R)`. -/
theorem exact_openKernelInclusion_restrict :
    Exact (openKernelInclusion R) (compactlySupported.restrict ℂ ℂ (isClosed_singularLocus R)) := by
  intro Ψ
  rw [Set.mem_range, ← LinearMap.mem_range, mem_range_openKernelInclusion_iff]
  constructor
  · intro h m y hm
    simpa using congr_arg (fun f : compactlySupported ℂ (singularLocus R) ℂ ↦ f.val ⟨(m, y), hm⟩) h
  · intro h
    exact compactlySupported.ext fun x ↦ by simpa using h _ _ x.property

/-- **Extension by zero from the open part intertwines the outer actions.** The outer actions
preserve the coordinate `y det m`. -/
theorem openKernelInclusion_openOuterRep_apply (g : GL (Fin 2) R × GL (Fin 2) R)
    (Φ : OpenKernelSpace R) :
    openKernelInclusion R (openOuterRep R g Φ) = outerRep R g (openKernelInclusion R Φ) := by
  refine compactlySupported.ext fun ⟨m, y⟩ ↦ ?_
  by_cases hm : IsUnit m
  · obtain ⟨h, rfl⟩ := hm
    -- The new matrix argument is the invertible matrix `g₁⁻¹ h g₃⁻ᵀ`.
    have hmat : ((g.1⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * h *
        ((g.2⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ =
        ((g.1⁻¹ * h * (GeneralLinearGroup.transposeMulEquiv (Fin 2) g.2⁻¹).unop :
          GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) := by
      simp [transpose_nonsing_inv]
    simp only [openKernelInclusion_apply_val, openOuterRep_apply_apply, outerRep_apply_apply, hmat]
    simp [mul_assoc, mul_comm, mul_left_comm]
  · have hm' : ¬IsUnit (((g.1⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * m *
        ((g.2⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ) := by
      rwa [IsUnit.mul_right_iff ((isUnit_transpose _).2 (g.2⁻¹).isUnit),
        IsUnit.mul_left_iff (g.1⁻¹).isUnit]
    rw [openKernelInclusion_apply_of_not_isUnit _ hm, outerRep_apply_apply,
      openKernelInclusion_apply_of_not_isUnit _ hm']

end Ring

/-! ### The middle mirabolic action on the open part -/

section Mirabolic

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (e : AddChar K Circle)

/-- The open part of the triality kernel is stable under the middle mirabolic action, since that
action does not move the matrix variable. -/
private theorem range_openKernelInclusion_le_comap_mirabolicRep (he : Continuous e)
    (p : GL2Mirabolic K) :
    LinearMap.range (openKernelInclusion K) ≤
      (LinearMap.range (openKernelInclusion K)).comap (mirabolicRep e he p) := fun Ψ hΨ ↦ by
  rw [Submodule.mem_comap, mem_range_openKernelInclusion_iff] at *
  intro m y hm
  rw [mirabolicRep_apply_apply, hΨ m _ hm, mul_zero]

/-- The **middle mirabolic action on the open part** of the triality kernel: the restriction of
the middle mirabolic action of `Y` to the stable subspace `Y°`. The element `!![a, b; 0, 1]` acts
by `Φ (g, t) ↦ |a| e (b t) Φ (g, a t)` (`openMirabolicRep_apply_apply`), on the second variable
alone. -/
def openMirabolicRep (he : Continuous e) :
    Representation ℂ (GL2Mirabolic K) (OpenKernelSpace K) :=
  (LinearEquiv.ofInjective _ openKernelInclusion_injective).symm.conjRingEquiv.toMonoidHom.comp
    ((mirabolicRep e he).subrepresentation _ (range_openKernelInclusion_le_comap_mirabolicRep e he))

/-- **Extension by zero from the open part intertwines the middle mirabolic actions.** -/
theorem openKernelInclusion_openMirabolicRep_apply (he : Continuous e) (p : GL2Mirabolic K)
    (Φ : OpenKernelSpace K) :
    openKernelInclusion K (openMirabolicRep e he p Φ) =
      mirabolicRep e he p (openKernelInclusion K Φ) := by
  simp [openMirabolicRep]

/-- The middle mirabolic action on the open part:
`!![a, b; 0, 1] · Φ (g, t) = |a| e (b t) Φ (g, a t)`, where `a = det p` and `b` is the upper right
entry of `p`. -/
@[simp]
theorem openMirabolicRep_apply_apply (he : Continuous e) (p : GL2Mirabolic K)
    (Φ : OpenKernelSpace K) (g : GL (Fin 2) K) (t : Kˣ) :
    (openMirabolicRep e he p Φ : LocallyConstant _ ℂ) (g, t) =
      ((normalizedAbsoluteValue K (GeneralLinearGroup.det (p : GL (Fin 2) K) : K) : ℚ≥0) : ℂ) *
        (e (((p : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1 * t) : ℂ) *
        (Φ : LocallyConstant _ ℂ) (g, GeneralLinearGroup.det (p : GL (Fin 2) K) * t) := by
  -- Evaluate the intertwining relation at `(g, det g⁻¹ t)`, the point with coordinate `t`.
  have h := congr_arg (fun Ψ : KernelSpace K ↦ (Ψ : LocallyConstant _ ℂ)
    ((g : Matrix (Fin 2) (Fin 2) K), (GeneralLinearGroup.det g)⁻¹ * t))
    (openKernelInclusion_openMirabolicRep_apply e he p Φ)
  simp only [openKernelInclusion_apply_val, mul_inv_cancel_left, mirabolicRep_apply_apply] at h
  rw [h]
  simp [g.det_ne_zero, mul_comm, mul_left_comm, mul_assoc]

/-- The middle mirabolic action on the open part is smooth. -/
instance isSmooth_openMirabolicRep (he : Continuous e) : (openMirabolicRep e he).IsSmooth :=
  .of_injective (σ := mirabolicRep e he)
    ⟨openKernelInclusion K,
      fun p ↦ LinearMap.ext (openKernelInclusion_openMirabolicRep_apply e he p)⟩
    openKernelInclusion_injective

/-- **The outer and middle mirabolic actions on the open part commute.** -/
theorem commute_openOuterRep_openMirabolicRep (he : Continuous e)
    (g : GL (Fin 2) K × GL (Fin 2) K) (p : GL2Mirabolic K) :
    Commute (openOuterRep K g) (openMirabolicRep e he p) :=
  LinearMap.ext fun Φ ↦ openKernelInclusion_injective <| by
    simpa [openKernelInclusion_openOuterRep_apply, openKernelInclusion_openMirabolicRep_apply] using
      LinearMap.congr_fun (commute_outerRep_mirabolicRep e he g p).eq (openKernelInclusion K Φ)

/-- **The open part is a proper subspace**: over a nonarchimedean local field, some function in the
triality kernel, for instance one not vanishing at `(0, 1)`, is not supported on invertible
matrices. -/
theorem range_openKernelInclusion_ne_top : LinearMap.range (openKernelInclusion K) ≠ ⊤ := fun h ↦ by
  obtain ⟨Ψ, hΨ⟩ := compactlySupported.evalₗ_surjective (R := ℂ) (M := ℂ)
    ((0 : Matrix (Fin 2) (Fin 2) K), (1 : Kˣ)) 1
  have h₀ :=
    mem_range_openKernelInclusion_iff.1 (h ▸ Submodule.mem_top (x := Ψ)) 0 1 not_isUnit_zero
  rw [compactlySupported.evalₗ_apply] at hΨ
  exact one_ne_zero (hΨ.symm.trans h₀)

end Mirabolic

end TauCeti.GL2Triality
