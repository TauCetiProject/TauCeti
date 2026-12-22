/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
import TauCeti.Topology.VectorBundle.Smul

/-!
# The sphere bundle of a fibre gauge is collared in its disc bundle

Let `ρ` be a fibre gauge on a real vector bundle `E → B` (`TauCeti.IsFiberGauge`), with disc bundle
`D_ρ(E) = {ρ ≤ 1}` and sphere bundle `S_ρ(E) = {ρ = 1}`. Shrinking along the rays,

`(v, t) ↦ (1 - t / 2) • v`,  `v ∈ S_ρ(E)`, `t ∈ [0, 1)`,

is a collar of the sphere bundle in the disc bundle
(`TauCeti.IsFiberGauge.isCollar_gaugeSphereCollar`): an open embedding of `S_ρ(E) × [0, 1)` into
`D_ρ(E)` which is the inclusion at `t = 0`. Its image is the shell `{1/2 < ρ ≤ 1}`, and its
inverse there is `w ↦ (w / ρ w, 2 (1 - ρ w))`.

So the boundary of the disc bundle of a fibre gauge is collared, one of the hypotheses under which
fundamental classes relative to the boundary, Lefschetz duality and shriek maps are constructed
(`TauCeti.HomologicalOrientation.fundamentalClassRel`,
`TauCeti.HomologicalOrientation.shriekIntoRel`). The same holds for any pair of sets equal to the
sphere and disc bundles (`TauCeti.IsFiberGauge.isCollared_inclusion_of_eq`), such as the unit
cosphere and codisc bundles of a Riemannian manifold.

## Main definitions

* `TauCeti.IsFiberGauge.gaugeSphereCollar`: the collar `(v, t) ↦ (1 - t / 2) • v`.

## Main results

* `TauCeti.IsFiberGauge.isCollar_gaugeSphereCollar`,
  `TauCeti.IsFiberGauge.isCollared_inclusion_gaugeSphereBundle`: the sphere bundle is collared in
  the disc bundle.
-/

public section

noncomputable section

open Bundle Set Topology

universe w

namespace TauCeti

variable {B : Type w} {F : Type*} {E : B → Type w} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)] {ρ : TotalSpace F E → ℝ}

variable (ρ) in
/-- The shell `{1/2 < ρ ≤ 1}` of the disc bundle, the image of the collar. -/
private def shell : Set (gaugeDiscBundle ρ) :=
  {w | 1 / 2 < ρ w}

omit [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)] in
private theorem mem_shell {w : gaugeDiscBundle ρ} : w ∈ shell ρ ↔ 1 / 2 < ρ w :=
  Iff.rfl

namespace IsFiberGauge

variable (hρ : IsFiberGauge ρ)
include hρ

/-- The vector `(1 - t / 2) • v` of a vector `v` of the sphere bundle and `t ∈ [0, 1)` lies in the
disc bundle. -/
private theorem smul_mem_gaugeDiscBundle (p : gaugeSphereBundle ρ × Ico (0 : ℝ) 1) :
    TotalSpace.mk' F p.1.val.proj ((1 - (p.2 : ℝ) / 2) • p.1.val.snd) ∈ gaugeDiscBundle ρ := by
  have ht := p.2.property
  rw [mem_gaugeDiscBundle, hρ.smul_of_nonneg (by linarith [ht.2]),
    mem_gaugeSphereBundle.1 p.1.property, mul_one]
  linarith [ht.1]

/-- **The collar of the sphere bundle in the disc bundle** of a fibre gauge,
`(v, t) ↦ (1 - t / 2) • v`, shrinking the sphere bundle along the rays onto the shell
`{1/2 < ρ ≤ 1}`. -/
def gaugeSphereCollar (p : gaugeSphereBundle ρ × Ico (0 : ℝ) 1) : gaugeDiscBundle ρ :=
  ⟨TotalSpace.mk' F p.1.val.proj ((1 - (p.2 : ℝ) / 2) • p.1.val.snd), hρ.smul_mem_gaugeDiscBundle p⟩

@[simp]
theorem coe_gaugeSphereCollar (p : gaugeSphereBundle ρ × Ico (0 : ℝ) 1) :
    (hρ.gaugeSphereCollar p : TotalSpace F E) =
      TotalSpace.mk' F p.1.val.proj ((1 - (p.2 : ℝ) / 2) • p.1.val.snd) :=
  (rfl)

/-- The gauge of the collar at `(v, t)` is `1 - t / 2`. -/
theorem apply_gaugeSphereCollar (p : gaugeSphereBundle ρ × Ico (0 : ℝ) 1) :
    ρ (hρ.gaugeSphereCollar p) = 1 - (p.2 : ℝ) / 2 := by
  have ht := p.2.property
  rw [coe_gaugeSphereCollar, hρ.smul_of_nonneg (by linarith [ht.2]),
    mem_gaugeSphereBundle.1 p.1.property, mul_one]

private theorem isOpen_shell : IsOpen (shell ρ) :=
  isOpen_lt continuous_const (hρ.continuous.comp continuous_subtypeVal)

/-- The inverse `w ↦ (w / ρ w, 2 (1 - ρ w))` of the collar on the shell `{1/2 < ρ ≤ 1}`. -/
private def shellInv (w : shell ρ) : gaugeSphereBundle ρ × Ico (0 : ℝ) 1 :=
  have hw : 1 / 2 < ρ w.val.val := mem_shell.1 w.property
  have hpos : 0 < ρ w.val.val := by linarith
  have hle : ρ w.val.val ≤ 1 := mem_gaugeDiscBundle.1 w.val.property
  (⟨TotalSpace.mk' F w.val.val.proj ((ρ w.val.val)⁻¹ • w.val.val.snd), by
      rw [mem_gaugeSphereBundle, hρ.smul_of_nonneg (inv_nonneg.2 hpos.le),
        inv_mul_cancel₀ hpos.ne']⟩,
    ⟨2 * (1 - ρ w.val.val), by constructor <;> linarith⟩)

@[simp]
private theorem coe_shellInv_fst (w : shell ρ) :
    ((hρ.shellInv w).1 : TotalSpace F E) =
      TotalSpace.mk' F w.val.val.proj ((ρ w.val.val)⁻¹ • w.val.val.snd) :=
  rfl

@[simp]
private theorem coe_shellInv_snd (w : shell ρ) :
    ((hρ.shellInv w).2 : ℝ) = 2 * (1 - ρ w.val.val) :=
  rfl

variable [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The collar, as a homeomorphism of `S_ρ(E) × [0, 1)` onto the shell `{1/2 < ρ ≤ 1}`, with
inverse `w ↦ (w / ρ w, 2 (1 - ρ w))`. -/
private def shellHomeomorph : gaugeSphereBundle ρ × Ico (0 : ℝ) 1 ≃ₜ shell ρ where
  toFun p := ⟨hρ.gaugeSphereCollar p, mem_shell.2 <| by
    rw [hρ.apply_gaugeSphereCollar]
    linarith [p.2.property.2]⟩
  invFun := hρ.shellInv
  left_inv p := by
    have hs : 1 - (p.2 : ℝ) / 2 ≠ 0 := by linarith [p.2.property.2]
    have hρp := hρ.apply_gaugeSphereCollar p
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [coe_shellInv_fst, hρp, coe_gaugeSphereCollar]
      simp only [TotalSpace.mk', smul_smul, inv_mul_cancel₀ hs, one_smul]
    · rw [coe_shellInv_snd, hρp]
      ring
  right_inv w := by
    have hpos : 0 < ρ w.val.val := by linarith [mem_shell.1 w.property]
    refine Subtype.ext (Subtype.ext ?_)
    rw [coe_gaugeSphereCollar, coe_shellInv_snd, coe_shellInv_fst]
    simp only [TotalSpace.mk', smul_smul]
    rw [show (1 - 2 * (1 - ρ w.val.val) / 2) * (ρ w.val.val)⁻¹ = 1 by field_simp; ring, one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact Continuous.smul_totalSpace (continuous_const.sub
      ((continuous_subtypeVal.comp continuous_snd).div_const _))
      (continuous_subtypeVal.comp continuous_fst)
  continuous_invFun := by
    have hval : Continuous fun w : shell ρ ↦ (w.val.val : TotalSpace F E) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    have hρc : Continuous fun w : shell ρ ↦ ρ w.val.val := hρ.continuous.comp hval
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact Continuous.smul_totalSpace (hρc.inv₀ fun w ↦
        (lt_trans one_half_pos (mem_shell.1 w.property)).ne') hval
    · exact continuous_const.mul (continuous_const.sub hρc)

/-- The collar is the shell homeomorphism followed by the inclusion of the shell. -/
private theorem coe_shellHomeomorph :
    hρ.gaugeSphereCollar = Subtype.val ∘ hρ.shellHomeomorph :=
  rfl

/-- **The sphere bundle of a fibre gauge is collared in its disc bundle**, by the collar
`(v, t) ↦ (1 - t / 2) • v` (`TauCeti.IsFiberGauge.gaugeSphereCollar`). -/
theorem isCollar_gaugeSphereCollar :
    IsCollar (inclusion (gaugeSphereBundle_subset_gaugeDiscBundle ρ)) hρ.gaugeSphereCollar where
  isOpenEmbedding := by
    rw [hρ.coe_shellHomeomorph]
    exact (hρ.isOpen_shell.isOpenEmbedding_subtypeVal).comp hρ.shellHomeomorph.isOpenEmbedding
  apply_zero v := Subtype.ext <| by simp

/-- The sphere bundle of a fibre gauge is collared in its disc bundle. -/
theorem isCollared_inclusion_gaugeSphereBundle :
    IsCollared (inclusion (gaugeSphereBundle_subset_gaugeDiscBundle ρ)) :=
  hρ.isCollar_gaugeSphereCollar.isCollared

/-- Sets `s ⊆ t` equal to the sphere and disc bundles of a fibre gauge, such as the unit sphere and
disc bundles of a continuous fibre norm, are collared: `s` is collared in `t`. -/
theorem isCollared_inclusion_of_eq {s t : Set (TotalSpace F E)} (hs : s = gaugeSphereBundle ρ)
    (ht : t = gaugeDiscBundle ρ) (h : s ⊆ t) : IsCollared (inclusion h) := by
  subst hs ht
  exact hρ.isCollared_inclusion_gaugeSphereBundle

end IsFiberGauge

end TauCeti
