/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Principal
public import TauCeti.Topology.FiberBundle.Separation
public import TauCeti.Topology.VectorBundle.Associated.Metric
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic

/-!
# The unit sphere bundle of the Hopf line

The Hopf line `L = S²ⁿ⁺¹ ×_{U(1)} ℂ → CPⁿ` is the complex line bundle associated with the
principal Hopf bundle, on which `U(1)` acts on `ℂ` by multiplication. Its unit sphere bundle is
the Hopf sphere: `x ↦ [x, 1]` is a homeomorphism `S²ⁿ⁺¹ ≃ S(L)` over the Hopf projection
(`TauCeti.ComplexProjectiveSpace.hopfLineSphereBundleHomeomorph`). The point `[x, 1]` determines
`x`, and every unit vector `[p, c]`, `|c| = 1`, is `[p · c, 1]`; a continuous bijection from the
compact sphere onto the Hausdorff sphere bundle is a homeomorphism.
-/

public section

noncomputable section

open Bundle Metric MulOpposite

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

local notation "Sph" => sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

/-- The class `[q, v]` of a point `q` of the fibre of the Hopf projection over `b` does not change
when `q` is read as a point of the fibre over its own image `[q]`. -/
private theorem totalSpaceMk_mk_val {b : ComplexProjectiveSpace n} (q : MapFiber (mk n) b) (v : ℂ) :
    (TotalSpace.mk' ℂ (mk n q.val)
        (AssociatedBundle.mk Circle (⟨q.val, rfl⟩ : MapFiber (mk n) (mk n q.val)) v) :
      TotalSpace ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ)) =
      TotalSpace.mk' ℂ b (AssociatedBundle.mk Circle q v) := by
  obtain ⟨q, rfl⟩ := q
  rfl

variable (n) in
/-- The map `x ↦ [x, 1]` from the Hopf sphere to the unit sphere bundle of the Hopf line. -/
private def toHopfLineSphereBundle :
    C(Sph, sphereBundle ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ)) where
  toFun x := ⟨TotalSpace.mk' ℂ (mk n x)
      (AssociatedBundle.mk Circle (⟨x, rfl⟩ : MapFiber (mk n) (mk n x)) (1 : ℂ)), by
    rw [mem_sphereBundle, AssociatedBundle.norm_mk, norm_one]⟩
  continuous_toFun := by
    have h : Continuous fun x : Sph ↦
        (⟨mk n x, ⟨x, rfl⟩⟩ : TotalSpace Circle (MapFiber (mk n))) := by
      simpa only [← MapFiber.totalSpaceHomeomorph_symm_apply] using
        (MapFiber.totalSpaceHomeomorph Circle (mk n)).symm.continuous
    exact (Continuous.totalSpaceMk_associatedBundleMk h continuous_const).subtype_mk _

/-- The map `x ↦ [x, 1]` is a bijection onto the unit sphere bundle of the Hopf line: `[x, 1]`
determines `x`, and every unit vector `[p, c]`, `|c| = 1`, is `[p · c, 1]`. -/
private theorem bijective_toHopfLineSphereBundle :
    Function.Bijective (toHopfLineSphereBundle n) := by
  constructor
  · intro x y hxy
    obtain ⟨g, hg⟩ := AssociatedBundle.totalSpaceMk_mk_eq_iff
      (x := ((⟨mk n x, ⟨x, rfl⟩⟩ : TotalSpace Circle (MapFiber (mk n))), (1 : ℂ)))
      (y := ((⟨mk n y, ⟨y, rfl⟩⟩ : TotalSpace Circle (MapFiber (mk n))), (1 : ℂ))) |>.1
      (congrArg Subtype.val hxy)
    -- The second coordinates give `1 = g⁻¹ • 1`, so `g = 1`, and then the first ones `y = x`.
    obtain rfl : g = 1 := by
      have h := congrArg Prod.snd hg
      simp only [Circle.smul_def] at h
      exact Circle.coe_inj.1 (by simpa using h.symm)
    have h := congrArg (fun z : TotalSpace Circle (MapFiber (mk n)) × ℂ ↦ z.1.snd.val) hg
    simp only [op_one, one_smul] at h
    exact h.symm
  · rintro ⟨⟨b, w⟩, hw⟩
    obtain ⟨p, c, rfl⟩ := AssociatedBundle.exists_mk w
    rw [mem_sphereBundle, AssociatedBundle.norm_mk] at hw
    -- The unit complex number `c` is a point of the circle, and `[p, c] = [p • c, 1]`.
    let g : Circle := (⟨c, mem_sphere_zero_iff_norm.2 hw⟩ : sphere (0 : ℂ) 1)
    refine ⟨(op g • p).val, Subtype.ext ?_⟩
    refine (totalSpaceMk_mk_val (op g • p) 1).trans ?_
    rw [AssociatedBundle.mk_smul, Circle.smul_def]
    simp [g]

variable (n) in
/-- **The unit sphere bundle of the Hopf line is the Hopf sphere**: `x ↦ [x, 1]` is a
homeomorphism from the unit sphere `S²ⁿ⁺¹ ⊆ ℂⁿ⁺¹` onto the unit sphere bundle of the Hopf line
`S²ⁿ⁺¹ ×_{U(1)} ℂ → CPⁿ`, over the Hopf projection. -/
def hopfLineSphereBundleHomeomorph :
    Sph ≃ₜ sphereBundle ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_toHopfLineSphereBundle)
    (toHopfLineSphereBundle n).continuous

/-- The homeomorphism `hopfLineSphereBundleHomeomorph` sends `x` to the class `[x, 1]` over the
point `[x]` of `CPⁿ`. -/
@[simp]
theorem coe_hopfLineSphereBundleHomeomorph_apply (x : Sph) :
    (hopfLineSphereBundleHomeomorph n x :
        TotalSpace ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ)) =
      TotalSpace.mk' ℂ (mk n x)
        (AssociatedBundle.mk Circle (⟨x, rfl⟩ : MapFiber (mk n) (mk n x)) (1 : ℂ)) :=
  (rfl)

end TauCeti.ComplexProjectiveSpace
