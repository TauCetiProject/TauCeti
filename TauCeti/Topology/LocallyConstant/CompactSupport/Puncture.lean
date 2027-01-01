/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.CompactSupport
import TauCeti.Topology.LocallyConstant.CompactSupport.OpenClosed

/-!
# Locally constant functions modulo constants on a one-point compactification

Let `X` be a compact Hausdorff space, `o` a point of `X`, and `j : Y → X` an embedding with
image the complement of `o`, so that `X` is the one-point compactification of `Y`. A locally
constant function `f` on `X` is equal to `f o` near `o`, so `y ↦ f (j y) - f o` is a locally
constant function on `Y` with compact support. Every such function arises from some `f`, and it is
zero exactly when `f` is constant. So this map identifies the quotient of the locally constant
functions on `X` by the constant functions with the test functions on `Y`.

For example, `X` may be the projective line over a nonarchimedean local field `F`, with `o` the
point at infinity and `Y = F`.

## Main definitions

* `LocallyConstant.punctureₗ R M hj ho`: the linear map `f ↦ (y ↦ f (j y) - f o)`.

## Main results

* `LocallyConstant.punctureₗ_surjective`: every test function on `Y` arises in this way.
* `LocallyConstant.punctureₗ_eq_zero_iff`: the kernel consists of the constant functions.
-/

public section

open Function Set Topology

namespace LocallyConstant

variable {R M X Y : Type*} [Semiring R] [AddCommGroup M] [Module R M] [TopologicalSpace X]
  [TopologicalSpace Y] [CompactSpace X] {j : Y → X} (hj : IsEmbedding j) {o : X}
  (ho : range j = {o}ᶜ)

variable (R M) in
/-- For an embedding `j : Y → X` into a compact space with image the complement of a point
`o`, the linear map sending a locally constant function `f` on `X` to the locally constant function
`y ↦ f (j y) - f o` on `Y`, which has compact support. -/
def punctureₗ : LocallyConstant X M →ₗ[R] compactlySupported R Y M where
  toFun f := ⟨f.comap ⟨j, hj.continuous⟩ - const Y (f o), by
    have hK : IsClosed (f ⁻¹' {f o}ᶜ) :=
      (f.isLocallyConstant.isOpen_fiber (f o)).isClosed_compl
    refine mem_compactlySupported.2 (hasCompactSupport_iff_isCompact_support.2 ?_)
    convert hj.isInducing.isCompact_preimage' hK.isCompact (ho ▸ ?_) using 1
    · ext y
      simp [sub_eq_zero]
    · rintro x hx rfl
      exact hx rfl⟩
  map_add' f g := compactlySupported.ext fun y ↦ by simp [add_sub_add_comm]
  map_smul' c f := compactlySupported.ext fun y ↦ by simp [smul_sub]

@[simp]
theorem punctureₗ_apply (f : LocallyConstant X M) (y : Y) :
    (punctureₗ R M hj ho f : LocallyConstant Y M) y = f (j y) - f o :=
  (rfl)

/-- The functions `y ↦ f (j y) - f o` are zero exactly for the constant functions `f`. -/
theorem punctureₗ_eq_zero_iff {f : LocallyConstant X M} :
    punctureₗ R M hj ho f = 0 ↔ ∃ m, const X m = f := by
  refine ⟨fun h ↦ ⟨f o, LocallyConstant.ext fun x ↦ ?_⟩, ?_⟩
  · by_cases hx : x = o
    · rw [hx, coe_const, const_apply]
    · obtain ⟨y, rfl⟩ : x ∈ range j := ho ▸ hx
      have hy := punctureₗ_apply (R := R) hj ho f y
      rw [h, ZeroMemClass.coe_zero, zero_apply] at hy
      exact (sub_eq_zero.1 hy.symm).symm
  · rintro ⟨m, rfl⟩
    exact compactlySupported.ext fun y ↦ by simp

/-- Every test function on `Y` is `y ↦ f (j y) - f o` for a locally constant function `f` on `X`,
for instance its extension by zero. -/
theorem punctureₗ_surjective [T2Space X] : Surjective (punctureₗ R M hj ho) := fun g ↦ by
  let e := hj.toHomeomorph
  have hr : IsOpen (range j) := ho ▸ isOpen_compl_singleton
  let f := compactlySupported.extendByZero R M hr
    (compactlySupported.congrLeftₗ R M e g)
  have hfo : f.val o = 0 := compactlySupported.extendByZero_apply_of_notMem _ _ (by simp [ho])
  refine ⟨f.val, compactlySupported.ext fun y ↦ ?_⟩
  have hfy : f.val (e y) = g.val y := by simp [f]
  rw [punctureₗ_apply, hfo, sub_zero, ← hfy, hj.toHomeomorph_apply_coe]

end LocallyConstant
