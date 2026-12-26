/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
import TauCeti.LinearAlgebra.Eigenspace.Pairing

/-!
# Invariant forms on character eigensubmodules

Let `B` be a bilinear form on `V` invariant under a representation `δ` of a group `A`, and let
`θ`, `ψ` be linear characters of `A`. For `x ∈ V^θ` and `y ∈ V^ψ`,
`B (δ a x) (δ a y) = θ(a) ψ(a) B x y`, while invariance says that the left side is `B x y`. So
over a domain the eigensubmodules `V^θ` and `V^ψ` are orthogonal unless `θ ψ = 1`. In particular,
over a domain `B` pairs `V^θ` with itself to zero unless `θ² = 1`.

What survives is the pairing of `V^θ` with `V^{θ⁻¹}`. For a finite group `A`, the character sum
`S_{θ⁻¹}`, which projects onto `V^{θ⁻¹}` up to the factor `#A`, is adjoint to `S_θ`. Since `S_θ` is
multiplication by `#A` on `V^θ`, this gives `B x (S_{θ⁻¹} y) = #A • B x y` for `x ∈ V^θ`. Hence,
when `#A` is a unit and `B` is left-separating on `V`, a vector of `V^θ` orthogonal to `V^{θ⁻¹}`
vanishes: the pairing of `V^θ` with `V^{θ⁻¹}` is left-separating. No decomposition of `V` into
eigensubmodules is needed.

The basic example is the cup product on the cohomology of a cyclic cover of curves, with `A` the
group of deck transformations: it pairs the `θ`-part with the `θ⁻¹`-part.

## Main results

* `TauCeti.Representation.IsInvariantForm.apply_eq_zero_of_mem_charEigenspace`: over a domain,
  `V^θ` and `V^ψ` are orthogonal unless `θ ψ = 1`.
* `TauCeti.Representation.IsInvariantForm.isAdjointPair_charSum`: the character sums `S_χ` and
  `S_{χ⁻¹}` are adjoint.
* `TauCeti.Representation.IsInvariantForm.apply_charSum_inv`: `B x (S_{θ⁻¹} y) = #A • B x y` for
  `x ∈ V^θ`.
* `TauCeti.Representation.IsInvariantForm.eq_zero_of_mem_charEigenspace_of_forall_apply_eq_zero`:
  for a left-separating `B` and `#A` a unit, the pairing of `V^θ` with `V^{θ⁻¹}` is
  left-separating.
* `TauCeti.Representation.IsInvariantForm.separatingLeft_restrict_compl₂`: under the same
  hypotheses, if `w` is an involution with `w δ(a) = δ(a⁻¹) w`, then `(x, y) ↦ B x (w y)` is
  left-separating on `V^θ`.
-/

public section

namespace TauCeti.Representation

open LinearMap (BilinForm)

variable {k A V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

section Monoid

variable [Monoid A] {δ : _root_.Representation k A V} {B : BilinForm k V}

/-- **Character eigensubmodules are orthogonal unless the characters are inverse.** For a form
invariant under `δ`, over a domain, `B x y = 0` for `x ∈ V^θ` and `y ∈ V^ψ` as soon as
`θ(a) ψ(a) ≠ 1` for some `a`. -/
theorem IsInvariantForm.apply_eq_zero_of_mem_charEigenspace [IsCancelMulZero k]
    (hB : IsInvariantForm δ B) {θ ψ : A →* kˣ} {x y : V} (hx : x ∈ δ.charEigenspace θ)
    (hy : y ∈ δ.charEigenspace ψ) {a : A} (ha : θ a * ψ a ≠ 1) : B x y = 0 := by
  rw [δ.charEigenspace_def, Submodule.mem_iInf] at hx hy
  exact B.apply_eq_zero_of_mem_maxGenEigenspace_of_compl₁₂_eq_smul (c := 1)
    (LinearMap.ext₂ fun x y ↦ by simpa using hB.apply a x y)
    (by simpa using Units.val_injective.ne ha)
    (Module.End.eigenspace_le_maxGenEigenspace (hx a))
    (Module.End.eigenspace_le_maxGenEigenspace (hy a))

end Monoid

section Group

variable [Group A] {δ : _root_.Representation k A V} {B : BilinForm k V}

/-- **The character sums `S_χ` and `S_{χ⁻¹}` are adjoint** for a form invariant under `δ`:
`B (S_χ x) y = B x (S_{χ⁻¹} y)`. -/
theorem IsInvariantForm.isAdjointPair_charSum [Fintype A] (hB : IsInvariantForm δ B)
    (χ : A →* kˣ) : LinearMap.IsAdjointPair B B (δ.charSum χ) (δ.charSum χ⁻¹) := fun x y ↦ by
  -- The term of `a` on the left is the term of `a⁻¹` on the right.
  simp only [Representation.charSum_apply, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, hB.apply_left]
  exact Fintype.sum_equiv (Equiv.inv A) _ _ fun a ↦ by simp

/-- **The character sum `S_{θ⁻¹}` is adjoint to `#A` against `V^θ`.** For a form invariant
under `δ` and `x ∈ V^θ`, `B x (S_{θ⁻¹} y) = #A • B x y`. -/
theorem IsInvariantForm.apply_charSum_inv [Fintype A] (hB : IsInvariantForm δ B) {θ : A →* kˣ}
    {x : V} (hx : x ∈ δ.charEigenspace θ) (y : V) :
    B x (δ.charSum θ⁻¹ y) = (Nat.card A : k) * B x y := by
  rw [← hB.isAdjointPair_charSum θ x y, δ.charSum_apply_of_mem θ hx, map_nsmul,
    LinearMap.smul_apply, nsmul_eq_mul]

/-- **The pairing of `V^θ` with `V^{θ⁻¹}` is left-separating.** For a left-separating form
invariant under `δ`, with `#A` a unit, a vector of `V^θ` orthogonal to `V^{θ⁻¹}` is zero. -/
theorem IsInvariantForm.eq_zero_of_mem_charEigenspace_of_forall_apply_eq_zero
    (hB : IsInvariantForm δ B) (hB' : B.SeparatingLeft) (hA : IsUnit (Nat.card A : k))
    {θ : A →* kˣ} {x : V} (hx : x ∈ δ.charEigenspace θ)
    (h : ∀ y ∈ δ.charEigenspace θ⁻¹, B x y = 0) : x = 0 := by
  rcases finite_or_infinite A with _ | _
  · have := Fintype.ofFinite A
    refine hB' x fun y ↦ hA.mul_right_eq_zero.1 ?_
    rw [← hB.apply_charSum_inv hx]
    exact h _ (δ.charSum_apply_mem θ⁻¹ y)
  · -- For infinite `A` the hypothesis says that `0` is a unit, so `k` and `V` are trivial.
    have : Subsingleton k := by simpa [isUnit_zero_iff, subsingleton_iff_zero_eq_one] using hA
    have := Module.subsingleton k V
    exact Subsingleton.elim x 0

/-- **Inserting a reflection makes the pairing of `V^θ` with itself left-separating.** Let `B` be
a left-separating form invariant under `δ`, with `#A` a unit, and let `w` be an involution with
`w * δ a = δ a⁻¹ * w` for every `a`. Then the form `[x, y] = B x (w y)` is left-separating on
`V^θ`, because `w` maps `V^θ` onto `V^{θ⁻¹}`. -/
theorem IsInvariantForm.separatingLeft_restrict_compl₂ (hB : IsInvariantForm δ B)
    (hB' : B.SeparatingLeft) (hA : IsUnit (Nat.card A : k)) {w : Module.End k V} (hw : w * w = 1)
    (hwδ : ∀ a, w * δ a = δ a⁻¹ * w) (θ : A →* kˣ) :
    (BilinForm.restrict (B.compl₂ w) (δ.charEigenspace θ)).SeparatingLeft := fun x hx ↦ by
  refine Subtype.ext (hB.eq_zero_of_mem_charEigenspace_of_forall_apply_eq_zero hB' hA x.property
    fun y hy ↦ ?_)
  have hwy : w y ∈ δ.charEigenspace θ := by
    simpa using _root_.Representation.apply_mem_charEigenspace_inv hwδ hy
  have hwwy : w (w y) = y := by simpa using congr($hw y)
  simpa [hwwy] using hx ⟨w y, hwy⟩

end Group

end TauCeti.Representation
