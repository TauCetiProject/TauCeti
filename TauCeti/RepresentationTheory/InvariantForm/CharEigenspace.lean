/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace

/-!
# Invariant forms on character eigensubmodules

Let `B` be a bilinear form on `V` invariant under a representation `δ` of a group `A`, and let
`θ`, `ψ` be linear characters of `A`. Invariance gives `B (δ a x) (δ a y) = θ(a) ψ(a) B x y` for
`x ∈ V^θ` and `y ∈ V^ψ`, so over a domain the eigensubmodules `V^θ` and `V^ψ` are orthogonal
unless `θ ψ = 1`. In particular `B` pairs `V^θ` with itself to zero unless `θ² = 1`.

What survives is the pairing of `V^θ` with `V^{θ⁻¹}`. For a finite group `A`, the character sum
`S_{θ⁻¹}`, which projects onto `V^{θ⁻¹}` up to the factor `#A`, is adjoint to multiplication by
`#A` against `V^θ`: `B x (S_{θ⁻¹} y) = #A • B x y` for `x ∈ V^θ`. Hence, when `#A` is a unit and `B`
is left-separating on `V`, a vector of `V^θ` orthogonal to `V^{θ⁻¹}` vanishes: the pairing of
`V^θ` with `V^{θ⁻¹}` is left-separating. No decomposition of `V` into eigensubmodules is needed.

The basic example is the cup product on the cohomology of a cyclic cover of curves, with `A` the
group of deck transformations: it pairs the `θ`-part with the `θ⁻¹`-part.

## Main results

* `TauCeti.Representation.IsInvariantForm.apply_eq_zero_of_mem_charEigenspace`: over a domain,
  `V^θ` and `V^ψ` are orthogonal unless `θ ψ = 1`.
* `TauCeti.Representation.IsInvariantForm.apply_charSum_inv`: `B x (S_{θ⁻¹} y) = #A • B x y` for
  `x ∈ V^θ`.
* `TauCeti.Representation.IsInvariantForm.eq_zero_of_mem_charEigenspace_of_forall_apply_eq_zero`:
  for a left-separating `B` and `#A` a unit, the pairing of `V^θ` with `V^{θ⁻¹}` is
  left-separating.
-/

public section

namespace TauCeti.Representation

open LinearMap (BilinForm)

variable {k A V : Type*} [CommRing k] [Group A] [AddCommGroup V] [Module k V]
  {δ : _root_.Representation k A V} {B : BilinForm k V}

/-- **Character eigensubmodules are orthogonal unless the characters are inverse.** For a form
invariant under `δ`, over a domain, `B x y = 0` for `x ∈ V^θ` and `y ∈ V^ψ` as soon as
`θ(a) ψ(a) ≠ 1` for some `a`. -/
theorem IsInvariantForm.apply_eq_zero_of_mem_charEigenspace [IsDomain k]
    (hB : IsInvariantForm δ B) {θ ψ : A →* kˣ} {x y : V} (hx : x ∈ δ.charEigenspace θ)
    (hy : y ∈ δ.charEigenspace ψ) {a : A} (ha : θ a * ψ a ≠ 1) : B x y = 0 := by
  have h := hB.apply a x y
  rw [(δ.mem_charEigenspace_iff θ).1 hx a, (δ.mem_charEigenspace_iff ψ).1 hy a] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  have hne : (θ a : k) * ψ a - 1 ≠ 0 := sub_ne_zero.2 (by simpa using Units.val_injective.ne ha)
  exact (mul_eq_zero.1 (by linear_combination h : ((θ a : k) * ψ a - 1) * B x y = 0)).resolve_left
    hne

/-- **The character sum `S_{θ⁻¹}` is adjoint to `#A` against `V^θ`.** For a form invariant
under `δ` and `x ∈ V^θ`, `B x (S_{θ⁻¹} y) = #A • B x y`. -/
theorem IsInvariantForm.apply_charSum_inv [Fintype A] (hB : IsInvariantForm δ B) {θ : A →* kˣ}
    {x : V} (hx : x ∈ δ.charEigenspace θ) (y : V) :
    B x (δ.charSum θ⁻¹ y) = (Nat.card A : k) * B x y := by
  -- Each term is `θ a • B x (δ a y) = θ a • B (δ a⁻¹ x) y = θ a θ(a)⁻¹ • B x y`.
  have h (a : A) : B x (δ a y) = (((θ a)⁻¹ : kˣ) : k) * B x y := by
    rw [← inv_inv a, ← hB.apply_left, (δ.mem_charEigenspace_iff θ).1 hx, map_smul,
      LinearMap.smul_apply, smul_eq_mul, map_inv, inv_inv]
  simp [Representation.charSum_apply, map_sum, h, Finset.sum_const, Nat.card_eq_fintype_card,
    nsmul_eq_mul]

/-- **The pairing of `V^θ` with `V^{θ⁻¹}` is left-separating.** For a left-separating form
invariant under `δ`, with `#A` a unit, a vector of `V^θ` orthogonal to `V^{θ⁻¹}` is zero. -/
theorem IsInvariantForm.eq_zero_of_mem_charEigenspace_of_forall_apply_eq_zero [Finite A]
    (hB : IsInvariantForm δ B) (hB' : B.SeparatingLeft) (hA : IsUnit (Nat.card A : k))
    {θ : A →* kˣ} {x : V} (hx : x ∈ δ.charEigenspace θ)
    (h : ∀ y ∈ δ.charEigenspace θ⁻¹, B x y = 0) : x = 0 :=
  have := Fintype.ofFinite A
  hB' x fun y ↦ hA.mul_right_eq_zero.1 <| by
    rw [← hB.apply_charSum_inv hx]
    exact h _ (δ.charSum_apply_mem θ⁻¹ y)

end TauCeti.Representation
