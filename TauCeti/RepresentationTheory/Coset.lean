/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RepresentationTheory.Basic

/-!
# Invariant vectors and maps on cosets

For a representation `ρ` of a group `G` and a vector `x` fixed by a subgroup `H`, the value
`ρ a x` depends only on the left coset `aH`. This holds over any semiring.

For a representation `ρ` of a submonoid `Δ` of a group and a subgroup `Γ` contained in `Δ`,
let `q` be a semilinear map satisfying `q ∘ ρ(γ) = q` for `γ ∈ Γ`. Then `q ∘ ρ(x)` depends
only on the right coset `Γ x`. In particular, sums of these maps can be compared using coset
decompositions, as in `HeckeCoset.heckeSum_eq_sum_of_rightCosets`.

The target of `q` may be a module over a different semiring: the coset argument uses only
composition and the invariance of `q`.

For right cosets of a subgroup `S ≤ G` or the range of an injective group homomorphism
`φ : G →* H`, `TauCeti.Rep.rightCosetFactor` and `TauCeti.Rep.rightCosetFactorHom` extract the
canonical elements relating any element to the chosen representative of its right coset.

## References

* The right-coset factor `TauCeti.Rep.rightCosetFactor` and its two rewriting lemmas
  `rightCoset_mk_mul` and `rightCosetFactor_mul` are adapted from the proof of the
  `PreservesEpimorphisms` instance for `Rep.coindFunctor` in
  `Mathlib.RepresentationTheory.Coinduced`.
-/

public section

open scoped Pointwise

namespace Representation

section FixedVectors

variable {R G V : Type*} [Semiring R] [Group G] [AddCommMonoid V] [Module R V]
  (ρ : Representation R G V) {H : Subgroup G}

/-- The image of an `H`-fixed vector under `ρ` depends only on the left coset `aH`.

This adapts Mathlib's `Representation.apply_eq_of_coe_eq`, which assumes `ρ` is trivial on all
of `H`, to a single `H`-fixed vector; the proof follows the same argument. -/
theorem apply_eq_apply_of_quotientGroup_mk_eq {x : V}
    (hx : ∀ h : H, ρ h x = x) {a b : G}
    (hab : (a : G ⧸ H) = (b : G ⧸ H)) : ρ a x = ρ b x := by
  simpa using (congrArg (ρ a) (hx ⟨_, QuotientGroup.eq.mp hab⟩)).symm

end FixedVectors

variable {G : Type*} [Group G] {Δ : Submonoid G} {Γ : Subgroup G}
  {R S V W : Type*} [Semiring R] [Semiring S] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module S W] {σ : R →+* S} (ρ : Representation R Δ V)

/-- For a `Γ`-invariant semilinear map `q`, the map `q ∘ ρ(x)` depends only on the right
coset `Γ x`. -/
theorem comp_eq_of_rightCoset_eq (hΓ : Γ.toSubmonoid ≤ Δ) {q : V →ₛₗ[σ] W}
    (hq : ∀ γ (hγ : γ ∈ Γ), q ∘ₛₗ ρ ⟨γ, hΓ hγ⟩ = q) {x y : G}
    (hx : x ∈ Δ) (hy : y ∈ Δ)
    (h : MulOpposite.op x • (Γ : Set G) = MulOpposite.op y • (Γ : Set G)) :
    q ∘ₛₗ ρ ⟨x, hx⟩ = q ∘ₛₗ ρ ⟨y, hy⟩ := by
  have hγ : y * x⁻¹ ∈ Γ := (rightCoset_eq_iff Γ).mp h
  have hyx : (⟨y, hy⟩ : Δ) = ⟨y * x⁻¹, hΓ hγ⟩ * ⟨x, hx⟩ :=
    Subtype.ext (inv_mul_cancel_right y x).symm
  rw [hyx, map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hq _ hγ]

end Representation

namespace TauCeti.Rep

section RightCosetFactor

variable {G H : Type*} [Group G] [Group H]

/-- The element of `S` carrying the chosen representative of the right coset of `g` to `g`. -/
noncomputable def rightCosetFactor {S : Subgroup G} (g : G) : S :=
  ⟨g * (Quotient.out (Quotient.mk'' g :
      Quotient (QuotientGroup.rightRel S)))⁻¹,
    QuotientGroup.rightRel_apply.mp
      (Quotient.eq''.mp (Quotient.out_eq' (Quotient.mk'' g)))⟩

/-- Left multiplication by an element of `S` does not change a right coset. -/
@[simp]
theorem rightCoset_mk_mul {S : Subgroup G} (s : S) (g : G) :
    Quotient.mk'' ((s : G) * g) =
      (Quotient.mk'' g : Quotient (QuotientGroup.rightRel S)) :=
  Quotient.eq''.mpr (QuotientGroup.rightRel_apply.mpr (by simp))

/-- The right-coset factor is equivariant under left multiplication by `S`. -/
@[simp]
theorem rightCosetFactor_mul {S : Subgroup G} (s : S) (g : G) :
    rightCosetFactor (S := S) ((s : G) * g) = s * rightCosetFactor (S := S) g := by
  ext
  simp [rightCosetFactor, mul_assoc]

/-- The right-coset factor carries the chosen representative back to the original element. -/
@[simp]
theorem rightCosetFactor_mul_out {S : Subgroup G} (g : G) :
    (rightCosetFactor (S := S) g : G) *
      Quotient.out (Quotient.mk'' g : Quotient (QuotientGroup.rightRel S)) = g := by
  simp [rightCosetFactor]

/-- The right-coset factor of a chosen representative is trivial. -/
@[simp]
theorem rightCosetFactor_out {S : Subgroup G} (q : Quotient (QuotientGroup.rightRel S)) :
    rightCosetFactor (S := S) q.out = 1 := by
  ext
  simp [rightCosetFactor]

/-- For an injective homomorphism `φ : G →* H`, the element of `G` carrying `h` to the chosen
representative of its right coset modulo `φ.range`:
`φ (rightCosetFactorHom hφ h) * h = (Quotient.mk (QuotientGroup.rightRel φ.range) h).out`.
This is the inverse of `TauCeti.Rep.rightCosetFactor` on `φ.range`, transported back along
`MonoidHom.ofInjective hφ`. -/
noncomputable def rightCosetFactorHom {φ : G →* H} (hφ : Function.Injective φ) (h : H) : G :=
  (MonoidHom.ofInjective hφ).symm (rightCosetFactor (S := φ.range) h)⁻¹

/-- Left multiplication by `φ g` does not change a right coset modulo `φ.range`. -/
@[simp]
theorem rightCoset_mk_map_mul (φ : G →* H) (g : G) (h : H) :
    Quotient.mk (QuotientGroup.rightRel φ.range) (φ g * h) =
      Quotient.mk (QuotientGroup.rightRel φ.range) h :=
  rightCoset_mk_mul (⟨φ g, g, rfl⟩ : φ.range) h

/-- Equivariance of `rightCosetFactorHom` under left multiplication by `φ g`. -/
@[simp]
theorem rightCosetFactorHom_map_mul {φ : G →* H} (hφ : Function.Injective φ) (g : G) (h : H) :
    rightCosetFactorHom hφ (φ g * h) = rightCosetFactorHom hφ h * g⁻¹ := by
  apply hφ
  simp [rightCosetFactorHom, MonoidHom.apply_ofInjective_symm hφ,
    rightCosetFactor_mul (⟨φ g, g, rfl⟩ : φ.range) h]

/-- `rightCosetFactorHom hφ h` shifts `h` by `φ` on the left to its chosen right-coset
representative. -/
@[simp]
theorem map_rightCosetFactorHom_mul {φ : G →* H} (hφ : Function.Injective φ) (h : H) :
    φ (rightCosetFactorHom hφ h) * h =
      (Quotient.mk (QuotientGroup.rightRel φ.range) h).out := by
  simp [rightCosetFactorHom, MonoidHom.apply_ofInjective_symm hφ, rightCosetFactor]

/-- On a chosen right-coset representative, `rightCosetFactorHom` is trivial. -/
@[simp]
theorem rightCosetFactorHom_out {φ : G →* H} (hφ : Function.Injective φ)
    (q : Quotient (QuotientGroup.rightRel φ.range)) :
    rightCosetFactorHom hφ q.out = 1 := by
  simp [rightCosetFactorHom]

/-- For a subgroup inclusion `S.subtype`, `rightCosetFactorHom` is the inverse of
`rightCosetFactor`. -/
@[simp]
theorem rightCosetFactorHom_subtype (S : Subgroup G) (g : G) :
    rightCosetFactorHom S.subtype_injective g = (rightCosetFactor (S := S) g)⁻¹ := by
  apply S.subtype_injective
  simp only [Subgroup.coe_subtype, rightCosetFactorHom, MonoidHom.apply_ofInjective_symm,
    InvMemClass.coe_inv, rightCosetFactor]
  have hr : S.subtype.range = S := Subgroup.range_subtype S
  congr!

end RightCosetFactor

end TauCeti.Rep

end
