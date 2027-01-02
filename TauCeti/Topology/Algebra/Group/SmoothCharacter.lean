/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.LocallyConstant.Algebra
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Smooth characters

Let `G` be a topological group and `A` a monoid. A character `χ : G →* Aˣ` is *smooth*
(`TauCeti.IsSmoothCharacter χ`) when its kernel is open. For a group with separately continuous
multiplication this says equivalently that `χ` contains an open subgroup in its kernel, that `χ` is
locally constant, and that `χ` is continuous for the discrete topology on `Aˣ`. For instance an
unramified character `x ↦ t ^ v(x)` of the multiplicative group of a nonarchimedean local field is
smooth. Smooth characters pull back along continuous homomorphisms. For a group with separately
continuous multiplication, smooth characters with values in a commutative monoid form a subgroup of
the character group, and they push forward along maps of coefficients.

The representation-theoretic side, the rank-one representation of a smooth character and twists
by smooth characters, is in `TauCeti.RepresentationTheory.Smooth.Character`.

## Main definitions

* `TauCeti.IsSmoothCharacter χ`: the kernel of `χ : G →* Aˣ` is open.
* `TauCeti.IsSmoothCharacter.toLocallyConstant`: the values of a smooth character, as a locally
  constant function `G → A`.
* `TauCeti.IsSmoothCharacter.toLocallyConstantUnit`: for commutative `A`, the same values as a
  unit of `LocallyConstant G A`, with inverse the values of `χ⁻¹`.

## Main results

The results below other than `TauCeti.IsSmoothCharacter.comp`, `TauCeti.IsSmoothCharacter.inv`,
`TauCeti.isSmoothCharacter_inv_iff`, `TauCeti.isSmoothCharacter_one`,
`TauCeti.isSmoothCharacter_of_discreteTopology` and
`TauCeti.IsSmoothCharacter.isOpen_singleton_one_of_injective` assume `SeparatelyContinuousMul G`.

* `TauCeti.isSmoothCharacter_iff_continuous_of_discreteTopology` and
  `TauCeti.isSmoothCharacter_iff_continuous`: `χ` is smooth exactly when it is continuous for a
  discrete topology on `Aˣ`.
* `TauCeti.isSmoothCharacter_iff_exists_openSubgroup`,
  `TauCeti.isSmoothCharacter_iff_isLocallyConstant`: `χ` is smooth exactly when its kernel contains
  an open subgroup, exactly when it is locally constant.
* `TauCeti.IsSmoothCharacter.mul`, `TauCeti.IsSmoothCharacter.inv`,
  `TauCeti.isSmoothCharacter_one`, `TauCeti.IsSmoothCharacter.div`,
  `TauCeti.IsSmoothCharacter.pow`, `TauCeti.IsSmoothCharacter.zpow`: smooth characters form a
  subgroup, which contains every character of a discrete group
  (`TauCeti.isSmoothCharacter_of_discreteTopology`).
* `TauCeti.IsSmoothCharacter.comp`, `TauCeti.IsSmoothCharacter.unitsMap`: smooth characters pull
  back along continuous homomorphisms and push forward along maps of coefficients.
* `TauCeti.IsSmoothCharacter.isOfFinOrder_of_mem_of_isCompact`: the values of a smooth character on
  a compact subgroup have finite order.
* `TauCeti.IsSmoothCharacter.isOpen_singleton_one_of_injective`: an injective smooth character
  forces `{1}` to be open.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group GL(n, F) where F is a
  non-archimedean local field*, Russian Math. Surveys 31:3 (1976), Ch. I §1, 1.19, p. 11.
-/

public section

namespace TauCeti

variable {A G : Type*} [Group G] [TopologicalSpace G]

section Monoid

variable [Monoid A]

/-- A character `χ : G →* Aˣ` of a topological group is *smooth* when its kernel is open. -/
def IsSmoothCharacter (χ : G →* Aˣ) : Prop :=
  IsOpen (χ.ker : Set G)

/-- A character is smooth when its kernel is open. -/
theorem isSmoothCharacter_iff {χ : G →* Aˣ} : IsSmoothCharacter χ ↔ IsOpen (χ.ker : Set G) :=
  Iff.rfl

/-- The trivial character is smooth. -/
@[simp]
theorem isSmoothCharacter_one : IsSmoothCharacter (1 : G →* Aˣ) := by
  simp [isSmoothCharacter_iff, MonoidHom.ker_one]

/-- Every character of a discrete group is smooth. -/
@[simp]
theorem isSmoothCharacter_of_discreteTopology [DiscreteTopology G] (χ : G →* Aˣ) :
    IsSmoothCharacter χ :=
  isSmoothCharacter_iff.2 (isOpen_discrete _)

/-- A smooth character pulls back to a smooth character along a continuous homomorphism. -/
theorem IsSmoothCharacter.comp {H : Type*} [Group H] [TopologicalSpace H] {χ : G →* Aˣ}
    (hχ : IsSmoothCharacter χ) {f : H →* G} (hf : Continuous f) :
    IsSmoothCharacter (χ.comp f) := by
  rw [isSmoothCharacter_iff, ← MonoidHom.comap_ker, Subgroup.coe_comap]
  exact (isSmoothCharacter_iff.1 hχ).preimage hf

/-- An injective smooth character has kernel `{1}`, so `{1}` is open. -/
theorem IsSmoothCharacter.isOpen_singleton_one_of_injective {χ : G →* Aˣ}
    (hχ : IsSmoothCharacter χ) (hinj : Function.Injective χ) : IsOpen ({1} : Set G) := by
  rwa [isSmoothCharacter_iff, (MonoidHom.ker_eq_bot_iff χ).mpr hinj, Subgroup.coe_bot] at hχ

section SeparatelyContinuousMul

variable [SeparatelyContinuousMul G]

/-- A character is smooth exactly when it is continuous for a discrete topology on `Aˣ`. -/
theorem isSmoothCharacter_iff_continuous_of_discreteTopology [TopologicalSpace Aˣ]
    [DiscreteTopology Aˣ] {χ : G →* Aˣ} : IsSmoothCharacter χ ↔ Continuous χ :=
  (MonoidHom.continuous_iff_isOpen_ker χ).symm

/-- A character is smooth exactly when it is continuous for the discrete topology on `Aˣ`. -/
theorem isSmoothCharacter_iff_continuous {χ : G →* Aˣ} :
    IsSmoothCharacter χ ↔ @Continuous G Aˣ _ ⊥ χ := by
  let _ : TopologicalSpace Aˣ := ⊥
  have : DiscreteTopology Aˣ := discreteTopology_bot _
  exact isSmoothCharacter_iff_continuous_of_discreteTopology

/-- A character is smooth exactly when its kernel contains an open subgroup. -/
theorem isSmoothCharacter_iff_exists_openSubgroup {χ : G →* Aˣ} :
    IsSmoothCharacter χ ↔ ∃ U : OpenSubgroup G, (U : Subgroup G) ≤ χ.ker :=
  ⟨fun h ↦ ⟨⟨χ.ker, isSmoothCharacter_iff.1 h⟩, le_rfl⟩, fun ⟨U, hU⟩ ↦
    isSmoothCharacter_iff.2 (Subgroup.isOpen_mono hU U.isOpen)⟩

/-- A character is smooth exactly when it is locally constant. -/
theorem isSmoothCharacter_iff_isLocallyConstant {χ : G →* Aˣ} :
    IsSmoothCharacter χ ↔ IsLocallyConstant (χ : G → Aˣ) :=
  ⟨fun h ↦ χ.isLocallyConstant_of_isOpen_ker (isSmoothCharacter_iff.1 h), fun h ↦
    isSmoothCharacter_iff.2 (by rw [MonoidHom.coe_ker]; exact h.isOpen_fiber 1)⟩

/-- The values of a smooth character `χ : G →* Aˣ`, read in `A`, as a locally constant function
`G → A`. -/
def IsSmoothCharacter.toLocallyConstant {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) :
    LocallyConstant G A :=
  ⟨fun g ↦ χ g, (isSmoothCharacter_iff_isLocallyConstant.1 hχ).comp Units.val⟩

@[simp]
theorem IsSmoothCharacter.coe_toLocallyConstant {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) :
    ⇑hχ.toLocallyConstant = fun g ↦ (χ g : A) :=
  (rfl)

/-- **The values of a smooth character on a compact subgroup have finite order.** -/
theorem IsSmoothCharacter.isOfFinOrder_of_mem_of_isCompact {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ)
    {K : Subgroup G} (hK : IsCompact (K : Set G)) {x : G} (hx : x ∈ K) : IsOfFinOrder (χ x) := by
  -- The kernel is open, so it has finite index in the compact subgroup.
  obtain ⟨j, hj, -, h⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero
    (Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact (isSmoothCharacter_iff.1 hχ) hK) hx
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨j, hj, by simpa using h.1⟩

/-- The pushforward of a smooth character along a homomorphism of coefficient monoids is smooth. -/
theorem IsSmoothCharacter.unitsMap {B : Type*} [Monoid B] {χ : G →* Aˣ}
    (hχ : IsSmoothCharacter χ) (φ : A →* B) : IsSmoothCharacter ((Units.map φ).comp χ) :=
  isSmoothCharacter_iff_isLocallyConstant.2
    ((isSmoothCharacter_iff_isLocallyConstant.1 hχ).comp (Units.map φ))

end SeparatelyContinuousMul

end Monoid

section CommMonoid

variable [CommMonoid A]

/-- The inverse of a character is smooth exactly when the character is. -/
@[simp]
theorem isSmoothCharacter_inv_iff {χ : G →* Aˣ} : IsSmoothCharacter χ⁻¹ ↔ IsSmoothCharacter χ := by
  rw [isSmoothCharacter_iff, isSmoothCharacter_iff, MonoidHom.ker_inv]

/-- The inverse of a smooth character is smooth. -/
theorem IsSmoothCharacter.inv {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) :
    IsSmoothCharacter χ⁻¹ :=
  isSmoothCharacter_inv_iff.2 hχ

variable [SeparatelyContinuousMul G]

/-- The values of a smooth character `χ : G →* Aˣ`, as a unit of the locally constant functions
`G → A`, with inverse the values of `χ⁻¹`. -/
def IsSmoothCharacter.toLocallyConstantUnit {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) :
    (LocallyConstant G A)ˣ where
  val := hχ.toLocallyConstant
  inv := hχ.inv.toLocallyConstant
  val_inv := LocallyConstant.ext fun g ↦ by simp
  inv_val := LocallyConstant.ext fun g ↦ by simp

@[simp]
theorem IsSmoothCharacter.val_toLocallyConstantUnit {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) :
    (hχ.toLocallyConstantUnit : LocallyConstant G A) = hχ.toLocallyConstant :=
  (rfl)

@[simp]
theorem IsSmoothCharacter.val_inv_toLocallyConstantUnit {χ : G →* Aˣ}
    (hχ : IsSmoothCharacter χ) :
    (↑hχ.toLocallyConstantUnit⁻¹ : LocallyConstant G A) = hχ.inv.toLocallyConstant :=
  (rfl)

/-- The product of two smooth characters is smooth. -/
theorem IsSmoothCharacter.mul {χ ψ : G →* Aˣ} (hχ : IsSmoothCharacter χ)
    (hψ : IsSmoothCharacter ψ) : IsSmoothCharacter (χ * ψ) :=
  isSmoothCharacter_iff_isLocallyConstant.2
    ((isSmoothCharacter_iff_isLocallyConstant.1 hχ).mul
      (isSmoothCharacter_iff_isLocallyConstant.1 hψ))

/-- The quotient of two smooth characters is smooth. -/
theorem IsSmoothCharacter.div {χ ψ : G →* Aˣ} (hχ : IsSmoothCharacter χ)
    (hψ : IsSmoothCharacter ψ) : IsSmoothCharacter (χ / ψ) := by
  rw [div_eq_mul_inv]
  exact hχ.mul hψ.inv

/-- A natural power of a smooth character is smooth. -/
theorem IsSmoothCharacter.pow {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) (n : ℕ) :
    IsSmoothCharacter (χ ^ n) :=
  isSmoothCharacter_iff_isLocallyConstant.2
    ((isSmoothCharacter_iff_isLocallyConstant.1 hχ).comp fun a ↦ a ^ n)

/-- An integer power of a smooth character is smooth. -/
theorem IsSmoothCharacter.zpow {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) (n : ℤ) :
    IsSmoothCharacter (χ ^ n) :=
  isSmoothCharacter_iff_isLocallyConstant.2
    ((isSmoothCharacter_iff_isLocallyConstant.1 hχ).comp fun a ↦ a ^ n)

end CommMonoid

end TauCeti
