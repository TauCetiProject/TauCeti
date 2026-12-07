/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Stabilizer
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Basic
public import TauCeti.Topology.Algebra.GroupExtension.FactorSet

/-!
# The Schrödinger representation as an induced representation

Let `B : X × Y → C` be a pairing, `ψ` a character of `C`, and `H(W)` the Heisenberg group of the
symplectic form `ω((x, y), (x', y')) = B x y' - B x' y` on `W = X × Y`, in the half-form
convention `(t, w)(s, v) = (t + s + ½ω(w, v), w + v)`. The Lagrangian `Y` gives the abelian
subgroup `H(Y) = {(t, (0, y))}`, the image of `C × Y` under `LinearMap.heisenbergLagrangianHom`,
with the character `ψ_Y(t, y) = ψ t` (`AddChar.lagrangianCharacter`).

Functions `f : H(W) → V` with `f (h_Y h) = ψ_Y(h_Y) f h` (Mathlib's `Representation.coindV`) are
determined by their values on the section `u ↦ (0, (u, 0))` of `X`: every `(t, (x, y))` is
`(t + ½ B x y, (0, y)) · (0, (x, 0))`, so such an `f` is
`f (t, (x, y)) = ψ (t + ½ B x y) φ x` for `φ u = f (0, (u, 0))`, and conversely this formula is
covariant for every `φ : X → V`. This gives a linear equivalence
`LinearMap.inducedSchroedingerEquiv` between the covariant functions and `X → V`, and right
translation by `h` on covariant functions (Mathlib's `Representation.coind`) becomes the
Schrödinger operator `ρψ(h)` of `LinearMap.schroedinger`
(`LinearMap.inducedSchroedingerEquiv_coind`).

The image `H(Y)` is also a subgroup (`LinearMap.heisenbergLagrangian`) with the character
`ψ_Y(t, (0, y)) = ψ t` (`LinearMap.heisenbergLagrangianCharacter`), and covariance for this
subgroup is the same condition (`LinearMap.coindV_heisenbergLagrangian`), so the equivalence
transports to `LinearMap.inducedSchroedingerSubgroupEquiv`.

The section `u ↦ (0, (u, 0))` and the restriction `y ↦ (0, (0, y))` of
`LinearMap.heisenbergLagrangianHom` to `Y` are the position and modulation homomorphisms
`LinearMap.heisenbergPositionHom` and `LinearMap.heisenbergModulationHom`. For a representation
`ρ` with central character `ψ`, the operators `σ(x) = ρ(0, (x, 0))` and `τ(y) = ρ(0, (0, y))`
satisfy the Heisenberg commutation relation `σ(x) τ(y) = ψ(B x y) τ(y) σ(x)`
(`LinearMap.apply_heisenbergPositionHom_heisenbergModulationHom`).

This is the algebraic part of the induced model: smoothness and compact support modulo `H(Y)`
correspond to local constancy and compact support of `φ` at a nonarchimedean place, which is
`TauCeti.RepresentationTheory.Heisenberg.Schroedinger.CompactInduction`.

## Main definitions

* `LinearMap.heisenbergLagrangianHom`: the inclusion `(t, y) ↦ (t, (0, y))` of `C × Y` into the
  Heisenberg group.
* `LinearMap.heisenbergPositionHom`, `LinearMap.heisenbergModulationHom`: the position elements
  `x ↦ (0, (x, 0))` and the modulation elements `y ↦ (0, (0, y))` of the Heisenberg group.
* `AddChar.lagrangianCharacter`: the character `(t, y) ↦ ψ t` of `C × Y` acting on `V`.
* `LinearMap.inducedSchroedingerEquiv`: covariant functions on the Heisenberg group are functions
  on `X`, by evaluation on the section `u ↦ (0, (u, 0))`.
* `LinearMap.heisenbergLagrangian`: the subgroup `H(Y)` of elements `(t, (0, y))`.
* `LinearMap.heisenbergLagrangianCharacter`: the character `(t, (0, y)) ↦ ψ t` of `H(Y)`.
* `LinearMap.inducedSchroedingerSubgroupEquiv`: the induced model for the subgroup `H(Y)`.

## Main results

* `LinearMap.heisenbergLagrangianHom_injective`, `LinearMap.mem_heisenbergLagrangian_iff`:
  `C × Y` is the subgroup `H(Y)` of elements `(t, (0, y))`.
* `LinearMap.heisenbergLagrangianHom_mul_section`: every element is a product
  `(t + ½ B x y, (0, y)) · (0, (x, 0))` of an element of `H(Y)` and one of the section.
* `LinearMap.heisenbergPositionHom_mul_eq`: the product of a position element with an arbitrary
  element, `(0, (u, 0)) (t, (x, y)) = (t + B u y + ½ B x y, 0) (0, (0, y)) (0, (u + x, 0))`.
* `LinearMap.apply_heisenbergPositionHom_heisenbergModulationHom`,
  `LinearMap.apply_heisenbergModulationHom_heisenbergPositionHom`: the Heisenberg commutation
  relations for a representation with central character `ψ`.
* `LinearMap.inducedSchroedingerEquiv_apply`: the equivalence is `f ↦ (u ↦ f (0, (u, 0)))`.
* `LinearMap.inducedSchroedingerEquiv_symm_apply`: its inverse is
  `φ ↦ ((t, (x, y)) ↦ ψ (t + ½ B x y) φ x)`; in particular `f (t, (u, 0)) = ψ t φ u`.
* `LinearMap.inducedSchroedingerEquiv_coind`: it intertwines right translation with the
  Schrödinger representation.
* `LinearMap.coindV_heisenbergLagrangian`: covariance for `H(Y)` is covariance for
  `LinearMap.heisenbergLagrangianHom`.
* `LinearMap.inducedSchroedingerSubgroupEquiv_symm_apply`,
  `LinearMap.inducedSchroedingerSubgroupEquiv_coind`: the induced model for `H(Y)` has the same
  inverse formula and intertwines right translation with the Schrödinger representation.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.2, Lemma 2.2.
-/

public section

noncomputable section

open Multiplicative TauCeti

attribute [local instance] trivialMulDistribMulAction

namespace AddChar

variable {C Y k : Type*} [AddMonoid C] [AddMonoid Y] [CommSemiring k] (ψ : AddChar C k)
  (V : Type*) [AddCommMonoid V] [Module k V]

/-- The character `(t, y) ↦ ψ t` of `C × Y`, acting on `V` by scalars. -/
def lagrangianCharacter : Representation k (Multiplicative (C × Y)) V where
  toFun p := ψ p.toAdd.1 • LinearMap.id
  map_one' := by ext; simp
  map_mul' p q := by
    ext v
    simp only [toAdd_mul, Prod.fst_add, AddChar.map_add_eq_mul, mul_apply_eq_comp,
      LinearMap.smul_apply, LinearMap.id_apply, mul_smul]

/-- `(t, y)` acts on `V` by the scalar `ψ t`. -/
@[simp]
theorem lagrangianCharacter_apply (p : Multiplicative (C × Y)) (v : V) :
    ψ.lagrangianCharacter (Y := Y) V p v = ψ p.toAdd.1 • v :=
  (rfl)

end AddChar

namespace LinearMap

variable {R X Y C k : Type*} [CommSemiring R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup C] [Module R C] [CommSemiring k]
  [Invertible (2 : R)] (B : X →ₗ[R] Y →ₗ[R] C)

/-- The inclusion `(t, y) ↦ (t, (0, y))` of `C × Y` into the Heisenberg group of `B`, whose image
is the subgroup `H(Y)` of the Lagrangian `Y`. -/
def heisenbergLagrangianHom :
    Multiplicative (C × Y) →*
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension where
  toFun p := ⟨ofAdd p.toAdd.1, ofAdd (0, p.toAdd.2)⟩
  map_one' := rfl
  map_mul' p q := by
    rw [halfForm_mul_eq]
    refine FactorSet.Extension.ext ?_ ?_ <;> simp

/-- `(t, y) ↦ (t, (0, y))`. -/
@[simp]
theorem heisenbergLagrangianHom_apply (p : Multiplicative (C × Y)) :
    B.heisenbergLagrangianHom p = ⟨ofAdd p.toAdd.1, ofAdd (0, p.toAdd.2)⟩ :=
  (rfl)

/-- The inclusion of `C × Y` into the Heisenberg group is injective. -/
theorem heisenbergLagrangianHom_injective : Function.Injective B.heisenbergLagrangianHom := by
  intro p q hpq
  have h₁ := congrArg (fun h ↦ h.left.toAdd) hpq
  have h₂ := congrArg (fun h ↦ h.right.toAdd.2) hpq
  simp only [heisenbergLagrangianHom_apply, toAdd_ofAdd] at h₁ h₂
  exact toAdd.injective (Prod.ext h₁ h₂)

/-- Every element of the Heisenberg group is a product of an element of `H(Y)` and an element of
the section `u ↦ (0, (u, 0))`: `(t, (x, y)) = (t + ½ B x y, (0, y)) · (0, (x, 0))`. -/
theorem heisenbergLagrangianHom_mul_section
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :
    B.heisenbergLagrangianHom
        (ofAdd (h.left.toAdd + ⅟(2 : R) • B h.right.toAdd.1 h.right.toAdd.2, h.right.toAdd.2)) *
      ⟨1, ofAdd (h.right.toAdd.1, 0)⟩ = h := by
  rw [halfForm_mul_eq]
  refine FactorSet.Extension.ext ?_ ?_ <;> simp

/-- The position elements `x ↦ (0, (x, 0))` of the Heisenberg group of `B`, the section
`u ↦ (0, (u, 0))` of the induced model. -/
def heisenbergPositionHom :
    Multiplicative X →*
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension where
  toFun x := ⟨1, ofAdd (x.toAdd, 0)⟩
  map_one' := rfl
  map_mul' x x' := by
    rw [halfForm_mul_eq]
    refine FactorSet.Extension.ext ?_ ?_ <;> simp

/-- `x ↦ (0, (x, 0))`. -/
@[simp]
theorem heisenbergPositionHom_apply (x : Multiplicative X) :
    B.heisenbergPositionHom x = ⟨1, ofAdd (x.toAdd, 0)⟩ :=
  (rfl)

/-- The modulation elements `y ↦ (0, (0, y))` of the Heisenberg group of `B`, the restriction of
`LinearMap.heisenbergLagrangianHom` to `Y`. -/
def heisenbergModulationHom :
    Multiplicative Y →*
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension where
  toFun y := ⟨1, ofAdd (0, y.toAdd)⟩
  map_one' := rfl
  map_mul' y y' := by
    rw [halfForm_mul_eq]
    refine FactorSet.Extension.ext ?_ ?_ <;> simp

/-- `y ↦ (0, (0, y))`. -/
@[simp]
theorem heisenbergModulationHom_apply (y : Multiplicative Y) :
    B.heisenbergModulationHom y = ⟨1, ofAdd (0, y.toAdd)⟩ :=
  (rfl)

/-- `(0, (u, 0)) (t, (x, y)) = (t + B u y + ½ B x y, 0) (0, (0, y)) (0, (u + x, 0))`. -/
theorem heisenbergPositionHom_mul_eq (u : X)
    (p : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :
    B.heisenbergPositionHom (ofAdd u) * p =
      FactorSet.inl _ (ofAdd (p.left.toAdd + B u p.right.toAdd.2 +
          ⅟(2 : R) • B p.right.toAdd.1 p.right.toAdd.2)) *
        (B.heisenbergModulationHom (ofAdd p.right.toAdd.2) *
          B.heisenbergPositionHom (ofAdd (u + p.right.toAdd.1))) := by
  refine FactorSet.Extension.ext (toAdd.injective ?_) ?_
  · -- `b - ½ b = ½ b`.
    have h : B u p.right.toAdd.2 + -(⅟(2 : R) • B u p.right.toAdd.2) =
        ⅟(2 : R) • B u p.right.toAdd.2 := by
      rw [← sub_eq_add_neg, sub_eq_iff_eq_add, ← add_smul, invOf_two_add_invOf_two, one_smul]
    simp [BilinMap.bilinearFactorSet_apply, polarizedForm_apply, add_assoc, h]
  · refine toAdd.injective (Prod.ext ?_ ?_) <;> simp

section Continuous

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace C]

/-- The position elements depend continuously on `x`, for the product topology on the Heisenberg
group. -/
theorem continuous_heisenbergPositionHom : Continuous B.heisenbergPositionHom :=
  FactorSet.Extension.isInducing_leftRight.continuous_iff.2 <|
    continuous_const.prodMk (continuous_ofAdd.comp (continuous_toAdd.prodMk continuous_const))

/-- The modulation elements depend continuously on `y`, for the product topology on the
Heisenberg group. -/
theorem continuous_heisenbergModulationHom : Continuous B.heisenbergModulationHom :=
  FactorSet.Extension.isInducing_leftRight.continuous_iff.2 <|
    continuous_const.prodMk (continuous_ofAdd.comp (continuous_const.prodMk continuous_toAdd))

end Continuous

section Commutation

variable {B} {E : Type*} [AddCommMonoid E] [Module k E] {ψ : AddChar C k}
  {ρ : Representation k
    (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E}

/-- The action of a position element on `ρ p ξ`, for a representation `ρ` with central character
`ψ`, read off from `LinearMap.heisenbergPositionHom_mul_eq`. -/
theorem apply_heisenbergPositionHom_apply
    (hρ : ∀ (t : C) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) (u : X)
    (p : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    (ξ : E) :
    ρ (B.heisenbergPositionHom (ofAdd u)) (ρ p ξ) =
      ψ (p.left.toAdd + B u p.right.toAdd.2 + ⅟(2 : R) • B p.right.toAdd.1 p.right.toAdd.2) •
        ρ (B.heisenbergModulationHom (ofAdd p.right.toAdd.2))
          (ρ (B.heisenbergPositionHom (ofAdd (u + p.right.toAdd.1))) ξ) := by
  rw [← mul_apply_eq_comp, ← map_mul, heisenbergPositionHom_mul_eq, map_mul,
    mul_apply_eq_comp, hρ, map_mul, mul_apply_eq_comp]

/-- **The Heisenberg commutation relation** `σ(x) τ(y) = ψ(B x y) τ(y) σ(x)` for the position
operators `σ(x) = ρ(0, (x, 0))` and modulation operators `τ(y) = ρ(0, (0, y))` of a representation
`ρ` with central character `ψ`. -/
theorem apply_heisenbergPositionHom_heisenbergModulationHom
    (hρ : ∀ (t : C) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) (x : X) (y : Y)
    (ξ : E) :
    ρ (B.heisenbergPositionHom (ofAdd x)) (ρ (B.heisenbergModulationHom (ofAdd y)) ξ) =
      ψ (B x y) •
        ρ (B.heisenbergModulationHom (ofAdd y)) (ρ (B.heisenbergPositionHom (ofAdd x)) ξ) := by
  simpa using apply_heisenbergPositionHom_apply hρ x (B.heisenbergModulationHom (ofAdd y)) ξ

/-- The Heisenberg commutation relation in the order `τ(y) σ(x) = ψ(B (-x) y) σ(x) τ(y)`. -/
theorem apply_heisenbergModulationHom_heisenbergPositionHom
    (hρ : ∀ (t : C) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) (x : X) (y : Y)
    (ξ : E) :
    ρ (B.heisenbergModulationHom (ofAdd y)) (ρ (B.heisenbergPositionHom (ofAdd x)) ξ) =
      ψ (B (-x) y) •
        ρ (B.heisenbergPositionHom (ofAdd x)) (ρ (B.heisenbergModulationHom (ofAdd y)) ξ) := by
  have h := congrArg (ρ (B.heisenbergPositionHom (ofAdd x)))
    (apply_heisenbergPositionHom_heisenbergModulationHom hρ (-x) y
      (ρ (B.heisenbergPositionHom (ofAdd x)) ξ))
  rwa [ofAdd_neg, map_inv, Representation.inv_self_apply, Representation.self_inv_apply,
    map_smul] at h

/-- The modulation operators `τ(y) = ρ(0, (0, y))` commute with each other. -/
theorem apply_heisenbergModulationHom_comm (y y' : Multiplicative Y) (ξ : E) :
    ρ (B.heisenbergModulationHom y) (ρ (B.heisenbergModulationHom y') ξ) =
      ρ (B.heisenbergModulationHom y') (ρ (B.heisenbergModulationHom y) ξ) := by
  rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm, map_mul, map_mul,
    mul_apply_eq_comp]

end Commutation

variable (ψ : AddChar C k) (V : Type*) [AddCommMonoid V] [Module k V]

/-- The covariant function `(t, (x, y)) ↦ ψ (t + ½ B x y) φ x` attached to `φ : X → V`. -/
private def inducedFun (φ : X → V)
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) : V :=
  ψ (h.left.toAdd + ⅟(2 : R) • B h.right.toAdd.1 h.right.toAdd.2) • φ h.right.toAdd.1

private theorem inducedFun_mem (φ : X → V) :
    inducedFun B ψ V φ ∈
      Representation.coindV B.heisenbergLagrangianHom (ψ.lagrangianCharacter (Y := Y) V) := by
  rw [Representation.mem_coindV]
  intro p h
  have key := add_rotate p.toAdd.1 h.left.toAdd (⅟(2 : R) • B h.right.toAdd.1 h.right.toAdd.2)
  simp [inducedFun, halfForm_mul_eq, smul_smul, ← AddChar.map_add_eq_mul, key]

/-- **The induced model of the Schrödinger representation.** Functions `f` on the Heisenberg
group with `f ((t, (0, y)) h) = ψ t f h` are functions on `X`, by evaluation on the section
`u ↦ (0, (u, 0))`; the inverse sends `φ` to `(t, (x, y)) ↦ ψ (t + ½ B x y) φ x`. -/
def inducedSchroedingerEquiv :
    Representation.coindV B.heisenbergLagrangianHom (ψ.lagrangianCharacter (Y := Y) V) ≃ₗ[k]
      (X → V) where
  toFun f u := f.val ⟨1, ofAdd (u, 0)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := ⟨inducedFun B ψ V φ, inducedFun_mem B ψ V φ⟩
  left_inv f := by
    ext h
    have hf := f.property (ofAdd (h.left.toAdd + ⅟(2 : R) • B h.right.toAdd.1 h.right.toAdd.2,
      h.right.toAdd.2)) ⟨1, ofAdd (h.right.toAdd.1, 0)⟩
    rw [heisenbergLagrangianHom_mul_section] at hf
    rw [hf]
    simp [inducedFun]
  right_inv φ := by
    ext u
    simp [inducedFun]

/-- The induced model evaluates a covariant function on the section `u ↦ (0, (u, 0))`. -/
@[simp]
theorem inducedSchroedingerEquiv_apply
    (f : Representation.coindV B.heisenbergLagrangianHom (ψ.lagrangianCharacter (Y := Y) V))
    (u : X) :
    B.inducedSchroedingerEquiv ψ V f u = f.val ⟨1, ofAdd (u, 0)⟩ :=
  (rfl)

/-- The covariant function attached to `φ` is `(t, (x, y)) ↦ ψ (t + ½ B x y) φ x`. -/
@[simp]
theorem inducedSchroedingerEquiv_symm_apply (φ : X → V)
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :
    ((B.inducedSchroedingerEquiv ψ V).symm φ).val h =
      ψ (h.left.toAdd + ⅟(2 : R) • B h.right.toAdd.1 h.right.toAdd.2) • φ h.right.toAdd.1 :=
  (rfl)

/-- On the section `(t, (u, 0))`, the covariant function attached to `φ` is `ψ t φ u`. -/
theorem inducedSchroedingerEquiv_symm_apply_section (φ : X → V) (t : C) (u : X) :
    ((B.inducedSchroedingerEquiv ψ V).symm φ).val ⟨ofAdd t, ofAdd (u, 0)⟩ = ψ t • φ u := by
  simp

/-- **The induced model intertwines right translation with the Schrödinger representation.** -/
theorem inducedSchroedingerEquiv_coind
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    (f : Representation.coindV B.heisenbergLagrangianHom (ψ.lagrangianCharacter (Y := Y) V)) :
    B.inducedSchroedingerEquiv ψ V (Representation.coind _ _ h f) =
      B.schroedinger ψ V h (B.inducedSchroedingerEquiv ψ V f) := by
  ext u
  obtain ⟨φ, rfl⟩ := (B.inducedSchroedingerEquiv ψ V).symm.surjective f
  have key : h.left.toAdd + ⅟(2 : R) • B u h.right.toAdd.2 +
      (⅟(2 : R) • B u h.right.toAdd.2 + ⅟(2 : R) • B h.right.toAdd.1 h.right.toAdd.2) =
      h.left.toAdd + B u h.right.toAdd.2 + ⅟(2 : R) • B h.right.toAdd.1 h.right.toAdd.2 := by
    linear_combination (norm := abel) invOf_two_smul_add_invOf_two_smul R (B u h.right.toAdd.2)
  simp [schroedinger_apply, halfForm_mul_eq, smul_add, key]

/-! ### The subgroup `H(Y)` and its character -/

/-- The subgroup `H(Y)` of elements `(t, (0, y))` of the Heisenberg group of `B`, the image of
`LinearMap.heisenbergLagrangianHom`. -/
def heisenbergLagrangian :
    Subgroup (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension :=
  B.heisenbergLagrangianHom.range

/-- `H(Y)` consists of the elements whose `X`-coordinate vanishes. -/
@[simp]
theorem mem_heisenbergLagrangian_iff
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :
    h ∈ B.heisenbergLagrangian ↔ h.right.toAdd.1 = 0 := by
  refine ⟨?_, fun hh ↦ ⟨ofAdd (h.left.toAdd, h.right.toAdd.2), ?_⟩⟩
  · rintro ⟨p, rfl⟩
    simp
  · refine FactorSet.Extension.ext ?_ (toAdd.injective (Prod.ext ?_ rfl))
    · simp
    · simp [hh]

/-- The character `(t, (0, y)) ↦ ψ t` of `H(Y)`, acting on `V` by scalars. -/
def heisenbergLagrangianCharacter : Representation k B.heisenbergLagrangian V where
  toFun h := ψ h.val.left.toAdd • LinearMap.id
  map_one' := by ext; simp
  map_mul' h h' := by
    ext v
    -- The cocycle term `½ (B x y' - B x' y)` vanishes, since `x = x' = 0` on `H(Y)`.
    have hx := (B.mem_heisenbergLagrangian_iff _).mp h.property
    have hx' := (B.mem_heisenbergLagrangian_iff _).mp h'.property
    simpa [halfForm_mul_eq, hx, hx', AddChar.map_add_eq_mul, mul_smul] using smul_comm _ _ v

/-- `(t, (0, y))` acts on `V` by the scalar `ψ t`. -/
@[simp]
theorem heisenbergLagrangianCharacter_apply (h : B.heisenbergLagrangian) (v : V) :
    B.heisenbergLagrangianCharacter ψ V h v = ψ h.val.left.toAdd • v :=
  (rfl)

/-- Covariance under the subgroup `H(Y)` with the character `ψ_Y` is covariance along
`LinearMap.heisenbergLagrangianHom` with the character `AddChar.lagrangianCharacter`. -/
theorem coindV_heisenbergLagrangian :
    Representation.coindV B.heisenbergLagrangian.subtype (B.heisenbergLagrangianCharacter ψ V) =
      Representation.coindV B.heisenbergLagrangianHom (ψ.lagrangianCharacter (Y := Y) V) := by
  ext f
  simp only [Representation.mem_coindV]
  refine ⟨fun hf p g ↦ ?_, fun hf h g ↦ ?_⟩
  · simpa using hf ⟨B.heisenbergLagrangianHom p, p, rfl⟩ g
  · obtain ⟨p, hp⟩ := h.property
    simpa [← hp] using hf p g

/-- **The induced model for the subgroup `H(Y)`.** Functions `f` on the Heisenberg group with
`f ((t, (0, y)) h) = ψ t f h` are functions on `X`, by evaluation on the section
`u ↦ (0, (u, 0))`. -/
def inducedSchroedingerSubgroupEquiv :
    Representation.coindV B.heisenbergLagrangian.subtype (B.heisenbergLagrangianCharacter ψ V) ≃ₗ[k]
      (X → V) :=
  (LinearEquiv.ofEq _ _ (B.coindV_heisenbergLagrangian ψ V)).trans
    (B.inducedSchroedingerEquiv ψ V)

/-- The induced model evaluates a covariant function on the section `u ↦ (0, (u, 0))`. -/
@[simp]
theorem inducedSchroedingerSubgroupEquiv_apply
    (f : Representation.coindV B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V)) (u : X) :
    B.inducedSchroedingerSubgroupEquiv ψ V f u = f.val ⟨1, ofAdd (u, 0)⟩ := by
  rw [inducedSchroedingerSubgroupEquiv, LinearEquiv.trans_apply, inducedSchroedingerEquiv_apply,
    LinearEquiv.coe_ofEq_apply]

/-- The covariant function attached to `φ` is `(t, (x, y)) ↦ ψ (t + ½ B x y) φ x`. -/
@[simp]
theorem inducedSchroedingerSubgroupEquiv_symm_apply (φ : X → V)
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :
    ((B.inducedSchroedingerSubgroupEquiv ψ V).symm φ).val h =
      ψ (h.left.toAdd + ⅟(2 : R) • B h.right.toAdd.1 h.right.toAdd.2) • φ h.right.toAdd.1 := by
  rw [inducedSchroedingerSubgroupEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply, inducedSchroedingerEquiv_symm_apply]

/-- **The induced model intertwines right translation with the Schrödinger representation.** -/
theorem inducedSchroedingerSubgroupEquiv_coind
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    (f : Representation.coindV B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V)) :
    B.inducedSchroedingerSubgroupEquiv ψ V (Representation.coind _ _ h f) =
      B.schroedinger ψ V h (B.inducedSchroedingerSubgroupEquiv ψ V f) := by
  -- `LinearEquiv.ofEq` keeps the underlying function, and both coinductions send it to
  -- `g ↦ f (g * h)`, so the two sides agree pointwise by definition.
  have hcoind : LinearEquiv.ofEq _ _ (B.coindV_heisenbergLagrangian ψ V)
      (Representation.coind _ _ h f) =
        Representation.coind _ _ h (LinearEquiv.ofEq _ _ (B.coindV_heisenbergLagrangian ψ V) f) :=
    Subtype.ext rfl
  rw [inducedSchroedingerSubgroupEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, hcoind,
    inducedSchroedingerEquiv_coind]

/-- `h` fixes a covariant function `f` exactly when its Schrödinger operator fixes the function
`φ` on `X` attached to `f`. -/
theorem mem_stabilizer_coind_heisenbergLagrangian_iff
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    (f : Representation.coindV B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V)) :
    h ∈ (Representation.coind B.heisenbergLagrangian.subtype
        (B.heisenbergLagrangianCharacter ψ V)).stabilizer f ↔
      B.schroedinger ψ V h (B.inducedSchroedingerSubgroupEquiv ψ V f) =
        B.inducedSchroedingerSubgroupEquiv ψ V f := by
  rw [Representation.mem_stabilizer, ← inducedSchroedingerSubgroupEquiv_coind,
    (B.inducedSchroedingerSubgroupEquiv ψ V).injective.eq_iff]

/-- The function on `X` attached to a covariant function `f` vanishes at the `X`-coordinate of `h`
exactly when `f` vanishes at `h`. -/
theorem inducedSchroedingerSubgroupEquiv_ne_zero_iff
    (f : Representation.coindV B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V))
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :
    B.inducedSchroedingerSubgroupEquiv ψ V f h.right.toAdd.1 ≠ 0 ↔ f.val h ≠ 0 := by
  obtain ⟨φ, rfl⟩ := (B.inducedSchroedingerSubgroupEquiv ψ V).symm.surjective f
  rw [inducedSchroedingerSubgroupEquiv_symm_apply, LinearEquiv.apply_symm_apply, Ne, Ne,
    (ψ.val_isUnit _).smul_eq_zero]

/-- An element with `X`-coordinate `u` lies in the coset of `(0, (u, 0))`, the value of the
canonical section at `(u, 0)`, modulo `H(Y)`. -/
theorem mk_eq_mk_canonicalSection_of_right_fst_eq
    {h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension} {u : X}
    (hu : h.right.toAdd.1 = u) :
    QuotientGroup.mk (s := B.heisenbergLagrangian) h =
      QuotientGroup.mk (s := B.heisenbergLagrangian)
        ((⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.canonicalSection
          (ofAdd (u, 0))) := by
  rw [FactorSet.canonicalSection_apply, QuotientGroup.eq, mem_heisenbergLagrangian_iff,
    halfForm_mul_eq]
  simp [hu]

end LinearMap
