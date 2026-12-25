/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RepresentationTheory.Equiv
public import TauCeti.RepresentationTheory.AsModule

/-!
# Representations with a freely permuted or monomial basis

Let `ρ` be a representation of a monoid `G` with a basis `b` whose index set is identified with
`Σ _ : ι, G`, so that every basis vector is `b ⟨i, h⟩` for a label `i` and a group element `h`. If
`ρ g` sends `b ⟨i, h⟩` to `b ⟨i, g * h⟩`, then `ρ` is the free representation on `ι`: the
generator `single i (single h 1)` of `Representation.free k G ι` corresponds to `b ⟨i, h⟩`
(`Representation.freeEquivOfBasis`), so the coefficient of `h` in the `i`-th component of the
image of a vector is its coordinate at `b ⟨i, h⟩`
(`Representation.coeff_freeEquivOfBasis_symm_apply`).

When `G` is a group and `ρ g` only sends each `b ⟨i, h⟩` to a scalar multiple of `b ⟨i, g * h⟩`,
the group laws force those scalars to be units (`Representation.unitOfApplyBasisEqSMul`).
Rescaling the basis vector at `⟨i, h⟩` to `ρ h (b ⟨i, 1⟩)` therefore produces a new basis freely
permuted by `G` without scalars, so `ρ` is still equivalent to the free representation on `ι`, with
the generator `single i (single h 1)` corresponding to `ρ h (b ⟨i, 1⟩)`
(`Representation.freeEquivOfMonomialBasis`).

An equivalence `e` of the free representation on `ι` with `ρ` makes the `k[G]`-module of `ρ` free
on `ι`: the basis vector at `i` of `Representation.asModuleBasisOfFreeEquiv e` is the image under
`e` of the generator `single i (single 1 1)`.

## Main definitions

* `Representation.freeEquivOfBasis`: a basis freely permuted by the action identifies the
  representation with the free representation on the labels.
* `Representation.unitOfApplyBasisEqSMul`: packages a scalar by which a group element carries one
  basis vector to another, together with the scalar for its inverse, as a unit in `kˣ`.
* `Representation.monomialRescaledBasis`: rescaling a monomial basis along group translates so
  that the group permutes the rescaled basis without scalars.
* `Representation.freeEquivOfMonomialBasis`: a basis on which a group acts monomially and freely on
  the index set identifies the representation with the free representation on the labels.
* `Representation.asModuleBasisOfFreeEquiv`: an equivalence with the free representation on `ι`
  gives a `k[G]`-basis of the module of the representation, indexed by `ι`.
-/

public section

noncomputable section

open Finsupp

namespace Representation

section Basis

variable {k G V ι X : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V) (b : Module.Basis X k V) (e : (Σ _ : ι, G) ≃ X)
  (hb : ∀ (g h : G) (i : ι), ρ g (b (e ⟨i, h⟩)) = b (e ⟨i, g * h⟩))

omit [Monoid G] in
/-- The basis equivalence underlying `Representation.freeEquivOfBasis` sends the generator
`single i (single h 1)` to the basis vector `b (e ⟨i, h⟩)`. -/
private lemma basisEquiv_single (i : ι) (h : G) :
    (Finsupp.basis fun _ ↦ MonoidAlgebra.basis G k).equiv b e
        (Finsupp.single i (MonoidAlgebra.single h 1)) = b (e ⟨i, h⟩) := by
  simpa only [Finsupp.coe_basis, MonoidAlgebra.basis_apply] using
    Module.Basis.equiv_apply (b := Finsupp.basis fun _ ↦ MonoidAlgebra.basis G k) (i := ⟨i, h⟩)
      b e

/-- **A representation with a freely permuted basis is free.** If the basis `b` of `ρ` is indexed,
through `e`, by `Σ _ : ι, G`, and `ρ g` sends `b (e ⟨i, h⟩)` to `b (e ⟨i, g * h⟩)`, then `ρ` is
equivalent to the free representation on `ι`, the generator `single i (single h 1)` corresponding
to `b (e ⟨i, h⟩)`. -/
def freeEquivOfBasis : (free k G ι).Equiv ρ :=
  .mk ((Finsupp.basis fun _ ↦ MonoidAlgebra.basis G k).equiv b e) fun g ↦
    (Finsupp.basis fun _ ↦ MonoidAlgebra.basis G k).ext fun x ↦ by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
        Finsupp.coe_basis,
        MonoidAlgebra.basis_apply, free_single_single, basisEquiv_single, hb]

/-- The generator `single i (single h r)` of the free representation corresponds to
`r • b (e ⟨i, h⟩)`. -/
@[simp]
theorem freeEquivOfBasis_single (i : ι) (h : G) (r : k) :
    ρ.freeEquivOfBasis b e hb (Finsupp.single i (MonoidAlgebra.single h r)) = r • b (e ⟨i, h⟩) := by
  rw [freeEquivOfBasis, Equiv.mk_apply, ← basisEquiv_single b e i h, ← map_smul,
    Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- The basis vector `b (e ⟨i, h⟩)` corresponds to the generator `single i (single h 1)` of the
free representation. -/
@[simp]
theorem freeEquivOfBasis_symm_basis (i : ι) (h : G) :
    (ρ.freeEquivOfBasis b e hb).symm (b (e ⟨i, h⟩)) =
      Finsupp.single i (MonoidAlgebra.single h 1) := by
  rw [← one_smul k (b (e ⟨i, h⟩)), ← freeEquivOfBasis_single ρ b e hb]
  exact (ρ.freeEquivOfBasis b e hb).symm_apply_apply _

/-- The coefficient of `h` in the `i`-th component of the image of a vector `x` in the free
representation is the coordinate of `x` at the basis vector `b (e ⟨i, h⟩)`. -/
@[simp]
theorem coeff_freeEquivOfBasis_symm_apply (x : V) (i : ι) (h : G) :
    ((ρ.freeEquivOfBasis b e hb).symm x i).coeff h = b.repr x (e ⟨i, h⟩) := by
  -- In the reindexed generator basis, the coordinates of the image of `x` are those of `x` in `b`.
  have key : ((Finsupp.basis fun _ ↦ MonoidAlgebra.basis G k).reindex e).repr
      ((ρ.freeEquivOfBasis b e hb).symm x) = b.repr x :=
    -- `(freeEquivOfBasis).symm` is `b.equiv _ e.symm`, which is `b.repr` followed by the inverse
    -- of the coordinates in the reindexed generator basis.
    LinearEquiv.apply_symm_apply _ _
  rw [← key, Module.Basis.repr_reindex_apply, e.symm_apply_apply, Finsupp.basis_repr]
  -- The coordinates in `MonoidAlgebra.basis` are the coefficients, by definition.
  rfl

end Basis

section Monomial

/-- **Scalars of a monomial group action on a basis are units.** If `ρ g` sends `b x` to `c • b y`
and `ρ g⁻¹` sends `b y` to `d • b x`, this packages `c` with inverse `d` as a unit in `kˣ`. -/
def unitOfApplyBasisEqSMul {k G V X : Type*} [Semiring k] [Group G]
    [AddCommMonoid V] [Module k V] (ρ : Representation k G V) (b : Module.Basis X k V)
    {g : G} {x y : X} {c d : k} (hxy : ρ g (b x) = c • b y) (hyx : ρ g⁻¹ (b y) = d • b x) :
    kˣ where
  val := c
  inv := d
  val_inv := by
    apply b.linearIndependent.smul_left_injective x
    have h := ρ.inv_self_apply g (b x)
    rw [hxy, map_smul, hyx, ← mul_smul] at h
    simpa [one_smul] using h
  inv_val := by
    apply b.linearIndependent.smul_left_injective y
    have h := ρ.self_inv_apply g (b y)
    rw [hyx, map_smul, hxy, ← mul_smul] at h
    simpa [one_smul] using h

/-- The underlying scalar of `Representation.unitOfApplyBasisEqSMul` is `c`. -/
@[simp]
theorem val_unitOfApplyBasisEqSMul {k G V X : Type*} [Semiring k] [Group G]
    [AddCommMonoid V] [Module k V] (ρ : Representation k G V) (b : Module.Basis X k V)
    {g : G} {x y : X} {c d : k} (hxy : ρ g (b x) = c • b y) (hyx : ρ g⁻¹ (b y) = d • b x) :
    (ρ.unitOfApplyBasisEqSMul b hxy hyx : k) = c :=
  (rfl)

/-- The inverse scalar of `Representation.unitOfApplyBasisEqSMul` is `d`. -/
@[simp]
theorem val_inv_unitOfApplyBasisEqSMul {k G V X : Type*} [Semiring k] [Group G]
    [AddCommMonoid V] [Module k V] (ρ : Representation k G V) (b : Module.Basis X k V)
    {g : G} {x y : X} {c d : k} (hxy : ρ g (b x) = c • b y) (hyx : ρ g⁻¹ (b y) = d • b x) :
    (↑(ρ.unitOfApplyBasisEqSMul b hxy hyx)⁻¹ : k) = d :=
  (rfl)

section Rescale

variable {k G V ι X : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V) (b : Module.Basis X k V) (e : (Σ _ : ι, G) ≃ X)
  (hb : ∀ (g h : G) (i : ι), ∃ c : k, ρ g (b (e ⟨i, h⟩)) = c • b (e ⟨i, g * h⟩))

include hb in
/-- The scalar relating `ρ g (b (e ⟨i, h⟩))` to `b (e ⟨i, g * h⟩)` is its coordinate at
`e ⟨i, g * h⟩`. -/
private lemma apply_basis_eq_repr_smul (g h : G) (i : ι) :
    ρ g (b (e ⟨i, h⟩)) = b.repr (ρ g (b (e ⟨i, h⟩))) (e ⟨i, g * h⟩) • b (e ⟨i, g * h⟩) := by
  obtain ⟨c, hc⟩ := hb g h i
  have hrepr : b.repr (ρ g (b (e ⟨i, h⟩))) (e ⟨i, g * h⟩) = c := by
    rw [hc, ← b.repr_symm_single, b.repr.apply_symm_apply, Finsupp.single_eq_same]
  rw [hrepr, hc]

/-- **Rescaling a monomial basis along group translates.** Given a basis `b` on which `G` acts
monomially along `e`, rescales `b` so that the basis vector at `e ⟨i, h⟩` is
`ρ h (b (e ⟨i, 1⟩))`. -/
def monomialRescaledBasis : Module.Basis X k V :=
  b.unitsSMul fun x ↦
    let h1 : ρ (e.symm x).2 (b (e ⟨(e.symm x).1, 1⟩)) =
        b.repr (ρ (e.symm x).2 (b (e ⟨(e.symm x).1, 1⟩))) x • b x := by
      have h := apply_basis_eq_repr_smul ρ b e hb (e.symm x).2 1 (e.symm x).1
      rwa [mul_one, _root_.Equiv.apply_symm_apply] at h
    let h2 : ρ (e.symm x).2⁻¹ (b x) =
        b.repr (ρ (e.symm x).2⁻¹ (b x)) (e ⟨(e.symm x).1, 1⟩) • b (e ⟨(e.symm x).1, 1⟩) := by
      have h := apply_basis_eq_repr_smul ρ b e hb (e.symm x).2⁻¹ (e.symm x).2 (e.symm x).1
      rwa [inv_mul_cancel, _root_.Equiv.apply_symm_apply] at h
    ρ.unitOfApplyBasisEqSMul b h1 h2

/-- The rescaled basis `Representation.monomialRescaledBasis` sends `e ⟨i, h⟩` to
`ρ h (b (e ⟨i, 1⟩))`. -/
@[simp]
theorem monomialRescaledBasis_apply (i : ι) (h : G) :
    ρ.monomialRescaledBasis b e hb (e ⟨i, h⟩) = ρ h (b (e ⟨i, 1⟩)) := by
  rw [monomialRescaledBasis, Module.Basis.unitsSMul_apply, Units.smul_def,
    val_unitOfApplyBasisEqSMul, e.symm_apply_apply]
  have h1 := apply_basis_eq_repr_smul ρ b e hb h 1 i
  rw [mul_one] at h1
  exact h1.symm

end Rescale

variable {k G V ι X : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V) (b : Module.Basis X k V) (e : (Σ _ : ι, G) ≃ X)
  (hb : ∀ (g h : G) (i : ι), ∃ c : k, ρ g (b (e ⟨i, h⟩)) = c • b (e ⟨i, g * h⟩))

/-- **A representation with a freely permuted monomial basis is free.** If the basis `b` of `ρ` is
indexed, through `e`, by `Σ _ : ι, G`, and `ρ g` sends each `b (e ⟨i, h⟩)` to a scalar multiple of
`b (e ⟨i, g * h⟩)`, then `ρ` is equivalent to the free representation on `ι`, the generator
`single i (single h 1)` corresponding to `ρ h (b (e ⟨i, 1⟩))`. -/
def freeEquivOfMonomialBasis : (free k G ι).Equiv ρ :=
  ρ.freeEquivOfBasis (monomialRescaledBasis ρ b e hb) e fun g h i ↦ by
    rw [monomialRescaledBasis_apply, monomialRescaledBasis_apply, ← mul_apply_eq_comp,
      ← map_mul]

/-- The single-supported element `single i (single h r)` of the free representation corresponds
to `r • ρ h (b (e ⟨i, 1⟩))`. -/
@[simp]
theorem freeEquivOfMonomialBasis_single (i : ι) (h : G) (r : k) :
    ρ.freeEquivOfMonomialBasis b e hb (Finsupp.single i (MonoidAlgebra.single h r)) =
      r • ρ h (b (e ⟨i, 1⟩)) := by
  rw [freeEquivOfMonomialBasis, freeEquivOfBasis_single, monomialRescaledBasis_apply]

/-- The translated representative `ρ h (b (e ⟨i, 1⟩))` corresponds to the generator
`single i (single h 1)` of the free representation. -/
@[simp]
theorem freeEquivOfMonomialBasis_symm_apply_basis (i : ι) (h : G) :
    (ρ.freeEquivOfMonomialBasis b e hb).symm (ρ h (b (e ⟨i, 1⟩))) =
      Finsupp.single i (MonoidAlgebra.single h 1) := by
  rw [freeEquivOfMonomialBasis, ← monomialRescaledBasis_apply ρ b e hb i h]
  exact ρ.freeEquivOfBasis_symm_basis (monomialRescaledBasis ρ b e hb) e _ i h

/-- The basis vector `b (e ⟨i, 1⟩)` corresponds to the generator `single i (single 1 1)` of the
free representation. -/
@[simp]
theorem freeEquivOfMonomialBasis_symm_basis_one (i : ι) :
    (ρ.freeEquivOfMonomialBasis b e hb).symm (b (e ⟨i, 1⟩)) =
      Finsupp.single i (MonoidAlgebra.single 1 1) := by
  simpa only [map_one, one_apply_eq_self] using
    freeEquivOfMonomialBasis_symm_apply_basis ρ b e hb i 1

/-- The basis vector `b (e ⟨i, h⟩)` corresponds to `single i (single h c)`, where `c` is the
coordinate of `ρ h⁻¹ (b (e ⟨i, h⟩))` at `e ⟨i, 1⟩`. -/
theorem freeEquivOfMonomialBasis_symm_basis (i : ι) (h : G) :
    (ρ.freeEquivOfMonomialBasis b e hb).symm (b (e ⟨i, h⟩)) =
      Finsupp.single i (MonoidAlgebra.single h
        (b.repr (ρ h⁻¹ (b (e ⟨i, h⟩))) (e ⟨i, 1⟩))) := by
  apply EquivLike.injective (ρ.freeEquivOfMonomialBasis b e hb)
  rw [Equiv.apply_symm_apply, freeEquivOfMonomialBasis_single, ← map_smul]
  have hinv := apply_basis_eq_repr_smul ρ b e hb h⁻¹ h i
  rw [inv_mul_cancel] at hinv
  rw [← hinv, ρ.self_inv_apply]

end Monomial

section AsModule

variable {k G V ι : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  {ρ : Representation k G V}

/-- The vector of `Representation.freeAsModuleBasis` at `i` is the generator
`single i (single 1 1)` of the free representation. -/
theorem asModuleEquiv_freeAsModuleBasis (i : ι) :
    (free k G ι).asModuleEquiv (freeAsModuleBasis k G ι i) =
      Finsupp.single i (MonoidAlgebra.single 1 1) :=
  (rfl)

/-- The coordinates of a vector in `Representation.freeAsModuleBasis` are its components in
`ι →₀ k[G]`. -/
@[simp]
theorem freeAsModuleBasis_repr_apply (x : (free k G ι).asModule) :
    (freeAsModuleBasis k G ι).repr x = (free k G ι).asModuleEquiv x :=
  (rfl)

/-- **The module of a representation equivalent to a free one is free.** An equivalence `e` of the
free representation on `ι` with `ρ` gives a `k[G]`-basis of `ρ.asModule` indexed by `ι`, whose
vector at `i` is the image under `e` of the generator `single i (single 1 1)`. -/
def asModuleBasisOfFreeEquiv (e : (free k G ι).Equiv ρ) :
    Module.Basis ι (MonoidAlgebra k G) ρ.asModule :=
  (freeAsModuleBasis k G ι).map (TauCeti.Representation.asModuleLinearEquivOfEquiv e)

/-- The vector of `Representation.asModuleBasisOfFreeEquiv e` at `i` is the image under `e` of the
generator `single i (single 1 1)`. -/
theorem asModuleEquiv_asModuleBasisOfFreeEquiv (e : (free k G ι).Equiv ρ) (i : ι) :
    ρ.asModuleEquiv (asModuleBasisOfFreeEquiv e i) =
      e (Finsupp.single i (MonoidAlgebra.single 1 1)) := by
  rw [asModuleBasisOfFreeEquiv, Module.Basis.map_apply,
    TauCeti.Representation.asModuleLinearEquivOfEquiv_apply, LinearEquiv.apply_symm_apply,
    asModuleEquiv_freeAsModuleBasis]

/-- The coordinates of a vector in `Representation.asModuleBasisOfFreeEquiv e` are the components
of its image under `e.symm`. -/
@[simp]
theorem asModuleBasisOfFreeEquiv_repr_apply (e : (free k G ι).Equiv ρ) (x : ρ.asModule) :
    (asModuleBasisOfFreeEquiv e).repr x = e.symm (ρ.asModuleEquiv x) := by
  rw [asModuleBasisOfFreeEquiv, Module.Basis.map_repr, LinearEquiv.trans_apply,
    TauCeti.Representation.asModuleLinearEquivOfEquiv_symm_apply, freeAsModuleBasis_repr_apply,
    LinearEquiv.apply_symm_apply]

end AsModule

end Representation
