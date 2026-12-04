/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RingTheory.QuotSMulTop

/-!
# Reducing a representation modulo a scalar

For a representation `ρ` of a monoid `G` on a module `V` over a commutative ring `k` and an
element `r : k`, every operator `ρ g` is `k`-linear and so preserves `r • V`. The representation
therefore descends to the quotient `QuotSMulTop r V = V ⧸ r • V`; this is
`Representation.quotSMulTop`, whose operators are Mathlib's `QuotSMulTop.map r` applied to those
of `ρ`. It is Mathlib's `Representation.quotient` by the `G`-stable submodule `r • ⊤`.

Reducing the regular representation `k[G]` modulo `r` gives, up to isomorphism, the regular
representation of `G` over `k ⧸ (r)`. Such reductions are the graded pieces of filtrations
`V ⊇ r • V ⊇ r ^ 2 • V ⊇ ⋯` of a representation, and of the multiplicative filtrations of unit
groups modelled on them. More generally a representation descends to `V ⧸ I • V` for an ideal `I`
of `k`, and reductions modulo the powers `Iⁿ` describe its `I`-adic topology.

## Main definitions

* `Representation.quotSMulTop`: the representation induced by `ρ` on `V ⧸ r • V`.
* `Representation.IntertwiningMap.quotSMulTop`: the reduction modulo `r` of an intertwining map.
* `Representation.quotientSMulTop`, `Representation.IntertwiningMap.quotientSMulTop`: the
  reductions modulo an ideal `I`, on `V ⧸ I • V`.
* `Representation.quotientSMulTopSpanSingletonEquiv`: reduction modulo the ideal `(r)` is
  reduction modulo `r`.
* `Representation.quotSMulTopMulLeft`, `Representation.quotSMulTopFactor`: multiplication by `a`
  from `V ⧸ b • V` to `V ⧸ (a * b) • V`, and the reduction from `V ⧸ (a * b) • V` to `V ⧸ a • V`.

## Main statements

* `Representation.quotSMulTop_forall_eq_sum`: if the identity of `ρ` is a norm
  `x ↦ ∑ g, ρ g (φ (ρ g⁻¹ x))`, then so is the identity of `ρ.quotSMulTop r`.
* `Representation.injective_quotSMulTopMulLeft`,
  `Representation.exact_quotSMulTopMulLeft_quotSMulTopFactor`: for `a`-regular `V` the sequence
  `0 → V ⧸ b • V → V ⧸ (a * b) • V → V ⧸ a • V` is exact.
-/

public section

open scoped Pointwise

namespace Representation

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]

/-- The representation induced by `ρ` on the reduction `V ⧸ r • V` of `V` modulo `r`: Mathlib's
quotient representation `Representation.quotient` by the `G`-stable submodule `r • ⊤`. Its
operators are `QuotSMulTop.map r (ρ g)` (`Representation.quotSMulTop_apply`). -/
noncomputable def quotSMulTop (ρ : Representation k G V) (r : k) :
    Representation k G (QuotSMulTop r V) :=
  ρ.quotient (r • ⊤) fun g ↦ by
    simpa only [Submodule.ideal_span_singleton_smul] using
      Submodule.smul_top_le_comap_smul_top (Ideal.span {r}) (ρ g)

/-- The operators of `ρ.quotSMulTop r` are the reductions `QuotSMulTop.map r (ρ g)`. -/
@[simp]
theorem quotSMulTop_apply (ρ : Representation k G V) (r : k) (g : G) :
    ρ.quotSMulTop r g = QuotSMulTop.map r (ρ g) :=
  (rfl)

/-- `ρ.quotSMulTop r g` sends the class of `x` to the class of `ρ g x`. -/
theorem quotSMulTop_apply_mk (ρ : Representation k G V) (r : k) (g : G) (x : V) :
    ρ.quotSMulTop r g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) :=
  (rfl)

namespace IntertwiningMap

variable {W : Type*} [AddCommGroup W] [Module k W] {ρ : Representation k G V}
  {σ : Representation k G W}

/-- **Reduction of an intertwining map modulo `r`**: `QuotSMulTop.map r f : V ⧸ rV → W ⧸ rW`
intertwines `ρ.quotSMulTop r` and `σ.quotSMulTop r`. -/
noncomputable def quotSMulTop (f : IntertwiningMap ρ σ) (r : k) :
    IntertwiningMap (ρ.quotSMulTop r) (σ.quotSMulTop r) where
  toLinearMap := QuotSMulTop.map r f.toLinearMap
  isIntertwining' g := by
    simp only [quotSMulTop_apply, ← QuotSMulTop.map_comp, f.isIntertwining']

/-- The linear map underlying the reduction of an intertwining map is `QuotSMulTop.map`. -/
@[simp]
theorem toLinearMap_quotSMulTop (f : IntertwiningMap ρ σ) (r : k) :
    (f.quotSMulTop r).toLinearMap = QuotSMulTop.map r f.toLinearMap :=
  (rfl)

end IntertwiningMap

/-! ### Reduction modulo an ideal -/

/-- The representation induced by `ρ` on the reduction `V ⧸ I • V` of `V` modulo an ideal `I`:
Mathlib's quotient representation `Representation.quotient` by the `G`-stable submodule
`I • ⊤`. -/
def quotientSMulTop (ρ : Representation k G V) (I : Ideal k) :
    Representation k G (V ⧸ I • (⊤ : Submodule k V)) :=
  ρ.quotient (I • ⊤) fun g ↦ Submodule.smul_top_le_comap_smul_top I (ρ g)

theorem quotientSMulTop_def (ρ : Representation k G V) (I : Ideal k) :
    ρ.quotientSMulTop I =
      ρ.quotient (I • ⊤) fun g ↦ Submodule.smul_top_le_comap_smul_top I (ρ g) :=
  (rfl)

/-- `ρ.quotientSMulTop I g` sends the class of `x` to the class of `ρ g x`. -/
@[simp]
theorem quotientSMulTop_apply_mk (ρ : Representation k G V) (I : Ideal k) (g : G) (x : V) :
    ρ.quotientSMulTop I g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) :=
  (rfl)

/-- Reduction modulo the ideal `(r)` is reduction modulo `r`. -/
noncomputable def quotientSMulTopSpanSingletonEquiv (ρ : Representation k G V) (r : k) :
    (ρ.quotientSMulTop (Ideal.span {r})).Equiv (ρ.quotSMulTop r) :=
  .mk (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul r ⊤)) fun g ↦ by
    ext x
    simp

/-- The equivalence `quotientSMulTopSpanSingletonEquiv` sends a class to the class of the same
vector. -/
@[simp]
theorem quotientSMulTopSpanSingletonEquiv_apply_mk (ρ : Representation k G V) (r : k) (x : V) :
    ρ.quotientSMulTopSpanSingletonEquiv r (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
  (rfl)

namespace IntertwiningMap

variable {W : Type*} [AddCommGroup W] [Module k W] {ρ : Representation k G V}
  {σ : Representation k G W}

/-- **Reduction of an intertwining map modulo an ideal**: the map `V ⧸ I • V → W ⧸ I • W`
induced by `f` intertwines `ρ.quotientSMulTop I` and `σ.quotientSMulTop I`. -/
noncomputable def quotientSMulTop (f : IntertwiningMap ρ σ) (I : Ideal k) :
    IntertwiningMap (ρ.quotientSMulTop I) (σ.quotientSMulTop I) where
  toLinearMap :=
    Submodule.mapQ _ _ f.toLinearMap (Submodule.smul_top_le_comap_smul_top I f.toLinearMap)
  isIntertwining' g := by
    ext x
    simp [f.isIntertwining]

/-- The linear map underlying the reduction of an intertwining map is `Submodule.mapQ`. -/
@[simp]
theorem toLinearMap_quotientSMulTop (f : IntertwiningMap ρ σ) (I : Ideal k) :
    (f.quotientSMulTop I).toLinearMap =
      Submodule.mapQ _ _ f.toLinearMap (Submodule.smul_top_le_comap_smul_top I f.toLinearMap) :=
  (rfl)

/-- The reduction of `f` modulo `I` sends the class of `x` to the class of `f x`. -/
@[simp]
theorem quotientSMulTop_apply_mk (f : IntertwiningMap ρ σ) (I : Ideal k) (x : V) :
    f.quotientSMulTop I (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  (rfl)

/-- Reduction modulo an ideal sends the identity to the identity. -/
@[simp]
theorem quotientSMulTop_id (I : Ideal k) :
    (IntertwiningMap.id ρ).quotientSMulTop I = IntertwiningMap.id (ρ.quotientSMulTop I) := by
  ext x
  simp

/-- Reduction modulo an ideal is compatible with composition. -/
@[simp]
theorem quotientSMulTop_comp {U : Type*} [AddCommGroup U] [Module k U]
    {τ : Representation k G U} (g : IntertwiningMap σ τ) (f : IntertwiningMap ρ σ)
    (I : Ideal k) :
    (g.comp f).quotientSMulTop I = (g.quotientSMulTop I).comp (f.quotientSMulTop I) := by
  ext x
  simp

end IntertwiningMap

/-! ### Multiplication and reduction between reductions modulo scalars -/

section MulLeft

variable (ρ : Representation k G V) (a b : k)

/-- Multiplication by `a` induces the intertwining map `V ⧸ b • V → V ⧸ (a * b) • V`. -/
noncomputable def quotSMulTopMulLeft :
    (ρ.quotSMulTop b).IntertwiningMap (ρ.quotSMulTop (a * b)) where
  toLinearMap := Submodule.mapQ _ _ (a • LinearMap.id) <| by
    intro y hy
    rw [Submodule.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨x, -, rfl⟩ := hy
    rw [Submodule.mem_comap, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨x, Submodule.mem_top, mul_smul a b x⟩
  isIntertwining' g := by
    ext x
    simp

/-- `ρ.quotSMulTopMulLeft a b` sends the class of `x` to the class of `a • x`. -/
@[simp]
theorem quotSMulTopMulLeft_apply_mk (x : V) :
    ρ.quotSMulTopMulLeft a b (Submodule.Quotient.mk x) = Submodule.Quotient.mk (a • x) :=
  (rfl)

/-- The reduction `V ⧸ (a * b) • V → V ⧸ a • V`, as an intertwining map. -/
noncomputable def quotSMulTopFactor :
    (ρ.quotSMulTop (a * b)).IntertwiningMap (ρ.quotSMulTop a) where
  toLinearMap := Submodule.factor <| by
    intro y hy
    rw [Submodule.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨x, -, rfl⟩ := hy
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨b • x, Submodule.mem_top, (mul_smul a b x).symm⟩
  isIntertwining' g := by
    ext x
    simp

/-- `ρ.quotSMulTopFactor a b` sends the class of `x` to the class of `x`. -/
@[simp]
theorem quotSMulTopFactor_apply_mk (x : V) :
    ρ.quotSMulTopFactor a b (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
  (rfl)

/-- Multiplication by a `V`-regular scalar `a` injects `V ⧸ b • V` into `V ⧸ (a * b) • V`. -/
theorem injective_quotSMulTopMulLeft (ha : IsSMulRegular V a) :
    Function.Injective (ρ.quotSMulTopMulLeft a b) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  induction x using Submodule.Quotient.induction_on with | H w => ?_
  rw [quotSMulTopMulLeft_apply_mk, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_smul_pointwise_iff_exists] at hx
  obtain ⟨u, -, hu⟩ := hx
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨u, Submodule.mem_top, ha ?_⟩
  simpa [mul_smul] using hu

/-- The sequence `V ⧸ b • V → V ⧸ (a * b) • V → V ⧸ a • V` of multiplication by `a` and
reduction is exact. -/
theorem exact_quotSMulTopMulLeft_quotSMulTopFactor :
    Function.Exact (ρ.quotSMulTopMulLeft a b) (ρ.quotSMulTopFactor a b) := by
  refine fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
  · induction y using Submodule.Quotient.induction_on with | H v => ?_
    rw [quotSMulTopFactor_apply_mk, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨w, -, rfl⟩ := hy
    exact ⟨Submodule.Quotient.mk w, rfl⟩
  · rintro ⟨x, rfl⟩
    induction x using Submodule.Quotient.induction_on with | H w => ?_
    rw [quotSMulTopMulLeft_apply_mk, quotSMulTopFactor_apply_mk, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

end MulLeft

section Group

variable {G : Type*} [Group G] [Fintype G] {ρ : Representation k G V}

/-- If the identity of `ρ` is the norm `x ↦ ∑ g, ρ g (φ (ρ g⁻¹ x))` of a `k`-linear map `φ`, then
the identity of `ρ.quotSMulTop r` is the norm of the reduction `QuotSMulTop.map r φ`. -/
theorem quotSMulTop_forall_eq_sum (φ : V →ₗ[k] V) (hφ : ∀ x, x = ∑ g : G, ρ g (φ (ρ g⁻¹ x)))
    (r : k) : ∀ x : QuotSMulTop r V,
      x = ∑ g : G, ρ.quotSMulTop r g (QuotSMulTop.map r φ (ρ.quotSMulTop r g⁻¹ x)) := by
  intro x
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  conv_lhs => rw [hφ x, ← Submodule.mkQ_apply, map_sum]
  simp

end Group

end Representation
