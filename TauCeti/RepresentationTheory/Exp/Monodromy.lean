/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.RingTheory.Nilpotent.Exp.Basic
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential.Basic
import TauCeti.LinearAlgebra.End.Exp
import TauCeti.LinearAlgebra.End.Log
import Mathlib.Tactic.LinearCombination

/-!
# Representations with exponential monodromy

Let `ρ` be a representation of a topological group `W` on a module `V` over `E`, and let `τ : W → E`
be a function. The representation has *exponential monodromy* `N` for `τ` if `N` is a nilpotent
endomorphism and `ρ w = exp (τ w • N)` on an open subgroup of `W`. By Grothendieck's `ℓ`-adic
monodromy theorem, for `ℓ` different from the residue characteristic, every finite-dimensional
continuous `ℓ`-adic representation of the Galois (or Weil) group of a local field, restricted to
inertia, has exponential monodromy for the tame character. This file does not use or prove that
theorem.

If `τ` takes a unit as value on each open subgroup, then the operator `N` is natural: a linear map
which intertwines two representations intertwines the operators. Along a continuous homomorphism
of groups `φ : W →* W'` with `τ' ∘ φ = c • τ` on enough elements, a linear map `f` that intertwines
`ρ` with `ρ' ∘ φ` satisfies `f ∘ N = (c • N') ∘ f`. Uniqueness of `N` and the conjugation relation
with a Frobenius element are special cases.

## Main definitions

* `Representation.HasExpMonodromy`: exponential monodromy on an open subgroup.

## Main results

* `Representation.hasExpMonodromy_iff_exists_isOpen_sum`: on a finite-dimensional vector space,
  exponential monodromy `N` is the formula `ρ w = ∑_{i < dim V} (τ w) ^ i / i! • N ^ i` on an open
  subgroup.
* `Representation.HasExpMonodromy.comp_eq_smul_comp`: naturality along a continuous homomorphism
  of groups that scales `τ` by `c`; the operator `N` goes to `c • N'`.
* `Representation.HasExpMonodromy.comp_eq_comp`: naturality for one group.
* `Representation.HasExpMonodromy.unique`: uniqueness of the monodromy.
* `Representation.HasExpMonodromy.comp`: exponential monodromy pulls back along a continuous
  homomorphism.
* `Representation.HasExpMonodromy.mul_eq_smul_mul`: the conjugation relation with a Frobenius
  element.
* `Representation.hasExpMonodromy_comp_iff`: exponential monodromy can be tested on an open
  subgroup, or along a continuous open homomorphism.
* `Representation.HasExpMonodromy.eq_zero_iff_isOpen_ker`: if `τ` takes a unit as value on each open
  subgroup, the monodromy is zero exactly when the kernel of the representation is open.
* `Representation.HasExpMonodromy.continuous_apply`: on a topological module `V`, a representation
  with exponential monodromy for a function `τ` that is continuous at `1` is continuous in each
  vector.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.
-/

public section

namespace Representation

open IsNilpotent

variable {E W W' V V' : Type*} [CommRing E] [Group W] [TopologicalSpace W]
  [Group W'] [TopologicalSpace W'] [AddCommGroup V] [Module E V] [Module ℚ V]
  [AddCommGroup V'] [Module E V'] [Module ℚ V']

/-- A representation `ρ` has **exponential monodromy** `N` for the function `τ` if `N` is nilpotent
and `ρ w = exp (τ w • N)` on an open subgroup. -/
structure HasExpMonodromy (ρ : Representation E W V) (τ : W → E) (N : Module.End E V) : Prop where
  /-- The monodromy is nilpotent. -/
  isNilpotent : IsNilpotent N
  /-- An open subgroup acts by the exponential of the monodromy. -/
  exists_isOpen : ∃ U : Subgroup W, IsOpen (U : Set W) ∧ ∀ w ∈ U, ρ w = exp (τ w • N)

namespace HasExpMonodromy

variable {ρ : Representation E W V} {ρ' : Representation E W' V'} {τ : W → E} {τ' : W' → E}
  {N : Module.End E V} {N' : Module.End E V'}

/-- **Naturality of the monodromy.** Let `f` intertwine `ρ` and `ρ'` along a continuous homomorphism
`φ`. Assume that each open subgroup has an element `w` such that `τ w` is a unit and
`τ' (φ w) = c * τ w`. Then `f` intertwines the monodromy of `ρ` and `c` times the monodromy of
`ρ'`. -/
theorem comp_eq_smul_comp (h : ρ.HasExpMonodromy τ N) (h' : ρ'.HasExpMonodromy τ' N')
    {φ : W →* W'} (hφ : Continuous φ) {f : V →ₗ[E] V'} (hf : ∀ w, f ∘ₗ ρ w = ρ' (φ w) ∘ₗ f) {c : E}
    (hτ : ∀ U : Subgroup W, IsOpen (U : Set W) → ∃ w ∈ U, IsUnit (τ w) ∧ τ' (φ w) = c * τ w) :
    f ∘ₗ N = (c • N') ∘ₗ f := by
  obtain ⟨U, hU, hρ⟩ := h.exists_isOpen
  obtain ⟨U', hU', hρ'⟩ := h'.exists_isOpen
  obtain ⟨w, hw, hunit, hc⟩ := hτ (U ⊓ U'.comap φ) (hU.inter (hU'.preimage hφ))
  obtain ⟨hwU, hwU'⟩ := Subgroup.mem_inf.mp hw
  have h1 := hf w
  rw [hρ w hwU, hρ' _ (Subgroup.mem_comap.mp hwU'), hc, Module.End.comp_exp_eq_exp_comp_iff
    (h.isNilpotent.smul _) (h'.isNilpotent.smul _), mul_comm, mul_smul, LinearMap.comp_smul,
    LinearMap.smul_comp] at h1
  exact hunit.smul_left_cancel.mp h1

/-- A linear map which intertwines two representations of `W` intertwines their monodromy, if `τ`
takes a unit as value on each open subgroup. -/
theorem comp_eq_comp {ρ' : Representation E W V'} (h : ρ.HasExpMonodromy τ N)
    (h' : ρ'.HasExpMonodromy τ N') {f : V →ₗ[E] V'} (hf : ∀ w, f ∘ₗ ρ w = ρ' w ∘ₗ f)
    (hτ : ∀ U : Subgroup W, IsOpen (U : Set W) → ∃ w ∈ U, IsUnit (τ w)) : f ∘ₗ N = N' ∘ₗ f := by
  have h1 := h.comp_eq_smul_comp h' (φ := .id W) (c := 1) continuous_id hf fun U hU ↦
    (hτ U hU).imp fun _ hw ↦ ⟨hw.1, hw.2, (one_mul _).symm⟩
  rwa [one_smul] at h1

/-- The exponential monodromy is unique if `τ` takes a unit as value on each open subgroup. -/
theorem unique {N' : Module.End E V} (h : ρ.HasExpMonodromy τ N) (h' : ρ.HasExpMonodromy τ N')
    (hτ : ∀ U : Subgroup W, IsOpen (U : Set W) → ∃ w ∈ U, IsUnit (τ w)) : N = N' := by
  have h1 := h.comp_eq_comp h' (f := .id) (fun _ ↦ rfl) hτ
  rwa [LinearMap.id_comp, LinearMap.comp_id] at h1

/-- Exponential monodromy depends only on the restriction of `τ` to an open subgroup. -/
theorem congr {σ : W → E} (h : ρ.HasExpMonodromy τ N) {U : Subgroup W} (hU : IsOpen (U : Set W))
    (hσ : ∀ w ∈ U, σ w = τ w) : ρ.HasExpMonodromy σ N := by
  obtain ⟨U', hU', hρ⟩ := h.exists_isOpen
  exact ⟨h.isNilpotent, U ⊓ U', hU.inter hU', fun w hw ↦ by rw [hρ w hw.2, hσ w hw.1]⟩

/-- **Exponential monodromy pulls back** along a continuous homomorphism, with the same operator. -/
theorem comp (h : ρ.HasExpMonodromy τ N) {φ : W' →* W} (hφ : Continuous φ) :
    HasExpMonodromy (ρ.comp φ) (τ ∘ φ) N := by
  obtain ⟨U, hU, hρ⟩ := h.exists_isOpen
  exact ⟨h.isNilpotent, U.comap φ, hU.preimage hφ, fun w hw ↦ by simpa using hρ (φ w) hw⟩

/-- The monodromy is zero exactly when the representation is trivial on an open subgroup, if `τ`
takes a unit as value on each open subgroup. -/
theorem eq_zero_iff_isOpen_ker [SeparatelyContinuousMul W] (h : ρ.HasExpMonodromy τ N)
    (hτ : ∀ U : Subgroup W, IsOpen (U : Set W) → ∃ w ∈ U, IsUnit (τ w)) :
    N = 0 ↔ IsOpen (ρ.ker : Set W) := by
  refine ⟨fun hN ↦ ?_, fun hρ ↦ h.unique ⟨.zero, ρ.ker, hρ, fun w hw ↦ ?_⟩ hτ⟩
  · obtain ⟨U, hU, hρ⟩ := h.exists_isOpen
    exact Subgroup.isOpen_mono (H₁ := U) (fun w hw ↦ by simp [MonoidHom.mem_ker, hρ w hw, hN]) hU
  · rw [MonoidHom.mem_ker.1 hw, smul_zero, exp_zero]

/-- A representation on a topological module with exponential monodromy for a function `τ` that is
continuous at `1` is continuous in each vector. -/
theorem continuous_apply [SeparatelyContinuousMul W] [TopologicalSpace E] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul E V] (h : ρ.HasExpMonodromy τ N) (hτ : ContinuousAt τ 1)
    (v : V) : Continuous (ρ · v) := by
  obtain ⟨U, hU, hρ⟩ := h.exists_isOpen
  have h1 (v : V) : ContinuousAt (ρ · v) 1 :=
    ((h.isNilpotent.continuous_exp_smul_apply v).continuousAt.comp hτ).congr <|
      Filter.eventually_of_mem (hU.mem_nhds U.one_mem) fun w hw ↦ by simp [hρ w hw]
  -- Translate by `w`: `ρ x v = ρ (x * w⁻¹) (ρ w v)`.
  refine continuous_iff_continuousAt.2 fun w ↦ ?_
  have h2 : (ρ · v) = (ρ · (ρ w v)) ∘ (· * w⁻¹) := funext fun x ↦ by
    simp [← mul_apply_eq_comp, ← map_mul]
  rw [h2]
  refine ContinuousAt.comp ?_ (continuous_mul_const w⁻¹).continuousAt
  rw [mul_inv_cancel]
  exact h1 _

section Conjugation

variable {K W V : Type*} [Field K] [Group W] [TopologicalSpace W] [SeparatelyContinuousMul W]
  [AddCommGroup V] [Module K V] [Module ℚ V] {ρ : Representation K W V} {τ : W → K}
  {N : Module.End K V} {deg : W →* Multiplicative ℤ} {q : ℕ}

/-- **The conjugation relation.** Let `τ` be a cocycle for the character `w ↦ q ^ deg w`, and
assume that each open subgroup has an element `w` of degree zero (`deg w = 1` in
`Multiplicative ℤ`) with `τ w ≠ 0`. Then
`ρ w * N = q ^ deg w • N * ρ w`. -/
theorem mul_eq_smul_mul (h : ρ.HasExpMonodromy τ N)
    (hτ : ∀ w w', τ (w * w') = τ w + (q : K) ^ (deg w).toAdd * τ w')
    (hτ0 : ∀ U : Subgroup W, IsOpen (U : Set W) → ∃ w ∈ U, deg w = 1 ∧ τ w ≠ 0) (w : W) :
    ρ w * N = ((q : K) ^ (deg w).toAdd • N) * ρ w := by
  refine h.comp_eq_smul_comp h (φ := (MulAut.conj w).toMonoidHom)
    (IsTopologicalGroup.continuous_conj w) (fun x ↦ ?_) fun U hU ↦ ?_
  · simp [← Module.End.mul_eq_comp, ← map_mul]
  · obtain ⟨x, hx, hdeg, hx0⟩ := hτ0 U hU
    refine ⟨x, hx, hx0.isUnit, ?_⟩
    have h2 := hτ (w * x * w⁻¹) w
    rw [inv_mul_cancel_right, hτ w x] at h2
    simp only [map_mul, map_inv, hdeg, mul_one, mul_inv_cancel, toAdd_one, zpow_zero,
      one_mul] at h2
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    linear_combination -h2

end Conjugation

end HasExpMonodromy

/-- Exponential monodromy can be tested along a continuous open homomorphism, for example on an open
subgroup. -/
theorem hasExpMonodromy_comp_iff {ρ : Representation E W V} {τ : W → E} {N : Module.End E V}
    {φ : W' →* W} (hφ : Continuous φ) (hφo : IsOpenMap φ) :
    HasExpMonodromy (ρ.comp φ) (τ ∘ φ) N ↔ ρ.HasExpMonodromy τ N := by
  refine ⟨fun ⟨hN, U, hU, hρ⟩ ↦ ⟨hN, U.map φ, by simpa using hφo _ hU, ?_⟩, fun h ↦ h.comp hφ⟩
  rintro _ ⟨w, hw, rfl⟩
  simpa using hρ w hw

/-- On a finite-dimensional vector space `V`, a representation `ρ` has exponential monodromy `N` for
`τ`, with `N` nilpotent, if and only if `ρ w = ∑_{i < dim V} (τ w) ^ i / i! • N ^ i` on an open
subgroup. -/
theorem hasExpMonodromy_iff_exists_isOpen_sum {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Module ℚ V] {ρ : Representation K W V} {τ : W → K}
    {N : Module.End K V} (hN : IsNilpotent N) :
    ρ.HasExpMonodromy τ N ↔ ∃ U : Subgroup W, IsOpen (U : Set W) ∧ ∀ w ∈ U,
      ρ w = ∑ i ∈ Finset.range (Module.finrank K V), (τ w ^ i / (i.factorial : K)) • N ^ i := by
  simp only [← hN.exp_smul_eq_sum_range_finrank]
  exact ⟨fun h ↦ h.exists_isOpen, fun h ↦ ⟨hN, h⟩⟩

end Representation
