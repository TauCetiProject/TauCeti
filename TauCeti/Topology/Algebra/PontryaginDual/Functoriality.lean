/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Functoriality and evaluation of Pontryagin characters

An isomorphism of topological monoids induces an isomorphism of their duals by
precomposition. Evaluation at an element is a character of the dual. With the compact-open
topology, evaluation into the bidual is continuous for weakly locally compact monoids and
is natural in the original monoid.
-/

public section

namespace ContinuousMulEquiv

variable {M N : Type*} [Monoid M] [Monoid N] [TopologicalSpace M] [TopologicalSpace N]

/-- A topological monoid isomorphism induces an isomorphism of Pontryagin duals in the opposite
direction, by precomposition. -/
noncomputable def pontryaginDual (e : M ≃ₜ* N) : PontryaginDual N ≃ₜ* PontryaginDual M where
  toFun := PontryaginDual.map e.toContinuousMonoidHom
  invFun := PontryaginDual.map e.symm.toContinuousMonoidHom
  left_inv χ := PontryaginDual.ext fun x ↦ by
    simp [ContinuousMulEquiv.coe_toContinuousMonoidHom]
  right_inv χ := PontryaginDual.ext fun x ↦ by
    simp [ContinuousMulEquiv.coe_toContinuousMonoidHom]
  map_mul' := map_mul (PontryaginDual.map e.toContinuousMonoidHom)
  continuous_toFun := (PontryaginDual.map e.toContinuousMonoidHom).continuous
  continuous_invFun := (PontryaginDual.map e.symm.toContinuousMonoidHom).continuous

/-- The dual isomorphism has precomposition as its underlying continuous homomorphism. -/
@[simp]
theorem toContinuousMonoidHom_pontryaginDual (e : M ≃ₜ* N) :
    e.pontryaginDual.toContinuousMonoidHom = PontryaginDual.map e.toContinuousMonoidHom := by
  rfl

/-- Inverting the dual isomorphism is the same as dualizing the inverse. -/
theorem pontryaginDual_symm (e : M ≃ₜ* N) :
    e.pontryaginDual.symm = e.symm.pontryaginDual := by
  ext χ x
  -- The inverse field of `pontryaginDual` is precomposition with `e.symm`.
  rfl

/-- Dualizing an isomorphism precomposes characters with that isomorphism. -/
@[simp]
theorem pontryaginDual_apply (e : M ≃ₜ* N) (χ : PontryaginDual N) (x : M) :
    e.pontryaginDual χ x = χ (e x) := by
  simpa only [← toContinuousMonoidHom_pontryaginDual, coe_toContinuousMonoidHom] using
    PontryaginDual.map_apply e.toContinuousMonoidHom χ x

/-- The inverse dual isomorphism precomposes with the inverse of the original isomorphism. -/
@[simp]
theorem pontryaginDual_symm_apply (e : M ≃ₜ* N) (χ : PontryaginDual M) (x : N) :
    e.pontryaginDual.symm χ x = χ (e.symm x) := by
  rw [pontryaginDual_symm]
  exact e.symm.pontryaginDual_apply χ x

end ContinuousMulEquiv

namespace PontryaginDual

noncomputable section

variable {G H : Type*} [Monoid G] [Monoid H] [TopologicalSpace G] [TopologicalSpace H]

/-- Dual precomposition is composition of continuous homomorphisms. This is not tagged `@[simp]`
because `map_apply` already provides the preferred pointwise simplification rule. -/
theorem map_eq_comp (f : G →ₜ* H) (χ : PontryaginDual H) : map f χ = χ.comp f :=
  PontryaginDual.ext fun x ↦ map_apply f χ x

instance : IsPowApply ℕ (PontryaginDual G) :=
  inferInstanceAs (IsPowApply ℕ (G →ₜ* Circle))

/-- Evaluation sends an element to the character on the dual that evaluates at that element. -/
def eval [WeaklyLocallyCompactSpace G] : G →ₜ* PontryaginDual (PontryaginDual G) where
  toFun x := ⟨FunLike.evalMonoidHom (G →ₜ* Circle) x, continuous_eval_const (F := G →ₜ* Circle) x⟩
  map_one' := PontryaginDual.ext fun χ ↦ _root_.map_one χ
  map_mul' x y := PontryaginDual.ext fun χ ↦ _root_.map_mul χ x y
  continuous_toFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _
    ((continuous_eval (F := G →ₜ* Circle)).comp continuous_swap)

/-- The canonical map into the bidual evaluates a character. -/
@[simp]
theorem eval_apply [WeaklyLocallyCompactSpace G] (x : G) (χ : PontryaginDual G) :
    eval x χ = χ x :=
  (rfl)

/-- Evaluation into the Pontryagin bidual is injective if characters detect every nonidentity
element. -/
theorem eval_injective_of_separates {K : Type*} [Group K] [TopologicalSpace K]
    [WeaklyLocallyCompactSpace K] (h : ∀ x : K, x ≠ 1 → ∃ χ : PontryaginDual K, χ x ≠ 1) :
    Function.Injective (eval (G := K)) := by
  refine (injective_iff_map_eq_one eval).2 fun x hx ↦ ?_
  by_contra hne
  obtain ⟨χ, hχ⟩ := h x hne
  exact hχ (by simpa using DFunLike.congr_fun hx χ)

/-- Bidual evaluation is natural with respect to continuous homomorphisms. -/
@[simp]
theorem map_map_comp_eval [WeaklyLocallyCompactSpace G] [WeaklyLocallyCompactSpace H]
    (f : G →ₜ* H) : (map (map f)).comp eval = eval.comp f :=
  ContinuousMonoidHom.ext fun x ↦ PontryaginDual.ext fun χ ↦ by simp

/-- Evaluating at a character and then restricting along bidual evaluation recovers that
character. -/
@[simp]
theorem map_eval_eval [WeaklyLocallyCompactSpace G]
    [WeaklyLocallyCompactSpace (PontryaginDual G)] (χ : PontryaginDual G) :
    map (eval (G := G)) (eval χ) = χ :=
  PontryaginDual.ext fun x ↦ by simp

end

end PontryaginDual
