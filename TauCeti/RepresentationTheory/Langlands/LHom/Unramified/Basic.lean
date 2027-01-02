/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.Unramified.Basic
public import TauCeti.RepresentationTheory.Langlands.LHom.Basic

/-!
# Unramified L-homomorphisms

The point homomorphism of an L-homomorphism `(f, a)` is a homomorphism of L-groups over `W`
(`TauCeti.Langlands.LHom.rightHom_comp_pointHom`), so the results on
`TauCeti.Langlands.LGroup.IsUnramifiedOn` apply to it. This file expresses in terms of the crossed
cocycle `a` that it is unramified on a subgroup of `W`.

## Main results

* `TauCeti.Langlands.LHom.isUnramifiedOn_pointHom_iff`: the point homomorphism of `(f, a)` is
  unramified on `I` exactly when `a` is trivial on `I`.
* `TauCeti.Langlands.LHom.le_ker_comp_cocycle`, `TauCeti.Langlands.LHom.le_ker_smul_cocycle_iff`:
  composites and conjugates.
* `TauCeti.Langlands.LHom.pointHom_comap_mk`: the pull-back of an L-homomorphism that descends to a
  quotient of `W`, in terms of the induced homomorphism.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §15.
-/

public section

open CategoryTheory SemidirectProduct WithConv

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [CommRing E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A B C : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W] [TopologicalSpace W]
  {σ : W →* Aut A} {τ : W →* Aut B} {υ : W →* Aut C} {I : Subgroup W}

/-- **Unramified L-homomorphisms.** The point homomorphism of an L-homomorphism `(f, a)` is
unramified on `I` exactly when the crossed cocycle `a` is trivial on `I`. -/
@[simp]
theorem isUnramifiedOn_pointHom_iff (φ : LHom σ τ) :
    LGroup.IsUnramifiedOn (φ.pointHom : LGroup σ E →* LGroup τ E) I ↔ I ≤ φ.cocycle.ker := by
  rw [← LGroup.le_ker_crossedCocycle_iff φ.rightHom_comp_pointHom, crossedCocycle_pointHom]

/-- The composite of two L-homomorphisms with cocycles trivial on `I` has a cocycle that is trivial
on `I`. -/
theorem le_ker_comp_cocycle {ψ : LHom τ υ} {φ : LHom σ τ} (hψ : I ≤ ψ.cocycle.ker)
    (hφ : I ≤ φ.cocycle.ker) : I ≤ (ψ.comp φ).cocycle.ker := by
  rw [← isUnramifiedOn_pointHom_iff] at hψ hφ ⊢
  rw [pointHom_comp]
  exact hψ.comp hφ

/-- If `I` acts trivially on the target, then the cocycle of a conjugate of `φ` is trivial on `I`
exactly when the cocycle of `φ` is. -/
theorem le_ker_smul_cocycle_iff [SeparatelyContinuousMul (LGroup τ E)] (φ : LHom σ τ)
    (hI : I ≤ τ.ker) (g : WithConv (B →ₐ[E] E)) :
    I ≤ (g • φ).cocycle.ker ↔ I ≤ φ.cocycle.ker := by
  rw [← isUnramifiedOn_pointHom_iff, ← isUnramifiedOn_pointHom_iff]
  refine .trans ?_ (LGroup.isUnramifiedOn_conj_iff hI g)
  simp only [LGroup.isUnramifiedOn_iff, MonoidHom.comp_apply, MonoidHom.coe_ofClass,
    pointHom_smul_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]

/-- **Pull-back and descent.** Let `W` act through a surjection `η : W → W'` and let `φ` be
unramified on its kernel, so that it induces a homomorphism of the L-groups over `W'`. Then the
pull-back of `φ` along `κ : W'' → W` maps `(g, w)` to `(g', w)`, where `g'` is the component in the
affine group of the image of `(g, η (κ w))` under the induced homomorphism. -/
theorem pointHom_comap_mk {W' W'' : Type*} [Group W'] [Group W''] [TopologicalSpace W'']
    {η : W →* W'} {σ : W' →* Aut A} {τ : W' →* Aut B} {φ : LHom (σ.comp η) (τ.comp η)}
    (h : LGroup.IsUnramifiedOn (φ.pointHom : LGroup (σ.comp η) E →* LGroup (τ.comp η) E) η.ker)
    (hη : Function.Surjective η) (κ : W'' →ₜ* W) (g : WithConv (A →ₐ[E] E)) (w : W'') :
    (φ.comap κ).pointHom ⟨g, w⟩ = ⟨(h.descend hη ⟨g, η (κ w)⟩).left, w⟩ := by
  ext : 1 <;> simp

end TauCeti.Langlands.LHom
