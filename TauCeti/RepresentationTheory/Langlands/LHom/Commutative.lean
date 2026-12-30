/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LHom.Basic

/-!
# L-homomorphisms into a commutative group

Let `W` act on two affine groups `G₁` and `G₂`, and let `G₂` be commutative, for example a torus.
Conjugation in `G₂` is trivial, so the compatibility `Int(a(w)) ∘ w ∘ f = f ∘ w` of an
L-homomorphism `(f, a)` does not involve `a`. It says that `f` is equivariant. So the
L-homomorphisms are the pairs of an equivariant homomorphism `f : G₁ → G₂` and a continuous crossed
cocycle `a`, with no condition that relates them.

## Main definitions

* `TauCeti.Langlands.LHom.ofIsCocomm`: the L-homomorphism of an equivariant homomorphism and a
  continuous crossed cocycle.
* `TauCeti.Langlands.LHom.equivOfIsCocomm`: every L-homomorphism is of this form.

## References

* A. Borel, *Automorphic L-functions*, §§9 and 15.1.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [CommRing E] [TopologicalSpace E] {A B : _root_.CommHopfAlgCat.{u} E}
  [Coalgebra.IsCocomm E B] {W : Type*} [Group W] [TopologicalSpace W] {σ : W →* Aut A}
  {τ : W →* Aut B}

/-- The homomorphism of affine groups of an L-homomorphism into a commutative group is
equivariant. -/
theorem asIso_hom_comp_hom_of_isCocomm (φ : LHom σ τ) (w : W) :
    (τ w).asIso.hom ≫ φ.hom = φ.hom ≫ (σ w).asIso.hom := by
  have h := φ.cocycle_smul w⁻¹
  rw [CommHopfAlgCat.smul_hom_of_isCocomm] at h
  simpa using h

/-- **An equivariant homomorphism `f` and a continuous crossed cocycle `a` form an L-homomorphism**
`(f, a)`, if the target group is commutative. -/
def ofIsCocomm (f : B ⟶ A) (hf : ∀ w, (τ w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom)
    (a : CrossedCocycle (pointsAction τ E)) (ha : Continuous a) : LHom σ τ where
  hom := f
  cocycle := a
  continuous_cocycle := ha
  cocycle_smul w := by
    rw [CommHopfAlgCat.smul_hom_of_isCocomm]
    simpa using hf w⁻¹

@[simp]
theorem ofIsCocomm_hom (f : B ⟶ A) (hf : ∀ w, (τ w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom)
    (a : CrossedCocycle (pointsAction τ E)) (ha : Continuous a) : (ofIsCocomm f hf a ha).hom = f :=
  (rfl)

@[simp]
theorem ofIsCocomm_cocycle (f : B ⟶ A) (hf : ∀ w, (τ w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom)
    (a : CrossedCocycle (pointsAction τ E)) (ha : Continuous a) :
    (ofIsCocomm f hf a ha).cocycle = a :=
  (rfl)

/-- **L-homomorphisms into a commutative group** are the pairs of an equivariant homomorphism of
affine groups and a continuous crossed cocycle. -/
def equivOfIsCocomm : LHom σ τ ≃
    {f : B ⟶ A // ∀ w, (τ w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom} ×
      {a : CrossedCocycle (pointsAction τ E) // Continuous a} where
  toFun φ := (⟨φ.hom, φ.asIso_hom_comp_hom_of_isCocomm⟩, ⟨φ.cocycle, φ.continuous_cocycle⟩)
  invFun p := ofIsCocomm p.fst.val p.fst.property p.snd.val p.snd.property
  left_inv _ := LHom.ext (ofIsCocomm_hom ..) (ofIsCocomm_cocycle ..)
  right_inv p := Prod.ext
    (Subtype.ext (ofIsCocomm_hom p.fst.val p.fst.property p.snd.val p.snd.property))
    (Subtype.ext (ofIsCocomm_cocycle p.fst.val p.fst.property p.snd.val p.snd.property))

@[simp]
theorem coe_equivOfIsCocomm_fst (φ : LHom σ τ) : ((equivOfIsCocomm φ).fst : B ⟶ A) = φ.hom :=
  (rfl)

@[simp]
theorem coe_equivOfIsCocomm_snd (φ : LHom σ τ) :
    ((equivOfIsCocomm φ).snd : CrossedCocycle (pointsAction τ E)) = φ.cocycle :=
  (rfl)

@[simp]
theorem equivOfIsCocomm_symm_apply
    (p : {f : B ⟶ A // ∀ w, (τ w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom} ×
      {a : CrossedCocycle (pointsAction τ E) // Continuous a}) :
    equivOfIsCocomm.symm p =
      ofIsCocomm p.fst.val p.fst.property p.snd.val p.snd.property :=
  (rfl)

end TauCeti.Langlands.LHom
