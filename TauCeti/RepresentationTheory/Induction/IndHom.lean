/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Induced
import TauCeti.RepresentationTheory.Induction.Basic

/-!
# The internal hom out of an induced representation is coinduced

For a group homomorphism `φ : G →* H`, a `G`-representation `A` and an `H`-representation `B`, this
file constructs the isomorphism of `H`-representations

`Hom(Ind_φ A, B) ≅ Coind_φ (Hom(A, Res_φ B))`, `F ↦ (h ↦ (a ↦ h • F ⟦h ⊗ₜ a⟧))`.

Its inverse sends `f` to the map `⟦h ⊗ₜ a⟧ ↦ h⁻¹ • f h a`. No finiteness of the index is assumed.
For the inclusion of a subgroup and the trivial representation `A = k`, the left side is the
internal hom out of the permutation module `k[H ⧸ G]`. Together with Shapiro's lemma for coinduced
representations, the isomorphism computes the cohomology of this internal hom.

## Main definitions

* `MonoidHom.indHomCoindLEquiv`: the isomorphism as a `k`-linear equivalence.
* `MonoidHom.indHomCoindEquiv`: the isomorphism as an equivalence of representations.
* `MonoidHom.indHomCoindIso`: the isomorphism in `Rep k H`.

## Main results

* `MonoidHom.indHomCoindLEquiv_apply_coe`, `MonoidHom.indHomCoindLEquiv_symm_apply_mk`: the two
  directions on elements.

## Implementation notes

The inverse map follows the construction of `Rep.indResHomEquiv` in Mathlib
(`Mathlib/RepresentationTheory/Induced.lean`), which descends an equivariant map `A → Res_φ B` to
`Ind_φ A → B`. Here the single map is replaced by the function `f` on `H`, and its equivariance is
replaced by the condition that defines the coinduced representation.

## References

* K. S. Brown, *Cohomology of Groups*, Springer (1982), Chapter III, §5.
-/

public section

open CategoryTheory Representation TensorProduct

namespace MonoidHom

universe u v v' w

section Linear

variable {k G H A B : Type*} [CommRing k] [Group G] [Group H] (φ : G →* H)
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  (ρ : Representation k G A) (τ : Representation k H B)

/-- The `k`-linear equivalence `Hom(Ind_φ A, B) ≃ Coind_φ (Hom(A, Res_φ B))` that sends `F` to the
function `h ↦ (a ↦ h • F ⟦h ⊗ₜ a⟧)`. -/
noncomputable def indHomCoindLEquiv :
    (IndV φ ρ →ₗ[k] B) ≃ₗ[k] coindV φ (linHom ρ (τ.comp φ)) where
  toFun F := ⟨fun h ↦ τ h ∘ₗ F ∘ₗ IndV.mk φ ρ h, fun g h ↦ LinearMap.ext fun a ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, IndV.mk_map_mul, map_mul]
    rfl⟩
  map_add' F F' := Subtype.ext <| funext fun h ↦ LinearMap.ext fun a ↦
    map_add (τ h) (F (IndV.mk φ ρ h a)) (F' (IndV.mk φ ρ h a))
  map_smul' c F := Subtype.ext <| funext fun h ↦ LinearMap.ext fun a ↦
    map_smul (τ h) c (F (IndV.mk φ ρ h a))
  invFun f := Coinvariants.lift _ (TensorProduct.lift <|
      (Finsupp.lift _ k H fun h ↦ τ h⁻¹ ∘ₗ f.val h) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) fun g ↦ by
    ext h a
    simp [f.property g h, ← mul_apply_eq_comp, ← map_mul]
  left_inv F := IndV.hom_ext φ ρ fun h ↦ LinearMap.ext fun a ↦ by simp
  right_inv f := Subtype.ext <| funext fun h ↦ LinearMap.ext fun a ↦ by simp

/-- The value of `MonoidHom.indHomCoindLEquiv` at a group element. -/
@[simp]
theorem indHomCoindLEquiv_apply_coe (F : IndV φ ρ →ₗ[k] B) (h : H) (a : A) :
    (indHomCoindLEquiv φ ρ τ F).val h a = τ h (F (IndV.mk φ ρ h a)) :=
  (rfl)

/-- The inverse of `MonoidHom.indHomCoindLEquiv` on generators. -/
@[simp↓]
theorem indHomCoindLEquiv_symm_apply_mk (f : coindV φ (linHom ρ (τ.comp φ))) (h : H) (a : A) :
    (indHomCoindLEquiv φ ρ τ).symm f (IndV.mk φ ρ h a) = τ h⁻¹ (f.val h a) := by
  simp [indHomCoindLEquiv]

/-- The equivalence of representations `Hom(Ind_φ A, B) ≃ Coind_φ (Hom(A, Res_φ B))`. -/
noncomputable def indHomCoindEquiv :
    (linHom (Representation.ind φ ρ) τ).Equiv
      (Representation.coind φ (linHom ρ (τ.comp φ))) :=
  Representation.Equiv.mk (indHomCoindLEquiv φ ρ τ) fun h₀ ↦
    LinearMap.ext fun F ↦ Subtype.ext <| funext fun h ↦ LinearMap.ext fun a ↦ by
      -- The right side is definitionally `τ (h * h₀) (F ⟦h * h₀ ⊗ₜ a⟧)`; `simp` cannot evaluate the
      -- restricted action of `Representation.coind`.
      refine (indHomCoindLEquiv_apply_coe φ ρ τ _ h a).trans (Eq.trans ?_
        (indHomCoindLEquiv_apply_coe φ ρ τ F (h * h₀) a).symm)
      rw [linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, ind_mk, inv_inv, map_mul]
      rfl

/-- `MonoidHom.indHomCoindEquiv` is `MonoidHom.indHomCoindLEquiv` on vectors. -/
@[simp]
theorem indHomCoindEquiv_apply (F : IndV φ ρ →ₗ[k] B) :
    indHomCoindEquiv φ ρ τ F = indHomCoindLEquiv φ ρ τ F :=
  (rfl)

/-- The inverse of `MonoidHom.indHomCoindEquiv` is the inverse of `MonoidHom.indHomCoindLEquiv` on
vectors. -/
@[simp]
theorem indHomCoindEquiv_symm_apply (f : coindV φ (linHom ρ (τ.comp φ))) :
    (indHomCoindEquiv φ ρ τ).symm f = (indHomCoindLEquiv φ ρ τ).symm f :=
  (rfl)

end Linear

section Rep

variable {k : Type u} {G : Type v} {H : Type v'} [CommRing k] [Group G] [Group H] (φ : G →* H)

/-- The isomorphism `Hom(Ind_φ X, Y) ≅ Coind_φ (Hom(X, Res_φ Y))` in `Rep k H`. -/
noncomputable def indHomCoindIso (X : Rep.{max u v' w} k G) (Y : Rep.{max u v' w} k H) :
    (Rep.ihom (Rep.ind φ X)).obj Y ≅ Rep.coind φ ((Rep.ihom X).obj (Rep.res φ Y)) :=
  Rep.mkIso (indHomCoindEquiv φ X.ρ Y.ρ)

/-- The forward direction of `MonoidHom.indHomCoindIso` is `MonoidHom.indHomCoindLEquiv`. -/
@[simp]
theorem indHomCoindIso_hom_hom_toLinearMap (X : Rep.{max u v' w} k G)
    (Y : Rep.{max u v' w} k H) :
    (indHomCoindIso φ X Y).hom.hom.toLinearMap =
      (indHomCoindLEquiv φ X.ρ Y.ρ).toLinearMap :=
  (rfl)

/-- The forward direction of `MonoidHom.indHomCoindIso` on vectors. -/
@[simp]
theorem indHomCoindIso_hom_hom_apply (X : Rep.{max u v' w} k G) (Y : Rep.{max u v' w} k H)
    (F : IndV φ X.ρ →ₗ[k] Y) :
    (indHomCoindIso φ X Y).hom.hom F = indHomCoindLEquiv φ X.ρ Y.ρ F :=
  (rfl)

/-- The inverse of `MonoidHom.indHomCoindIso` on vectors. -/
@[simp]
theorem indHomCoindIso_inv_hom_apply (X : Rep.{max u v' w} k G) (Y : Rep.{max u v' w} k H)
    (f : coindV φ (linHom X.ρ (Y.ρ.comp φ))) :
    (indHomCoindIso φ X Y).inv.hom f = (indHomCoindLEquiv φ X.ρ Y.ρ).symm f :=
  (rfl)

end Rep

end MonoidHom
