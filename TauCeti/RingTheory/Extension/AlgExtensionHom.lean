/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Groupoid
import TauCeti.Algebra.Exact.ShortFive

/-!
# Morphisms of algebra extensions with a fixed kernel and quotient

Let `R` be a commutative semiring, `A` an `R`-algebra and `M` a type. For sequences
`M --ι--> E --π--> A` and `M --ι'--> F --π'--> A`, in which `π` and `π'` are `R`-algebra
homomorphisms, a morphism is an `R`-algebra homomorphism `E → F` compatible with the projections
to `A` and the inclusions of `M`.

If the sequences are short exact sequences of additive groups, every morphism is bijective by the
short five lemma. The extensions of `A` by `M` of any given kind, such as
`TauCeti.SquareZeroExtension` and `TauCeti.LinearlySplitSqZeroExt`, therefore form a groupoid.

## Main definitions

* `TauCeti.AlgExtensionHom ι π ι' π'`: the morphisms from `M → E → A` to `M → F → A`.
* `TauCeti.AlgExtensionHom.toAlgEquiv`: the algebra isomorphism underlying a morphism of short
  exact sequences.
* `TauCeti.AlgExtensionHom.groupoid`: the groupoid structure on a family of extensions.

## Main results

* `TauCeti.AlgExtensionHom.bijective`: morphisms of short exact sequences are bijective.
-/

public section

universe w

namespace TauCeti

open CategoryTheory

/-- A morphism from the sequence `M --ι--> E --π--> A` to the sequence `M --ι'--> F --π'--> A`: an
`R`-algebra homomorphism `E → F` compatible with the projections to `A` and the inclusions of `M`.
If both sequences are short exact, every morphism is bijective
(`TauCeti.AlgExtensionHom.bijective`). -/
@[ext]
structure AlgExtensionHom {R A M E F : Type*} [CommSemiring R] [Semiring A] [Semiring E]
    [Semiring F] [Algebra R A] [Algebra R E] [Algebra R F] (ι : M → E) (π : E →ₐ[R] A)
    (ι' : M → F) (π' : F →ₐ[R] A) where
  /-- The underlying `R`-algebra homomorphism. -/
  toAlgHom : E →ₐ[R] F
  π_toAlgHom (x : E) : π' (toAlgHom x) = π x
  toAlgHom_ι (m : M) : toAlgHom (ι m) = ι' m

namespace AlgExtensionHom

attribute [simp] π_toAlgHom toAlgHom_ι

variable {R A M : Type*} [CommSemiring R] [Ring A] [Algebra R A] [AddGroup M]

section Bijective

variable {E F I J : Type*} [Ring E] [Ring F] [Algebra R E] [Algebra R F]
  [FunLike I M E] [AddMonoidHomClass I M E] [FunLike J M F] [AddMonoidHomClass J M F]
  {ι : I} {π : E →ₐ[R] A} {ι' : J} {π' : F →ₐ[R] A}

/-- The five lemma for algebra extensions: a morphism of extensions of `A` by `M` is bijective. -/
theorem bijective (f : AlgExtensionHom ι π ι' π') (hexact : Function.Exact ι π)
    (hπ : Function.Surjective π) (hexact' : Function.Exact ι' π')
    (hι' : Function.Injective ι') : Function.Bijective f.toAlgHom :=
  AddMonoidHom.bijective_of_bijective_of_bijective_of_shortExact
    (f₁ := (ι : M →+ E)) (f₂ := (π : E →+ A)) (g₁ := (ι' : M →+ F)) (g₂ := (π' : F →+ A))
    (i₁ := .id M) (i₂ := (f.toAlgHom : E →+ F)) (i₃ := .id A)
    (by ext; simp) (by ext; simp) hexact hπ hexact' hι' Function.bijective_id Function.bijective_id

/-- The `R`-algebra isomorphism underlying a morphism of extensions of `A` by `M`. -/
noncomputable def toAlgEquiv (f : AlgExtensionHom ι π ι' π') (hexact : Function.Exact ι π)
    (hπ : Function.Surjective π) (hexact' : Function.Exact ι' π')
    (hι' : Function.Injective ι') : E ≃ₐ[R] F :=
  AlgEquiv.ofBijective f.toAlgHom (f.bijective hexact hπ hexact' hι')

@[simp]
theorem toAlgEquiv_apply (f : AlgExtensionHom ι π ι' π') (hexact : Function.Exact ι π)
    (hπ : Function.Surjective π) (hexact' : Function.Exact ι' π') (hι' : Function.Injective ι')
    (x : E) : f.toAlgEquiv hexact hπ hexact' hι' x = f.toAlgHom x :=
  (rfl)

@[simp]
theorem toAlgHom_toAlgEquiv_symm_apply (f : AlgExtensionHom ι π ι' π')
    (hexact : Function.Exact ι π) (hπ : Function.Surjective π) (hexact' : Function.Exact ι' π')
    (hι' : Function.Injective ι') (y : F) :
    f.toAlgHom ((f.toAlgEquiv hexact hπ hexact' hι').symm y) = y :=
  (f.toAlgEquiv hexact hπ hexact' hι').apply_symm_apply y

@[simp]
theorem toAlgEquiv_symm_toAlgHom_apply (f : AlgExtensionHom ι π ι' π')
    (hexact : Function.Exact ι π) (hπ : Function.Surjective π) (hexact' : Function.Exact ι' π')
    (hι' : Function.Injective ι') (x : E) :
    (f.toAlgEquiv hexact hπ hexact' hι').symm (f.toAlgHom x) = x :=
  (f.toAlgEquiv hexact hπ hexact' hι').symm_apply_apply x

end Bijective

section Groupoid

variable {C : Type*} {Carrier : C → Type w} [∀ X, Ring (Carrier X)] [∀ X, Algebra R (Carrier X)]
  {I : C → Type*} [∀ X, FunLike (I X) M (Carrier X)] [∀ X, AddMonoidHomClass (I X) M (Carrier X)]
  (ι : ∀ X, I X) (π : ∀ X, Carrier X →ₐ[R] A) (hι : ∀ X, Function.Injective (ι X))
  (hexact : ∀ X, Function.Exact (ι X) (π X)) (hπ : ∀ X, Function.Surjective (π X))

/-- The groupoid structure on a family `C` of extensions `M --ι X--> Carrier X --π X--> A` of the
`R`-algebra `A` by `M`, with the morphisms `TauCeti.AlgExtensionHom`: every morphism is an
isomorphism by `TauCeti.AlgExtensionHom.bijective`. -/
noncomputable abbrev groupoid : Groupoid C where
  Hom X Y := AlgExtensionHom (ι X) (π X) (ι Y) (π Y)
  id X := ⟨AlgHom.id R (Carrier X), fun _ ↦ rfl, fun _ ↦ rfl⟩
  comp f g := ⟨g.toAlgHom.comp f.toAlgHom, by simp, by simp⟩
  inv {X Y} f :=
    let e := f.toAlgEquiv (hexact X) (hπ X) (hexact Y) (hι Y)
    { toAlgHom := e.symm
      π_toAlgHom y := by simpa [e] using (f.π_toAlgHom (e.symm y)).symm
      toAlgHom_ι m := by simp [e, AlgEquiv.symm_apply_eq] }
  inv_comp f := AlgExtensionHom.ext <| AlgHom.ext fun y ↦ by simp
  comp_inv f := AlgExtensionHom.ext <| AlgHom.ext fun x ↦ by simp

variable {X Y Z : C}

@[simp]
theorem id_toAlgHom :
    letI := groupoid ι π hι hexact hπ
    toAlgHom (𝟙 X) = AlgHom.id R (Carrier X) :=
  rfl

@[simp]
theorem comp_toAlgHom :
    letI := groupoid ι π hι hexact hπ
    ∀ (f : X ⟶ Y) (g : Y ⟶ Z), toAlgHom (f ≫ g) = g.toAlgHom.comp f.toAlgHom :=
  fun _ _ ↦ rfl

@[simp]
theorem inv_toAlgHom_apply :
    letI := groupoid ι π hι hexact hπ
    ∀ (f : X ⟶ Y) (x : Carrier X), toAlgHom (inv f) (f.toAlgHom x) = x :=
  letI := groupoid ι π hι hexact hπ
  fun f x ↦ congr(toAlgHom $(IsIso.hom_inv_id f) x)

@[simp]
theorem toAlgHom_inv_apply :
    letI := groupoid ι π hι hexact hπ
    ∀ (f : X ⟶ Y) (y : Carrier Y), f.toAlgHom (toAlgHom (inv f) y) = y :=
  letI := groupoid ι π hι hexact hπ
  fun f y ↦ congr(toAlgHom $(IsIso.inv_hom_id f) y)

end Groupoid

end AlgExtensionHom

end TauCeti
