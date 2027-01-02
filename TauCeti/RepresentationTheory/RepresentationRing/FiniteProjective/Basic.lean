/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Ring
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Exact
public import TauCeti.RepresentationTheory.Rep.FiniteProjective
public import Mathlib.RepresentationTheory.Rep.Res
import TauCeti.LinearAlgebra.Exact

/-!
# The exact representation ring over a commutative ring

Let `A` be a commutative ring and `G` a monoid. The exact representation ring `R_A(G)` is the
Grothendieck ring of the representations of `G` on finitely generated projective `A`-modules, with
one relation `[V₂] = [V₁] + [V₃]` for every equivariant short exact sequence
`0 → V₁ → V₂ → V₃ → 0`, whether or not it splits equivariantly. The product is the tensor product
over `A`, and `1` is the class of the trivial representation on `A`.

Restriction along a monoid homomorphism is a ring homomorphism, contravariantly functorial.
Forgetting the action gives a ring homomorphism to the Grothendieck ring `K₀(A)` of finitely
generated projective modules, where short exact sequences split. It is a retraction of the map
`K₀(A) → R_A(G)` that regards a module as a trivial representation, and for a trivial monoid the two
maps are inverse isomorphisms.

For a field `A`, the representation ring `TauCeti.repRing A G` has relations only for direct sums of
representations.

## Main definitions

* `TauCeti.exactRepRing A G`: the exact representation ring.
* `TauCeti.exactRepRingRes A φ`: restriction along `φ : G →* H`.
* `TauCeti.exactRepRingForget A G`: the underlying class in `K₀(A)`.
* `TauCeti.exactRepRingTrivial A G`: modules as trivial representations.
* `TauCeti.exactRepRingEquivOfSubsingleton A G`: `R_A(G) ≃ K₀(A)` for a trivial monoid `G`.

## Main results

* `TauCeti.exactRepRing_of_congr`, `TauCeti.exactRepRing_of_eq_add`,
  `TauCeti.exactRepRing_of_trivial`, `TauCeti.exactRepRing_of_tprod`: the relations between the
  classes of representations.
* `TauCeti.exactRepRingRes_id`, `TauCeti.exactRepRingRes_comp`: functoriality of restriction.
* `TauCeti.exactRepRingForget_comp_exactRepRingTrivial`: `K₀(A)` is a retract of `R_A(G)`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society, 2013, Chapter II, Exercise 4.2.
* C. Kratzer, *λ-structure en K-théorie algébrique*, Comment. Math. Helv. 55 (1980), §2.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Rep
open scoped TensorProduct

namespace TauCeti

universe u v v' v''

/-- The **exact representation ring** `R_A(G)` of a monoid `G` over a commutative ring `A`: the
Grothendieck ring of the exact category of representations of `G` on finitely generated projective
`A`-modules. -/
abbrev exactRepRing (A : Type u) (G : Type v) [CommRing A] [Monoid G] : Type (max u v) :=
  ExactK0.{max u v} (finiteProjectiveExactStructure A G)

variable {A : Type u} [CommRing A] {G : Type v} {H : Type v'} {K : Type v''} [Monoid G] [Monoid H]
  [Monoid K]

section Classes

variable {V₁ V₂ V₃ : Type u}
  [AddCommGroup V₁] [Module A V₁] [Module.Finite A V₁] [Module.Projective A V₁]
  [AddCommGroup V₂] [Module A V₂] [Module.Finite A V₂] [Module.Projective A V₂]
  [AddCommGroup V₃] [Module A V₃] [Module.Finite A V₃] [Module.Projective A V₃]
  {ρ₁ : Representation A G V₁} {ρ₂ : Representation A G V₂} {ρ₃ : Representation A G V₃}

/-- Equivalent representations have the same class. -/
theorem exactRepRing_of_congr (e : ρ₁.Equiv ρ₂) :
    (ExactK0.of (finiteProjective ρ₁) : exactRepRing A G) = ExactK0.of (finiteProjective ρ₂) :=
  ExactK0.of_congr (finiteProjectiveIso e)

/-- **Additivity on extensions**: `[V₂] = [V₁] + [V₃]` for a short exact sequence
`0 → V₁ → V₂ → V₃ → 0` of representations on finitely generated projective modules. -/
theorem exactRepRing_of_eq_add (f : ρ₁.IntertwiningMap ρ₂) (g : ρ₂.IntertwiningMap ρ₃)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    (ExactK0.of (finiteProjective ρ₂) : exactRepRing A G) =
      ExactK0.of (finiteProjective ρ₁) + ExactK0.of (finiteProjective ρ₃) :=
  ExactK0.of_conflation (conflation_finiteProjective f g hf hfg hg)

/-- The class of the trivial representation on `A` is `1`. -/
theorem exactRepRing_of_trivial :
    (ExactK0.of (finiteProjective (Representation.trivial A G A)) : exactRepRing A G) = 1 :=
  (rfl)

/-- The class of a tensor product of representations is the product of their classes. -/
theorem exactRepRing_of_tprod :
    (ExactK0.of (finiteProjective (ρ₁.tprod ρ₂)) : exactRepRing A G) =
      ExactK0.of (finiteProjective ρ₁) * ExactK0.of (finiteProjective ρ₂) :=
  (ExactK0.of_mul_of (finiteProjective ρ₁) (finiteProjective ρ₂)).symm

end Classes

/-! ### Restriction -/

variable (A) in
/-- **Restriction** of the exact representation ring along a monoid homomorphism `φ : G →* H`. -/
def exactRepRingRes (φ : G →* H) : exactRepRing A H →+* exactRepRing A G :=
  ExactK0.liftRingHom
    { obj V := ExactK0.of (finiteProjective (V.obj.ρ.comp φ))
      map_conflation S hS := by
        obtain ⟨hf, hfg, hg⟩ := finiteProjectiveExactStructure_conflation_iff_exact.1 hS
        exact exactRepRing_of_eq_add (ρ₁ := S.X₁.obj.ρ.comp φ) (ρ₂ := S.X₂.obj.ρ.comp φ)
          (ρ₃ := S.X₃.obj.ρ.comp φ) (Rep.resMap φ S.f.hom).hom (Rep.resMap φ S.g.hom).hom
          hf hfg hg }
    (rfl) fun V W ↦ exactRepRing_of_tprod (ρ₁ := V.obj.ρ.comp φ) (ρ₂ := W.obj.ρ.comp φ)

/-- Restriction sends the class of a representation to the class of its
restriction. -/
@[simp]
theorem exactRepRingRes_of (φ : G →* H) (V : (isFiniteProjective A H).FullSubcategory) :
    exactRepRingRes A φ (ExactK0.of V) = ExactK0.of (finiteProjective (V.obj.ρ.comp φ)) :=
  ExactK0.liftRingHom_of ..

/-- Restriction along the identity is the identity. -/
@[simp]
theorem exactRepRingRes_id : exactRepRingRes A (.id G) = .id (exactRepRing A G) :=
  ExactK0.ringHom_ext fun V ↦ by rw [exactRepRingRes_of]; rfl

/-- Restriction along a composite is the composite of the restrictions. -/
theorem exactRepRingRes_comp (φ : G →* H) (ψ : H →* K) :
    exactRepRingRes A (ψ.comp φ) = (exactRepRingRes A φ).comp (exactRepRingRes A ψ) :=
  ExactK0.ringHom_ext fun V ↦ by
    rw [RingHom.comp_apply, exactRepRingRes_of, exactRepRingRes_of, exactRepRingRes_of]; rfl

/-! ### The underlying module -/

variable (A G) in
/-- **The underlying module** of a virtual representation: the ring homomorphism `R_A(G) → K₀(A)`
that forgets the action of `G`. It is defined because a short exact sequence of projective modules
splits. -/
def exactRepRingForget :
    exactRepRing A G →+* SplitK0.{u} (finiteProjectiveModules A).FullSubcategory :=
  ExactK0.liftRingHom
    { obj V := SplitK0.of.{u} (FiniteProjectiveModules.of A V.obj)
      map_conflation S hS := by
        obtain ⟨hf, hfg, hg⟩ := finiteProjectiveExactStructure_conflation_iff_exact.1 hS
        obtain ⟨e, -⟩ := Function.Exact.exists_linearEquiv_prod_of_projective
          (f := S.f.hom.hom.toLinearMap) (g := S.g.hom.hom.toLinearMap) hfg hf hg
        exact SplitK0.of_eq_add_of_linearEquiv_prod e }
    (FiniteProjectiveModules.splitK0_of_self A)
    fun _ _ ↦ FiniteProjectiveModules.splitK0_of_tensorProduct _ _

/-- Forgetting the action sends the class of a representation to the class of its module. -/
@[simp]
theorem exactRepRingForget_of (V : (isFiniteProjective A G).FullSubcategory) :
    exactRepRingForget A G (ExactK0.of V) = SplitK0.of.{u} (FiniteProjectiveModules.of A V.obj) :=
  ExactK0.liftRingHom_of ..

/-- Restriction does not change the underlying module. -/
@[simp]
theorem exactRepRingForget_comp_exactRepRingRes (φ : G →* H) :
    (exactRepRingForget A G).comp (exactRepRingRes A φ) = exactRepRingForget A H :=
  ExactK0.ringHom_ext fun V ↦ by simp

/-! ### Trivial representations -/

variable (A G) in
/-- The ring homomorphism `K₀(A) → R_A(G)` that regards a module as a trivial representation. -/
def exactRepRingTrivial :
    SplitK0.{u} (finiteProjectiveModules A).FullSubcategory →+* exactRepRing A G :=
  SplitK0.liftRingHom
    { obj P := ExactK0.of (finiteProjective (.trivial A G P.obj))
      map_iso P Q e := exactRepRing_of_congr
        (.mk ((finiteProjectiveModules A).ι.mapIso e).toLinearEquiv fun _ ↦ rfl)
      map_biprod P Q := by
        have e := FiniteProjectiveModules.biprodLinearEquiv P Q
        refine exactRepRing_of_eq_add
          (.mk (e.symm.toLinearMap ∘ₗ .inl A P.obj Q.obj) fun _ ↦ rfl)
          (.mk (.snd A P.obj Q.obj ∘ₗ e.toLinearMap) fun _ ↦ rfl) ?_ ?_ ?_
        · exact e.symm.injective.comp LinearMap.inl_injective
        · exact (LinearEquiv.conj_exact_iff_exact (LinearMap.inl A P.obj Q.obj) (.snd A P.obj Q.obj)
            e.symm).2 .inl_snd
        · exact (LinearMap.snd_surjective (R := A)).comp e.surjective }
    (rfl) fun P Q ↦ by
      rw [← exactRepRing_of_tprod]
      exact exactRepRing_of_congr (ρ₁ := .trivial A G (P.obj ⊗[A] Q.obj))
        (.mk (.refl A _) fun _ ↦ by ext; simp)

/-- The class of a module is sent to the class of the trivial representation on it. -/
@[simp]
theorem exactRepRingTrivial_of (P : (finiteProjectiveModules A).FullSubcategory) :
    exactRepRingTrivial A G (SplitK0.of.{u} P) =
      ExactK0.of (finiteProjective (.trivial A G P.obj)) :=
  SplitK0.liftRingHom_of ..

/-- **`K₀(A)` is a retract of `R_A(G)`.** -/
@[simp]
theorem exactRepRingForget_comp_exactRepRingTrivial :
    (exactRepRingForget A G).comp (exactRepRingTrivial A G) = .id _ :=
  SplitK0.ringHom_ext fun P ↦ by simp

/-- **`K₀(A)` is a retract of `R_A(G)`**, elementwise. -/
@[simp]
theorem exactRepRingForget_exactRepRingTrivial
    (x : SplitK0.{u} (finiteProjectiveModules A).FullSubcategory) :
    exactRepRingForget A G (exactRepRingTrivial A G x) = x :=
  RingHom.congr_fun exactRepRingForget_comp_exactRepRingTrivial x

/-- The restriction of a trivial representation is trivial. -/
@[simp]
theorem exactRepRingRes_comp_exactRepRingTrivial (φ : G →* H) :
    (exactRepRingRes A φ).comp (exactRepRingTrivial A H) = exactRepRingTrivial A G :=
  SplitK0.ringHom_ext fun P ↦ by simp; rfl

variable (A G) in
/-- For a trivial monoid `G`, forgetting the action is an isomorphism `R_A(G) ≃ K₀(A)`. -/
def exactRepRingEquivOfSubsingleton [Subsingleton G] :
    exactRepRing A G ≃+* SplitK0.{u} (finiteProjectiveModules A).FullSubcategory :=
  .ofRingHom (exactRepRingForget A G) (exactRepRingTrivial A G)
    exactRepRingForget_comp_exactRepRingTrivial <| ExactK0.ringHom_ext fun V ↦ by
      simp only [RingHom.comp_apply, exactRepRingForget_of, exactRepRingTrivial_of,
        RingHom.id_apply]
      exact exactRepRing_of_congr (ρ₂ := V.obj.ρ) (.mk (.refl A _) fun g ↦ by
        rw [Subsingleton.elim g 1, map_one, map_one]; rfl)

@[simp]
theorem exactRepRingEquivOfSubsingleton_apply [Subsingleton G] (x : exactRepRing A G) :
    exactRepRingEquivOfSubsingleton A G x = exactRepRingForget A G x :=
  (rfl)

@[simp]
theorem exactRepRingEquivOfSubsingleton_symm_apply [Subsingleton G]
    (x : SplitK0.{u} (finiteProjectiveModules A).FullSubcategory) :
    (exactRepRingEquivOfSubsingleton A G).symm x = exactRepRingTrivial A G x :=
  (rfl)

end TauCeti
