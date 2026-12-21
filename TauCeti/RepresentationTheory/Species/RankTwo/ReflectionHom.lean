/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Reflection.Hom
public import TauCeti.CategoryTheory.Preadditive.Endomorphism
public import TauCeti.RepresentationTheory.Species.RankTwo.FiniteType
import TauCeti.CategoryTheory.Endomorphism

/-!
# Transport of morphisms along the right-dual orbit

At each step the functor takes the kernel of the incoming map and transposes
the kernel inclusion. For an indecomposable whose incoming maps are epic at
all steps before `k`, the result represents its image under the iterated
class bijection. This qualification matters because the functor kills the
sink simple while the bijection pairs it with the new source simple.

The same condition on an arbitrary object `X` ensures that reflection preserves
the group of morphisms from `X` to any object `Y`. The two endomorphism actions
are transported by the same functor when both objects satisfy the condition.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), §1, pp. 233–234.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.Species.Arrow

variable {M : Arrow.{u}} (h : M.FiniteLeft) (hf : Finite (M.IndecomposableClasses h))

/-- The composite of the first `k` sink reflection functors along the dual orbit. -/
noncomputable def rightDualReflection (k : ℕ) :
    Comma (M.tensorFunctor h) (𝟭 _) ⥤
      Comma ((rightDual^[k] M).tensorFunctor
        (finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k).1)
        (𝟭 _) := by
  induction k with
  | zero => exact 𝟭 _
  | succ k ih =>
    have hk := finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k
    exact ih ⋙ ((rightDual^[k] M).tensorAdjunction hk.1 hk.2).commaSinkReflection

/-- An empty sequence of reflections acts as the identity. -/
@[simp]
theorem rightDualReflection_zero : rightDualReflection h hf 0 = 𝟭 _ := by rfl

/-- The next functor uses the adjunction at the current dual. -/
theorem rightDualReflection_succ (k : ℕ) :
    rightDualReflection h hf (k + 1) = rightDualReflection h hf k ⋙
      ((rightDual^[k] M).tensorAdjunction
        (finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k).1
        (finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k).2
      ).commaSinkReflection := by
  rfl

/-- Reflection along the dual orbit preserves sums of morphisms. -/
instance rightDualReflection_additive (k : ℕ) : (rightDualReflection h hf k).Additive := by
  induction k with
  | zero =>
    rw [rightDualReflection_zero]
    -- State the category before reducing the zeroth iterate of the dual.
    exact inferInstanceAs (𝟭 (Comma (M.tensorFunctor h) (𝟭 _))).Additive
  | succ k ih =>
    rw [rightDualReflection_succ]
    have hk := finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k
    -- Use the current adjunction to fix the two vertex categories.
    exact inferInstanceAs (rightDualReflection h hf k ⋙
      ((rightDual^[k] M).tensorAdjunction hk.1 hk.2).commaSinkReflection).Additive

variable (k : ℕ) {X Y Z : Comma (M.tensorFunctor h) (𝟭 _)}

/-- An indecomposable remains indecomposable as long as each incoming map is epic. -/
theorem indecomposable_rightDualReflection_obj (hX : Indecomposable X)
    (he : ∀ i < k, Epi ((rightDualReflection h hf i).obj X).hom) :
    Indecomposable ((rightDualReflection h hf k).obj X) := by
  induction k with
  | zero => rw [rightDualReflection_zero]; exact hX
  | succ k ih =>
    have := he k k.lt_succ_self
    rw [rightDualReflection_succ, Functor.comp_obj]
    have hk := finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k
    exact Adjunction.indecomposable_commaSinkReflection_obj_of_epi
      ((rightDual^[k] M).tensorAdjunction hk.1 hk.2)
      (ih fun i hi ↦ he i (Nat.lt_succ_of_lt hi))

/-- On surviving objects the composite functor realizes the composite class bijection. -/
theorem rightDualIterateIndecomposableEquiv_toSkeleton_of_epi (hX : Indecomposable X)
    (he : ∀ i < k, Epi ((rightDualReflection h hf i).obj X).hom) :
    rightDualIterateIndecomposableEquiv h hf k
        (finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k).1
        (toSkeleton ⟨X, hX⟩) =
      toSkeleton ⟨_, indecomposable_rightDualReflection_obj h hf k hX he⟩ := by
  induction k with
  | zero => rw [rightDualIterateIndecomposableEquiv_zero]; rfl
  | succ k ih =>
    have := he k k.lt_succ_self
    have he' := fun i hi ↦ he i (Nat.lt_succ_of_lt hi)
    rw [rightDualIterateIndecomposableEquiv_succ_apply, ih he',
      rightDualIndecomposableEquiv_toSkeleton_of_epi]
    rfl

variable (X Y)

/-- Iterated reflection is bijective on morphisms out of an object whose structure
maps are epic throughout the segment. There is no condition on the target. -/
theorem rightDualReflection_map_bijective
    (he : ∀ i < k, Epi ((rightDualReflection h hf i).obj X).hom) :
    Function.Bijective ((rightDualReflection h hf k).map (X := X) (Y := Y)) := by
  induction k with
  | zero => rw [rightDualReflection_zero]; exact Function.bijective_id
  | succ k ih =>
    have := he k k.lt_succ_self
    let := normalEpiOfEpi ((rightDualReflection h hf k).obj X).hom
    rw [rightDualReflection_succ]
    exact (Adjunction.commaSinkReflection_map_bijective _).comp
      (ih fun i hi ↦ he i (Nat.lt_succ_of_lt hi))

/-- The additive identification of Hom groups obtained by iterated reflection. -/
noncomputable def rightDualReflectionHomEquiv
    (he : ∀ i < k, Epi ((rightDualReflection h hf i).obj X).hom) :
    (X ⟶ Y) ≃+ ((rightDualReflection h hf k).obj X ⟶ (rightDualReflection h hf k).obj Y) :=
  AddEquiv.ofBijective (rightDualReflection h hf k).mapAddHom
    (rightDualReflection_map_bijective h hf k X Y he)

/-- The ring identification of endomorphisms obtained by iterated reflection. -/
noncomputable def rightDualReflectionEndEquiv
    (he : ∀ i < k, Epi ((rightDualReflection h hf i).obj X).hom) :
    End X ≃+* End ((rightDualReflection h hf k).obj X) :=
  RingEquiv.ofBijective ((rightDualReflection h hf k).mapEndRingHom X) (by
    rw [Functor.coe_mapEndRingHom, Functor.mapEnd_bijective_iff]
    exact rightDualReflection_map_bijective h hf k X X he)

variable {X Y} (hX : ∀ i < k, Epi ((rightDualReflection h hf i).obj X).hom)
    (hY : ∀ i < k, Epi ((rightDualReflection h hf i).obj Y).hom)

/-- On a morphism the identification applies the composite functor. -/
@[simp]
theorem rightDualReflectionHomEquiv_apply (f : X ⟶ Y) :
    rightDualReflectionHomEquiv h hf k X Y hX f = (rightDualReflection h hf k).map f :=
  (rfl)

/-- The endomorphism identification applies the same functor. -/
@[simp]
theorem rightDualReflectionEndEquiv_apply_asHom (a : End X) :
    (rightDualReflectionEndEquiv h hf k X hX a).asHom =
      (rightDualReflection h hf k).map a.asHom := by
  rw [rightDualReflectionEndEquiv, RingEquiv.ofBijective_apply, Functor.mapEndRingHom_apply_asHom]

/-- Reflection transports composition of morphisms. -/
theorem rightDualReflectionHomEquiv_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    rightDualReflectionHomEquiv h hf k X Z hX (f ≫ g) =
      rightDualReflectionHomEquiv h hf k X Y hX f ≫
        rightDualReflectionHomEquiv h hf k Y Z hY g := by
  simp

/-- The two endomorphism actions on a Hom group are intertwined by the
respective ring identifications. -/
theorem rightDualReflectionHomEquiv_end_comp (a : End X) (f : X ⟶ Y) (b : End Y) :
    rightDualReflectionHomEquiv h hf k X Y hX (a.asHom ≫ f ≫ b.asHom) =
      (rightDualReflectionEndEquiv h hf k X hX a).asHom ≫
        rightDualReflectionHomEquiv h hf k X Y hX f ≫
        (rightDualReflectionEndEquiv h hf k Y hY b).asHom := by
  simp

end TauCeti.Species.Arrow
