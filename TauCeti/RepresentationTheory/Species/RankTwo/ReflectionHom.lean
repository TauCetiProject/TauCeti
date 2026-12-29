/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Reflection.Hom
public import TauCeti.CategoryTheory.Preadditive.Endomorphism
public import TauCeti.RepresentationTheory.Species.RankTwo.FiniteType
import TauCeti.CategoryTheory.Functor.MapBijective

/-!
# Transport of morphisms along the right-dual orbit

The functor and its action on morphisms require only that each right-dual iterate
be finite on both sides. Finite representation type supplies this hypothesis
when we compare the functor with the bijection on indecomposable classes.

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

section

variable {M : Arrow.{u}}
  (hd : ∀ i : ℕ, (rightDual^[i] M).FiniteLeft ∧ (rightDual^[i] M).FiniteRight)

/-- The composite of the first `k` sink reflection functors along the dual orbit. -/
noncomputable def rightDualReflection (k : ℕ) :
    Comma ((rightDual^[0] M).tensorFunctor (hd 0).1) (𝟭 _) ⥤
      Comma ((rightDual^[k] M).tensorFunctor (hd k).1) (𝟭 _) := by
  induction k with
  | zero => exact 𝟭 _
  | succ k ih =>
    exact ih ⋙ ((rightDual^[k] M).tensorAdjunction (hd k).1 (hd k).2).commaSinkReflection

/-- An empty sequence of reflections acts as the identity. -/
@[simp]
theorem rightDualReflection_zero : rightDualReflection hd 0 = 𝟭 _ := by rfl

/-- The next functor uses the adjunction at the current dual. -/
theorem rightDualReflection_succ (k : ℕ) :
    rightDualReflection hd (k + 1) = rightDualReflection hd k ⋙
      ((rightDual^[k] M).tensorAdjunction (hd k).1 (hd k).2).commaSinkReflection := by
  rfl

/-- Reflection along the dual orbit preserves sums of morphisms. -/
instance rightDualReflection_additive (k : ℕ) : (rightDualReflection hd k).Additive := by
  induction k with
  | zero =>
    rw [rightDualReflection_zero]
    -- Keeping the zeroth iterate explicit aligns the proof of finiteness with the arrow.
    exact inferInstanceAs (𝟭 (Comma ((rightDual^[0] M).tensorFunctor (hd 0).1) (𝟭 _))).Additive
  | succ k ih =>
    rw [rightDualReflection_succ]
    -- Use the current adjunction to fix the two vertex categories.
    exact inferInstanceAs (rightDualReflection hd k ⋙
      ((rightDual^[k] M).tensorAdjunction (hd k).1 (hd k).2).commaSinkReflection).Additive

variable (k : ℕ) {X Y : Comma ((rightDual^[0] M).tensorFunctor (hd 0).1) (𝟭 _)}

/-- An indecomposable remains indecomposable as long as each incoming map is epic. -/
theorem indecomposable_rightDualReflection_obj (hX : Indecomposable X)
    (he : ∀ i < k, Epi ((rightDualReflection hd i).obj X).hom) :
    Indecomposable ((rightDualReflection hd k).obj X) := by
  induction k with
  | zero => rw [rightDualReflection_zero]; exact hX
  | succ k ih =>
    have := he k k.lt_succ_self
    rw [rightDualReflection_succ, Functor.comp_obj]
    exact Adjunction.indecomposable_commaSinkReflection_obj_of_epi
      ((rightDual^[k] M).tensorAdjunction (hd k).1 (hd k).2)
      (ih fun i hi ↦ he i (Nat.lt_succ_of_lt hi))

variable (X Y)

/-- Iterated reflection is bijective on morphisms out of an object whose structure
maps are epic throughout the segment. There is no condition on the target. -/
theorem rightDualReflection_map_bijective
    (he : ∀ i < k, Epi ((rightDualReflection hd i).obj X).hom) :
    Function.Bijective ((rightDualReflection hd k).map (X := X) (Y := Y)) := by
  induction k with
  | zero => rw [rightDualReflection_zero]; exact Function.bijective_id
  | succ k ih =>
    have := he k k.lt_succ_self
    let := normalEpiOfEpi ((rightDualReflection hd k).obj X).hom
    rw [rightDualReflection_succ]
    exact (Adjunction.commaSinkReflection_map_bijective _).comp
      (ih fun i hi ↦ he i (Nat.lt_succ_of_lt hi))

/-- The additive identification of Hom groups obtained by iterated reflection. -/
noncomputable def rightDualReflectionHomEquiv
    (he : ∀ i < k, Epi ((rightDualReflection hd i).obj X).hom) :
    (X ⟶ Y) ≃+ ((rightDualReflection hd k).obj X ⟶ (rightDualReflection hd k).obj Y) :=
  (rightDualReflection hd k).mapAddEquivOfBijective
    (rightDualReflection_map_bijective hd k X Y he)

/-- The ring identification of endomorphisms obtained by iterated reflection. -/
noncomputable def rightDualReflectionEndEquiv
    (he : ∀ i < k, Epi ((rightDualReflection hd i).obj X).hom) :
    End X ≃+* End ((rightDualReflection hd k).obj X) :=
  (rightDualReflection hd k).mapEndRingEquivOfBijective X
    (rightDualReflection_map_bijective hd k X X he)

variable {X Y} (hX : ∀ i < k, Epi ((rightDualReflection hd i).obj X).hom)

/-- On a morphism the identification applies the composite functor. -/
@[simp]
theorem rightDualReflectionHomEquiv_apply (f : X ⟶ Y) :
    rightDualReflectionHomEquiv hd k X Y hX f = (rightDualReflection hd k).map f := by
  rw [rightDualReflectionHomEquiv, Functor.mapAddEquivOfBijective_apply]

/-- The endomorphism identification applies the same functor. -/
@[simp]
theorem rightDualReflectionEndEquiv_apply_asHom (a : End X) :
    (rightDualReflectionEndEquiv hd k X hX a).asHom =
      (rightDualReflection hd k).map a.asHom := by
  rw [rightDualReflectionEndEquiv, Functor.mapEndRingEquivOfBijective_apply_asHom]

end

variable {M : Arrow.{u}} (h : M.FiniteLeft) (hf : Finite (M.IndecomposableClasses h))
    (k : ℕ) {X : Comma (M.tensorFunctor h) (𝟭 _)}

local notation "hdual" => finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf

/-- On surviving objects the composite functor realizes the composite class bijection. -/
theorem rightDualIterateIndecomposableEquiv_toSkeleton_of_epi (hX : Indecomposable X)
    (he : ∀ i < k, Epi ((rightDualReflection hdual i).obj X).hom) :
    rightDualIterateIndecomposableEquiv h hf k (hdual k).1 (toSkeleton ⟨X, hX⟩) =
      toSkeleton ⟨_, indecomposable_rightDualReflection_obj hdual k hX he⟩ := by
  induction k with
  | zero =>
    rw [rightDualIterateIndecomposableEquiv_zero]
    -- The proof in the subtype depends on the reflected object, so rewriting the
    -- functor alone is ill-typed. Its recursion at zero reduces to the identity.
    rfl
  | succ k ih =>
    have := he k k.lt_succ_self
    have he' := fun i hi ↦ he i (Nat.lt_succ_of_lt hi)
    rw [rightDualIterateIndecomposableEquiv_succ_apply, ih he',
      rightDualIndecomposableEquiv_toSkeleton_of_epi]
    -- The same dependent pair prevents rewriting by rightDualReflection_succ.
    -- The successor case of the recursion composes with the next sink reflection.
    rfl

end TauCeti.Species.Arrow
