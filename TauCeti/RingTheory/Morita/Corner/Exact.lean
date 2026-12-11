/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Morita.Corner.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Exactness of the corner functor

For any idempotent `e` of a ring `A`, taking the corner `M ↦ eM` preserves exact
sequences, hence finite limits and finite colimits. Fullness of the idempotent is not
needed. A lift of an element of `eM` can be projected by `e` to obtain a lift in the
corner. This applies in particular to restriction functors defined by block idempotents.
-/

public section

open CategoryTheory
open scoped Pointwise

universe v u

namespace IsIdempotentElem

variable {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)

/-- The corner functor is additive on module homomorphisms. -/
instance : he.cornerFunctor.{v}.Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext <|
    (he.coe_cornerFunctor_map_hom_apply (f + g) x).trans
      ((congrArg₂ (· + ·) (he.coe_cornerFunctor_map_hom_apply f x)
        (he.coe_cornerFunctor_map_hom_apply g x)).symm))

/-- Taking the piece cut out by an idempotent preserves exact sequences of modules. -/
theorem cornerFunctor_map_exact (S : ShortComplex (ModuleCat.{v} A)) (hS : S.Exact) :
    (S.map he.cornerFunctor).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at hS ⊢
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
    ShortComplex.map_f, ShortComplex.map_g]
  intro x hx
  obtain ⟨y, hy⟩ := hS x.val
    ((he.coe_cornerFunctor_map_hom_apply S.g x).symm.trans
      (congrArg Subtype.val hx))
  refine ⟨TauCeti.smulTopRetraction e y, Subtype.ext ?_⟩
  rw [coe_cornerFunctor_map_hom_apply, TauCeti.coe_smulTopRetraction_apply,
    S.f.hom.map_smul, hy]
  exact he.smul_eq_self_of_mem_smul_top x.property

/-- The corner functor is left exact for every idempotent. -/
instance : Limits.PreservesFiniteLimits he.cornerFunctor.{v} := by
  have h := ((Functor.exact_tfae he.cornerFunctor.{v}).out 2 4).mp
    (he.cornerFunctor_map_exact)
  exact h.1

/-- The corner functor is right exact for every idempotent. -/
instance : Limits.PreservesFiniteColimits he.cornerFunctor.{v} := by
  have h := ((Functor.exact_tfae he.cornerFunctor.{v}).out 2 4).mp
    (he.cornerFunctor_map_exact)
  exact h.2

end IsIdempotentElem
