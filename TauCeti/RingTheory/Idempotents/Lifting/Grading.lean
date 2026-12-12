/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Lifting.Basic
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Lifting idempotents in degree zero

Idempotents in the multiplicative image of the degree-zero part lift within that part when
it is integral over an Artinian commutative ring, in particular when it is a finite module.
-/

public section

variable {K A B F : Type*} [CommRing K] [IsArtinianRing K] [Ring A] [Algebra K A]
  [Monoid B] [FunLike F A B] [MonoidHomClass F A B]

/-- **Idempotents lift in degree zero.** Let `𝒜` grade a `K`-algebra `A` whose degree-zero part
is integral over the Artinian commutative ring `K`. If `x` has degree zero and `f x` is
idempotent for a multiplicative unital map `f`, then `f x = f e` for an idempotent `e` of degree
zero. -/
theorem SetLike.GradeZero.exists_isIdempotentElem_map_eq {ι : Type*} [AddMonoid ι]
    (𝒜 : ι → Submodule K A) [SetLike.GradedMonoid 𝒜] [Algebra.IsIntegral K (𝒜 0)] (f : F)
    {x : A} (hx : x ∈ 𝒜 0) (hfx : IsIdempotentElem (f x)) :
    ∃ e ∈ 𝒜 0, IsIdempotentElem e ∧ f e = f x := by
  let A₀ := SetLike.GradeZero.subalgebra 𝒜
  -- The degree-zero subalgebra and homogeneous piece have the same underlying submodule.
  have hA₀ : A₀.toSubmodule = 𝒜 0 := rfl
  have hx' : x ∈ A₀ := by
    change x ∈ A₀.toSubmodule
    rwa [hA₀]
  have : Algebra.IsIntegral K A₀ := by
    change Algebra.IsIntegral K (SetLike.GradeZero.subalgebra 𝒜)
    exact inferInstanceAs (Algebra.IsIntegral K (𝒜 0))
  have hint : IsIntegral K x :=
    (Algebra.IsIntegral.isIntegral (R := K) (⟨x, hx'⟩ : A₀)).map A₀.val
  obtain ⟨e, he, hidem, hfe⟩ := hint.exists_isIdempotentElem_mem_adjoin_map_eq f hfx
  exact ⟨e, Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx') he, hidem, hfe⟩

