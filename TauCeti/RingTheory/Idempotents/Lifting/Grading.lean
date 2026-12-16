/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Lifting.Integral
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Lifting idempotents in degree zero

Idempotents in the multiplicative image of the degree-zero part lift within that part when
it is integral over an Artinian commutative ring, in particular when it is a finite module.
-/

public section

variable {K A B F : Type*} [CommRing K] [IsArtinianRing K] [Ring A] [Algebra K A]
  [Mul B] [FunLike F A B] [MulHomClass F A B]

/-- **Idempotents lift in degree zero.** Let `𝒜` grade a `K`-algebra `A` whose degree-zero part
is integral over the Artinian commutative ring `K`. If `x` has degree zero and `f x` is
idempotent for a multiplicative map `f`, then `f x = f e` for an idempotent `e` of degree
zero. -/
theorem SetLike.GradeZero.exists_isIdempotentElem_map_eq {ι : Type*} [AddMonoid ι]
    (𝒜 : ι → Submodule K A) [SetLike.GradedMonoid 𝒜] [Algebra.IsIntegral K (𝒜 0)] (f : F)
    {x : A} (hx : x ∈ 𝒜 0) (hfx : IsIdempotentElem (f x)) :
    ∃ e ∈ 𝒜 0, IsIdempotentElem e ∧ f e = f x := by
  -- `A₀` is the degree-zero part `𝒜 0` with its algebra structure: the two have the same
  -- underlying submodule, and the integrality instance of `𝒜 0` is the one of `A₀`.
  let A₀ := SetLike.GradeZero.subalgebra 𝒜
  have hA₀ : A₀.toSubmodule = 𝒜 0 := rfl
  have hx' : x ∈ A₀ := by rwa [← Subalgebra.mem_toSubmodule, hA₀]
  have hint : IsIntegral K x :=
    A₀.isIntegral_iff.mp (inferInstanceAs (Algebra.IsIntegral K (𝒜 0))) x hx'
  obtain ⟨e, he, hidem, hfe⟩ := hint.exists_isIdempotentElem_mem_adjoin_map_eq f hfx
  refine ⟨e, ?_, hidem, hfe⟩
  rw [← hA₀, Subalgebra.mem_toSubmodule]
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx') he
