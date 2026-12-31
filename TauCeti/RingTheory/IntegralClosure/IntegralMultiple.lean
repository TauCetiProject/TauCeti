/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.IntegralClosure.TensorProduct

/-!
# Submodules compared with the integral closure through a multiplier

Let `A` be a commutative ring, let `F` be a domain that is an `A`-algebra, and let `N` be an
`A`-submodule of `F`. Two comparisons of `N` with the elements of `F` integral over `A`, each
through one nonzero multiplier, control `N`:

* if one nonzero `a` multiplies `N` into the integral closure of `A` in `F`, and that closure is a
  finite module over a Noetherian `A`, then `N` is finitely generated;
* if `F` is a field algebraic over the fraction field `K` of `A`, and one nonzero `b` multiplies
  every element integral over `A` into `N`, then `N` spans `F` over `K`.

These are the two halves of showing that a submodule is a lattice: finitely generated, and of full
rank.

## Main results

* `Submodule.finite_of_forall_isIntegral_mul`: a submodule of a domain multiplied into a finite
  integral closure by a nonzero element is finitely generated.
* `Submodule.span_eq_top_of_forall_isIntegral_mul_mem`: a submodule of a field `F` algebraic over
  the fraction field `K` into which a nonzero element multiplies every integral element spans `F`
  over `K`.
-/

public section

namespace Submodule

variable {A F : Type*} [CommRing A]

/-- A submodule `N` of a domain `F` over a Noetherian ring `A` whose integral closure in `F` is
finite is finitely generated as soon as one nonzero `a` multiplies all of `N` into that
closure. -/
theorem finite_of_forall_isIntegral_mul [CommRing F] [IsDomain F] [IsNoetherianRing A]
    [Algebra A F] [Module.Finite A (integralClosure A F)] (N : Submodule A F) {a : F} (ha : a ≠ 0)
    (h : ∀ f ∈ N, IsIntegral A (a * f)) : Module.Finite A N :=
  let φ : N →ₗ[A] integralClosure A F :=
    { toFun f := ⟨a * f, h f f.property⟩
      map_add' f g := Subtype.ext (mul_add a f g)
      map_smul' c f := Subtype.ext (by simp [Algebra.smul_def, mul_left_comm]) }
  .of_injective φ fun f g hfg ↦ Subtype.ext (mul_left_cancel₀ ha (congrArg Subtype.val hfg))

/-- Let `A` be a ring with fraction field `K`, and let `F` be a field algebraic over `K`. An
`A`-submodule `N` of `F` spans `F` over `K` as soon as one nonzero `b` multiplies every element of
`F` integral over `A` into `N`: multiplication by `b` carries the `K`-span of the integral elements,
which is `F` because `F` is algebraic over `K`, into the `K`-span of `N`. -/
theorem span_eq_top_of_forall_isIntegral_mul_mem {K : Type*} [Field F] [Field K] [Algebra A K]
    [IsFractionRing A K] [Algebra K F] [Algebra A F] [IsScalarTower A K F]
    [Algebra.IsAlgebraic K F] (N : Submodule A F) {b : F} (hb : b ≠ 0)
    (h : ∀ g : F, IsIntegral A g → b * g ∈ N) : span K (N : Set F) = ⊤ := by
  have hsurj : Function.Surjective (LinearMap.mulLeft K b) := fun f ↦
    ⟨b⁻¹ * f, by simp [mul_inv_cancel_left₀ hb]⟩
  rw [eq_top_iff, ← LinearMap.range_eq_top.mpr hsurj, LinearMap.range_eq_map,
    ← TauCeti.span_setOf_isIntegral_eq_top (A := A), map_span, span_le]
  rintro _ ⟨g, hg, rfl⟩
  exact subset_span (h g hg)

end Submodule
