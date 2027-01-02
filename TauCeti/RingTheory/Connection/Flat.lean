/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.Algebra.Lie.Restricted.Jacobson
public import TauCeti.RingTheory.Connection.Evaluation

/-!
# Flat connections in the bracket form

A Kähler-valued connection `∇` on an `A`-module `M` is flat in the bracket form when its covariant
derivative `D ↦ ∇_D` (`TauCeti.ModuleConnection.evalDerivation`) carries the bracket of
derivations to the commutator of `R`-linear endomorphisms, `∇_⁅D, E⁆ = ⁅∇_D, ∇_E⁆`. This is the
Lie–Rinehart notion of flatness. When `Ω[A⁄R]` is projective, for instance over a smooth base, it
agrees with the vanishing of the curvature `M → M ⊗ Ω²` (Katz, (1.0.5));
`TauCeti.ModuleConnection.isIntegrable_iff_isFlat` proves this. The canonical connection `d` on
`A` is flat (`TauCeti.ModuleConnection.isFlat_moduleConnection`), and for a flat connection the
covariant derivatives along commuting derivations commute.

A flat connection makes `evalDerivation` a morphism of Lie algebras over `R`
(`TauCeti.ModuleConnection.IsFlat.evalDerivationLieHom`), so it preserves every Lie polynomial,
in particular Jacobson's `Λ_p` (`TauCeti.ModuleConnection.IsFlat.evalDerivation_jacobson`). This
is the input to the additivity of the `p`-curvature of a flat connection.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, (1.0.5) and (5.2.7).
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

namespace TauCeti.ModuleConnection

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
variable (c : ModuleConnection (KaehlerDifferential.D R A) M)

/-- A Kähler-valued connection is *flat* (in the bracket form) if the covariant derivative along
the bracket of two derivations is the commutator of the covariant derivatives,
`∇_⁅D, E⁆ = ∇_D ∘ ∇_E - ∇_E ∘ ∇_D`. -/
def IsFlat : Prop :=
  ∀ D E : Derivation R A A, c.evalDerivation ⁅D, E⁆ = ⁅c.evalDerivation D, c.evalDerivation E⁆

variable {c}

/-- Unfolding `IsFlat`: the covariant derivative preserves brackets of derivations. -/
theorem isFlat_iff : c.IsFlat ↔
    ∀ D E : Derivation R A A, c.evalDerivation ⁅D, E⁆ = ⁅c.evalDerivation D, c.evalDerivation E⁆ :=
  Iff.rfl

/-- The covariant derivative of a flat connection preserves brackets. -/
theorem IsFlat.evalDerivation_lie (hc : c.IsFlat) (D E : Derivation R A A) :
    c.evalDerivation ⁅D, E⁆ = ⁅c.evalDerivation D, c.evalDerivation E⁆ :=
  hc D E

/-- The covariant derivatives of a flat connection along two commuting derivations commute. -/
theorem IsFlat.commute_evalDerivation_of_lie_eq_zero (hc : c.IsFlat) {D E : Derivation R A A}
    (h : ⁅D, E⁆ = 0) : Commute (c.evalDerivation D) (c.evalDerivation E) := by
  have := hc.evalDerivation_lie D E
  rwa [h, map_zero, Ring.lie_def, eq_comm, sub_eq_zero] at this

/-- The canonical connection `d` on `A` is flat. -/
theorem isFlat_moduleConnection :
    (KaehlerDifferential.D R A).moduleConnection.IsFlat := fun D E ↦ by
  simp only [evalDerivation_moduleConnection, Derivation.commutator_coe_linear_map]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The covariant derivative of a flat connection, as a morphism of Lie algebras over `R` from the
derivations of `A` to the `R`-linear endomorphisms of `M`. -/
noncomputable def IsFlat.evalDerivationLieHom (hc : c.IsFlat) :
    Derivation R A A →ₗ⁅R⁆ Module.End R M :=
  { c.evalDerivation.restrictScalars R with map_lie' := hc _ _ }

@[simp]
theorem IsFlat.evalDerivationLieHom_apply (hc : c.IsFlat) (D : Derivation R A A) :
    hc.evalDerivationLieHom D = c.evalDerivation D :=
  (rfl)

/-- The covariant derivative of a flat connection carries Jacobson's Lie polynomial `Λ_p(D, E)`
of two derivations to `Λ_p(∇_D, ∇_E)` in the endomorphisms of `M`. -/
theorem IsFlat.evalDerivation_jacobson (hc : c.IsFlat) (p : ℕ) (D E : Derivation R A A) :
    c.evalDerivation (TauCeti.LieAlgebra.jacobson p D E) =
      TauCeti.LieAlgebra.jacobson p (c.evalDerivation D) (c.evalDerivation E) := by
  rw [← hc.evalDerivationLieHom_apply, LieHom.map_jacobson, hc.evalDerivationLieHom_apply,
    hc.evalDerivationLieHom_apply]

/-- Flatness passes along a surjective horizontal linear map. -/
theorem IsHorizontal.isFlat_of_surjective {N : Type*} [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (hs : Function.Surjective f) (hc : c.IsFlat) : c'.IsFlat := by
  rw [isFlat_iff]
  intro D E
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨m, rfl⟩ := hs y
  have hm := congrArg f (LinearMap.congr_fun (hc.evalDerivation_lie D E) m)
  simpa only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub,
    hf.evalDerivation] using hm

/-- Flatness passes back along an injective horizontal linear map. -/
theorem IsHorizontal.isFlat_of_injective {N : Type*} [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (hi : Function.Injective f) (hc' : c'.IsFlat) : c.IsFlat := by
  rw [isFlat_iff]
  intro D E
  refine LinearMap.ext fun m ↦ hi ?_
  have hm := LinearMap.congr_fun (hc'.evalDerivation_lie D E) (f m)
  simpa only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub,
    hf.evalDerivation] using hm

end TauCeti.ModuleConnection
