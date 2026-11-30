/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LevelForms.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Integral level forms in double-coset coordinates

The integral structure on a space of algebraic modular forms can depend on the finite adelic
point: the coefficient lattice is measured in the coordinates at that point. A family of
coefficient submodules compatible with the transformation law of the form lets us test
integrality on one representative per double coset. Under evaluation, the integral submodule
is the product of the integral stabilizer-fixed submodules, whether or not the level is free.

The class coordinates are those used for the local integrality tests in
`New.Data.targetLattice` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean
-/

public section

open MulOpposite

namespace Representation

section Semiring

variable {A R G M : Type*} [Semiring A] [CommSemiring R] [SMul A R]
  [Group G] [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower A R M]
  {J Γ : Subgroup G} (ρ : Representation R Jᵐᵒᵖ M)

/-- Level forms with values in the prescribed coefficient submodules at all points. The
coefficient submodules are over the smaller scalar ring `A`, such as a valuation ring. -/
def integralLevelForms (Γ : Subgroup G) (L : G → Submodule A M) :
    Submodule A (ρ.levelForms Γ) :=
  (Submodule.pi Set.univ L).comap ((ρ.levelForms Γ).subtype.restrictScalars A)

/-- An integral level form takes values in the prescribed submodule at each point. -/
@[simp] theorem mem_integralLevelForms_iff (L : G → Submodule A M) (f : ρ.levelForms Γ) :
    f ∈ ρ.integralLevelForms Γ L ↔ ∀ g, (f : G → M) g ∈ L g := by
  simp [integralLevelForms, Submodule.mem_pi]

/-- For a family of coefficient submodules preserved by the two transformation laws, a level
form is integral if and only if its values at the double-coset representatives are integral. -/
theorem mem_integralLevelForms_iff_of_doubleCoset (L : G → Submodule A M)
    (c : DoubleCoset.Quotient (Γ : Set G) J → G) (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
    (hleft : ∀ γ ∈ Γ, ∀ g, L g ≤ L (γ * g))
    (hright : ∀ (u : J) g, L g ≤ (L (g * u)).comap ((ρ (op u)).restrictScalars A))
    (f : ρ.levelForms Γ) :
    f ∈ ρ.integralLevelForms Γ L ↔ ∀ q, (f : G → M) (c q) ∈ L (c q) := by
  rw [ρ.mem_integralLevelForms_iff]
  refine ⟨fun h q ↦ h (c q), fun h g ↦ ?_⟩
  obtain ⟨γ, hγ, u, hu, hg⟩ := DoubleCoset.eq.mp (hc (DoubleCoset.mk Γ J g))
  let v : J := ⟨u, hu⟩
  have hgv : g = γ * (c (DoubleCoset.mk Γ J g) * (v : G)) := hg.trans (mul_assoc ..)
  rw [hgv, levelForms_apply_mul_left f hγ, levelForms_apply_mul_right f]
  exact hleft γ hγ _ (hright v _ (h (DoubleCoset.mk Γ J g)))

end Semiring

variable {A R G M : Type*} [Semiring A] [CommRing R] [SMul A R]
  [Group G] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
  {J Γ : Subgroup G} (ρ : Representation R Jᵐᵒᵖ M)

/-- Evaluation identifies integral forms with arbitrary families of integral vectors in the
stabilizer-fixed coefficient spaces. This is an equality of `A`-submodules inside the product
of stabilizer invariants, so no freeness or finiteness of the level is required. -/
theorem map_integralLevelForms_levelFormsEquivPi (L : G → Submodule A M)
    (c : DoubleCoset.Quotient (Γ : Set G) J → G) (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
    (hleft : ∀ γ ∈ Γ, ∀ g, L g ≤ L (γ * g))
    (hright : ∀ (u : J) g, L g ≤ (L (g * u)).comap ((ρ (op u)).restrictScalars A)) :
    (ρ.integralLevelForms Γ L).map ((ρ.levelFormsEquivPi Γ c hc).restrictScalars A).toLinearMap =
      Submodule.pi Set.univ fun q ↦ (L (c q)).comap
        ((invariants (ρ.comp (MonoidHom.op
          ((TauCeti.mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J).subtype))).subtype.restrictScalars
            A) := by
  let e := (ρ.levelFormsEquivPi Γ c hc).restrictScalars A
  refine (Submodule.comap_injective_of_surjective e.surjective) ?_
  rw [Submodule.comap_map_eq_of_injective e.injective]
  ext f
  simpa only [Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, forall_const,
    LinearEquiv.coe_coe, e, LinearEquiv.restrictScalars_apply, LinearMap.restrictScalars_apply,
    Submodule.subtype_apply, coe_levelFormsEquivPi_apply] using
    ρ.mem_integralLevelForms_iff_of_doubleCoset L c hc hleft hright f

end Representation
