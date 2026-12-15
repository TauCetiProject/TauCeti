/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
public import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentCoefficients

/-!
# Scaled group-algebra actions on lifts of level forms

For a lift intertwining a finite group action with right translations by representatives,
the group-order-scaled action is a finite sum of translated values. When the coefficients
come from a central idempotent and the representatives preserve the local integrality
condition, the scaled action preserves integrality of the lifted form.

The value formula and integrality preservation correspond to
`New.Data.lowerChain_goodProjTranslate_apply` and `New.Data.goodProjTranslate_mem_integralForms` in
[lsernau/grh-lean, `New/UpperBound/Size/ArchimedeanSize.lean`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean
-/

public section

open TauCeti

namespace Representation

/-- If a lift intertwines `ρ` with right translations by `γ`, then the group-order-scaled
operator acts on its values by the sum of right translates with scaled coefficients. The
representatives `γ` need not form a homomorphism. -/
theorem lift_card_nsmul_asAlgebraHom_apply {k H G V M : Type*} [CommSemiring k]
    [Monoid H] [Fintype H] [Mul G] [AddCommMonoid V] [Module k V] [AddCommMonoid M] [Module k M]
    (ρ : Representation k H V) (F : V →ₗ[k] G → M) {γ : H → G}
    (e : MonoidAlgebra k H) (s : H) (v : V)
    (hF : ∀ t g, F (ρ t v) g = F v (g * γ t)) (g : G) :
    F (Fintype.card H • ρ.asAlgebraHom e (ρ s v)) g =
      ∑ t, ((Fintype.card H : k) * e.coeff t) • F v (g * γ (t * s)) := by
  rw [← Nat.cast_smul_eq_nsmul k, ρ.asAlgebraHom_eq_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, map_sum, map_smul,
    Pi.smul_apply, Finset.sum_apply, smul_smul]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [← mul_apply_eq_comp, ← map_mul, hF]

/-- Scaling a central idempotent by the group order preserves integrality of the lifted
form. At each point `g`, the submodule `Λ g` is the local integrality condition; right
translation by the chosen representatives must carry integral values back into it. -/
theorem lift_card_nsmul_asAlgebraHom_apply_mem {H G V M : Type*} [Group H] [Fintype H] [Mul G]
    [AddCommMonoid V] [Module ℂ V] [AddCommMonoid M] [Module ℂ M]
    (ρ : Representation ℂ H V) (F : V →ₗ[ℂ] G → M) {γ : H → G}
    {e : MonoidAlgebra ℂ H} (he : IsIdempotentElem e) (hc : e ∈ Subring.center (MonoidAlgebra ℂ H))
    (ι : PrimePadicIso) (Λ : G → Submodule ι.integers M)
    (hΛ : ∀ g t, Λ (g * γ t) ≤ Λ g) (s : H) {v : V}
    (hF : ∀ t g, F (ρ t v) g = F v (g * γ t)) (hv : ∀ g, F v g ∈ Λ g) (g : G) :
    F (Fintype.card H • ρ.asAlgebraHom e (ρ s v)) g ∈ Λ g := by
  rw [ρ.lift_card_nsmul_asAlgebraHom_apply F e s v hF]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  have h : IsIntegral ℤ ((Fintype.card H : ℂ) * e.coeff t) := by
    simpa only [Nat.card_eq_fintype_card] using he.isIntegral_card_mul_coeff hc t
  simpa only [Subring.smul_def] using
    (Λ g).smul_mem ⟨_, ι.mem_integers_of_isIntegral h⟩ (hΛ g (t * s) (hv _))

end Representation
