/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
public import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RepresentationTheory.BoundedCoefficient
import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentCoefficients

/-!
# Scaled group-algebra actions on lifts of level forms

For a lift intertwining a finite group action with right translations by representatives,
the group-order-scaled action is a finite sum of translated values. When the coefficients
come from a central idempotent and the representatives preserve the local integrality
condition, the scaled action preserves integrality of the lifted form. The order-scaled
central projector incurs at most a factor of `|H|⁴` in the squared norm bound, with at
most one copy of that bound per double coset in the stabilizer-weighted class sum.

The value formula, integrality preservation and norm bound correspond respectively to
`New.Data.lowerChain_goodProjTranslate_apply`, `New.Data.goodProjTranslate_mem_integralForms`
and `New.Data.normSqAt_goodProjTranslate_le` in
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
  have hmem : (Fintype.card H : ℂ) * e.coeff t ∈ ι.integers := by
    rw [PrimePadicIso.mem_integers]
    exact IsUltrametricDist.norm_le_one_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
      (h.map ι.iso.toRingHom.toIntAlgHom)
  exact (Λ g).smul_mem ⟨_, hmem⟩ (hΛ g (t * s) (hv _))

/-- The order-scaled central projector costs at most `|H|⁴` in a squared norm bound.
The weighted class sum costs at most one copy of this bound per double coset. The
observations can transport the scalar coefficients through any automorphism of `ℂ`. -/
theorem doubleCosetClassSum_norm_sq_card_nsmul_asAlgebraHom_apply_le
    {H G V E : Type*} [Group H] [Fintype H] [Group G] [AddCommMonoid V] [Module ℂ V]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : Representation ℂ H V) (Γ J : Subgroup G) [Finite (DoubleCoset.Quotient (Γ : Set G) J)]
    {e : MonoidAlgebra ℂ H} (he : IsIdempotentElem e) (hc : e ∈ Subring.center (MonoidAlgebra ℂ H))
    (σ : ℂ ≃+* ℂ) (F : G → V →ₛₗ[σ.toRingHom] E) (s : H) (v : V) {B : ℝ}
    (hB : ∀ g t, ‖F g (ρ t v)‖ ^ 2 ≤ B) :
    doubleCosetClassSum Γ J (fun g ↦ ‖F g (Fintype.card H • ρ.asAlgebraHom e (ρ s v))‖ ^ 2) ≤
      (Fintype.card H : ℝ) ^ 4 * (Nat.card (DoubleCoset.Quotient (Γ : Set G) J) * B) := by
  classical
  let C := DoubleCoset.Quotient (Γ : Set G) J
  let : Fintype C := Fintype.ofFinite C
  let w (q : C) := (Nat.card (mackeySubgroup q.out J Γ) : ℝ)⁻¹
  have hw (q : C) : 0 ≤ w q := by dsimp [w]; positivity
  have hw' (q : C) : w q ≤ 1 := Nat.cast_inv_le_one _
  have hsum : ∑ q, w q ≤ Nat.card C := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Nat.card_eq_fintype_card]
      using Finset.sum_le_sum (s := Finset.univ) (fun q _ ↦ hw' q)
  rw [doubleCosetClassSum_def, finsum_eq_sum_of_fintype]
  simp only [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
  exact (ρ.sum_norm_sq_card_smul_asAlgebraHom_apply_le e v s Finset.univ
    (fun q : C ↦ F q.out) (fun q _ ↦ hw q) (he.norm_map_coeff_le_one hc σ)
    (fun q _ t ↦ hB q.out t)).trans <|
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum ((sq_nonneg _).trans (hB 1 1)))
        (by positivity)

end Representation
