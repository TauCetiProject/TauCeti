/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.MonoidAlgebra.Star
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Unitary

/-!
# Convolution by a self-adjoint idempotent of a group algebra

Let `e = ∑ e_t t` be a self-adjoint idempotent of the group algebra `𝕜[K]` of a finite group, over
`𝕜 = ℝ` or `ℂ`. If `K` acts on a finite set `ι`, then `f ↦ ∑ e_t f(t⁻¹ · )` is an orthogonal
projection on the functions on `ι` with values in an inner product space, so it does not increase
`∑ ‖f i‖²`.

We use this for right translations along `φ : K → G` on a finite region `Ω ⊆ G`. If `Ω` contains
a subgroup `H` and `f` is covariant for a norm-preserving action of `H` on the left, then
`∑ e_t f(h φ(t))` has the same norm for every `h ∈ H`, and the value at `1` satisfies
`#H · ‖∑ e_t f(φ(t))‖² ≤ ∑_{g ∈ Ω} ‖f g‖²`. The factor `#H` is what makes the bound useful: it
turns a second moment over `Ω` into its mean over `H`.

## Main results

* `IsStarProjection.sum_sq_norm_sum_smul_le`: the contraction for an action on a finite set.
* `IsStarProjection.card_mul_sq_norm_sum_smul_le`: the bound for a covariant function on a region.
* `IsStarProjection.card_mul_sq_frobenius_sum_smul_le`: the same for operators in the Frobenius
  (Hilbert–Schmidt) seminorm.

## References

The argument is that of
`New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le` in
[`New/Spanning/Unfolding/Moments.lean`][moments] of lsernau/grh-lean. The formulation with a
covariant function on a region is adapted from
[TauCetiProject/TauCeti#49597](https://github.com/TauCetiProject/TauCeti/pull/49597) by sqrt-of-2.

[moments]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean
-/

public section

open Module TauCeti.UnitarilyInvariantSeminorm
open scoped InnerProductSpace

namespace IsStarProjection

variable {𝕜 K E : Type*} [RCLike 𝕜] [Group K] [Fintype K]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {e : MonoidAlgebra 𝕜 K}

/-- A self-adjoint idempotent `e` of `𝕜[K]` acts on the functions on a finite `K`-set by an
orthogonal projection, which does not increase the sum of the squared norms. -/
theorem sum_sq_norm_sum_smul_le (he : IsStarProjection e) {ι : Type*} [Fintype ι] [MulAction K ι]
    (f : ι → E) :
    ∑ i, ‖∑ t, e.coeff t • f (t⁻¹ • i)‖ ^ 2 ≤ ∑ i, ‖f i‖ ^ 2 := by
  let shift (t : K) := LinearIsometryEquiv.piLpCongrLeft 2 𝕜 E (MulAction.toPerm (β := ι) t)
  have h_shift (t : K) (v : PiLp 2 fun _ : ι ↦ E) (i : ι) : shift t v i = v (t⁻¹ • i) := by
    simp [shift, Equiv.piCongrLeft']
  let ρ : Representation 𝕜 K (PiLp 2 fun _ : ι ↦ E) :=
    { toFun t := (shift t).toLinearEquiv.toLinearMap
      map_one' := by ext v i; simp [h_shift]
      map_mul' s t := by ext v i; simp [h_shift, mul_smul] }
  have h_proj := ρ.isSymmetricProjection_asAlgebraHom (fun t v w ↦ (shift t).inner_map_map v w)
    (MonoidAlgebra.coeff_inv_of_isSelfAdjoint he.isSelfAdjoint) he.isIdempotentElem
  let v : PiLp 2 fun _ : ι ↦ E := WithLp.toLp 2 f
  have h_eval (i : ι) : ρ.asAlgebraHom e v i = ∑ t, e.coeff t • f (t⁻¹ • i) := by
    simp [Representation.asAlgebraHom_eq_sum, ρ, h_shift, v]
  have h_norm : ‖ρ.asAlgebraHom e v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [h_proj.norm_sq_eq_add_norm_sq v]
    exact le_add_of_nonneg_right (sq_nonneg _)
  simpa only [PiLp.norm_sq_eq_of_L2, h_eval] using h_norm

/-- Let `Ω` be a finite subset of `G` that contains the subgroup `H` and is stable under right
translation by `φ t` for `t ∈ K`. If `f (h * φ t) = σ h (f (φ t))` for a norm-preserving action
`σ` of `H`, then `#H` times the squared norm of `∑ e_t f(φ t)` is at most the sum of `‖f‖²`
over `Ω`. -/
theorem card_mul_sq_norm_sum_smul_le (he : IsStarProjection e) {G : Type*} [Group G]
    (φ : K →* G) {H : Subgroup G} (σ : Representation 𝕜 H E) (hσ : ∀ h x, ‖σ h x‖ = ‖x‖)
    {Ω : Finset G} (hH : (H : Set G) ⊆ Ω) (hΩ : ∀ g ∈ Ω, ∀ t, g * φ t ∈ Ω) {f : G → E}
    (hf : ∀ (h : H) t, f (h * φ t) = σ h (f (φ t))) :
    Nat.card H * ‖∑ t, e.coeff t • f (φ t)‖ ^ 2 ≤ ∑ g ∈ Ω, ‖f g‖ ^ 2 := by
  have : Finite H := (Ω.finite_toSet.subset hH).to_subtype
  cases nonempty_fintype H
  -- `K` acts on `Ω` by `t • g = g * φ t⁻¹`. The `change` steps unfold this definition.
  let _ : MulAction K Ω :=
    { smul t g := ⟨g * φ t⁻¹, hΩ g g.property t⁻¹⟩
      one_smul g := Subtype.ext <| by
        change (g : G) * φ 1⁻¹ = g
        simp
      mul_smul s t g := Subtype.ext <| by
        change (g : G) * φ (s * t)⁻¹ = g * φ t⁻¹ * φ s⁻¹
        simp [mul_assoc] }
  have h_smul (t : K) (g : Ω) : ((t⁻¹ • g : Ω) : G) = g * φ t := by
    change (g : G) * φ t⁻¹⁻¹ = g * φ t
    rw [inv_inv]
  -- The convolution has the same norm at every element of `H`.
  have h_const (h : H) : ‖∑ t, e.coeff t • f (h * φ t)‖ = ‖∑ t, e.coeff t • f (φ t)‖ := by
    simp only [hf, ← map_smul, ← map_sum, hσ]
  let F (g : G) : ℝ := ‖∑ t, e.coeff t • f (g * φ t)‖ ^ 2
  let incl : H ↪ G := ⟨(↑), Subtype.coe_injective⟩
  calc (Nat.card H : ℝ) * ‖∑ t, e.coeff t • f (φ t)‖ ^ 2
    _ = ∑ h : H, F h := by simp [F, h_const]
    _ = ∑ g ∈ Finset.univ.map incl, F g := by
      rw [Finset.sum_map]
      simp only [incl, Function.Embedding.coeFn_mk]
    _ ≤ ∑ g ∈ Ω, F g := Finset.sum_le_sum_of_subset_of_nonneg
      (fun g hg ↦ by
        obtain ⟨h, -, rfl⟩ := Finset.mem_map.1 hg
        exact hH h.property) fun _ _ _ ↦ sq_nonneg _
    _ = ∑ g : Ω, F g := (Finset.sum_coe_sort Ω F).symm
    _ ≤ ∑ g : Ω, ‖f g‖ ^ 2 := by
      simpa only [F, h_smul] using he.sum_sq_norm_sum_smul_le fun g : Ω ↦ f g
    _ = ∑ g ∈ Ω, ‖f g‖ ^ 2 := Finset.sum_coe_sort Ω fun g ↦ ‖f g‖ ^ 2

/-- The bound `IsStarProjection.card_mul_sq_norm_sum_smul_le` for functions whose values are linear
maps, in the Frobenius seminorm. -/
theorem card_mul_sq_frobenius_sum_smul_le (he : IsStarProjection e) {S G : Type*} [Group G]
    [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [FiniteDimensional 𝕜 S]
    (φ : K →* G) {H : Subgroup G} (σ : Representation 𝕜 H E) (hσ : ∀ h x, ‖σ h x‖ = ‖x‖)
    {Ω : Finset G} (hH : (H : Set G) ⊆ Ω) (hΩ : ∀ g ∈ Ω, ∀ t, g * φ t ∈ Ω) {D : G → S →ₗ[𝕜] E}
    (hD : ∀ (h : H) t, D (h * φ t) = σ h ∘ₗ D (φ t)) :
    Nat.card H * frobenius 𝕜 S E (∑ t, e.coeff t • D (φ t)) ^ 2 ≤
      ∑ g ∈ Ω, frobenius 𝕜 S E (D g) ^ 2 := by
  simp only [sq_frobenius_apply (stdOrthonormalBasis 𝕜 S), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa using he.card_mul_sq_norm_sum_smul_le φ σ hσ hH hΩ
    (f := fun g ↦ D g (stdOrthonormalBasis 𝕜 S i)) fun h t ↦ by simp [hD]

end IsStarProjection
