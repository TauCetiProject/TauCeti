/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.MonoidAlgebra.Star
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Unitary

/-!
# Energy bounds for convolution by group-algebra projections

A self-adjoint idempotent of `𝕜[K]` acts by orthogonal projection on functions on a finite
set on which `K` acts by permutations. For right translation along `K →* G`, if a function
is equivariant under a finite subgroup `H` on the left, the translated coefficient sum has
constant norm on `H`. Its energy at the identity, multiplied by `|H|`, is thus bounded by
the energy of the input on the region swept out by those translates. The ambient group
`G` need not be finite: the estimate uses only the finite region `H · φ(K)`.

The local energy comparison follows the remainder estimate
`New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le`
in `New/Spanning/Unfolding/Moments.lean` of [grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean
-/

public section

open scoped InnerProductSpace

namespace MonoidAlgebra

/-- A self-adjoint idempotent acting by permuting the arguments of a function does not increase
its sum of squared norms. The permutation action need not be faithful. -/
theorem sum_norm_sq_sum_smul_perm_le {𝕜 K ι E : Type*} [RCLike 𝕜] [Group K]
    [Fintype ι] [Fintype K] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {a : MonoidAlgebra 𝕜 K} (ha : IsStarProjection a) (π : K →* Equiv.Perm ι) (f : ι → E) :
    ∑ i, ‖∑ t : K, a.coeff t • f ((π t).symm i)‖ ^ 2 ≤ ∑ i, ‖f i‖ ^ 2 := by
  let shift (t : K) := LinearIsometryEquiv.piLpCongrLeft 2 𝕜 E (π t)
  have hshift (t : K) (v : PiLp 2 (fun _ : ι ↦ E)) (i : ι) : shift t v i = v ((π t).symm i) := by
    simp [shift, Equiv.piCongrLeft']
  let ρ : Representation 𝕜 K (PiLp 2 (fun _ : ι ↦ E)) :=
    { toFun t := (shift t).toLinearEquiv.toLinearMap
      map_one' := by ext v i; simp [hshift, Equiv.Perm.one_def]
      map_mul' s t := by ext v i; simp [hshift, Equiv.Perm.mul_def] }
  have hρ t v w : ⟪ρ t v, ρ t w⟫_𝕜 = ⟪v, w⟫_𝕜 := (shift t).inner_map_map v w
  have hstar t : a.coeff t⁻¹ = star (a.coeff t) := by
    have h := congrArg (fun b : MonoidAlgebra 𝕜 K ↦ b.coeff t⁻¹) ha.isSelfAdjoint.star_eq
    simpa only [coeff_star, inv_inv] using h.symm
  obtain ⟨_, hp⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp
    (ρ.isSymmetricProjection_asAlgebraHom hρ hstar ha.isIdempotentElem)
  let v : PiLp 2 (fun _ : ι ↦ E) := WithLp.toLp 2 f
  have heval (i : ι) : (ρ.asAlgebraHom a v) i = ∑ t : K, a.coeff t • f ((π t).symm i) := by
    simp [Representation.asAlgebraHom_eq_sum, ρ, hshift, v]
  have hnorm : ‖ρ.asAlgebraHom a v‖ ≤ ‖v‖ := by
    rw [hp]
    exact (LinearMap.range (ρ.asAlgebraHom a)).norm_starProjection_apply_le v
  simpa only [PiLp.norm_sq_eq_of_L2, heval] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- The coefficient sum along `φ` has squared norm at most the input energy
on `Ω` divided by `|H|`, expressed without division. It suffices to have covariance on the
translates `h * φ t` for nonzero coefficients, and to include those points in `Ω`. -/
theorem card_mul_norm_sq_sum_smul_le_sum_norm_sq {𝕜 G K E : Type*} [RCLike 𝕜]
    [Group G] [Group K] [Fintype K] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {a : MonoidAlgebra 𝕜 K} (ha : IsStarProjection a) (φ : K →* G) (H : Subgroup G) [Fintype H]
    (ρ : Representation 𝕜 H E) (hρ : ∀ h x, ‖ρ h x‖ = ‖x‖) (Ω : Finset G) (f : G → E)
    (hΩ : ∀ (h : H) t, a.coeff t ≠ 0 → (h : G) * φ t ∈ Ω)
    (hf : ∀ (h : H) t, a.coeff t ≠ 0 → f ((h : G) * φ t) = ρ h (f (φ t))) :
    (Fintype.card H : ℝ) * ‖∑ t : K, a.coeff t • f (φ t)‖ ^ 2 ≤ ∑ g ∈ Ω, ‖f g‖ ^ 2 := by
  classical
  let F : G → E := (↑Ω : Set G).indicator f
  have htranslate (h : H) :
      ∑ t : K, a.coeff t • F ((h : G) * φ t) = ρ h (∑ t : K, a.coeff t • f (φ t)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : a.coeff t = 0
    · simp [ht]
    · simp [F, hΩ h t ht, hf h t ht]
  -- Use the finite union of right-translation orbits through the subgroup.
  let S := Finset.image₂ (fun (h : H) (t : K) ↦ (h : G) * φ t) Finset.univ Finset.univ
  have hS (h : H) (t : K) : (h : G) * φ t ∈ S := Finset.mem_image₂_of_mem (by simp) (by simp)
  have hstable (t : K) {g : G} (hg : g ∈ S) : g * φ t ∈ S := by
    obtain ⟨h, -, u, -, rfl⟩ := Finset.mem_image₂.mp hg
    simpa [mul_assoc] using hS h (u * t)
  let perm (t : K) : Equiv.Perm S := (Equiv.mulRight (φ t)⁻¹).subtypeEquiv fun g ↦ by
    have heq : (Equiv.mulRight (φ t)⁻¹) g = g * φ t⁻¹ := by simp [Equiv.mulRight]
    rw [heq]
    exact ⟨hstable t⁻¹, fun hg ↦ by simpa [mul_assoc] using hstable t hg⟩
  have hperm (t : K) (g : S) : (perm t g : G) = g * (φ t)⁻¹ := rfl
  let π : K →* Equiv.Perm S :=
    { toFun := perm
      map_one' := by ext g; simp [hperm]
      map_mul' s t := by ext g; simp [Equiv.Perm.mul_apply, hperm, mul_assoc] }
  have hπ (t : K) (g : S) : ((π t).symm g : G) = (g : G) * φ t := by
    rw [← Equiv.Perm.inv_def, ← map_inv]
    simp [π, hperm]
  let e : H ↪ S := ⟨fun h ↦ ⟨h, by simpa using hS h 1⟩, fun _ _ he ↦
    Subtype.val_injective (congrArg (fun g : S ↦ (g : G)) he)⟩
  calc
    _ = ∑ h : H, ‖∑ t : K, a.coeff t • F ((h : G) * φ t)‖ ^ 2 := by
      simp only [htranslate, hρ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ g ∈ Finset.univ.map e, ‖∑ t : K, a.coeff t • F ((g : G) * φ t)‖ ^ 2 := by
      rw [Finset.sum_map]; rfl
    _ ≤ ∑ g : S, ‖∑ t : K, a.coeff t • F ((g : G) * φ t)‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    _ ≤ ∑ g : S, ‖F g‖ ^ 2 := by
      simpa only [hπ] using sum_norm_sq_sum_smul_perm_le ha π (fun g ↦ F g)
    _ = ∑ g ∈ S, ‖F g‖ ^ 2 := Finset.sum_attach S (fun g ↦ ‖F g‖ ^ 2)
    _ = ∑ g ∈ S ∩ Ω, ‖f g‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.inter_subset_left : S ∩ Ω ⊆ S) (f := fun g ↦ ‖F g‖ ^ 2)]
      · exact Finset.sum_congr rfl fun g hg ↦ by simp [F, (Finset.mem_inter.mp hg).2]
      · intro g hg hn
        have hg' : g ∉ Ω := fun h ↦ hn (Finset.mem_inter.mpr ⟨hg, h⟩)
        simp [F, hg']
    _ ≤ ∑ g ∈ Ω, ‖f g‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ sq_nonneg _

end MonoidAlgebra
