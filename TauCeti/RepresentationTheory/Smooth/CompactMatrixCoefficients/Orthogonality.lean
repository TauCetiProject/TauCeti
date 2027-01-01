/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import TauCeti.RepresentationTheory.Smooth.Character
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Separating
import TauCeti.RepresentationTheory.Smooth.Dual.SesquilinearForm
import TauCeti.Topology.Algebra.Group.Quotient.Compact

/-!
# Schur orthogonality modulo the centre

Let `ρ` be an irreducible admissible representation of a topological group `G` on `V` that is
compact modulo the centre, over a star-ordered field `𝕜`, for instance `ℂ` with the order of the
scope `ComplexOrder`. Let `H` be an open subgroup that contains the centre and acts on a smooth
linear form `l ≠ 0` by scalars. Then there is a vector `v`, on which `H` acts by the same scalars,
with

`∑_{x ∈ G ⧸ H} l(ρ(x⁻¹) w) ρ(x) v = w` for all `w ∈ V`.

Applying a linear form `l'` gives the Schur orthogonality relation
`∑_x l(ρ(x⁻¹) w) l'(ρ(x) v) = l'(w)` between matrix coefficients; the pair `(l, v)` is normalized so
that no formal degree appears. The sum is over the chosen representatives `x.out` of the cosets, but
each summand only depends on the coset, as `H` acts on `l` and `v` by the same scalars.

If the scalars have absolute value one, then the matrix coefficients of `l` define an invariant
positive definite form `B(w, w') = ∑_x star l(ρ(x⁻¹) w) * l(ρ(x⁻¹) w')`, and `v` is the vector with
`B(v, ·) = l`. In general it is enough that this holds after a twist by a smooth character `χ` of
`G`: the sum above is the same for `ρ` and for the twist.

## Main results

* `Representation.HasCompactMatrixCoefficientsModCenter.finite_support_apply_inv_out`: the sums
  over `G ⧸ H` of matrix coefficients are finite.
* `Representation.HasCompactMatrixCoefficientsModCenter.exists_forall_finsum_smul_eq`: the
  normalized orthogonality relation.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5, pp. 22–26, for compact representations.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §10, for compactness modulo the centre.
-/

public section

open Function Module

namespace Representation

/-- Let `ρ` be compact modulo the centre, `l` a smooth linear form and `H` an open subgroup that
contains the centre. For a vector `w` only finitely many cosets `x ∈ G ⧸ H` satisfy
`l (ρ(x⁻¹) w) ≠ 0` at the chosen representative. -/
theorem HasCompactMatrixCoefficientsModCenter.finite_support_apply_inv_out {A G V : Type*}
    [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommMonoid V]
    [Module A V] {ρ : Representation A G V} [HasCompactMatrixCoefficientsModCenter ρ]
    (H : OpenSubgroup G) (hH : Subgroup.center G ≤ H) {l : Dual A V}
    (hl : l ∈ ρ.dual.smoothVectors) (w : V) :
    (support fun x : G ⧸ (H : Subgroup G) ↦ l (ρ x.out⁻¹ w)).Finite := by
  refine (QuotientGroup.finite_setOf_mk_out_mem H hH
    (isCompact_closure_image_support_matrixCoefficient hl w).inv).subset fun x hx ↦ ?_
  exact subset_closure ⟨x.out⁻¹, by simpa [matrixCoefficient_apply] using hx, rfl⟩

variable {𝕜 G V : Type*} [Field 𝕜] [StarRing 𝕜] [Group G] [AddCommGroup V] [Module 𝕜 V]
  {ρ : Representation 𝕜 G V}

/-- The form `B(w, w') = ∑_x star l(ρ(x⁻¹) w) * l(ρ(x⁻¹) w')` attached to a linear form `l` for
which these sums are finite. -/
private theorem exists_sesqForm_apply_eq_finsum (ρ : Representation 𝕜 G V) (H : Subgroup G)
    (l : Dual 𝕜 V) (hfin : ∀ w, (support fun x : G ⧸ H ↦ l (ρ x.out⁻¹ w)).Finite) :
    ∃ B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜, ∀ w w',
      B w w' = ∑ᶠ x : G ⧸ H, star (l (ρ x.out⁻¹ w)) * l (ρ x.out⁻¹ w') := by
  have h (w w' : V) : HasFiniteSupport fun x : G ⧸ H ↦ star (l (ρ x.out⁻¹ w)) * l (ρ x.out⁻¹ w') :=
    (hfin w').subset fun x hx ↦ right_ne_zero_of_mul hx
  refine ⟨LinearMap.mk₂'ₛₗ _ _
    (fun w w' ↦ ∑ᶠ x : G ⧸ H, star (l (ρ x.out⁻¹ w)) * l (ρ x.out⁻¹ w')) ?_ ?_ ?_ ?_,
    fun _ _ ↦ rfl⟩
  · intro w₁ w₂ w'
    simp only [map_add, star_add, add_mul, finsum_add_distrib (h w₁ w') (h w₂ w')]
  · intro c w w'
    simp only [map_smul, smul_eq_mul, star_mul', mul_assoc, ← mul_finsum, starRingEnd_apply]
  · intro w w₁ w₂
    simp only [map_add, mul_add, finsum_add_distrib (h w w₁) (h w w₂)]
  · intro c w w'
    simp only [map_smul, smul_eq_mul, mul_left_comm _ c, ← mul_finsum, RingHom.id_apply]

/-- If `H` acts on `l ≠ 0` by scalars of absolute value one and `ρ` is irreducible, then the form of
`Representation.exists_sesqForm_apply_eq_finsum` is invariant and definite. -/
private theorem exists_isInvariantSesqForm_apply_eq_finsum [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    [ρ.IsIrreducible] (H : Subgroup G) {l : Dual 𝕜 V} (hl0 : l ≠ 0)
    (hlH : ∀ h ∈ H, ∃ u : 𝕜, star u * u = 1 ∧ ∀ w, l (ρ h w) = u * l w)
    (hfin : ∀ w, (support fun x : G ⧸ H ↦ l (ρ x.out⁻¹ w)).Finite) :
    ∃ B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜, IsInvariantSesqForm ρ B ∧ (∀ w, w ≠ 0 → B w w ≠ 0) ∧ ∀ w w',
      B w w' = ∑ᶠ x : G ⧸ H, star (l (ρ x.out⁻¹ w)) * l (ρ x.out⁻¹ w') := by
  obtain ⟨B, hB⟩ := exists_sesqForm_apply_eq_finsum ρ H l hfin
  -- The summand only depends on the coset of `x`, so the form is invariant.
  let F (w w' : V) (y : G) : 𝕜 := star (l (ρ y⁻¹ w)) * l (ρ y⁻¹ w')
  have hF (w w' : V) (y h : G) (hh : h ∈ H) : F w w' (y * h) = F w w' y := by
    obtain ⟨u, hu, hlu⟩ := hlH _ (inv_mem hh)
    simp only [F, mul_inv_rev, map_mul, mul_apply_eq_comp, hlu, star_mul']
    linear_combination (star (l (ρ y⁻¹ w)) * l (ρ y⁻¹ w')) * hu
  refine ⟨B, isInvariantSesqForm_iff.2 fun g w w' ↦ ?_, fun w hw h0 ↦ ?_, hB⟩
  · rw [hB, hB, ← finsum_comp_equiv (MulAction.toPerm g)]
    refine finsum_congr fun x ↦ ?_
    simpa [F] using QuotientGroup.apply_out_smul (hF (ρ g w) (ρ g w')) g x
  · -- If `B w w = 0` then `l` vanishes on the orbit of `w`, which spans the representation.
    have hsum := hB w w
    rw [h0, finsum_eq_sum_of_support_subset (s := (hfin w).toFinset) _ fun x hx ↦ by
      simpa using right_ne_zero_of_mul hx, eq_comm,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ star_mul_self_nonneg _] at hsum
    have hx (x : G ⧸ H) : F w w x.out = 0 := by
      by_cases hx : x ∈ (hfin w).toFinset
      · exact hsum x hx
      · have : l (ρ x.out⁻¹ w) = 0 := by simpa using hx
        simp [F, this]
    refine hl0 (LinearMap.ext_on_range (IsIrreducible.span_range_apply_eq_top (ρ := ρ) hw)
      fun y ↦ ?_)
    have hy := (QuotientGroup.apply_out_mk (hF w w) y⁻¹).symm.trans (hx _)
    simpa [F] using hy

/-- The orthogonality relation when `H` acts on `l` by scalars of absolute value one. -/
private theorem exists_forall_finsum_smul_eq_of_star_mul_self [PartialOrder 𝕜]
    [StarOrderedRing 𝕜] [TopologicalSpace G] [SeparatelyContinuousMul G] [IsSmooth ρ]
    [ρ.IsIrreducible] (H K : Subgroup G) [CompactSpace K]
    [FiniteDimensional 𝕜 (invariants (ρ.comp K.subtype))] {l : Dual 𝕜 V} (hl0 : l ≠ 0)
    (hlK : K ≤ ρ.dual.stabilizer l)
    (hlH : ∀ h ∈ H, ∃ u : 𝕜, star u * u = 1 ∧ ∀ w, l (ρ h w) = u * l w)
    (hfin : ∀ w, (support fun x : G ⧸ H ↦ l (ρ x.out⁻¹ w)).Finite) :
    ∃ v, (∀ h ∈ H, ∀ u : 𝕜, (∀ w, l (ρ h w) = u * l w) → ρ h v = u • v) ∧
      ∀ w, ∑ᶠ x : G ⧸ H, l (ρ x.out⁻¹ w) • ρ x.out v = w := by
  obtain ⟨B, hinv, hdef, hB⟩ := exists_isInvariantSesqForm_apply_eq_finsum H hl0 hlH hfin
  have hsymm (w w' : V) : star (B w w') = B w' w := by
    rw [hB, hB, ← starAddEquiv_apply, map_finsum _ ((hfin w').subset fun x hx ↦
      right_ne_zero_of_mul hx)]
    simp [mul_comm]
  obtain ⟨v, -, hv⟩ := hinv.exists_forall_apply_eq hdef K hlK
  have hv' (g : G) (w : V) : B (ρ g v) w = l (ρ g⁻¹ w) := by rw [hinv.apply_left, hv]
  refine ⟨v, fun h hh u hu ↦ LinearMap.eq_of_forall_sesq_eq hdef fun w ↦ ?_, fun w ↦
    LinearMap.eq_of_forall_sesq_eq (B := B.flip) hdef fun w' ↦ ?_⟩
  · obtain ⟨u', hu', hlu'⟩ := hlH h hh
    obtain ⟨w₀, hw₀⟩ := DFunLike.ne_iff.1 hl0
    obtain rfl : u = u' := mul_right_cancel₀ hw₀ ((hu w₀).symm.trans (hlu' w₀))
    have := hu (ρ h⁻¹ w)
    rw [self_inv_apply] at this
    rw [hv', map_smulₛₗ, LinearMap.smul_apply, hv, this, smul_eq_mul, starRingEnd_apply,
      ← mul_assoc, hu', one_mul]
  · rw [LinearMap.flip_apply, LinearMap.flip_apply, map_finsum _ ((hfin w).subset fun x hx ↦
      left_ne_zero_of_smul hx), hB]
    refine finsum_congr fun x ↦ ?_
    rw [map_smul, ← hsymm, hv', smul_eq_mul, mul_comm]

/-- **Schur orthogonality modulo the centre, normalized.** Let `ρ` be irreducible, admissible and
compact modulo the centre, over a star-ordered field such as `ℂ`. Let `H` be an open subgroup that
contains the centre and acts by scalars on the smooth linear form `l ≠ 0`. Suppose that, for some
smooth character `χ` of `G`, the scalars of the twist `χ ⊗ ρ` have absolute value one. Then there is
a vector `v`, on which `H` acts by the same scalars as on `l`, such that
`∑_x l(ρ(x⁻¹) w) ρ(x) v = w` for all `w`, where `x` runs over `G ⧸ H`.

The compact open subgroup `K` only expresses that `G` has one. -/
theorem HasCompactMatrixCoefficientsModCenter.exists_forall_finsum_smul_eq [PartialOrder 𝕜]
    [StarOrderedRing 𝕜] [TopologicalSpace G] [IsTopologicalGroup G]
    [HasCompactMatrixCoefficientsModCenter ρ] [IsAdmissible ρ] [ρ.IsIrreducible]
    (K : OpenSubgroup G) [CompactSpace K] (H : OpenSubgroup G) (hH : Subgroup.center G ≤ H)
    {χ : G →* 𝕜ˣ} (hχ : TauCeti.IsSmoothCharacter χ) {l : Dual 𝕜 V}
    (hl : l ∈ ρ.dual.smoothVectors) (hl0 : l ≠ 0)
    (hlH : ∀ h ∈ H, ∃ u : 𝕜, star u * u = 1 ∧ ∀ w, χ h * l (ρ h w) = u * l w) :
    ∃ v, (∀ h ∈ H, ∀ u : 𝕜, (∀ w, l (ρ h w) = u * l w) → ρ h v = u • v) ∧
      ∀ w, ∑ᶠ x : G ⧸ (H : Subgroup G), l (ρ x.out⁻¹ w) • ρ x.out v = w := by
  have := hχ.isSmooth_charTwist ρ
  -- On a small compact open subgroup `K'` the twist by `χ` agrees with `ρ`, and `l` is fixed.
  obtain ⟨U, hU⟩ := mem_smoothVectors_iff_exists_openSubgroup.1 hl
  let K' : OpenSubgroup G := K ⊓ U ⊓ ⟨χ.ker, TauCeti.isSmoothCharacter_iff.1 hχ⟩
  have hK'χ : (K' : Subgroup G) ≤ χ.ker := fun _ h ↦ h.2
  have hK' : IsCompact (K' : Set G) := (isCompact_iff_compactSpace.2 ‹CompactSpace K›)
    |>.of_isClosed_subset K'.isClosed fun _ h ↦ h.1.1
  have : CompactSpace (K' : Subgroup G) := isCompact_iff_compactSpace.1 hK'
  have : FiniteDimensional 𝕜 (invariants ((charTwist χ ρ).comp (K' : Subgroup G).subtype)) := by
    rw [charTwist_comp_subtype_of_le_ker χ ρ hK'χ]
    exact IsAdmissible.finite_invariants K' hK'
  obtain ⟨v, hv, hsum⟩ := exists_forall_finsum_smul_eq_of_star_mul_self (ρ := charTwist χ ρ)
    (H : Subgroup G) K' hl0 (fun k hk ↦ mem_stabilizer_dual_iff.2 fun w ↦ by
      rw [charTwist_apply_apply, MonoidHom.mem_ker.1 (hK'χ hk), Units.val_one, one_smul]
      exact mem_stabilizer_dual_iff.1 (hU hk.1.2) w)
    (fun h hh ↦ by simpa using hlH h hh) fun w ↦
      (finite_support_apply_inv_out H hH hl w).subset fun x hx h0 ↦ hx (by simp [h0])
  refine ⟨v, fun h hh u hu ↦ ?_, fun w ↦ ?_⟩
  · have := hv h hh (χ h * u) fun w ↦ by simp [hu, mul_assoc]
    rw [charTwist_apply_apply, mul_smul] at this
    exact (smul_right_injective V (χ h).ne_zero) this
  · refine (finsum_congr fun x ↦ ?_).trans (hsum w)
    simp [smul_smul, mul_comm]

end Representation
