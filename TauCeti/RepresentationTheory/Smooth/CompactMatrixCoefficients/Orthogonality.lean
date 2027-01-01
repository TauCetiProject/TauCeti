/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import TauCeti.RepresentationTheory.Smooth.Character
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
import TauCeti.Algebra.MonoidAlgebra.SesquilinearForm
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Separating
import TauCeti.RepresentationTheory.Smooth.Dual.SesquilinearForm

/-!
# Schur orthogonality modulo the centre

Let `ρ` be an irreducible admissible representation of a topological group `G` on `V` that is
compact modulo the centre, over a star-ordered field `𝕜`, for instance `ℂ` with the order of the
scope `ComplexOrder`. Suppose that `G` has a compact open subgroup. Let `H` be an open subgroup that
contains the centre, and `l ≠ 0` a smooth linear form with `l ∘ ρ(h) = a(h) l` for scalars `a(h)`,
`h ∈ H`. Suppose that these scalars have absolute value one, if necessary after a twist of `ρ` by a
smooth character `χ` of `G`. Then there is a vector `v` with `ρ(h) v = a(h) v` for `h ∈ H` and

`∑_{x ∈ G ⧸ H} l(ρ(x⁻¹) w) ρ(x) v = w` for all `w ∈ V`.

Applying a linear form `l'` gives the Schur orthogonality relation
`∑_x l(ρ(x⁻¹) w) l'(ρ(x) v) = l'(w)` between matrix coefficients; the pair `(l, v)` is normalized so
that no formal degree appears. The sum is over the chosen representatives `x.out` of the cosets, but
each summand only depends on the coset, as `l ∘ ρ(h) = a(h) l` and `ρ(h) v = a(h) v`.

If the `a(h)` have absolute value one, then the matrix coefficients of `l` define an invariant
positive definite form `B(w, w') = ∑_x star l(ρ(x⁻¹) w) * l(ρ(x⁻¹) w')`, and `v` is the vector with
`B(v, ·) = l`. If they have absolute value one only after the twist by `χ`, this applies to the
twist, and the sum above is the same for `ρ` and for the twist.

## Main results

* `Representation.exists_forall_finsum_smul_eq_of_star_mul_self`: the normalized orthogonality
  relation for a linear form `l` whose matrix coefficients have finite support on `G ⧸ H`, if the
  `a(h)` have absolute value one.
* `Representation.HasCompactMatrixCoefficientsModCenter.exists_forall_finsum_smul_eq`: the
  normalized orthogonality relation for a representation that is compact modulo the centre.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5, pp. 22–26, for compact representations.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §10, for compactness modulo the centre.
-/

public section

open Function Module MonoidAlgebra

namespace Representation

variable {𝕜 G V : Type*} [Field 𝕜] [StarRing 𝕜] [Group G] [AddCommGroup V] [Module 𝕜 V]
  {ρ : Representation 𝕜 G V}

/-- The form `B(w, w') = ∑_x star l(ρ(x⁻¹) w) * l(ρ(x⁻¹) w')` attached to a linear form `l ≠ 0` is
Hermitian, and it is invariant and definite if `ρ` is irreducible and `l ∘ ρ(h)`, for `h ∈ H`, is
the multiple of `l` by a scalar of absolute value one. It is the pullback of
`MonoidAlgebra.sesqForm`. -/
private theorem exists_isInvariantSesqForm_apply_eq_finsum [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    [ρ.IsIrreducible] (H : Subgroup G) {l : Dual 𝕜 V} (hl0 : l ≠ 0)
    (hlH : ∀ h ∈ H, ∃ u : 𝕜, star u * u = 1 ∧ ∀ w, l (ρ h w) = u * l w)
    (hfin : ∀ w, (support fun x : G ⧸ H ↦ l (ρ x.out⁻¹ w)).Finite) :
    ∃ B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜, IsInvariantSesqForm ρ B ∧ (∀ w, w ≠ 0 → B w w ≠ 0) ∧
      (∀ w w', star (B w w') = B w' w) ∧
      ∀ w w', B w w' = ∑ᶠ x : G ⧸ H, star (l (ρ x.out⁻¹ w)) * l (ρ x.out⁻¹ w') := by
  let i : V →ₗ[𝕜] 𝕜[G ⧸ H] :=
    { toFun w := .ofCoeff (Finsupp.ofSupportFinite _ (hfin w))
      map_add' _ _ := by ext; simp [Finsupp.ofSupportFinite_coe]
      map_smul' _ _ := by ext; simp [Finsupp.ofSupportFinite_coe] }
  have hi (w : V) (x : G ⧸ H) : (i w).coeff x = l (ρ x.out⁻¹ w) := by
    simp [i, Finsupp.ofSupportFinite_coe]
  let B := (sesqForm.comp i).compl₂ i
  have hB (w w' : V) : B w w' = ∑ᶠ x : G ⧸ H, star (l (ρ x.out⁻¹ w)) * l (ρ x.out⁻¹ w') := by
    simp only [B, LinearMap.compl₂_apply, LinearMap.comp_apply, sesqForm_apply, Finsupp.sum, hi]
    rw [finsum_eq_sum_of_support_subset (s := (i w').coeff.support) _ fun x hx ↦ by
      simpa [hi] using right_ne_zero_of_mul hx]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  -- The summand only depends on the coset of `x`, so the form is invariant.
  let F (w w' : V) (y : G) : 𝕜 := star (l (ρ y⁻¹ w)) * l (ρ y⁻¹ w')
  have hF (w w' : V) (y h : G) (hh : h ∈ H) : F w w' (y * h) = F w w' y := by
    obtain ⟨u, hu, hlu⟩ := hlH _ (inv_mem hh)
    simp only [F, mul_inv_rev, map_mul, mul_apply_eq_comp, hlu, star_mul']
    linear_combination (star (l (ρ y⁻¹ w)) * l (ρ y⁻¹ w')) * hu
  refine ⟨B, isInvariantSesqForm_iff.2 fun g w w' ↦ ?_, fun w hw h0 ↦ ?_, fun w w' ↦ by
    simp only [B, LinearMap.compl₂_apply, LinearMap.comp_apply, star_sesqForm], hB⟩
  · rw [hB, hB]
    simpa [F] using (QuotientGroup.finsum_mulLeft_eq g (F (ρ g w) (ρ g w')) (hF _ _)).symm
  · -- If `B w w = 0` then `l` vanishes on the orbit of `w`, which spans the representation.
    have hw0 : i w = 0 := by
      simpa only [B, LinearMap.compl₂_apply, LinearMap.comp_apply, sesqForm_self_eq_zero] using h0
    refine hl0 (LinearMap.ext_on_range (IsIrreducible.span_range_apply_eq_top (ρ := ρ) hw)
      fun y ↦ ?_)
    have hy : F w w y⁻¹ = 0 := (QuotientGroup.apply_out_mk (hF w w) y⁻¹).symm.trans (by
      simp [F, ← hi, hw0])
    simpa [F] using hy

/-- **Schur orthogonality for a linear form with finitely supported matrix coefficients.** Let `ρ` be
irreducible and smooth over a star-ordered field, and `l ≠ 0` a linear form fixed by a compact
subgroup `K` whose invariants are finite-dimensional. Let `H` be a subgroup such that `l ∘ ρ(h)`,
for `h ∈ H`, is the multiple of `l` by a scalar of absolute value one, and such that for every `w`
the function `x ↦ l(ρ(x⁻¹) w)` on the chosen representatives of `G ⧸ H` has finite support. Then
there is a vector `v` such that `∑_x l(ρ(x⁻¹) w) ρ(x) v = w` for all `w`, where `x` runs over
`G ⧸ H`, and such that `ρ(h) v = u v` whenever `h ∈ H` and `l ∘ ρ(h) = u l`. -/
theorem exists_forall_finsum_smul_eq_of_star_mul_self [PartialOrder 𝕜]
    [StarOrderedRing 𝕜] [TopologicalSpace G] [SeparatelyContinuousMul G] [IsSmooth ρ]
    [ρ.IsIrreducible] (H K : Subgroup G) [CompactSpace K]
    [FiniteDimensional 𝕜 (invariants (ρ.comp K.subtype))] {l : Dual 𝕜 V} (hl0 : l ≠ 0)
    (hlK : K ≤ ρ.dual.stabilizer l)
    (hlH : ∀ h ∈ H, ∃ u : 𝕜, star u * u = 1 ∧ ∀ w, l (ρ h w) = u * l w)
    (hfin : ∀ w, (support fun x : G ⧸ H ↦ l (ρ x.out⁻¹ w)).Finite) :
    ∃ v, (∀ h ∈ H, ∀ u : 𝕜, (∀ w, l (ρ h w) = u * l w) → ρ h v = u • v) ∧
      ∀ w, ∑ᶠ x : G ⧸ H, l (ρ x.out⁻¹ w) • ρ x.out v = w := by
  obtain ⟨B, hinv, hdef, hsymm, hB⟩ := exists_isInvariantSesqForm_apply_eq_finsum H hl0 hlH hfin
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
contains the centre, and `l ≠ 0` a smooth linear form. Suppose that, for some smooth character `χ`
of `G` and every `h ∈ H`, the linear form `χ(h) l ∘ ρ(h)` is the multiple of `l` by a scalar of
absolute value one. Then there is a vector `v` such that `∑_x l(ρ(x⁻¹) w) ρ(x) v = w` for all `w`,
where `x` runs over `G ⧸ H`, and such that `ρ(h) v = u v` whenever `h ∈ H` and `l ∘ ρ(h) = u l`.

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
