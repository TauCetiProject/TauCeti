/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.SquareIntegrable.Orthogonality
public import TauCeti.RepresentationTheory.Smooth.SquareIntegrable.Unitary
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.MeasureTheory.Group.QuotientGroup
import TauCeti.RepresentationTheory.Smooth.Admissible.IntertwiningMap
import TauCeti.RepresentationTheory.Smooth.Dual.Biduality
import TauCeti.RepresentationTheory.Smooth.Dual.SesquilinearForm

/-!
# The formal degree of a square-integrable smooth representation

Let `ρ` be an irreducible complex representation of a topological group `G` that is
square-integrable modulo a normal subgroup `Z`, for a measure `μ` on `G ⧸ Z` that is invariant under
translation and inversion. This file proves the Schur orthogonality relation
`d * ∫ l (ρ(g⁻¹) v) * m (ρ(g) w) dμ(g) = l w * m v`
for all vectors `v`, `w` and all smooth linear forms `l`, `m`, with a real number `d > 0` that
depends only on `ρ` and `μ`. This number is the *formal degree* of `ρ`. For an invariant Hermitian
form `B` the relation becomes
`d * ∫ conj (B u (ρ(g) v)) * B u (ρ(g) w) dμ(g) = B u u * B v w`.

The first relation contains no complex conjugation, and the two scalars by which an element of `Z`
acts cancel. So it makes sense for every representation on which `Z` acts by scalars, and the
formal degree does not change under twists by smooth characters, unitary or not. In particular it is
defined for the representations that are square-integrable only after a twist. The irreducible
admissible representations which are compact modulo the centre and have unitary central character,
such as the unitary supercuspidal representations of a reductive group, are square-integrable by
`Representation.HasCompactMatrixCoefficientsModCenter.isIotaSquareIntegrableMod`.

The formal degree depends on the measure: multiplying `μ` by `c > 0` divides it by `c`. A nonzero
finite-dimensional representation has a formal degree only if `G ⧸ Z` has finite volume, and then
the formal degree is the dimension divided by the volume.

For a unitary representation on a Hilbert space the corresponding notion is
`ContRepresentation.HasFormalDegree`, with a measure on `G` itself.

## Main definitions

* `Representation.HasFormalDegreeMod ρ Z μ d`: the number `d > 0` satisfies the Schur orthogonality
  relation for `ρ`, on which `Z` acts by scalars.
* `Representation.formalDegreeMod ρ Z μ`: the formal degree, or `0` if there is none.

## Main results

* `Representation.IsIotaSquareIntegrableMod.exists_hasFormalDegreeMod`: **irreducible
  square-integrable representations have a formal degree**.
* `Representation.HasFormalDegreeMod.unique`: uniqueness.
* `Representation.HasFormalDegreeMod.smul_measure`: rescaling of the measure.
* `Representation.Equiv.hasFormalDegreeMod_iff`, `Representation.hasFormalDegreeMod_charTwist_iff`,
  `Representation.HasFormalDegreeMod.smoothDual`: equivalences, twists and the smooth dual.
* `Representation.HasFormalDegreeMod.mul_measureReal_univ`: finite-dimensional representations.
* `Representation.HasFormalDegreeMod.mul_coeffForm_apply`,
  `Representation.HasFormalDegreeMod.mul_integral_normCoeffMod_sq`: orthogonality and the `L²`-norms
  of matrix coefficients, in terms of an invariant Hermitian form.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §2.5 and §5.2.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §10a.
-/

public section

open MeasureTheory Module TauCeti
open scoped ComplexConjugate ComplexOrder

namespace Representation

variable {G V W : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [MeasurableSpace G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {Z : Subgroup G}
  {μ : Measure (G ⧸ Z)} {d d' : ℝ}

/-! ### Representations with a formal degree -/

variable (ρ Z μ) in
/-- A real number `d > 0` is a **formal degree** of a complex representation `ρ` modulo a subgroup
`Z`, for a measure `μ` on `G ⧸ Z`, if `Z` acts by scalars and the matrix coefficients satisfy the
Schur orthogonality relation
`d * ∫ l (ρ(g⁻¹) v) * m (ρ(g) w) dμ(g) = l w * m v`
for all vectors `v`, `w` and all smooth linear forms `l`, `m`. The integral is over `G ⧸ Z`. -/
structure HasFormalDegreeMod (d : ℝ) : Prop where
  /-- The formal degree is positive. -/
  pos : 0 < d
  /-- The subgroup `Z` acts by scalars. -/
  exists_forall_apply_eq_smul : ∀ z ∈ Z, ∃ c : ℂ, ∀ v, ρ z v = c • v
  /-- Schur orthogonality. -/
  mul_integral_eq {l m : Dual ℂ V} (hl : l ∈ ρ.dual.smoothVectors) (v : V)
    (hm : m ∈ ρ.dual.smoothVectors) (w : V) :
    d * ∫ x, coeffInvMulMod ρ ρ Z l v m w x ∂μ = l w * m v

namespace HasFormalDegreeMod

/-- The formal degree is unique if there is a nonzero smooth linear form, as there is for every
nonzero smooth representation of a locally profinite group. -/
theorem unique [Nontrivial ρ.dual.smoothVectors.toSubmodule] (h : HasFormalDegreeMod ρ Z μ d)
    (h' : HasFormalDegreeMod ρ Z μ d') : d = d' := by
  obtain ⟨⟨l, hl⟩, hl0⟩ := exists_ne (0 : ρ.dual.smoothVectors.toSubmodule)
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 fun h0 ↦ hl0 (Subtype.ext h0)
  have h1 := h.mul_integral_eq hl v hl v
  refine Complex.ofReal_injective (mul_right_cancel₀ (fun h0 ↦ ?_)
    (h1.trans (h'.mul_integral_eq hl v hl v).symm))
  rw [h0, mul_zero] at h1
  exact mul_self_ne_zero.2 hv h1.symm

/-- **Rescaling the measure** by `c > 0` divides the formal degree by `c`. -/
theorem smul_measure (h : HasFormalDegreeMod ρ Z μ d) {c : ℝ} (hc : 0 < c) :
    HasFormalDegreeMod ρ Z (ENNReal.ofReal c • μ) (d / c) where
  pos := div_pos h.pos hc
  exists_forall_apply_eq_smul := h.exists_forall_apply_eq_smul
  mul_integral_eq hl v hm w := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, div_mul_cancel₀ d hc.ne', h.mul_integral_eq hl v hm w]

/-- A formal degree of a representation is a formal degree of its quotients. -/
theorem of_surjective (h : HasFormalDegreeMod ρ Z μ d) (f : ρ.IntertwiningMap σ)
    (hf : Function.Surjective f) : HasFormalDegreeMod σ Z μ d where
  pos := h.pos
  exists_forall_apply_eq_smul z hz := by
    obtain ⟨c, hc⟩ := h.exists_forall_apply_eq_smul z hz
    exact ⟨c, hf.forall.2 fun v ↦ by rw [← f.isIntertwining, hc, map_smul]⟩
  mul_integral_eq {l m} hl v hm w := by
    obtain ⟨v, rfl⟩ := hf v
    obtain ⟨w, rfl⟩ := hf w
    rw [← coeffInvMulMod_dualMap, h.mul_integral_eq (f.dualMap_mem_smoothVectors hl) v
      (f.dualMap_mem_smoothVectors hm) w, f.dualMap_apply_apply, f.dualMap_apply_apply]

/-- Twisting by a smooth character, unitary or not, does not change the formal degree. -/
theorem charTwist (h : HasFormalDegreeMod ρ Z μ d) {χ : G →* ℂˣ} (hχ : IsSmoothCharacter χ) :
    HasFormalDegreeMod (Representation.charTwist χ ρ) Z μ d where
  pos := h.pos
  exists_forall_apply_eq_smul z hz := by
    obtain ⟨c, hc⟩ := h.exists_forall_apply_eq_smul z hz
    exact ⟨χ z * c, fun v ↦ by simp [hc, smul_smul]⟩
  mul_integral_eq hl v hm w := by
    rw [coeffInvMulMod_charTwist]
    exact h.mul_integral_eq (hχ.mem_smoothVectors_dual_charTwist_iff.1 hl) v
      (hχ.mem_smoothVectors_dual_charTwist_iff.1 hm) w

/-- **The smooth dual** of an admissible representation has the same formal degree. -/
theorem smoothDual [IsAdmissible ρ] (h : HasFormalDegreeMod ρ Z μ d)
    (hG : HasCofinalUnitProOrder ℂ G) :
    HasFormalDegreeMod (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual Z μ d := by
  have hZ : ∀ z ∈ Z, ∃ c : ℂ, ∀ l, ρ.smoothDual z l = c • l := fun z hz ↦ by
    obtain ⟨c, hc⟩ := h.exists_forall_apply_eq_smul z⁻¹ (inv_mem hz)
    exact ⟨c, fun l ↦ Subtype.ext <| LinearMap.ext fun v ↦ by
      simp [hc, Dual.transpose_apply]⟩
  refine ⟨h.pos, hZ, fun {b b'} hb l hb' m ↦ ?_⟩
  -- The smooth linear forms `b` and `b'` are evaluations at vectors `v` and `w`.
  have hev := ((ρ.smoothDualEval_bijective_iff_isAdmissible hG).2 ‹_›).2
  obtain ⟨v, hv⟩ := hev ⟨b, hb⟩
  obtain ⟨w, hw⟩ := hev ⟨b', hb'⟩
  have hv' (f) : b f = (f : Dual ℂ V) v := by rw [← smoothDualEval_apply_coe, hv]
  have hw' (f) : b' f = (f : Dual ℂ V) w := by rw [← smoothDualEval_apply_coe, hw]
  rw [hv', hw', ← h.mul_integral_eq m.property w l.property v]
  congr 2 with x
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [coeffInvMulMod_mk fun z hz ↦ (hZ z hz).imp fun _ hc ↦ ⟨hc, hc⟩,
      coeffInvMulMod_mk fun z hz ↦ (h.exists_forall_apply_eq_smul z hz).imp fun _ hc ↦ ⟨hc, hc⟩]
    simp [matrixCoefficient_apply, hv', hw', Dual.transpose_apply, mul_comm]

/-- **Finite-dimensional representations.** If a nonzero finite-dimensional smooth representation
has formal degree `d` modulo `Z`, then `d` times the volume of `G ⧸ Z` is the dimension. In
particular the volume is finite. -/
theorem mul_measureReal_univ [FiniteDimensional ℂ V] [Nontrivial V] [IsSmooth ρ]
    (h : HasFormalDegreeMod ρ Z μ d) : d * μ.real Set.univ = finrank ℂ V := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨m, hm⟩ := Projective.exists_dual_eq_one ℂ hv
  have hs (l : Dual ℂ V) : l ∈ ρ.dual.smoothVectors := by simp [smoothVectors_dual_eq_top]
  let b := Module.finBasis ℂ V
  have hi (i) := h.mul_integral_eq (hs (b.coord i)) v (hs m) (b i)
  simp only [hm, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, mul_one] at hi
  -- The integrals are not zero, so the functions are integrable.
  have hint (i) : Integrable (coeffInvMulMod ρ ρ Z (b.coord i) v m (b i)) μ := by
    by_contra h0
    simpa [integral_undef h0] using hi i
  -- The functions sum to the constant function `m v = 1`.
  have hsum (x : G ⧸ Z) : ∑ i, coeffInvMulMod ρ ρ Z (b.coord i) v m (b i) x = 1 := by
    induction x using QuotientGroup.induction_on with
    | H g =>
      simp only [coeffInvMulMod_mk fun z hz ↦ (h.exists_forall_apply_eq_smul z hz).imp
        fun _ hc ↦ ⟨hc, hc⟩, matrixCoefficient_apply, ← smul_eq_mul, ← map_smul, ← map_sum,
        Basis.coord_apply, b.sum_repr, self_inv_apply, hm]
  have key : (d : ℂ) * μ.real Set.univ = finrank ℂ V := by
    calc (d : ℂ) * μ.real Set.univ
        = d * ∫ x, ∑ i, coeffInvMulMod ρ ρ Z (b.coord i) v m (b i) x ∂μ := by simp [hsum]
      _ = finrank ℂ V := by
        rw [integral_finsetSum _ fun i _ ↦ hint i, Finset.mul_sum, Finset.sum_congr rfl
          fun i _ ↦ hi i]
        simp
  exact_mod_cast key

end HasFormalDegreeMod

/-- Equivalent representations have the same formal degrees. -/
theorem Equiv.hasFormalDegreeMod_iff (e : ρ.Equiv σ) :
    HasFormalDegreeMod ρ Z μ d ↔ HasFormalDegreeMod σ Z μ d :=
  ⟨fun h ↦ h.of_surjective e.toIntertwiningMap e.surjective,
    fun h ↦ h.of_surjective e.symm.toIntertwiningMap e.symm.surjective⟩

/-- **Invariance under twists**: a representation and its twist by a smooth character, unitary or
not, have the same formal degrees. -/
@[simp]
theorem hasFormalDegreeMod_charTwist_iff {χ : G →* ℂˣ} (hχ : IsSmoothCharacter χ) :
    HasFormalDegreeMod (charTwist χ ρ) Z μ d ↔ HasFormalDegreeMod ρ Z μ d :=
  ⟨fun h ↦ by simpa using h.charTwist hχ.inv, fun h ↦ h.charTwist hχ⟩

/-! ### The formal degree as a number -/

open Classical in
variable (ρ Z μ) in
/-- The **formal degree** of `ρ` modulo `Z` for the measure `μ` on `G ⧸ Z`, or `0` if `ρ` has no
formal degree. It is a formal degree by
`Representation.HasFormalDegreeMod.hasFormalDegreeMod_formalDegreeMod`, and the only one by
`Representation.HasFormalDegreeMod.formalDegreeMod_eq`. -/
noncomputable def formalDegreeMod : ℝ :=
  if h : ∃ d, HasFormalDegreeMod ρ Z μ d then h.choose else 0

/-- If `ρ` has a formal degree, then `Representation.formalDegreeMod` is one. -/
theorem HasFormalDegreeMod.hasFormalDegreeMod_formalDegreeMod (h : HasFormalDegreeMod ρ Z μ d) :
    HasFormalDegreeMod ρ Z μ (formalDegreeMod ρ Z μ) := by
  have hex : ∃ d, HasFormalDegreeMod ρ Z μ d := ⟨d, h⟩
  rw [formalDegreeMod, dite_eq_left hex]
  exact hex.choose_spec

/-- If there is a nonzero smooth linear form, a formal degree of `ρ` is the formal degree. -/
theorem HasFormalDegreeMod.formalDegreeMod_eq [Nontrivial ρ.dual.smoothVectors.toSubmodule]
    (h : HasFormalDegreeMod ρ Z μ d) : formalDegreeMod ρ Z μ = d :=
  h.hasFormalDegreeMod_formalDegreeMod.unique h

/-- Without a formal degree, `Representation.formalDegreeMod` is zero. -/
theorem formalDegreeMod_eq_zero (h : ∀ d, ¬HasFormalDegreeMod ρ Z μ d) :
    formalDegreeMod ρ Z μ = 0 := by
  rw [formalDegreeMod, dite_eq_right (not_exists.2 h)]

/-- The number `Representation.formalDegreeMod` is positive exactly when `ρ` has a formal
degree. -/
@[simp]
theorem formalDegreeMod_pos_iff : 0 < formalDegreeMod ρ Z μ ↔ ∃ d, HasFormalDegreeMod ρ Z μ d :=
  ⟨fun h ↦ not_not.1 fun h0 ↦ h.ne' (formalDegreeMod_eq_zero (not_exists.1 h0)),
    fun ⟨_, h⟩ ↦ h.hasFormalDegreeMod_formalDegreeMod.pos⟩

/-! ### Square-integrable representations have a formal degree -/

section Hermitian

variable {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}

omit [TopologicalSpace G] [SeparatelyContinuousMul G] [MeasurableSpace G] in
/-- For an invariant Hermitian form `B`, the products of coefficients of `ρ` at the linear forms
`B v` and `B u` are those which define the form `Representation.IsIotaSquareIntegrableMod.coeffForm`
at `B u`. -/
theorem IsInvariantSesqForm.coeffInvMulMod_eq_conjCoeffMulMod (hB : IsInvariantSesqForm ρ B)
    (hB' : B.IsSymm) (h : HasIotaUnitaryCentralCharacter (RingHom.id ℂ) ρ Z.subtype) (u v w : V) :
    coeffInvMulMod ρ ρ Z (B v) u (B u) w = h.conjCoeffMulMod (B u) v w := by
  obtain ⟨ω, hω, -⟩ := (hasIotaUnitaryCentralCharacter_iff _ _ _).1 h
  ext x
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [coeffInvMulMod_mk fun z hz ↦ ⟨(ω ⟨z, hz⟩ : ℂ), hω ⟨z, hz⟩, hω ⟨z, hz⟩⟩,
      h.conjCoeffMulMod_mk, matrixCoefficient_apply, matrixCoefficient_apply,
      matrixCoefficient_apply, ← hB.apply_left, ← hB'.eq]

/-- **Schur orthogonality for the invariant Hermitian form.** If `ρ` has formal degree `d` and `B`
is an invariant Hermitian form, then `d * ∫ conj (B u (ρ(g) v)) * B u (ρ(g) w) dμ(g)` is
`B u u * B v w`. -/
theorem HasFormalDegreeMod.mul_coeffForm_apply [OpensMeasurableSpace (G ⧸ Z)]
    (hd : HasFormalDegreeMod ρ Z μ d) (h : IsIotaSquareIntegrableMod (RingHom.id ℂ) ρ Z μ)
    (hB : IsInvariantSesqForm ρ B) (hB' : B.IsSymm) {u : V} (hu : B u ∈ ρ.dual.smoothVectors)
    (v w : V) : d * h.coeffForm hu v w = B u u * B v w := by
  have := h.toIsSmooth
  rw [h.coeffForm_apply, ← hB.coeffInvMulMod_eq_conjCoeffMulMod hB',
    hd.mul_integral_eq (hB.apply_mem_smoothVectors v) u hu w, mul_comm]

/-- **The `L²`-norm of a matrix coefficient.** If `ρ` has formal degree `d` and `B` is an invariant
Hermitian form, then `d * ∫ |B u (ρ(g) v)|² dμ(g)` is `B u u * B v v`. -/
theorem HasFormalDegreeMod.mul_integral_normCoeffMod_sq [OpensMeasurableSpace (G ⧸ Z)]
    (hd : HasFormalDegreeMod ρ Z μ d) (h : IsIotaSquareIntegrableMod (RingHom.id ℂ) ρ Z μ)
    (hB : IsInvariantSesqForm ρ B) (hB' : B.IsSymm) (u v : V) :
    (d : ℂ) * (∫ x, h.hasIotaUnitaryCentralCharacter.normCoeffMod (B u) v x ^ 2 ∂μ : ℝ) =
      B u u * B v v := by
  have := h.toIsSmooth
  rw [← hd.mul_coeffForm_apply h hB hB' (hB.apply_mem_smoothVectors u), h.coeffForm_apply_self]

end Hermitian

/-- **Irreducible square-integrable representations have a formal degree.** Let `ρ` be an
irreducible complex representation of `G` that is square-integrable modulo a normal subgroup `Z`,
for a measure on `G ⧸ Z` that is positive on nonempty open sets and invariant under translation and
inversion. If the compact open subgroups of `G` of pro-order invertible in `ℂ` form a neighbourhood
basis of `1`, as they do in every locally profinite group, then `ρ` has a formal degree. -/
theorem IsIotaSquareIntegrableMod.exists_hasFormalDegreeMod [Z.Normal] [MeasurableInv G]
    [MeasurableMul G] [OpensMeasurableSpace (G ⧸ Z)] [μ.IsInvInvariant] [μ.IsMulRightInvariant]
    [μ.IsOpenPosMeasure] [ρ.IsIrreducible] (h : IsIotaSquareIntegrableMod (RingHom.id ℂ) ρ Z μ)
    (hG : HasCofinalUnitProOrder ℂ G) : ∃ d, HasFormalDegreeMod ρ Z μ d := by
  have := h.toIsAdmissible
  have : Nontrivial V := IsIrreducible.nontrivial ‹_›
  obtain ⟨ω, hω, -⟩ := (hasIotaUnitaryCentralCharacter_iff _ _ _).1 h.hasIotaUnitaryCentralCharacter
  have hZ : ∀ z ∈ Z, ∃ c : ℂ, ∀ v, ρ z v = c • v := fun z hz ↦ ⟨ω ⟨z, hz⟩, hω ⟨z, hz⟩⟩
  have hZ' : ∀ z ∈ Z, ∃ c : ℂ, (∀ v, ρ z v = c • v) ∧ ∀ v, ρ z v = c • v := fun z hz ↦
    (hZ z hz).imp fun _ hc ↦ ⟨hc, hc⟩
  have hG' : ∃ U : OpenSubgroup G, IsCompact (U : Set G) :=
    (hG.exists_le ⊤).imp fun _ hU ↦ hU.1
  -- By Schur's lemma the integral is `c v m * l w`, for scalars `c v m`.
  have hc (v : V) (m : ρ.dual.smoothVectors.toSubmodule) : ∃ c : ℂ, ∀ l ∈ ρ.dual.smoothVectors,
      ∀ w, ∫ x, coeffInvMulMod ρ ρ Z l v m w x ∂μ = c * l w := by
    obtain ⟨T, hT⟩ := h.exists_intertwiningMap_forall_apply_eq_integral h hG hZ' v m.property
    obtain ⟨c, rfl⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible hG').2 T
    exact ⟨c, fun l hl w ↦ by rw [← hT l hl w]; simp [IntertwiningMap.algebraMap_apply]⟩
  choose c hc using hc
  -- Inverting the variable exchanges `(l, v)` and `(m, w)`.
  have hsymm (v w : V) (l m : ρ.dual.smoothVectors.toSubmodule) :
      c v m * (l : Dual ℂ V) w = c w l * (m : Dual ℂ V) v := by
    rw [← hc v m l l.property w, ← hc w l m m.property v, ← integral_inv_eq_self]
    simp only [coeffInvMulMod_inv hZ']
  -- Compute the constant with the invariant positive definite form `B`.
  obtain ⟨B, hB, hBp, hB0⟩ := h.exists_isInvariantSesqForm_isPosSemidef_apply_self_ne_zero hG
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have hu' := hB.apply_mem_smoothVectors u
  have hN : 0 < B u u := (hBp.nonneg u).lt_of_ne' (hB0 u hu)
  have hI : 0 < c u ⟨B u, hu'⟩ * B u u := by
    rw [← hc u ⟨B u, hu'⟩ _ hu' u, hB.coeffInvMulMod_eq_conjCoeffMulMod hBp.isSymm
      h.hasIotaUnitaryCentralCharacter, ← h.coeffForm_apply hu']
    exact ((h.isPosSemidef_coeffForm hu').nonneg u).lt_of_ne'
      (h.coeffForm_apply_self_ne_zero hu' (fun h0 ↦ hB0 u hu (by simp [h0])) hu)
  obtain ⟨n, hn, hnB⟩ := RCLike.pos_iff_exists_ofReal.1 hN
  obtain ⟨r, hr, hrc⟩ := RCLike.pos_iff_exists_ofReal.1 (pos_of_mul_pos_left hI hN.le)
  refine ⟨n / r, div_pos hn hr, hZ, fun {l m} hl v hm w ↦ ?_⟩
  have hcm := hsymm v u ⟨B u, hu'⟩ ⟨m, hm⟩
  rw [← hnB, ← hrc] at hcm
  rw [hc v ⟨m, hm⟩ l hl w]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  push_cast
  field_simp
  linear_combination l w * hcm

end Representation
