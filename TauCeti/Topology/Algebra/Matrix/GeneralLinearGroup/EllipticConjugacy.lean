/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.Topology.Instances.Matrix

/-!
# Conjugates of elliptic matrices leave every compact set modulo the centre

Let `K` be a proper normed field, for instance a local field, and let `g ∈ GL n K` have irreducible
characteristic polynomial. If `x` tends to infinity in `GL n K` modulo the centre and `h` tends to
`g`, then `x⁻¹ h x` tends to infinity modulo the centre
(`Matrix.GeneralLinearGroup.tendsto_mk_conj_cocompact_of_irreducible_charpoly`). This is what makes
orbital integrals at `g` of functions which are compactly supported modulo the centre converge,
locally uniformly in `g`.

The proof is by compactness. After scaling, `x` has entries of norm at most `1`, one of them equal
to `1`. If `x⁻¹ h x` stays in a compact set modulo the centre, then a limit `x` satisfies
`g x = z • x ω` for some `ω ∈ GL n K` and `z ∈ K`. So `g` preserves the range of `x ≠ 0`, which is
the whole space because the characteristic polynomial is irreducible. Hence the limit is invertible.

## Main results

* `IsCompact.isCompact_setOf_coe_units_mem`: the invertible matrices that lie in a compact set of
  matrices with nonzero determinant form a compact set.
* `Matrix.GeneralLinearGroup.det_ne_zero_of_mul_eq_smul_mul`: if `g` has irreducible characteristic
  polynomial and `g x = z • x ω` with `x ≠ 0`, then `x` is invertible.
* `Matrix.GeneralLinearGroup.tendsto_mk_conj_cocompact_of_irreducible_charpoly`: the statement
  above.

## References

* Harish-Chandra, *Harmonic analysis on reductive p-adic groups*, notes by G. van Dijk, Lecture
  Notes in Mathematics 162, Springer (1970), for compactness modulo the centre of the
  set of `x` with `x⁻¹ h x` in a compact set, for elliptic `h`.
-/

public section

open Filter Matrix Set Topology

variable {n K : Type*} [Fintype n] [DecidableEq n]

/-- The invertible matrices that lie in a compact set `D` of matrices with nonzero determinant form
a compact subset of `GL n K`. -/
theorem IsCompact.isCompact_setOf_coe_units_mem [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K] {D : Set (Matrix n n K)}
    (hD : IsCompact D) (h0 : ∀ x ∈ D, x.det ≠ 0) :
    IsCompact {u : GL n K | (u : Matrix n n K) ∈ D} := by
  have hinv : ContinuousOn (fun x : Matrix n n K ↦ x⁻¹) D := by
    simp_rw [inv_def, Ring.inverse_eq_inv']
    exact (continuous_id.matrix_det.continuousOn.inv₀ h0).smul
      continuous_id.matrix_adjugate.continuousOn
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage (hD.prod
    ((hD.image_of_continuousOn hinv).image MulOpposite.continuous_op))).of_isClosed_subset
    (hD.isClosed.preimage Units.continuous_val) fun u hu ↦ ?_
  exact ⟨hu, _, ⟨_, hu, rfl⟩, by simp⟩

namespace Matrix.GeneralLinearGroup

/-- If `g` has irreducible characteristic polynomial and `g x = z • x ω` for some nonzero matrix
`x`, then `x` is invertible: its range is stable under `g`. -/
theorem det_ne_zero_of_mul_eq_smul_mul [Field K] {g x ω : Matrix n n K}
    (hg : Irreducible g.charpoly) (hx : x ≠ 0) {z : K} (h : g * x = z • (x * ω)) : x.det ≠ 0 := by
  have hle : LinearMap.range x.mulVecLin ≤ (LinearMap.range x.mulVecLin).comap g.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact ⟨z • ω *ᵥ v, by simp [mulVec_mulVec, h, smul_mulVec]⟩
  have hbot : LinearMap.range x.mulVecLin ≠ ⊥ := by
    rwa [ne_eq, LinearMap.range_eq_bot, ← mulVecLin_zero, mulVecLin_injective.eq_iff]
  have htop : LinearMap.range x.mulVecLin = ⊤ := by
    by_contra htop
    exact g.mulVecLin.not_irreducible_charpoly_of_le_comap hle hbot htop (by simpa using hg)
  rw [← det_mulVecLin]
  exact (LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_range_eq_top _).2 htop)).ne_zero

/-- Every matrix in `GL n K` is a scalar multiple of one with entries of norm at most `1`, one of
them equal to `1`. -/
private theorem exists_smul_norm_apply_le_one [NormedField K] [Nonempty n] (x : GL n K) :
    ∃ (a : Kˣ) (p : n × n), (a • x.val) p.1 p.2 = 1 ∧ ∀ i j, ‖(a • x.val) i j‖ ≤ 1 := by
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : n × n ↦ ‖x.val p.1 p.2‖
  have hp0 : x.val p.1 p.2 ≠ 0 := fun h0 ↦ x.isUnit.ne_zero <| Matrix.ext fun i j ↦
    norm_le_zero_iff.1 ((hp (i, j)).trans (by simp [h0]))
  refine ⟨(Units.mk0 _ hp0)⁻¹, p, by simp [Units.smul_def, hp0], fun i j ↦ ?_⟩
  simpa [Units.smul_def, inv_mul_le_one₀ (norm_pos_iff.2 hp0)] using hp (i, j)

/-- Let `g` have irreducible characteristic polynomial and let `Ω` be compact. The scaled matrices
`x` with `h x = z • x ω` for some `h` near `g`, some `ω ∈ Ω` and some `z` lie in a compact set of
invertible matrices. -/
private theorem exists_mem_nhds_exists_isCompact_det_ne_zero [NormedField K] [ProperSpace K]
    {g : GL n K} (hg : Irreducible g.val.charpoly) {Ω : Set (GL n K)} (hΩ : IsCompact Ω) :
    ∃ U ∈ 𝓝 g, ∃ D : Set (Matrix n n K), IsCompact D ∧ (∀ x ∈ D, x.det ≠ 0) ∧
      ∀ h ∈ U, ∀ ω ∈ Ω, ∀ (x : Matrix n n K) (p : n × n) (z : K), x p.1 p.2 = 1 →
        (∀ i j, ‖x i j‖ ≤ 1) → h.val * x * (ω⁻¹).val = z • x → x ∈ D := by
  obtain ⟨U₀, hU₀, hgU₀⟩ := exists_compact_mem_nhds g
  -- `S p` is the compact set of the scaled matrices `x`, with entry `1` at `p`, and `T` consists of
  -- the triples `(h, x, ω)` for which `h x ω⁻¹` is a multiple of `x`.
  let S (p : n × n) : Set (Matrix n n K) := {x | x p.1 p.2 = 1 ∧ ∀ i j, ‖x i j‖ ≤ 1}
  have hS (p) : IsCompact (S p) := by
    refine (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_closedBall (0 : K) 1).of_isClosed_subset ?_ fun x hx i _ j _ ↦ by
        simpa using hx.2 i j
    simp only [S, ofPred_and, ofPred_forall]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le (by fun_prop) continuous_const)
  let P (t : GL n K × Matrix n n K × GL n K) : Matrix n n K := t.1.val * t.2.1 * (t.2.2⁻¹).val
  have hP : Continuous P := ((Units.continuous_val.comp continuous_fst).mul (by fun_prop)).mul
    (Units.continuous_val.comp (by fun_prop))
  let T : Set (GL n K × Matrix n n K × GL n K) :=
    ⋃ p : n × n, (U₀ ×ˢ S p ×ˢ Ω) ∩ {t | P t = P t p.1 p.2 • t.2.1}
  have hT : IsCompact T := isCompact_iUnion fun p ↦ (hU₀.prod ((hS p).prod hΩ)).inter_right
    (isClosed_eq hP ((hP.matrix_elem _ _).smul (by fun_prop)))
  -- The matrices `h` for which some `x` is singular form a closed set not containing `g`.
  have hsing : IsCompact (Prod.fst '' (T ∩ {t | t.2.1.det = 0})) :=
    (hT.inter_right (isClosed_eq (by fun_prop) continuous_const)).image continuous_fst
  have hg' : g ∉ Prod.fst '' (T ∩ {t | t.2.1.det = 0}) := by
    rintro ⟨⟨h, x, ω⟩, ⟨hx, hdet⟩, rfl⟩
    obtain ⟨p, ⟨-, hxp, -⟩, hx⟩ := mem_iUnion.1 hx
    refine det_ne_zero_of_mul_eq_smul_mul hg (x := x) (ω := ω) (z := P (h, x, ω) p.1 p.2) ?_ ?_ hdet
    · rintro rfl
      simpa using hxp.1
    · simpa [P, mul_assoc] using congr($hx * ω.val)
  obtain ⟨U, hU, hUs, hUc⟩ := local_compact_nhds
    (inter_mem hgU₀ (hsing.isClosed.isOpen_compl.mem_nhds hg'))
  refine ⟨U, hU, (fun t ↦ t.2.1) '' (T ∩ Prod.fst ⁻¹' U),
    (hT.inter_right (hUc.isClosed.preimage continuous_fst)).image (by fun_prop), ?_, ?_⟩
  · rintro _ ⟨t, ⟨ht, htU⟩, rfl⟩ h0
    exact (hUs htU).2 ⟨t, ⟨ht, h0⟩, rfl⟩
  · intro h hh ω hω x p z hxp hx1 hxz
    refine ⟨(h, x, ω), ⟨mem_iUnion.2 ⟨p, ⟨(hUs hh).1, ⟨hxp, hx1⟩, hω⟩, ?_⟩, hh⟩, rfl⟩
    rw [mem_ofPred_eq, show P (h, x, ω) = z • x from hxz, Matrix.smul_apply, hxp, smul_eq_mul,
      mul_one]

/-- **Conjugates of elliptic matrices leave every compact set modulo the centre.** Let `K` be a
proper normed field and let `g ∈ GL n K` have irreducible characteristic polynomial. If `h` tends to
`g` and `x` tends to infinity modulo the centre, then `x⁻¹ h x` tends to infinity modulo the
centre. -/
theorem tendsto_mk_conj_cocompact_of_irreducible_charpoly [NormedField K] [ProperSpace K]
    {g : GL n K} (hg : Irreducible g.val.charpoly) :
    Tendsto (fun p : GL n K × GL n K ↦
        ((p.2⁻¹ * p.1 * p.2 : GL n K) : GL n K ⧸ Subgroup.center (GL n K)))
      (𝓝 g ×ˢ comap (↑) (cocompact (GL n K ⧸ Subgroup.center (GL n K))))
      (cocompact (GL n K ⧸ Subgroup.center (GL n K))) := by
  have : Nonempty n := by
    by_contra hn
    have := not_nonempty_iff.1 hn
    exact hg.not_isUnit (by simp [charpoly, det_isEmpty])
  refine (hasBasis_cocompact.tendsto_right_iff).2 fun C hC ↦ ?_
  obtain ⟨Ω, hΩ, hCΩ⟩ := QuotientGroup.exists_isCompact_subset_image_mk hC
  obtain ⟨U, hU, D, hD, hD0, hUD⟩ := exists_mem_nhds_exists_isCompact_det_ne_zero hg hΩ
  have hK := (hD.isCompact_setOf_coe_units_mem hD0).image
    (QuotientGroup.continuous_mk (N := Subgroup.center (GL n K)))
  refine mem_of_superset (prod_mem_prod hU (preimage_mem_comap hK.compl_mem_cocompact)) ?_
  rintro ⟨h, x⟩ ⟨hh, hx⟩ hC'
  obtain ⟨ω, hω, hωx⟩ := hCΩ hC'
  obtain ⟨a, p, hap, ha⟩ := exists_smul_norm_apply_le_one x
  have hcent (b : Kˣ) (y : GL n K) : scalar n b * y = y * scalar n b :=
    (Subgroup.mem_center_iff.1 (by simp [center_eq_range_scalar]) y).symm
  -- Write `x⁻¹ h x = ω z` with `z` central; then the multiple `a • x` lies in `D`.
  obtain ⟨z, hz⟩ : ∃ z : Kˣ, x⁻¹ * h * x = ω * scalar n z := by
    have h' := QuotientGroup.eq.1 hωx
    rw [center_eq_range_scalar] at h'
    obtain ⟨z, hz⟩ := h'
    exact ⟨z, by rw [hz, mul_inv_cancel_left]⟩
  have hxz : h * x * ω⁻¹ = scalar n z * x := by
    rw [eq_mul_of_inv_mul_eq (by rw [← mul_assoc, hz] : x⁻¹ * (h * x) = ω * scalar n z),
      ← hcent z ω, ← mul_assoc, hcent z x]
    group
  have hxz' := congr(($hxz).val)
  simp only [Units.val_mul, coe_scalar, scalar_apply, ← smul_eq_diagonal_mul] at hxz'
  have hmem := hUD h hh ω hω (a • x.val) p z hap ha <| by
    simp only [Units.smul_def, Matrix.mul_smul, Matrix.smul_mul, hxz', smul_comm (z : K)]
  refine hx ⟨scalar n a * x, by simpa [Units.smul_def, smul_eq_diagonal_mul] using hmem, ?_⟩
  rw [hcent a x]
  exact QuotientGroup.mk_mul_of_mem x (by simp [center_eq_range_scalar])

end Matrix.GeneralLinearGroup
