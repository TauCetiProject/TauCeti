/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Analysis.Normed.Field.DivMul
import TauCeti.LinearAlgebra.Matrix.Charpoly.InvariantSubmodule
import TauCeti.NumberTheory.LocalField.Topology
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
the whole space because the characteristic polynomial is irreducible
(`Matrix.det_ne_zero_of_irreducible_charpoly_of_mul_eq_mul`). Hence the limit is invertible.

## Main results

* `Matrix.GeneralLinearGroup.tendsto_mk_conj_cocompact_of_irreducible_charpoly`: the statement
  above.
* `TauCeti.tendsto_mk_conj_cocompact_of_irreducible_charpoly`: the same for a nonarchimedean local
  field `K`, with its given topology.

## References

* Harish-Chandra, *Harmonic analysis on reductive p-adic groups*, notes by G. van Dijk, Lecture
  Notes in Mathematics 162, Springer (1970), for compactness modulo the centre of the
  set of `x` with `x⁻¹ h x` in a compact set, for elliptic `h`.
-/

public section

open Filter Matrix Set TauCeti Topology

variable {n K : Type*} [Fintype n] [DecidableEq n]

namespace Matrix.GeneralLinearGroup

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
  let S (p : n × n) : Set (Matrix n n K) :=
    (Metric.closedBall (0 : K) 1).matrix ∩ {x | x p.1 p.2 = 1}
  have hS (p) : IsCompact (S p) :=
    (isCompact_closedBall (0 : K) 1).matrix.inter_right (isClosed_eq (by fun_prop) continuous_const)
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
    refine det_ne_zero_of_irreducible_charpoly_of_mul_eq_mul hg (x := x)
      (ω := P (h, x, ω) p.1 p.2 • ω.val) ?_ ?_ hdet
    · rintro rfl
      simpa using hxp.2
    · simpa [P, mul_assoc] using congr($hx * ω.val)
  obtain ⟨U, hU, hUs, hUc⟩ := local_compact_nhds
    (inter_mem hgU₀ (hsing.isClosed.isOpen_compl.mem_nhds hg'))
  refine ⟨U, hU, (fun t ↦ t.2.1) '' (T ∩ Prod.fst ⁻¹' U),
    (hT.inter_right (hUc.isClosed.preimage continuous_fst)).image (by fun_prop), ?_, ?_⟩
  · rintro _ ⟨t, ⟨ht, htU⟩, rfl⟩ h0
    exact (hUs htU).2 ⟨t, ⟨ht, h0⟩, rfl⟩
  · intro h hh ω hω x p z hxp hx1 hxz
    have hxS : x ∈ S p := ⟨fun i j ↦ mem_closedBall_zero_iff.2 (hx1 i j), hxp⟩
    refine ⟨(h, x, ω), ⟨mem_iUnion.2 ⟨p, ⟨(hUs hh).1, hxS, hω⟩, ?_⟩, hh⟩, rfl⟩
    have hPx : P (h, x, ω) = z • x := by simpa only [P] using hxz
    rw [mem_ofPred_eq, hPx, Matrix.smul_apply, hxp, smul_eq_mul, mul_one]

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
  have hK := (IsOpenUnits.isOpenEmbedding_unitsVal.isInducing.isCompact_preimage' hD fun y hy ↦
    (isUnit_iff_isUnit_det y).2 (hD0 y hy).isUnit).image
    (QuotientGroup.continuous_mk (N := Subgroup.center (GL n K)))
  refine mem_of_superset (prod_mem_prod hU (preimage_mem_comap hK.compl_mem_cocompact)) ?_
  rintro ⟨h, x⟩ ⟨hh, hx⟩ hC'
  obtain ⟨ω, hω, hωx⟩ := hCΩ hC'
  -- Divide `x` by an entry of largest norm.
  obtain ⟨p, hp, hxp⟩ := exists_ne_zero_and_forall_norm_div_le_one
    (v := fun p : n × n ↦ x.val p.1 p.2) fun h0 ↦
      x.isUnit.ne_zero (Matrix.ext fun i j ↦ congrFun h0 (i, j))
  let a : Kˣ := (Units.mk0 _ hp)⁻¹
  have hap : (a • x.val) p.1 p.2 = 1 := by simp [a, Units.smul_def, hp]
  have ha (i j) : ‖(a • x.val) i j‖ ≤ 1 := by
    simpa [a, Units.smul_def, div_eq_inv_mul] using hxp (i, j)
  -- Write `x⁻¹ h x = ω z` with `z` central; then the multiple `a • x` lies in `D`.
  obtain ⟨z, hz⟩ : ∃ z : Kˣ, x⁻¹ * h * x = ω * scalar n z := by
    have h' := QuotientGroup.eq.1 hωx
    rw [center_eq_range_scalar] at h'
    obtain ⟨z, hz⟩ := h'
    exact ⟨z, by rw [hz, mul_inv_cancel_left]⟩
  have hxz : h * x * ω⁻¹ = scalar n z * x := by
    rw [eq_mul_of_inv_mul_eq (by rw [← mul_assoc, hz] : x⁻¹ * (h * x) = ω * scalar n z),
      ← scalar_commute z ω, ← mul_assoc, scalar_commute z x]
    group
  have hxz' := congr(($hxz).val)
  simp only [Units.val_mul, coe_scalar, scalar_apply, ← smul_eq_diagonal_mul] at hxz'
  have hmem := hUD h hh ω hω (a • x.val) p z hap ha <| by
    simp only [Units.smul_def, Matrix.mul_smul, Matrix.smul_mul, hxz', smul_comm (z : K)]
  refine hx ⟨scalar n a * x, by simpa [Units.smul_def, smul_eq_diagonal_mul] using hmem, ?_⟩
  rw [scalar_commute a x]
  exact QuotientGroup.mk_mul_of_mem x (by simp [center_eq_range_scalar])

end Matrix.GeneralLinearGroup

namespace TauCeti

variable [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Conjugates of elliptic elements leave every compact set modulo the centre**, over a
nonarchimedean local field: if `g ∈ GL n K` has irreducible characteristic polynomial, `h` tends to
`g` and `x` tends to infinity modulo the centre, then `x⁻¹ h x` tends to infinity modulo the
centre. -/
theorem tendsto_mk_conj_cocompact_of_irreducible_charpoly {g : GL n K}
    (hg : Irreducible g.val.charpoly) :
    Tendsto (fun p : GL n K × GL n K ↦
        ((p.2⁻¹ * p.1 * p.2 : GL n K) : GL n K ⧸ Subgroup.center (GL n K)))
      (𝓝 g ×ˢ comap (↑) (cocompact (GL n K ⧸ Subgroup.center (GL n K))))
      (cocompact (GL n K ⧸ Subgroup.center (GL n K))) := by
  -- The topology of the normalized absolute value is the given one only propositionally.
  have h : letI := normalizedNormedFieldTopology K
      Tendsto (fun p : GL n K × GL n K ↦
          ((p.2⁻¹ * p.1 * p.2 : GL n K) : GL n K ⧸ Subgroup.center (GL n K)))
        (𝓝 g ×ˢ comap (↑) (cocompact (GL n K ⧸ Subgroup.center (GL n K))))
        (cocompact (GL n K ⧸ Subgroup.center (GL n K))) := by
    let _ := normalizedNontriviallyNormedField K
    have := normalizedNontriviallyNormedField_properSpace K
    exact GeneralLinearGroup.tendsto_mk_conj_cocompact_of_irreducible_charpoly hg
  rwa [normalizedNormedField_topology_eq] at h

end TauCeti
