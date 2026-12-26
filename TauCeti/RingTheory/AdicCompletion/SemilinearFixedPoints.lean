/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.FieldTheory.Frobenius.FixedPoints
import TauCeti.FieldTheory.Frobenius.SepClosed
import TauCeti.LinearAlgebra.LinearMap.Semiconj
import TauCeti.RingTheory.AdicCompletion.CompleteFiltration
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.LocalRing.ResidueField.Map
import TauCeti.RingTheory.LocalRing.ResidueField.Semilinear

/-!
# Fixed vectors of semilinear maps over a complete local ring

Let `O` be a local ring with finitely generated maximal ideal `𝔪` and separably closed residue
field `k` of characteristic `p`, and let `φ : O → O` be a ring endomorphism which lifts the
`p ^ f`-power Frobenius of `k`, with `f ≠ 0`. Let `M` be a finite `𝔪`-adically complete `O`-module
and `Ψ : M → M` a `φ`-semilinear map.

The reduction of `Ψ` modulo `𝔪` is Frobenius-semilinear over `k`, so the equation `Ψ x - x = y`
has a solution for it, and the same holds for the restriction of `Ψ` to each `𝔪 ^ n M`. Successive
approximation then gives two consequences for `M`: the map `Ψ - 1` is surjective, and fixed vectors
lift from the reduction. If the range of `Ψ` spans `M`, then the fixed vectors of the reduction span
by Lang's lemma, and by Nakayama's lemma the fixed vectors of `Ψ` span `M`. If `k` is algebraically
closed, then `Ψ` has a fixed vector outside `𝔪 M` as soon as some vector stays outside `𝔪 M` under
all iterates of `Ψ`. In this last statement `Ψ` is not assumed to be injective, nor bijective modulo
`𝔪`; the hypothesis says exactly that its reduction is not nilpotent.

## Main results

* `LinearMap.surjective_sub_id_of_residue_eq_pow`: `x ↦ Ψ x - x` is surjective.
* `LinearMap.surjOn_sub_id_pow_smul_top_of_residue_eq_pow`: `x ↦ Ψ x - x` maps `𝔪 ^ n M` onto
  itself, so that `Ψ x - x = y` has a solution in the same step of the filtration as `y`.
* `LinearMap.exists_isFixedPt_sub_mem_of_sub_mem`: every fixed vector of the reduction of `Ψ` modulo
  `𝔪` lifts to a fixed vector of `Ψ`.
* `LinearMap.span_fixedPoints_eq_top_of_residue_eq_pow`: if the range of `Ψ` spans `M`, then the
  fixed vectors span `M`.
* `LinearMap.exists_basis_isFixedPt_of_residue_eq_pow`: if moreover `M` is flat, then it has a basis
  of fixed vectors.

For an algebraically closed residue field:

* `LinearMap.exists_isFixedPt_notMem_of_iterate_notMem`: `Ψ` has a fixed vector outside `𝔪 M` if
  some vector stays outside `𝔪 M` under every iterate of `Ψ`.
* `LinearMap.exists_isFixedPt_mem_notMem_of_mapsTo`: the same for a finite complete submodule `Λ`
  of a larger module which `Ψ` maps into itself, for instance a lattice in a vector space.

## References

* N. M. Katz, *Slope filtration of F-crystals*, Astérisque 63 (1979), 113–163, for fixed vectors
  of the unit-root part of an `F`-crystal over a perfect field.
-/

public section

open Function IsLocalRing Submodule

namespace LinearMap

variable {O M : Type*} [CommRing O] [IsLocalRing O] [AddCommGroup M] [Module O M]
  {p f : ℕ} [Fact p.Prime] [CharP (ResidueField O) p] {φ : O →+* O}

/-- A lift of the `p ^ f`-power Frobenius induces `iterateFrobenius` on the residue field. -/
private theorem residue_eq_iterateFrobenius (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f)
    (x : O) : residue O (φ x) = _root_.iterateFrobenius (ResidueField O) p f (residue O x) := by
  rw [hφ, _root_.iterateFrobenius_def]

variable [Module.Finite O M]

section IsSepClosed

variable [IsSepClosed (ResidueField O)]

/-- `Ψ - 1` is surjective modulo `𝔪`. -/
private theorem exists_sub_mem_smul_top (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (Ψ : M →ₛₗ[φ] M) (y : M) :
    ∃ x, y - (Ψ x - x) ∈ (maximalIdeal O • ⊤ : Submodule O M) := by
  have hF := Ψ.semiconj_mkQ_mapResidueField (residue_eq_iterateFrobenius hφ)
  obtain ⟨x, hx⟩ := surjective_sub_id_iterateFrobenius hf
    (Ψ.mapResidueField (residue_eq_iterateFrobenius hφ)) (mkQ _ y)
  obtain ⟨x, rfl⟩ := mkQ_surjective _ x
  refine ⟨x, ?_⟩
  rw [← Quotient.mk_eq_zero, ← mkQ_apply, map_sub, map_sub, hF x, sub_eq_zero]
  exact hx.symm

variable [IsAdicComplete (maximalIdeal O) M]

/-- **Surjectivity of `Ψ - 1` on each step of the filtration.** Let `O` be a local ring with
finitely generated maximal ideal `𝔪` and separably closed residue field of characteristic `p`,
and let `φ` be an endomorphism of `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. For
every `φ`-semilinear endomorphism `Ψ` of a finite `𝔪`-adically complete `O`-module `M` and every
`n`, each `y ∈ 𝔪 ^ n M` is of the form `Ψ x - x` with `x ∈ 𝔪 ^ n M`. -/
theorem surjOn_sub_id_pow_smul_top_of_residue_eq_pow (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (Ψ : M →ₛₗ[φ] M) (n : ℕ) :
    Set.SurjOn (fun x => Ψ x - x) (maximalIdeal O ^ n • ⊤ : Submodule O M)
      (maximalIdeal O ^ n • ⊤ : Submodule O M) := by
  have hΨ (m : ℕ) : (maximalIdeal O ^ m • ⊤ : Submodule O M) ≤
      (maximalIdeal O ^ m • ⊤ : Submodule O M).comap Ψ :=
    pow_smul_top_le_comap_pow_smul_topₛₗ
      (map_maximalIdeal_le_of_residue_eq (residue_eq_iterateFrobenius hφ)) Ψ m
  let P : M →ₗ[ℤ] M := (Ψ.toAddMonoidHom - AddMonoidHom.id M).toIntLinearMap
  have hP (x : M) : P x = Ψ x - x := by simp [P]
  have hF := ((TauCeti.isCompleteFiltration_pow_smul_top (M := M)
    (maximalIdeal O)).comp_add_right n).restrictScalars ℤ
  have h := hF.surjOn hF.eq_zero_of_forall_mem P
    (fun m => map_le_iff_le_comap.2 fun x hx => by
      rw [restrictScalars_mem] at hx
      rw [mem_comap, hP, restrictScalars_mem]
      exact sub_mem (mem_comap.1 (hΨ (m + n) hx)) hx) fun m z hz => ?_
  · simp only [Nat.zero_add] at h
    exact h.congr fun x _ => hP x
  -- apply surjectivity modulo `𝔪` to the restriction of `Ψ` to `𝔪 ^ (m + n) M`
  rw [restrictScalars_mem] at hz
  have : Module.Finite O (maximalIdeal O ^ (m + n) • ⊤ : Submodule O M) :=
    Module.Finite.iff_fg.2 (Submodule.FG.smul h𝔪.pow Module.Finite.fg_top)
  obtain ⟨x, hx⟩ := exists_sub_mem_smul_top hf hφ
    (Ψ.restrict (hΨ (m + n))) ⟨z, hz⟩
  refine ⟨x, x.property, ?_⟩
  have := mem_map_of_mem (f := (maximalIdeal O ^ (m + n) • ⊤ : Submodule O M).subtype) hx
  rw [map_smul'', Submodule.map_top, range_subtype, ← mul_smul, ← pow_succ'] at this
  rw [restrictScalars_mem, Nat.add_right_comm, hP]
  simpa only [subtype_apply, Submodule.coe_sub, coe_restrict_apply] using this

/-- **Surjectivity of `Ψ - 1`.** Let `O` be a local ring with finitely generated maximal ideal `𝔪`
and separably closed residue field of characteristic `p`, and let `φ` be an endomorphism of `O`
which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. For every `φ`-semilinear endomorphism `Ψ` of
a finite `𝔪`-adically complete `O`-module, `x ↦ Ψ x - x` is surjective. -/
theorem surjective_sub_id_of_residue_eq_pow (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (Ψ : M →ₛₗ[φ] M) :
    Surjective fun x => Ψ x - x := by
  simpa [Set.surjOn_univ] using
    surjOn_sub_id_pow_smul_top_of_residue_eq_pow h𝔪 hf hφ Ψ 0

/-- **Fixed vectors lift from the reduction.** Let `O` be a local ring with finitely generated
maximal ideal `𝔪` and separably closed residue field of characteristic `p`, and let `φ` be an
endomorphism of `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. Let `Ψ` be a
`φ`-semilinear endomorphism of a finite `𝔪`-adically complete `O`-module `M`. If `w` is fixed by `Ψ`
modulo `𝔪 M`, then `Ψ` has a fixed vector congruent to `w` modulo `𝔪 M`. -/
theorem exists_isFixedPt_sub_mem_of_sub_mem (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (Ψ : M →ₛₗ[φ] M) {w : M}
    (hw : Ψ w - w ∈ (maximalIdeal O • ⊤ : Submodule O M)) :
    ∃ x, IsFixedPt Ψ x ∧ x - w ∈ (maximalIdeal O • ⊤ : Submodule O M) := by
  -- correct `w` by an element of `𝔪 M`
  rw [← pow_one (maximalIdeal O)] at hw ⊢
  obtain ⟨u, hu, huw⟩ := surjOn_sub_id_pow_smul_top_of_residue_eq_pow h𝔪 hf hφ Ψ 1 hw
  refine ⟨w - u, ?_, by simpa using hu⟩
  rw [IsFixedPt, map_sub, sub_eq_sub_iff_sub_eq_sub]
  exact huw.symm

/-- The reduction modulo `𝔪` maps the fixed vectors of `Ψ` onto the fixed vectors of its
reduction. -/
private theorem image_mkQ_fixedPoints (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (Ψ : M →ₛₗ[φ] M) :
    (maximalIdeal O • ⊤ : Submodule O M).mkQ '' fixedPoints Ψ =
      fixedPoints (Ψ.mapResidueField (residue_eq_iterateFrobenius hφ)) := by
  have hF := Ψ.semiconj_mkQ_mapResidueField (residue_eq_iterateFrobenius hφ)
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun x hx ↦ hx.map hF) fun w hw ↦ ?_
  obtain ⟨w, rfl⟩ := mkQ_surjective _ w
  rw [mem_fixedPoints, IsFixedPt, ← hF w, ← sub_eq_zero, ← map_sub, mkQ_apply,
    Quotient.mk_eq_zero] at hw
  obtain ⟨x, hx, hxw⟩ := exists_isFixedPt_sub_mem_of_sub_mem h𝔪 hf hφ Ψ hw
  refine ⟨x, hx, ?_⟩
  rwa [← sub_eq_zero, ← map_sub, mkQ_apply, Quotient.mk_eq_zero]

/-- **The fixed vectors span.** Let `O` be a local ring with finitely generated maximal ideal `𝔪`
and separably closed residue field of characteristic `p`, and let `φ` be an endomorphism of `O`
which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. Let `Ψ` be a `φ`-semilinear endomorphism of
a finite `𝔪`-adically complete `O`-module `M` whose range spans `M`, that is, whose linearization
`φ^* M → M` is surjective. Then the fixed vectors of `Ψ` span `M`. -/
theorem span_fixedPoints_eq_top_of_residue_eq_pow (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) {Ψ : M →ₛₗ[φ] M}
    (hΨ : span O (Set.range Ψ) = ⊤) : span O (fixedPoints Ψ) = ⊤ := by
  have hF := Ψ.semiconj_mkQ_mapResidueField (residue_eq_iterateFrobenius hφ)
  set F := Ψ.mapResidueField (residue_eq_iterateFrobenius hφ)
  let π := (maximalIdeal O • ⊤ : Submodule O M).mkQ
  -- a set spans the reduction over `O` if and only if it spans over the residue field
  have hres (s : Set (M ⧸ (maximalIdeal O • ⊤ : Submodule O M))) :
      span (ResidueField O) s = ⊤ ↔ span O s = ⊤ := by
    rw [← restrictScalars_eq_top_iff (S := O),
      restrictScalars_span O (ResidueField O) residue_surjective]
  have hspan : span (ResidueField O) (Set.range F) = ⊤ := by
    rw [hres, eq_top_iff, ← IsLocalRing.map_mkQ_eq_top.2 hΨ, map_span, ← Set.range_comp]
    exact span_mono (Set.range_subset_iff.2 fun x ↦ ⟨π x, (hF x).symm⟩)
  rw [← IsLocalRing.map_mkQ_eq_top, map_span, image_mkQ_fixedPoints h𝔪 hf hφ, ← hres]
  exact span_fixedPoints_eq_top_of_span_range_eq_top_iterateFrobenius hf hspan

/-- **A basis of fixed vectors.** Under the hypotheses of
`LinearMap.span_fixedPoints_eq_top_of_residue_eq_pow`, a flat module `M` is free and has a basis of
fixed vectors of `Ψ`. This applies to the étale lattices of unit-root Frobenius modules. The
coordinates of the other fixed vectors in this basis are the elements fixed by `φ`, by
`Module.Basis.isFixedPt_iff_forall_repr`. -/
theorem exists_basis_isFixedPt_of_residue_eq_pow [Module.Flat O M] (h𝔪 : (maximalIdeal O).FG)
    (hf : f ≠ 0) (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) {Ψ : M →ₛₗ[φ] M}
    (hΨ : span O (Set.range Ψ) = ⊤) :
    ∃ b : Module.Basis (Fin (Module.finrank O M)) O M, ∀ i, IsFixedPt Ψ (b i) := by
  have : Module.Free O M := Module.free_of_flat_of_isLocalRing
  have : Module.FinitePresentation O M := Module.finitePresentation_of_projective O M
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat
    (Subtype.val : fixedPoints Ψ → M) (by
      rw [Subtype.range_coe]
      exact span_fixedPoints_eq_top_of_residue_eq_pow h𝔪 hf hφ hΨ)
  have : Finite κ := Module.Finite.finite_basis b
  have := Fintype.ofFinite κ
  refine ⟨b.reindex (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm), fun i ↦ ?_⟩
  rw [Module.Basis.reindex_apply, hb]
  exact (a _).property

end IsSepClosed

variable [IsAlgClosed (ResidueField O)] [IsAdicComplete (maximalIdeal O) M]

/-- **A fixed vector outside `𝔪 M`.** Let `O` be a local ring with finitely generated maximal ideal
`𝔪` and algebraically closed residue field of characteristic `p`, and let `φ` be an endomorphism of
`O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. Let `Ψ` be a `φ`-semilinear endomorphism
of a finite `𝔪`-adically complete `O`-module `M`. If some vector stays outside `𝔪 M` under every
iterate of `Ψ`, then `Ψ` has a fixed vector outside `𝔪 M`. -/
theorem exists_isFixedPt_notMem_of_iterate_notMem (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (Ψ : M →ₛₗ[φ] M) {v : M}
    (hv : ∀ n, Ψ^[n] v ∉ (maximalIdeal O • ⊤ : Submodule O M)) :
    ∃ x, x ∉ (maximalIdeal O • ⊤ : Submodule O M) ∧ IsFixedPt Ψ x := by
  have hF := Ψ.semiconj_mkQ_mapResidueField (residue_eq_iterateFrobenius hφ)
  obtain ⟨w, hw0, hw⟩ := exists_ne_zero_isFixedPt_of_iterate_ne_zero_iterateFrobenius hf
    (Ψ.mapResidueField (residue_eq_iterateFrobenius hφ)) (v := mkQ _ v) fun n h => hv n <| by
      rwa [← hF.iterate_right n v, mkQ_apply, Quotient.mk_eq_zero] at h
  obtain ⟨w, rfl⟩ := mkQ_surjective _ w
  rw [IsFixedPt, ← hF w, ← sub_eq_zero, ← map_sub, mkQ_apply, Quotient.mk_eq_zero] at hw
  obtain ⟨x, hx, hxw⟩ := exists_isFixedPt_sub_mem_of_sub_mem h𝔪 hf hφ Ψ hw
  refine ⟨x, fun h => hw0 ?_, hx⟩
  rw [mkQ_apply, Quotient.mk_eq_zero]
  exact (Submodule.sub_mem_iff_right _ h).1 hxw

omit [Module.Finite O M] [IsAdicComplete (maximalIdeal O) M] in
/-- **A fixed vector in a stable submodule.** Let `O` be a local ring with finitely generated
maximal ideal `𝔪` and algebraically closed residue field of characteristic `p`, and let `φ` be an
endomorphism of `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. Let `Ψ` be a
`φ`-semilinear endomorphism of an `O`-module which maps a finitely generated `𝔪`-adically complete
submodule `Λ` into itself, for instance a lattice in a vector space over the fraction field of `O`.
If some vector of `Λ` stays outside `𝔪 Λ` under every iterate of `Ψ`, then `Ψ` has a fixed vector
which lies in `Λ` and outside `𝔪 Λ`. -/
theorem exists_isFixedPt_mem_notMem_of_mapsTo (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (Ψ : M →ₛₗ[φ] M) {Λ : Submodule O M}
    [IsAdicComplete (maximalIdeal O) Λ] (hΛ : Λ.FG) (hΨ : ∀ x ∈ Λ, Ψ x ∈ Λ) {w : M} (hw : w ∈ Λ)
    (hwΛ : ∀ n, Ψ^[n] w ∉ maximalIdeal O • Λ) :
    ∃ x ∈ Λ, x ∉ maximalIdeal O • Λ ∧ IsFixedPt Ψ x := by
  have : Module.Finite O Λ := Module.Finite.iff_fg.2 hΛ
  have hsemi := semiconj_subtype_restrict hΨ
  obtain ⟨x, hx, hxΨ⟩ := exists_isFixedPt_notMem_of_iterate_notMem h𝔪 hf hφ (Ψ.restrict hΨ)
    (v := ⟨w, hw⟩) fun n h => hwΛ n <| by
      rw [mem_smul_top_iff] at h
      exact hsemi.iterate_right n ⟨w, hw⟩ ▸ h
  exact ⟨x, x.property, fun h => hx ((mem_smul_top_iff _ _ x).2 h),
    (hsemi x).symm.trans (congrArg _ hxΨ)⟩

end LinearMap
