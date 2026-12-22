/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.RepresentationTheory.Subrepresentation.Eigenvector
import TauCeti.RepresentationTheory.Unipotent.Semisimple
import TauCeti.RingTheory.Nilpotent.Units

/-!
# Semisimplicity of the adjoint representation on matrices

Let `ρ : G →* GL n k` be a homomorphism over a field `k`. This file decides when the adjoint
representation `TauCeti.adRepresentation ρ` on `n × n` matrices, by `X ↦ ρ(g) X ρ(g)⁻¹`, and its
subrepresentation `TauCeti.adZeroRepresentation ρ` on trace-zero matrices are semisimple, in two
opposite cases.

* If every `ρ g` is diagonal, both are semisimple: the matrix units are common eigenvectors.
* If every `ρ g` is unipotent, each is semisimple only if `ρ` is trivial: `ad ρ` is again
  unipotent, so if it is semisimple it is trivial, and then every `ρ g` is a unipotent scalar
  matrix.

## Main declarations

* `TauCeti.adZeroInclusion`: the inclusion of `ad⁰ ρ` in `ad ρ`.
* `TauCeti.isNilpotent_adRepresentation_sub_one`: the adjoint action of a unipotent matrix is
  unipotent.
* `TauCeti.isSemisimpleRepresentation_adRepresentation_of_isDiag`,
  `TauCeti.isSemisimpleRepresentation_adZeroRepresentation_of_isDiag`: the diagonal case.
* `TauCeti.isSemisimpleRepresentation_adRepresentation_iff_eq_one`,
  `TauCeti.isSemisimpleRepresentation_adZeroRepresentation_iff_eq_one`: the unipotent case.
-/

public section

open Matrix Representation

namespace TauCeti

variable {G n : Type*} [Fintype n] [DecidableEq n]

section CommRing

variable {A : Type*} [CommRing A] [Monoid G] (ρ : G →* GL n A)

/-- **The adjoint action of a unipotent matrix is unipotent**: it is the product of the commuting
unipotent operators of left multiplication by `ρ g` and right multiplication by `(ρ g)⁻¹`. -/
theorem isNilpotent_adRepresentation_sub_one {g : G}
    (hg : IsNilpotent ((ρ g : Matrix n n A) - 1)) : IsNilpotent (adRepresentation ρ g - 1) := by
  set a : Matrix n n A := ↑(ρ g)
  set b : Matrix n n A := ↑((ρ g)⁻¹ : GL n A)
  have hb : IsNilpotent (1 - b) := by
    rw [← neg_sub, isNilpotent_neg_iff]
    exact (Units.isNilpotent_inv_sub_one_iff (ρ g)).2 hg
  have hL := (LinearMap.isNilpotent_mulLeft_iff A (a - 1)).2 hg
  have hR := (LinearMap.isNilpotent_mulRight_iff A (1 - b)).2 hb
  -- `a X b - X = (a - 1) X - a X (1 - b)`
  have hsplit : adRepresentation ρ g - 1 =
      LinearMap.mulLeft A (a - 1) - LinearMap.mulLeft A a * LinearMap.mulRight A (1 - b) := by
    ext1 X
    simp only [LinearMap.sub_apply, adRepresentation_apply, one_apply_eq_self,
      mul_apply_eq_comp, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    change a * X * b - X = _
    noncomm_ring
  rw [hsplit]
  have hcommL : Commute (LinearMap.mulLeft A (a - 1)) (LinearMap.mulLeft A a) := by
    ext1 X
    simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply]
    noncomm_ring
  refine Commute.isNilpotent_sub ?_ hL
    ((LinearMap.commute_mulLeft_right a (1 - b)).isNilpotent_mul_left hR)
  exact hcommL.mul_right (LinearMap.commute_mulLeft_right _ _)

/-- The inclusion of the trace-zero adjoint representation in the adjoint representation. -/
def adZeroInclusion : (adZeroRepresentation ρ).IntertwiningMap (adRepresentation ρ) where
  toLinearMap := (LinearMap.ker (traceLinearMap n A A)).subtype
  isIntertwining' g := LinearMap.ext fun X ↦ coe_adZeroRepresentation_apply ρ g X

@[simp]
theorem adZeroInclusion_apply (X : LinearMap.ker (traceLinearMap n A A)) :
    adZeroInclusion ρ X = X :=
  (rfl)

theorem adZeroInclusion_injective : Function.Injective (adZeroInclusion ρ) :=
  Subtype.val_injective

end CommRing

section Field

variable {k : Type*} [Field k]

section Diagonal

variable [Monoid G] {ρ : G →* GL n k}

/-- **The adjoint representation of a diagonal homomorphism is semisimple**: the matrix unit
`E i j` is an eigenvector of `ad (ρ g)` with eigenvalue the ratio of the `i`-th and `j`-th
diagonal entries of `ρ g`. -/
theorem isSemisimpleRepresentation_adRepresentation_of_isDiag
    (hρ : ∀ g, (ρ g : Matrix n n k).IsDiag) :
    (adRepresentation ρ).IsSemisimpleRepresentation := by
  refine isSemisimpleRepresentation_of_span_eq_top _
    (S := Set.range fun p : n × n ↦ single p.1 p.2 (1 : k)) ?_ ?_
  · rintro _ ⟨⟨i, j⟩, rfl⟩ g
    set d := diag (ρ g : Matrix n n k)
    have hd : (ρ g : Matrix n n k) = diagonal d := (hρ g).diagonal_diag.symm
    have hright : single i j (1 : k) =
        d j • (single i j 1 * (↑((ρ g)⁻¹ : GL n k) : Matrix n n k)) := by
      rw [← smul_mul_assoc, smul_single, smul_eq_mul, mul_one, ← one_mul (d j),
        ← single_mul_diagonal, ← hd, mul_assoc, Units.mul_inv, mul_one]
    have hdj : d j ≠ 0 := by
      intro h
      rw [h, zero_smul] at hright
      exact one_ne_zero (α := k) (by simpa using congr_fun (congr_fun hright i) j)
    refine ⟨d i / d j, ?_⟩
    have hleft : diagonal d * single i j (1 : k) = d i • single i j 1 := by
      rw [diagonal_mul_single, smul_single, smul_eq_mul]
    dsimp only
    rw [adRepresentation_apply, hd, hleft, smul_mul_assoc, div_eq_mul_inv, mul_smul]
    congr 1
    rw [eq_inv_smul_iff₀ hdj, ← hright]
  · refine eq_top_iff.2 fun X _ ↦ ?_
    rw [matrix_eq_sum_single X]
    refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_
    rw [← mul_one (X i j), ← smul_eq_mul, ← smul_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

/-- The trace-zero adjoint representation of a diagonal homomorphism is semisimple. -/
theorem isSemisimpleRepresentation_adZeroRepresentation_of_isDiag
    (hρ : ∀ g, (ρ g : Matrix n n k).IsDiag) :
    (adZeroRepresentation ρ).IsSemisimpleRepresentation :=
  have := isSemisimpleRepresentation_adRepresentation_of_isDiag hρ
  (adZeroInclusion ρ).isSemisimpleRepresentation_of_injective (adZeroInclusion_injective ρ)

end Diagonal

section Unipotent

variable [Group G] {ρ : G →* GL n k}

/-- A unipotent matrix which commutes with every off-diagonal matrix unit is the identity. -/
private theorem eq_one_of_commute_single {M : Matrix n n k} (hM : IsNilpotent (M - 1))
    (h : Pairwise fun i j ↦ Commute (single i j 1) M) : M = 1 := by
  obtain ⟨c, rfl⟩ := mem_range_scalar_of_commute_single h
  cases isEmpty_or_nonempty n
  · exact Subsingleton.elim _ _
  have hc : IsNilpotent (c - 1) := by
    rwa [← map_one (scalar n), ← map_sub, IsNilpotent.map_iff fun _ _ h ↦ scalar_inj.1 h] at hM
  rw [sub_eq_zero.1 hc.eq_zero, map_one]

/-- **The trace-zero adjoint representation of a unipotent homomorphism `ρ` is semisimple exactly
when `ρ` is trivial.** -/
theorem isSemisimpleRepresentation_adZeroRepresentation_iff_eq_one
    (hρ : ∀ g, IsNilpotent ((ρ g : Matrix n n k) - 1)) :
    (adZeroRepresentation ρ).IsSemisimpleRepresentation ↔ ρ = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have htriv := h.eq_trivial_of_isUnipotent fun g ↦
      (adZeroInclusion ρ).isNilpotent_sub_one_of_injective (adZeroInclusion_injective ρ)
        (isNilpotent_adRepresentation_sub_one ρ (hρ g))
    ext1 g
    refine Units.ext (eq_one_of_commute_single (hρ g) fun i j hij ↦ ?_)
    have hE : single i j (1 : k) ∈ LinearMap.ker (traceLinearMap n k k) := by
      simp [trace_single_eq_of_ne i j (1 : k) hij]
    exact ((adZeroRepresentation_apply_eq_self_iff ρ g ⟨_, hE⟩).1 (by
      rw [htriv, trivial_apply])).symm
  · rintro rfl
    exact isSemisimpleRepresentation_adZeroRepresentation_of_isDiag fun _ ↦ isDiag_one

/-- **The adjoint representation of a unipotent homomorphism `ρ` is semisimple exactly when `ρ` is
trivial.** -/
theorem isSemisimpleRepresentation_adRepresentation_iff_eq_one
    (hρ : ∀ g, IsNilpotent ((ρ g : Matrix n n k) - 1)) :
    (adRepresentation ρ).IsSemisimpleRepresentation ↔ ρ = 1 := by
  refine ⟨fun h ↦ (isSemisimpleRepresentation_adZeroRepresentation_iff_eq_one hρ).1 ?_, ?_⟩
  · exact (adZeroInclusion ρ).isSemisimpleRepresentation_of_injective (adZeroInclusion_injective ρ)
  · rintro rfl
    exact isSemisimpleRepresentation_adRepresentation_of_isDiag fun _ ↦ isDiag_one

end Unipotent

end Field

end TauCeti
