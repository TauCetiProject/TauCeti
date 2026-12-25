/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.LinearAlgebra.Matrix.StdBasis
import TauCeti.Algebra.Algebra.Unipotent
import TauCeti.LinearAlgebra.Matrix.Commute.Single
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Duality
import TauCeti.RepresentationTheory.Intertwining.Unipotent
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Subrepresentation.Eigenvector
import TauCeti.RepresentationTheory.Unipotent.Semisimple

/-!
# Semisimplicity and irreducibility of the adjoint representation on matrices

Let `ρ : G →* GL n k` be a homomorphism over a field `k`. This file decides when the adjoint
representation `TauCeti.adRepresentation ρ` on `n × n` matrices, by `X ↦ ρ(g) X ρ(g)⁻¹`, and its
subrepresentation `TauCeti.adZeroRepresentation ρ` on trace-zero matrices are semisimple, in two
opposite cases.

* If every `ρ g` is diagonal, both are semisimple: the matrix units are common eigenvectors.
* If every `ρ g` is unipotent, each is semisimple only if `ρ` is trivial: `ad ρ` is again
  unipotent, so if it is semisimple it is trivial, and then every `ρ g` is a unipotent scalar
  matrix.

For irreducibility there is a descent statement: `ad⁰ ρ` is irreducible as soon as it becomes so
after a field embedding followed by a conjugation.

## Main declarations

* `TauCeti.isNilpotent_adRepresentation_sub_one`: the adjoint action of a unipotent matrix is
  unipotent.
* `TauCeti.isSemisimpleRepresentation_adRepresentation_of_isDiag`,
  `TauCeti.isSemisimpleRepresentation_adZeroRepresentation_of_isDiag`: the diagonal case.
* `TauCeti.isSemisimpleRepresentation_adRepresentation_iff_eq_one`,
  `TauCeti.isSemisimpleRepresentation_adZeroRepresentation_iff_eq_one`: the unipotent case.
* `TauCeti.isIrreducible_adZeroRepresentation_of_conj_map`: irreducibility of `ad⁰` descends along
  a field embedding followed by a conjugation.
-/

public section

open Matrix Representation

namespace TauCeti

variable {G n : Type*} [Fintype n] [DecidableEq n]

section CommRing

variable {A : Type*} [CommRing A] [Monoid G] (ρ : G →* GL n A)

/-- **The adjoint action of a unipotent matrix is unipotent**: it is conjugation by the unipotent
unit `ρ g` (`Units.isNilpotent_conjLinear_sub_one`). -/
theorem isNilpotent_adRepresentation_sub_one {g : G}
    (hg : IsNilpotent ((ρ g : Matrix n n A) - 1)) : IsNilpotent (adRepresentation ρ g - 1) := by
  have h : adRepresentation ρ g = Units.conjLinear A (ρ g) := LinearMap.ext fun X ↦ by
    rw [adRepresentation_apply, Units.conjLinear_apply, Units.inv_eq_val_inv]
  rw [h]
  exact Units.isNilpotent_conjLinear_sub_one A hg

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
  refine isSemisimpleRepresentation_of_span_eq_top _ (S := Set.range (stdBasis k n n)) ?_
    (stdBasis k n n).span_eq
  rintro _ ⟨⟨i, j⟩, rfl⟩ g
  rw [stdBasis_eq_single]
  set d := diag (ρ g : Matrix n n k)
  have hd : (ρ g : Matrix n n k) = diagonal d := (hρ g).diagonal_diag.symm
  -- `E i j * ρ g = d j • E i j`, so `E i j = d j • (E i j * (ρ g)⁻¹)`
  have hright : single i j (1 : k) =
      d j • (single i j 1 * (↑((ρ g)⁻¹ : GL n k) : Matrix n n k)) := by
    have hE : single i j (1 : k) * (ρ g : Matrix n n k) = d j • single i j 1 := by
      simp [hd, smul_single]
    rw [← smul_mul_assoc, ← hE, mul_assoc, Units.mul_inv, mul_one]
  have hdj : d j ≠ 0 := by
    intro h
    rw [h, zero_smul] at hright
    exact one_ne_zero (α := k) (by simpa using congr_fun (congr_fun hright i) j)
  refine ⟨d i / d j, ?_⟩
  have hleft : diagonal d * single i j (1 : k) = d i • single i j 1 := by
    rw [diagonal_mul_single, smul_single, smul_eq_mul]
  rw [adRepresentation_apply, hd, hleft, smul_mul_assoc, div_eq_mul_inv, mul_smul]
  congr 1
  rw [eq_inv_smul_iff₀ hdj, ← hright]

/-- The trace-zero adjoint representation of a diagonal homomorphism is semisimple. -/
theorem isSemisimpleRepresentation_adZeroRepresentation_of_isDiag
    (hρ : ∀ g, (ρ g : Matrix n n k).IsDiag) :
    (adZeroRepresentation ρ).IsSemisimpleRepresentation :=
  have := isSemisimpleRepresentation_adRepresentation_of_isDiag hρ
  (adZeroSubtype ρ).isSemisimpleRepresentation_of_injective (adZeroSubtype_injective ρ)

end Diagonal

section Unipotent

variable [Group G] {ρ : G →* GL n k}

/-- **The trace-zero adjoint representation of a unipotent homomorphism `ρ` is semisimple exactly
when `ρ` is trivial.** -/
theorem isSemisimpleRepresentation_adZeroRepresentation_iff_eq_one
    (hρ : ∀ g, IsNilpotent ((ρ g : Matrix n n k) - 1)) :
    (adZeroRepresentation ρ).IsSemisimpleRepresentation ↔ ρ = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have htriv := h.eq_trivial_of_isUnipotent fun g ↦
      (adZeroSubtype ρ).isNilpotent_sub_one_of_injective (adZeroSubtype_injective ρ)
        (isNilpotent_adRepresentation_sub_one ρ (hρ g))
    ext1 g
    refine Units.ext (eq_one_of_isNilpotent_sub_one_of_commute_single (hρ g) fun i j hij ↦ ?_)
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
  · exact (adZeroSubtype ρ).isSemisimpleRepresentation_of_injective (adZeroSubtype_injective ρ)
  · rintro rfl
    exact isSemisimpleRepresentation_adRepresentation_of_isDiag fun _ ↦ isDiag_one

end Unipotent

end Field

section Irreducible

/-! ### Irreducibility after a change of coefficients and a conjugation -/

/-- **Irreducibility of `ad⁰` descends along field embeddings and conjugation.** Let `f : k →+* K`
be a homomorphism of fields and `Q ∈ GL_n(K)`. If `ad⁰` of `g ↦ Q f(ρ g) Q⁻¹` is irreducible over
`K`, then `ad⁰ ρ` is irreducible over `k`. -/
theorem isIrreducible_adZeroRepresentation_of_conj_map {k K : Type*} [Field k] [Field K]
    [Monoid G] {ρ : G →* GL n k} (f : k →+* K) (Q : GL n K)
    (h : (adZeroRepresentation ((MulAut.conj Q).toMonoidHom.comp
      ((GeneralLinearGroup.map f).comp ρ))).IsIrreducible) :
    (adZeroRepresentation ρ).IsIrreducible := by
  -- `ad⁰ ρ` is nonzero: `n` has two elements, since `ad⁰` over `K` is nonzero.
  have : Nontrivial (LinearMap.ker (traceLinearMap n k k)) :=
    nontrivial_ker_traceLinearMap_iff.2 (nontrivial_ker_traceLinearMap_iff.1 h.nontrivial)
  refine ⟨fun W ↦ or_iff_not_imp_left.2 fun hW ↦ Subrepresentation.toSubmodule_injective ?_⟩
  obtain ⟨X, hX, hX0⟩ := W.toSubmodule.ne_bot_iff.1 fun h ↦
    hW (Subrepresentation.toSubmodule_injective (h.trans Subrepresentation.toSubmodule_bot.symm))
  rw [Subrepresentation.toSubmodule_top]
  by_contra hW1
  -- Otherwise `W` lies in the kernel of a nonzero functional `Y ↦ tr(A Y)`.
  obtain ⟨l, hl0, hl⟩ := W.toSubmodule.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hW1)
  obtain ⟨l', hl'⟩ := l.exists_extend
  obtain ⟨A, hA', -⟩ := LinearMap.existsUnique_trace_mul_eq l'
  have hA (Y : LinearMap.ker (traceLinearMap n k k)) : l Y = trace (A * Y.val) := by
    rw [← hA', ← hl', LinearMap.comp_apply, Submodule.subtype_apply]
  -- The orbit of `ψ X`, for `ψ Y = Q f(Y) Q⁻¹`, spans `ad⁰` of `g ↦ Q f(ρ g) Q⁻¹` and is killed by
  -- `Z ↦ tr(Q f(A) Q⁻¹ Z)`, so `tr(A Y) = 0` for every `Y`.
  let ψ := adZeroConjMap f Q
  have hψ (Y) : trace (GeneralLinearGroup.innerAut Q (A.map f) * (ψ Y).val) = f (l Y) := by
    rw [hA, coe_adZeroConjMap_apply, ← map_mul, ← Matrix.map_mul,
      GeneralLinearGroup.trace_innerAut_map]
  have hspan : Submodule.span K (Set.range fun g ↦ adZeroRepresentation
      ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)) g (ψ X)) ≤
      LinearMap.ker (traceLinearMap n K K ∘ₗ
        LinearMap.mulLeft K (GeneralLinearGroup.innerAut Q (A.map f)) ∘ₗ Submodule.subtype _) := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    simp only [ψ, adZeroRepresentation_conj_map_adZeroConjMap, SetLike.mem_coe, LinearMap.mem_ker,
      LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.mulLeft_apply, traceLinearMap_apply]
    rw [hψ, LinearMap.mem_ker.1 (hl (W.apply_mem_toSubmodule g hX)), map_zero]
  rw [IsIrreducible.span_range_apply_eq_top
    ((map_ne_zero_iff _ (adZeroConjMap_injective f.injective Q)).2 hX0)] at hspan
  refine hl0 (LinearMap.ext fun Y ↦ f.injective ?_)
  rw [← hψ, LinearMap.zero_apply, map_zero]
  simpa only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.mulLeft_apply, traceLinearMap_apply] using hspan (Submodule.mem_top (x := ψ Y))

end Irreducible

end TauCeti
