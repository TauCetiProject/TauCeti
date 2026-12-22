/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Ring.Hom.InjSurj
import TauCeti.Algebra.CharP.LocalRing

/-!
# Averaging over an absolutely irreducible representation

For an absolutely irreducible representation `ρ` of a finite group `G`, of dimension `n`, over a
field `k`, the operators `ρ g` span `End_k(V)`, so an average `∑ g, ρ(g) T ρ(g)⁻¹` commutes with
all of `End_k(V)` and is a scalar. Comparing traces, `n ∑ g, ρ(g) T ρ(g)⁻¹ = |G| tr(T)`; for `T`
an elementary matrix these are the orthogonality relations
`n ∑ g, ρ(g⁻¹)ᵢⱼ ρ(g)ₗₘ = |G| δᵢₘ δⱼₗ` of the matrix coefficients. Neither statement divides by
`|G|` or by `n`, so both hold in every characteristic. The argument is the classical one for complex
representations (Serre, §2.2), with irreducibility replaced by absolute irreducibility and the
divisions cleared.

For a representation on a lattice over a local ring `O` of residue characteristic `p`, the constant
`n / |G|` lies in `O` when the `p`-part of `|G|` divides `n`, the case of a character of defect
zero. The relations then hold over `O`, and so after every extension of scalars, in particular
modulo `p`.

## Main results

* `Representation.IsAbsolutelyIrreducible.finrank_smul_sum_conj`: the average of an endomorphism.
* `Representation.IsAbsolutelyIrreducible.finrank_mul_sum_toMatrix_mul`: the orthogonality
  relations.
* `Representation.IsMatrixCoefficientOrthogonal`: the orthogonality relations with a constant `c`,
  over a commutative ring. An absolutely irreducible representation satisfies them with
  `c = n / |G|` when `|G|` is not zero in the field
  (`Representation.IsAbsolutelyIrreducible.isMatrixCoefficientOrthogonal`). They persist under
  extension of scalars (`Representation.IsMatrixCoefficientOrthogonal.baseChange`), descend along an
  injective one (`Representation.IsMatrixCoefficientOrthogonal.of_baseChange`), and imply that the
  operators `ρ g` span all endomorphisms
  (`Representation.IsMatrixCoefficientOrthogonal.span_range_eq_top`), hence over a field that `ρ`,
  on a nonzero space, is absolutely irreducible
  (`Representation.IsMatrixCoefficientOrthogonal.isAbsolutelyIrreducible`).
  Averaging a diagonal matrix coefficient over conjugates gives the trace
  (`Representation.IsMatrixCoefficientOrthogonal.mul_sum_toMatrix_conj_eq_trace`).
* `Representation.exists_isMatrixCoefficientOrthogonal_of_ordProj_dvd_finrank` and
  `Representation.isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank`: for a lattice of rank
  divisible by the `p`-part of `|G|`, with absolutely irreducible generic fibre, the relations hold
  over the local ring, and every extension of scalars to a field is absolutely irreducible.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §2.2.
-/

public section

open Module

namespace Representation

open LinearMap (toMatrix)

section Relations

variable {R G L : Type*} [CommRing R] [Group G] [Fintype G] [AddCommGroup L] [Module R L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix coefficients of `ρ`, in the basis `β` of a free module over a commutative ring `R`,
satisfy the orthogonality relations with constant `c`: with `M g` the matrix of `ρ g`,
`c ∑ g, M(g⁻¹) i j · M(g) l m` is `1` if `i = m` and `j = l`, and `0` otherwise. For an absolutely
irreducible representation of dimension `n` over a field, `c` is `n / |G|` when this makes sense
(`Representation.IsAbsolutelyIrreducible.isMatrixCoefficientOrthogonal`). -/
structure IsMatrixCoefficientOrthogonal (ρ : Representation R G L) (β : Basis ι R L) (c : R) :
    Prop where
  /-- The orthogonality relations. -/
  mul_sum_toMatrix_mul : ∀ i j l m, c * ∑ g, toMatrix β β (ρ g⁻¹) i j * toMatrix β β (ρ g) l m =
    if i = m ∧ j = l then 1 else 0

variable {β : Basis ι R L} {c : R} {ρ : Representation R G L}

/-- The orthogonality relations persist under extension of scalars. -/
theorem IsMatrixCoefficientOrthogonal.baseChange (h : ρ.IsMatrixCoefficientOrthogonal β c)
    (A : Type*) [CommRing A] [Algebra R A] :
    (ρ.baseChange A).IsMatrixCoefficientOrthogonal (Algebra.TensorProduct.basis A β)
      (algebraMap R A c) := by
  refine ⟨fun i j l m ↦ ?_⟩
  have := congrArg (algebraMap R A) (h.mul_sum_toMatrix_mul i j l m)
  simpa [baseChange_apply, LinearMap.toMatrix_baseChange, apply_ite] using this

/-- The orthogonality relations descend along an injective extension of scalars. -/
theorem IsMatrixCoefficientOrthogonal.of_baseChange {A : Type*} [CommRing A] [Algebra R A]
    (hA : Function.Injective (algebraMap R A))
    (h : (ρ.baseChange A).IsMatrixCoefficientOrthogonal (Algebra.TensorProduct.basis A β)
      (algebraMap R A c)) :
    ρ.IsMatrixCoefficientOrthogonal β c := by
  refine ⟨fun i j l m ↦ hA ?_⟩
  have := h.mul_sum_toMatrix_mul i j l m
  simpa [baseChange_apply, LinearMap.toMatrix_baseChange, apply_ite] using this

/-- Averaging a diagonal matrix coefficient over conjugates gives the trace: with `M g` the matrix
of `ρ g`, `c ∑ x, M((x⁻¹ g x)⁻¹) i i = tr(ρ(g⁻¹))`. -/
theorem IsMatrixCoefficientOrthogonal.mul_sum_toMatrix_conj_eq_trace
    (h : ρ.IsMatrixCoefficientOrthogonal β c) (i : ι) (g : G) :
    c * ∑ x, toMatrix β β (ρ (x⁻¹ * g * x)⁻¹) i i = LinearMap.trace R L (ρ g⁻¹) := by
  have hx (x : G) : toMatrix β β (ρ (x⁻¹ * g * x)⁻¹) i i =
      ∑ j, ∑ l, toMatrix β β (ρ g⁻¹) j l *
        (toMatrix β β (ρ x⁻¹) i j * toMatrix β β (ρ x) l i) := by
    have hρ : ρ (x⁻¹ * g * x)⁻¹ = ρ x⁻¹ * (ρ g⁻¹ * ρ x) := by
      rw [← map_mul ρ, ← map_mul ρ]
      exact congrArg ρ (by group)
    rw [hρ, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ mul_left_comm _ _ _
  simp_rw [hx]
  rw [Finset.sum_comm, Finset.mul_sum, LinearMap.trace_eq_matrix_trace R β, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_eq_single j]
  · rw [← Finset.mul_sum, mul_left_comm, h.mul_sum_toMatrix_mul i j j i]
    simp
  · intro l _ hl
    rw [← Finset.mul_sum, mul_left_comm, h.mul_sum_toMatrix_mul i j l i]
    simp [hl.symm]
  · simp

/-- Fourier inversion for the elementary matrices: the operator with matrix `Eⱼᵢ` is a combination
of the operators `ρ g`. -/
theorem IsMatrixCoefficientOrthogonal.sum_smul_eq_toLin_single
    (h : ρ.IsMatrixCoefficientOrthogonal β c) (i j : ι) :
    ∑ g, (c * toMatrix β β (ρ g⁻¹) i j) • ρ g = Matrix.toLin β β (Matrix.single j i 1) := by
  apply (toMatrix β β).injective
  ext l m
  rw [map_sum, LinearMap.toMatrix_toLin, Matrix.sum_apply]
  simp only [map_smul, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, h.mul_sum_toMatrix_mul i j l m, Matrix.single_apply]
  simp [and_comm]

/-- A representation satisfying the orthogonality relations spans the endomorphisms. -/
theorem IsMatrixCoefficientOrthogonal.span_range_eq_top (h : ρ.IsMatrixCoefficientOrthogonal β c) :
    Submodule.span R (Set.range ρ) = ⊤ := by
  refine eq_top_iff.2 fun X _ ↦ ?_
  have hX : X = ∑ j, ∑ i, toMatrix β β X j i •
      Matrix.toLin β β (Matrix.single j i 1) := by
    apply (toMatrix β β).injective
    simp only [map_sum, map_smul, LinearMap.toMatrix_toLin, Matrix.smul_single, smul_eq_mul,
      mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [hX]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [← h.sum_smul_eq_toLin_single i j]
  exact Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

/-- Over a field, a representation on a nonzero space (one with a nonempty basis) satisfying the
orthogonality relations is absolutely irreducible. -/
theorem IsMatrixCoefficientOrthogonal.isAbsolutelyIrreducible {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] [Nonempty ι] {β : Basis ι k V} {c : k} {ρ : Representation k G V}
    (h : ρ.IsMatrixCoefficientOrthogonal β c) :
    ρ.IsAbsolutelyIrreducible :=
  ⟨by rw [finrank_eq_card_basis β]; exact Fintype.card_pos, h.span_range_eq_top⟩

end Relations

section Field

variable {k G V : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- **Schur's lemma for averages.** For an absolutely irreducible representation `ρ` of a finite
group, of dimension `n`, and a linear endomorphism `T`, the sum `∑ g, ρ(g) T ρ(g)⁻¹` is the scalar
`|G| tr(T) / n`, stated without division. -/
theorem IsAbsolutelyIrreducible.finrank_smul_sum_conj (hρ : ρ.IsAbsolutelyIrreducible)
    (T : End k V) :
    (finrank k V : k) • ∑ g, ρ g * T * ρ g⁻¹ = (Nat.card G * LinearMap.trace k V T) • 1 := by
  have := hρ.finiteDimensional
  set S := ∑ g, ρ g * T * ρ g⁻¹ with hS
  have hcomm (h : G) : ρ h * S = S * ρ h := by
    rw [hS, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
    simp only [Equiv.coe_mulLeft, mul_inv_rev, map_mul, mul_assoc]
    rw [← map_mul ρ h⁻¹ h, inv_mul_cancel, map_one, mul_one]
  obtain ⟨c, hc⟩ := exists_smul_eq_of_commute_of_span_range_eq_top hρ.span_range_eq_top
    fun g ↦ (hcomm g).symm
  have htr : LinearMap.trace k V S = Nat.card G * LinearMap.trace k V T := by
    rw [hS, map_sum, Finset.sum_congr rfl fun g _ ↦ (by
      rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] :
        LinearMap.trace k V (ρ g * T * ρ g⁻¹) = LinearMap.trace k V T)]
    simp
  rw [← hc, map_smul, LinearMap.trace_one, smul_eq_mul] at htr
  rw [← hc, smul_smul, ← htr, mul_comm]

/-- **Orthogonality of matrix coefficients** for an absolutely irreducible representation of
dimension `n` with matrices `M g`, over any field:
`n ∑ g, M(g⁻¹) i j · M(g) l m` is `|G|` if `i = m` and `j = l`, and `0` otherwise. -/
theorem IsAbsolutelyIrreducible.finrank_mul_sum_toMatrix_mul (hρ : ρ.IsAbsolutelyIrreducible)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (β : Basis ι k V) (i j l m : ι) :
    (finrank k V : k) * ∑ g, toMatrix β β (ρ g⁻¹) i j * toMatrix β β (ρ g) l m =
      if i = m ∧ j = l then (Nat.card G : k) else 0 := by
  have h := congrArg (fun X ↦ toMatrix β β X l j)
    (hρ.finrank_smul_sum_conj (Matrix.toLin β β (Matrix.single m i 1)))
  simp only [map_smul, map_sum, LinearMap.toMatrix_mul, LinearMap.toMatrix_toLin,
    LinearMap.toMatrix_one, Matrix.trace_toLin_eq, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul] at h
  have hg (g : G) :
      (toMatrix β β (ρ g) * Matrix.single m i 1 * toMatrix β β (ρ g⁻¹) : Matrix ι ι k) l j =
      toMatrix β β (ρ g⁻¹) i j * toMatrix β β (ρ g) l m := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun x _ hx ↦ by
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hx, zero_mul]) (by simp)]
    simp [mul_comm]
  simp only [hg] at h
  rw [h]
  by_cases hi : i = m <;> by_cases hj : j = l <;>
    simp [hi, hj, Matrix.one_apply, eq_comm]

/-- **Orthogonality of matrix coefficients**, as the predicate: when `|G|` is not zero in `k`, the
matrix coefficients of an absolutely irreducible representation of dimension `n` satisfy the
orthogonality relations with constant `n / |G|`. -/
theorem IsAbsolutelyIrreducible.isMatrixCoefficientOrthogonal (hρ : ρ.IsAbsolutelyIrreducible)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (β : Basis ι k V) (hG : (Nat.card G : k) ≠ 0) :
    ρ.IsMatrixCoefficientOrthogonal β (finrank k V / Nat.card G) := by
  refine ⟨fun i j l m ↦ ?_⟩
  rw [div_mul_eq_mul_div, hρ.finrank_mul_sum_toMatrix_mul β i j l m]
  split_ifs
  · exact div_self hG
  · exact zero_div _

end Field

section DefectZero

variable {O G L : Type*} [CommRing O] [IsLocalRing O] [Group G] [AddCommGroup L] [Module O L]
  {ρ : Representation O G L} (K : Type*) [Field K] [CharZero K] [Algebra O K] [FaithfulSMul O K]
  {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]

include K in
/-- **Orthogonality over a local ring for a character of defect zero.** Let `O` be a local ring with
residue field of characteristic `p`, embedded in a field `K` of characteristic `0`, and `ρ` a
representation of `G` on a free `O`-module `L` of rank `n` with `K ⊗_O L` absolutely irreducible. If
the `p`-part of `|G|` divides `n`, then `n / |G|` is an element `c` of `O`, and the matrix
coefficients of `ρ` satisfy the orthogonality relations over `O` with constant `c`. -/
theorem exists_isMatrixCoefficientOrthogonal_of_ordProj_dvd_finrank [Fintype G] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (β : Basis ι O L) (hρ : (baseChange K ρ).IsAbsolutelyIrreducible)
    (h : ordProj[p] (Nat.card G) ∣ finrank O L) :
    ∃ c : O, c * Nat.card G = finrank O L ∧ ρ.IsMatrixCoefficientOrthogonal β c := by
  have : Module.Free O L := .of_basis β
  have hG : (Nat.card G : K) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have := (FaithfulSMul.algebraMap_injective O K).isDomain
  have : CharZero O := (algebraMap O K).charZero
  obtain ⟨c, hc⟩ :=
    (IsLocalRing.natCast_dvd_natCast_iff_ordProj_dvd (R := O) p Nat.card_pos.ne').2 h
  refine ⟨c, by rw [hc, mul_comm], .of_baseChange (FaithfulSMul.algebraMap_injective O K) ?_⟩
  have hc' : algebraMap O K c = finrank O L / Nat.card G := by
    rw [eq_div_iff hG, mul_comm]
    simpa using (congrArg (algebraMap O K) hc).symm
  have := hρ.isMatrixCoefficientOrthogonal (Algebra.TensorProduct.basis K β) hG
  rwa [finrank_baseChange, ← hc'] at this

/-- **Every scalar extension of a lattice of defect zero is absolutely irreducible.** Let `O` be a
local ring with residue field of characteristic `p`, embedded in a field `K` of characteristic `0`.
If `K ⊗_O L` is absolutely irreducible, of dimension divisible by the `p`-part of `|G|`, then so is
`F ⊗_O L` for every field `F` with an `O`-algebra structure, in particular for the residue field of
`O`. -/
theorem isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank [Finite G] [Module.Free O L]
    [Module.Finite O L] (hρ : (baseChange K ρ).IsAbsolutelyIrreducible)
    (h : ordProj[p] (Nat.card G) ∣ finrank O L) (F : Type*) [Field F] [Algebra O F] :
    (baseChange F ρ).IsAbsolutelyIrreducible := by
  let _ := Fintype.ofFinite G
  obtain ⟨c, -, hr⟩ :=
    exists_isMatrixCoefficientOrthogonal_of_ordProj_dvd_finrank K (finBasis O L) hρ h
  have : Nonempty (Fin (finrank O L)) := ⟨⟨0, by simpa using hρ.finrank_pos⟩⟩
  exact (hr.baseChange F).isAbsolutelyIrreducible

end DefectZero

end Representation
