/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.LinearAlgebra.SymmetricAlgebra.Regular
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Regular sequences of forms

Let `k` be a field and `σ` a finite set of `n` variables. A list of forms of positive degree in
`MvPolynomial σ k` is a regular sequence as soon as its quotient has the expected dimension: at most
`n` minus the length of the list. In particular at most `n` forms of positive degree with a
finite-dimensional quotient are a regular sequence. For exactly `n` forms this is the statement
that a homogeneous system of parameters of a polynomial ring is a regular sequence.

The polynomial ring is the symmetric algebra of `σ →₀ k`, and the results are
`TauCeti.SymmetricAlgebra.isRegular_of_ringKrullDim_quotient_add_length_le` in coordinates.

## Main results

* `TauCeti.MvPolynomial.isRegular_of_ringKrullDim_quotient_add_length_le`: forms of positive degree
  cutting the dimension down by their number are a regular sequence.
* `TauCeti.MvPolynomial.isRegular_of_finite_quotient`: at most `n` forms of positive degree in `n`
  variables with a finite-dimensional quotient are a regular sequence.
* `TauCeti.MvPolynomial.isRegular_ofFn_of_finite_quotient`: the same for a finite family of
  forms, in the order given by any enumeration of the indices.

## References

* W. Bruns, J. Herzog, *Cohen–Macaulay Rings*, Cambridge Studies in Advanced Mathematics 39,
  Cambridge University Press, 1993, Theorem 2.1.2 and §1.5.
-/

public section

open MvPolynomial RingTheory.Sequence

namespace TauCeti.MvPolynomial

variable {k σ : Type*} [Field k] [Fintype σ] {rs : List (MvPolynomial σ k)}

/-- **Forms of the expected codimension are a regular sequence.** Over a field, let `r₁, …, rₘ` be
forms of positive degree in `n` variables whose quotient has Krull dimension at most `n - m`. Then
`r₁, …, rₘ` is a regular sequence. -/
theorem isRegular_of_ringKrullDim_quotient_add_length_le
    (hrs : ∀ r ∈ rs, ∃ d, 0 < d ∧ r.IsHomogeneous d)
    (hdim : ringKrullDim (MvPolynomial σ k ⧸ Ideal.ofList rs) + rs.length ≤ Fintype.card σ) :
    IsRegular (MvPolynomial σ k) rs := by
  -- Transport the statement along `Sym (σ →₀ k) ≃ k[σ]`.
  let e := SymmetricAlgebra.equivMvPolynomial (Finsupp.basisSingleOne (R := k) (ι := σ))
  have h : IsRegular (SymmetricAlgebra k (σ →₀ k)) (rs.map e.symm) := by
    refine TauCeti.SymmetricAlgebra.isRegular_of_ringKrullDim_quotient_add_length_le ?_ ?_
    · intro s hs
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      obtain ⟨d, hd, hrd⟩ := hrs r hr
      exact ⟨d, hd, SymmetricAlgebra.equivMvPolynomial_symm_mem_homogeneousSubmodule _ hrd⟩
    · rw [List.length_map, Module.finrank_finsupp_self]
      refine le_of_eq_of_le (congrArg (· + _) ?_) hdim
      exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ e.symm.toRingEquiv
        (Ideal.map_ofList _ _).symm)).symm
  simpa [List.map_map, Function.comp_def] using
    h.map_of_bijective (f := (e : SymmetricAlgebra k (σ →₀ k) →+* MvPolynomial σ k)) e.bijective

/-- **A homogeneous system of parameters is a regular sequence.** Over a field, at most `n` forms of
positive degree in `n` variables with a finite-dimensional quotient are a regular sequence. -/
theorem isRegular_of_finite_quotient (hrs : ∀ r ∈ rs, ∃ d, 0 < d ∧ r.IsHomogeneous d)
    (hlen : rs.length ≤ Fintype.card σ)
    [Module.Finite k (MvPolynomial σ k ⧸ Ideal.ofList rs)] :
    IsRegular (MvPolynomial σ k) rs := by
  refine isRegular_of_ringKrullDim_quotient_add_length_le hrs ?_
  have h : ringKrullDim (MvPolynomial σ k ⧸ Ideal.ofList rs) ≤ 0 :=
    TauCeti.ringKrullDim_le_of_isIntegral.trans_eq (ringKrullDim_eq_zero_of_field k)
  calc ringKrullDim (MvPolynomial σ k ⧸ Ideal.ofList rs) + rs.length
      ≤ 0 + (rs.length : WithBot ℕ∞) := by gcongr
    _ ≤ Fintype.card σ := by rw [zero_add]; exact_mod_cast hlen

/-- **A homogeneous system of parameters is a regular sequence**, for a family of forms: over a
field, at most `n` forms `gᵢ` of positive degree in `n` variables with a finite-dimensional quotient
are a regular sequence, in the order given by any enumeration `e` of the indices. -/
theorem isRegular_ofFn_of_finite_quotient {ι : Type*} {m : ℕ} {g : ι → MvPolynomial σ k}
    (e : Fin m ≃ ι) (hg : ∀ i, ∃ d, 0 < d ∧ (g i).IsHomogeneous d) (hm : m ≤ Fintype.card σ)
    [hfin : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range g))] :
    IsRegular (MvPolynomial σ k) (List.ofFn (g ∘ e)) := by
  rw [← EquivLike.range_comp g e, ← Ideal.ofList_ofFn] at hfin
  exact isRegular_of_finite_quotient (List.forall_mem_ofFn_iff.mpr fun i ↦ hg (e i))
    (by rwa [List.length_ofFn])

end TauCeti.MvPolynomial
