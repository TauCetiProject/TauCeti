/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TraceFunctional.CommutingSquare
public import TauCeti.RingTheory.TraceFunctional.MarkovTrace

/-!
# Symmetric commuting squares and their Markov parameters

Let `τ` be a tracial linear functional on an algebra `A` over a field, and consider a commuting
square of subalgebras
```
A₀ ⊆ A₁
 ∩     ∩
B₀ ⊆ A
```
(`Subalgebra.IsCommutingSquare A₀ A₁ B₀ τ`) whose members are finite-dimensional with
nondegenerate trace pairing `(x, y) ↦ τ (x * y)`, as are the star-subalgebras of a
finite-dimensional C⋆-algebra for a faithful positive trace. The square is *symmetric* when `A` is
spanned by the products `b * a` with `b ∈ B₀` and `a ∈ A₁`, that is,
`toSubmodule B₀ * toSubmodule A₁ = ⊤`.
Symmetric commuting squares are the squares from which Ocneanu's compactness theorem computes the
relative commutants of a hyperfinite subfactor.

The key observation is that, in a symmetric commuting square, a quasi-basis of the inclusion
`A₀ ⊆ B₀` is also a quasi-basis of the inclusion `A₁ ⊆ A`. If `uᵢ, vᵢ ∈ B₀` satisfy
`b = ∑ᵢ uᵢ E_{A₀} (vᵢ b)` for every `b ∈ B₀`, then `z = ∑ᵢ uᵢ E_{A₁} (vᵢ z)` for every `z : A`:
on a product `b * a` this is `E_{A₁} (vᵢ b a) = E_{A₀} (vᵢ b) a`, by the commuting condition.
Since a Markov trace with parameter `c` is characterized by `c • ∑ᵢ uᵢ vᵢ = 1` for any
quasi-basis (`Subalgebra.isMarkovTrace_iff_smul_sum_mul_eq_one`), the two vertical inclusions
`A₀ ⊆ B₀` and `A₁ ⊆ A` have the same Markov parameters. Expanding instead
`z = ∑ᵢ E_{A₁} (z uᵢ) vᵢ` shows that the symmetry condition does not depend on the order of the
factors, so the square with `A₁` and `B₀` exchanged is again a symmetric commuting square, and the
two horizontal inclusions `A₀ ⊆ A₁` and `B₀ ⊆ A` have the same Markov parameters as well.

The inclusions `A₀ ⊆ B₀` and `A₀ ⊆ A₁` are stated for `A₀` as a subalgebra of `B₀` (respectively
`A₁`), through `Subalgebra.comap`, with the restriction of `τ`. Quasi-bases exist when `A₀` is a
semisimple ring (`Subalgebra.exists_sum_mul_traceExpectation_mul_eq_of_le`).

## Main results

* `Subalgebra.IsCommutingSquare.sum_mul_traceExpectation_mul_eq`: in a symmetric commuting square,
  a quasi-basis of `A₀ ⊆ B₀` is a quasi-basis of `A₁ ⊆ A`.
* `Subalgebra.IsCommutingSquare.toSubmodule_mul_toSubmodule_eq_top_comm`: the symmetry condition
  does not depend on the order of `B₀` and `A₁`.
* `Subalgebra.IsCommutingSquare.isMarkovTrace_vertical_iff`: the vertical inclusions of a
  symmetric commuting square have the same Markov parameters.
* `Subalgebra.IsCommutingSquare.isMarkovTrace_horizontal_iff`: the horizontal inclusions of a
  symmetric commuting square have the same Markov parameters.

## References

* F. M. Goodman, P. de la Harpe and V. F. R. Jones, *Coxeter graphs and towers of algebras*,
  MSRI Publications 14, Springer, 1989, §4.2 (commuting and symmetric squares).
* V. F. R. Jones and V. S. Sunder, *Introduction to subfactors*, LMS Lecture Note Series 234,
  Cambridge University Press, 1997, §§5.1–5.3.
* M. Pimsner and S. Popa, *Entropy and index for subfactors*, Ann. Sci. ÉNS 19 (1986), 57–106,
  §1 (bases for conditional expectations).
-/

public section

namespace Subalgebra

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {A₀ A₁ B₀ : Subalgebra K A}
  {τ : A →ₗ[K] K} [FiniteDimensional K B₀]
  (h₀ : ∀ x ∈ A₀, (∀ y ∈ A₀, τ (x * y) = 0) → x = 0)
  (h₁ : ∀ x ∈ A₁, (∀ y ∈ A₁, τ (x * y) = 0) → x = 0)
  (hB : ∀ x ∈ B₀, (∀ y ∈ B₀, τ (x * y) = 0) → x = 0)

include hB in
/-- In a symmetric commuting square, a quasi-basis of `A₀ ⊆ B₀` is a quasi-basis of `A₁ ⊆ A`: if
`A` is spanned by the products `b * a` with `b ∈ B₀` and `a ∈ A₁`, and `uᵢ, vᵢ` with `vᵢ ∈ B₀`
satisfy `b = ∑ᵢ uᵢ E_{A₀} (vᵢ b)` for every `b ∈ B₀`, then `z = ∑ᵢ uᵢ E_{A₁} (vᵢ z)` for every
`z : A`. -/
theorem IsCommutingSquare.sum_mul_traceExpectation_mul_eq (h : IsCommutingSquare A₀ A₁ B₀ τ)
    (hspan : toSubmodule B₀ * toSubmodule A₁ = ⊤)
    {ι : Type*} [Fintype ι] {u v : ι → A} (hv : ∀ i, v i ∈ B₀)
    (huv : ∀ b ∈ B₀, ∑ i, u i * A₀.traceExpectation τ (v i * b) = b) (z : A) :
    ∑ i, u i * A₁.traceExpectation τ (v i * z) = z := by
  have hz : z ∈ toSubmodule B₀ * toSubmodule A₁ := hspan ▸ Submodule.mem_top
  refine Submodule.mul_induction_on hz (fun b hb a ha ↦ ?_) fun x y hx hy ↦ ?_
  · -- `E_{A₁} (vᵢ b a) = E_{A₁} (vᵢ b) a = E_{A₀} (vᵢ b) a`, since `vᵢ b ∈ B₀`.
    conv_rhs => rw [← huv b hb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc (v i), traceExpectation_mul_of_mem_right _ ha, mul_assoc,
      ← h.traceExpectation_traceExpectation, traceExpectation_of_mem hB (mul_mem (hv i) hb)]
  · simp only [mul_add, map_add, Finset.sum_add_distrib, hx, hy]

variable [FiniteDimensional K A₁] [IsSemisimpleRing A₀] (hτ : ∀ a b, τ (a * b) = τ (b * a))
  (hA : ∀ x, (∀ y, τ (x * y) = 0) → x = 0)

omit [FiniteDimensional K A₁] in
include h₀ hB in
/-- A symmetric commuting square with `A₀` semisimple has a quasi-basis `uᵢ, vᵢ ∈ B₀` of
`A₀ ⊆ B₀` that is also a quasi-basis of `A₁ ⊆ A`. -/
private theorem IsCommutingSquare.exists_sum_mul_traceExpectation_mul_eq (hAB : A₀ ≤ B₀)
    (h : IsCommutingSquare A₀ A₁ B₀ τ) (hspan : toSubmodule B₀ * toSubmodule A₁ = ⊤) :
    ∃ (n : ℕ) (u v : Fin n → A), (∀ i, u i ∈ B₀) ∧ (∀ i, v i ∈ B₀) ∧
      (∀ b ∈ B₀, ∑ i, u i * A₀.traceExpectation τ (v i * b) = b) ∧
      ∀ z, ∑ i, u i * A₁.traceExpectation τ (v i * z) = z := by
  obtain ⟨n, u, v, hu, hv, huv⟩ := exists_sum_mul_traceExpectation_mul_eq_of_le h₀ hB hAB
  exact ⟨n, u, v, hu, hv, huv, h.sum_mul_traceExpectation_mul_eq hB hspan hv huv⟩

include h₀ h₁ hB hτ hA in
/-- One direction of `Subalgebra.IsCommutingSquare.toSubmodule_mul_toSubmodule_eq_top_comm`. -/
private theorem IsCommutingSquare.toSubmodule_mul_toSubmodule_eq_top (hAB : A₀ ≤ B₀)
    (h : IsCommutingSquare A₀ A₁ B₀ τ) (hspan : toSubmodule B₀ * toSubmodule A₁ = ⊤) :
    toSubmodule A₁ * toSubmodule B₀ = ⊤ := by
  obtain ⟨n, u, v, -, hv, -, huv⟩ := h.exists_sum_mul_traceExpectation_mul_eq h₀ hB hAB hspan
  -- Every `z` is `∑ᵢ E_{A₁} (z uᵢ) vᵢ`, with `E_{A₁} (z uᵢ) ∈ A₁` and `vᵢ ∈ B₀`.
  refine eq_top_iff.mpr fun z _ ↦ ?_
  rw [← sum_traceExpectation_mul_mul_eq h₁ hτ hA huv z]
  exact sum_mem fun i _ ↦ Submodule.mul_mem_mul (traceExpectation_mem _) (hv i)

include h₀ h₁ hB hτ hA in
/-- The symmetry condition of a commuting square does not depend on the order of the factors: for
a tracial `τ` with nondegenerate trace pairing on `A` and on the members of the square, with `A₀`
semisimple, `A` is spanned by the products `b * a` with `b ∈ B₀` and `a ∈ A₁` exactly when it is
spanned by the products `a * b`. -/
theorem IsCommutingSquare.toSubmodule_mul_toSubmodule_eq_top_comm (hAB : A₀ ≤ B₀)
    (h : IsCommutingSquare A₀ A₁ B₀ τ) :
    toSubmodule B₀ * toSubmodule A₁ = ⊤ ↔ toSubmodule A₁ * toSubmodule B₀ = ⊤ := by
  have : FiniteDimensional K A₀ :=
    Submodule.finiteDimensional_of_le (S₁ := toSubmodule A₀) (S₂ := toSubmodule B₀) hAB
  exact ⟨h.toSubmodule_mul_toSubmodule_eq_top h₀ h₁ hB hτ hA hAB,
    (h.symm h₀ h₁ hB hτ hAB).toSubmodule_mul_toSubmodule_eq_top h₀ hB h₁ hτ hA (h.le h₀)⟩

include h₀ h₁ hB hτ hA in
/-- **The vertical Markov parameters of a symmetric commuting square are equal.** For a tracial
`τ` with nondegenerate trace pairing on `A` and on the members of a commuting square with `A₀`
semisimple and `A` spanned by the products `b * a` with `b ∈ B₀` and `a ∈ A₁`, the restriction of
`τ` to `B₀` is a Markov trace with parameter `c` for `A₀ ⊆ B₀` exactly when `τ` is a Markov trace
with parameter `c` for `A₁ ⊆ A`. -/
theorem IsCommutingSquare.isMarkovTrace_vertical_iff (hAB : A₀ ≤ B₀)
    (h : IsCommutingSquare A₀ A₁ B₀ τ) (hspan : toSubmodule B₀ * toSubmodule A₁ = ⊤) {c : K} :
    (A₀.comap B₀.val).IsMarkovTrace (τ ∘ₗ B₀.val.toLinearMap) c ↔ A₁.IsMarkovTrace τ c := by
  obtain ⟨n, u, v, hu, hv, huv, huv'⟩ := h.exists_sum_mul_traceExpectation_mul_eq h₀ hB hAB hspan
  rw [isMarkovTrace_iff_smul_sum_mul_eq_one h₁ hτ hA huv']
  -- The same quasi-basis, read inside `B₀`.
  have huvB (z : B₀) : ∑ i, (⟨u i, hu i⟩ : B₀) * (A₀.comap B₀.val).traceExpectation
      (τ ∘ₗ B₀.val.toLinearMap) (⟨v i, hv i⟩ * z) = z := by
    refine Subtype.ext ?_
    rw [coe_sum_mul_traceExpectation_comap_val hAB]
    simpa only [Subtype.coe_mk] using huv z z.property
  rw [isMarkovTrace_iff_smul_sum_mul_eq_one ((nondegenerate_comap_val_iff hAB).mpr h₀)
    (fun a b ↦ by rw [comp_val_apply_mul, comp_val_apply_mul, hτ])
    (nondegenerate_comp_val_iff.mpr hB) huvB, Subtype.ext_iff]
  simp

include h₀ h₁ hB hτ hA in
/-- **The horizontal Markov parameters of a symmetric commuting square are equal.** For a tracial
`τ` with nondegenerate trace pairing on `A` and on the members of a commuting square with `A₀`
semisimple and `A` spanned by the products `b * a` with `b ∈ B₀` and `a ∈ A₁`, the restriction of
`τ` to `A₁` is a Markov trace with parameter `c` for `A₀ ⊆ A₁` exactly when `τ` is a Markov trace
with parameter `c` for `B₀ ⊆ A`. -/
theorem IsCommutingSquare.isMarkovTrace_horizontal_iff (hAB : A₀ ≤ B₀)
    (h : IsCommutingSquare A₀ A₁ B₀ τ) (hspan : toSubmodule B₀ * toSubmodule A₁ = ⊤) {c : K} :
    (A₀.comap A₁.val).IsMarkovTrace (τ ∘ₗ A₁.val.toLinearMap) c ↔ B₀.IsMarkovTrace τ c := by
  have : FiniteDimensional K A₀ :=
    Submodule.finiteDimensional_of_le (S₁ := toSubmodule A₀) (S₂ := toSubmodule B₀) hAB
  exact (h.symm h₀ h₁ hB hτ hAB).isMarkovTrace_vertical_iff h₀ hB h₁ hτ hA (h.le h₀)
    ((h.toSubmodule_mul_toSubmodule_eq_top_comm h₀ h₁ hB hτ hA hAB).mp hspan)

end Subalgebra
