/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.Chart.Basic

/-!
# The diagonal in all coordinate charts

For a basis indexed by two copies of `Fin d`, the graph of the identity is transverse
to every coordinate submodule spanned by choosing one vector from each pair. The sign
convention for `chartBasisEquiv` means this graph has matrix `-1` in the chart at the second
half of the basis.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Chapter 8,
  theorem following Figure 175, for transversality to a coordinate Lagrangian over the reals.
  The proof over fields is the project's own argument (Mordell–Lawrence–Venkatesh roadmap §3.5).
* Mordell–Lawrence–Venkatesh roadmap §3.7, for the common section spanned by the sums
  of paired basis vectors.
* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  §6, proof of Lemma 6.2, for the application of the Lagrangian Grassmannian dimension formula.
-/

public section

open TensorProduct Submodule

namespace Module.Grassmannian

variable {R M A : Type*} [CommRing R] [AddCommGroup M] [Module R M] [CommRing A] [Algebra R A]
  {d : ℕ} (b : Basis (Fin d ⊕ Fin d) R M)

open Classical in
/-- The diagonal lies in the chart at every choice of one basis vector per pair. This
holds after any extension of scalars. -/
theorem chartBasisEquiv_symm_neg_one_mem_chart_piecewise (I : Set (Fin d)) :
    ((chartBasisEquiv b A).symm (-1)).val ∈
      chart A (fun i ↦ (1 : A) ⊗ₜ[R] I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr) i) := by
  rw [mem_chart_iff_sup_eq_top, toSubmodule_chartBasisEquiv_symm]
  let P := span A (Set.range (chartGraphVector b (-1 : Matrix (Fin d) (Fin d) A))) ⊔
    span A (Set.range fun i ↦ (1 : A) ⊗ₜ[R] I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr) i)
  have both (i : Fin d) :
      (1 : A) ⊗ₜ[R] b (.inl i) ∈ P ∧ (1 : A) ⊗ₜ[R] b (.inr i) ∈ P := by
    have hs : (1 : A) ⊗ₜ[R] b (.inl i) + (1 : A) ⊗ₜ[R] b (.inr i) ∈ P :=
      mem_sup_left (subset_span ⟨i, chartGraphVector_neg_one b i⟩)
    have ht : (1 : A) ⊗ₜ[R] I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr) i ∈ P :=
      mem_sup_right (subset_span (Set.mem_range_self i))
    by_cases hi : i ∈ I
    · rw [Set.piecewise_eq_of_mem _ _ _ hi, Function.comp_apply] at ht
      exact ⟨ht, by simpa using P.sub_mem hs ht⟩
    · rw [Set.piecewise_eq_of_notMem _ _ _ hi, Function.comp_apply] at ht
      exact ⟨by simpa using P.sub_mem hs ht, ht⟩
  apply eq_top_iff.mpr
  rw [← (b.baseChange A).span_eq, span_le]
  rintro _ ⟨i | i, rfl⟩
  · simpa only [SetLike.mem_coe, Basis.baseChange_apply] using (both i).1
  · simpa only [SetLike.mem_coe, Basis.baseChange_apply] using (both i).2

end Module.Grassmannian
