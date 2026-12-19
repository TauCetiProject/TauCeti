/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Submodules are determined by a jointly faithful family of flat scalar extensions

Let `R` be a commutative ring and `M` an `R`-module. Mathlib shows that a single faithfully flat
`R`-algebra `A` reflects the order of submodules of `M` through `Submodule.baseChange A`. Here the
single algebra is replaced by a family `A i` of flat `R`-algebras that is jointly faithful: every
proper ideal `I` of `R` has a proper extension `I A i` for some `i`. No member needs to be
faithfully flat over `R`. The result is used to compare two submodules, or two subalgebras, by
comparing their scalar extensions locally.

## Main results

* `Submodule.mem_of_forall_one_tmul_mem_baseChange`: an element `x` lies in a submodule `p` as soon
  as `1 ⊗ x` lies in `p.baseChange (A i)` for every `i`.
* `Submodule.le_of_forall_baseChange_le`: containment of submodules is detected by the family.
* `Submodule.eq_of_forall_baseChange_eq`: equality of submodules is detected by the family.
* `Subalgebra.eq_of_forall_baseChange_eq`: equality of subalgebras is detected by the family.

## References

* N. Bourbaki, *Commutative Algebra, Chapters 1-7*, 1989, Chapter I, §2 and §3 (flat and
  faithfully flat modules).
-/

public section

open TensorProduct

namespace Submodule

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] (A : ι → Type*)
  [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [∀ i, Module.Flat R (A i)]

/-- An element `x` of an `R`-module lies in a submodule `p` if `1 ⊗ x` lies in the scalar extension
of `p` to `A i` for every `i`, where the flat `R`-algebras `A i` are such that every proper ideal
of `R` has a proper extension to some `A i`. -/
theorem mem_of_forall_one_tmul_mem_baseChange
    (hA : ∀ I : Ideal R, I ≠ ⊤ → ∃ i, I.map (algebraMap R (A i)) ≠ ⊤)
    {p : Submodule R M} {x : M} (h : ∀ i, (1 : A i) ⊗ₜ[R] x ∈ p.baseChange (A i)) : x ∈ p := by
  -- The ideal of scalars `r` with `r • x ∈ p`.
  obtain ⟨I, hIdef⟩ : ∃ I : Ideal R, I = p.comap (LinearMap.toSpanSingleton R M x) := ⟨_, rfl⟩
  by_contra hx
  have hI : I ≠ ⊤ := fun hI ↦ hx (by
    have h1 := (Ideal.eq_top_iff_one I).1 hI
    simpa [hIdef, LinearMap.toSpanSingleton_apply_one] using h1)
  obtain ⟨i, hi⟩ := hA I hI
  refine hi ((Ideal.eq_top_iff_one _).2 ?_)
  have hf : LinearMap.ker (p.mkQ ∘ₗ LinearMap.toSpanSingleton R M x) = I := by
    rw [hIdef, LinearMap.ker_comp, Submodule.ker_mkQ]
  have h0 : (1 : A i) ⊗ₜ[R] (1 : R) ∈
      LinearMap.ker ((p.mkQ ∘ₗ LinearMap.toSpanSingleton R M x).baseChange (A i)) := by
    have h1 : (p.mkQ.baseChange (A i)) ((1 : A i) ⊗ₜ[R] x) = 0 := by
      rw [← LinearMap.mem_ker, LinearMap.ker_baseChange, Submodule.ker_mkQ]
      exact h i
    rw [LinearMap.baseChange_tmul] at h1
    rw [LinearMap.mem_ker, LinearMap.baseChange_tmul, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply_one]
    exact h1
  rw [LinearMap.ker_baseChange, hf] at h0
  -- Identify `1 ⊗ 1 ∈ I.baseChange` with `1 ∈ I A i` through `A i ⊗ R ≃ A i`.
  have hle : I.baseChange (A i) ≤
      Submodule.comap (TensorProduct.AlgebraTensorModule.rid R (A i) (A i)).toLinearMap
        (I.map (algebraMap R (A i))) := by
    rw [Submodule.baseChange_le_iff_le_comap]
    intro r hr
    simpa [Algebra.algebraMap_eq_smul_one] using Ideal.mem_map_of_mem (algebraMap R (A i)) hr
  simpa using hle h0

/-- Containment of submodules is detected by a jointly faithful family of flat scalar extensions. -/
theorem le_of_forall_baseChange_le
    (hA : ∀ I : Ideal R, I ≠ ⊤ → ∃ i, I.map (algebraMap R (A i)) ≠ ⊤) {p q : Submodule R M}
    (h : ∀ i, p.baseChange (A i) ≤ q.baseChange (A i)) : p ≤ q :=
  fun _ hx ↦ mem_of_forall_one_tmul_mem_baseChange A hA fun i ↦
    h i (tmul_mem_baseChange_of_mem 1 hx)

/-- Equality of submodules is detected by a jointly faithful family of flat scalar extensions. -/
theorem eq_of_forall_baseChange_eq
    (hA : ∀ I : Ideal R, I ≠ ⊤ → ∃ i, I.map (algebraMap R (A i)) ≠ ⊤) {p q : Submodule R M}
    (h : ∀ i, p.baseChange (A i) = q.baseChange (A i)) : p = q :=
  le_antisymm (le_of_forall_baseChange_le A hA fun i ↦ (h i).le)
    (le_of_forall_baseChange_le A hA fun i ↦ (h i).ge)

end Submodule

namespace Subalgebra

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] (A : ι → Type*)
  [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [∀ i, Module.Flat R (A i)]

/-- Equality of `R`-subalgebras of `S` is detected by a jointly faithful family of flat scalar
extensions, comparing the scalar extensions of the underlying submodules. -/
theorem eq_of_forall_baseChange_eq
    (hA : ∀ I : Ideal R, I ≠ ⊤ → ∃ i, I.map (algebraMap R (A i)) ≠ ⊤) {U V : Subalgebra R S}
    (h : ∀ i, (Subalgebra.toSubmodule U).baseChange (A i) =
      (Subalgebra.toSubmodule V).baseChange (A i)) : U = V :=
  Subalgebra.toSubmodule_injective (Submodule.eq_of_forall_baseChange_eq A hA h)

end Subalgebra
