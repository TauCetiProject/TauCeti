/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Support.BaseChange
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Submodules are determined by a jointly faithful family of flat scalar extensions

Let `R` be a commutative ring and `M` an `R`-module. Mathlib shows that a single faithfully flat
`R`-algebra `A` reflects the order of submodules of `M` through `Submodule.baseChange A`. Here the
single algebra is replaced by a family `A i` of flat `R`-algebras that is jointly faithful: every
proper ideal `I` of `R` has a proper extension `I A i` for some `i`. No member needs to be
faithfully flat over `R`. The result is used to compare two submodules, or two subalgebras, by
comparing their scalar extensions locally. For the completions of a Dedekind domain this gives
`TauCeti.le_iff_forall_baseChange_adicCompletionIntegers_le`.

The submodules `I • M` of a flat module `M` are detected by a single algebra under a weaker
hypothesis, which only concerns `I`: it suffices that `I` is contracted from `S`, that is, that
`R ⧸ I → S ⧸ I S` is injective. Here `S` need not be flat over `R`.

## Main results

* `Submodule.mem_of_forall_one_tmul_mem_baseChange`: an element `x` lies in a submodule `p` as soon
  as `1 ⊗ x` lies in `p.baseChange (A i)` for every `i`.
* `Submodule.le_of_forall_baseChange_le`: containment of submodules is detected by the family.
* `Submodule.eq_of_forall_baseChange_eq`: equality of submodules is detected by the family.
* `Subalgebra.eq_of_forall_baseChange_eq`: equality of subalgebras is detected by the family.
* `Module.Flat.mem_smul_top_of_one_tmul_mem`: for a flat module `M` and an ideal `I` contracted
  from `S`, an element `x` lies in `I • M` as soon as `1 ⊗ x` lies in `I S • (S ⊗[R] M)`.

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
  -- The scalars `r` with `r • x ∈ p` form the colon ideal of the cyclic submodule `R ∙ x`.
  by_contra hx
  obtain ⟨i, hi⟩ := hA (p.colon (Submodule.span R {x} : Set M)) fun htop ↦ hx <| by
    simpa using mem_colon.1 ((Ideal.eq_top_iff_one _).1 htop) x (mem_span_singleton_self x)
  refine hi ((baseChange_le_iff_map_colon_eq_top (fg_span_singleton x)).1 ?_)
  rw [baseChange_span, span_le, Set.image_singleton, Set.singleton_subset_iff]
  exact h i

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

variable {R S ι : Type*} [CommRing R] [Ring S] [Algebra R S] (A : ι → Type*)
  [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [∀ i, Module.Flat R (A i)]

/-- Equality of `R`-subalgebras of `S` is detected by a jointly faithful family of flat scalar
extensions. -/
theorem eq_of_forall_baseChange_eq
    (hA : ∀ I : Ideal R, I ≠ ⊤ → ∃ i, I.map (algebraMap R (A i)) ≠ ⊤) {U V : Subalgebra R S}
    (h : ∀ i, U.baseChange (A i) = V.baseChange (A i)) : U = V :=
  Subalgebra.toSubmodule_injective <| Submodule.eq_of_forall_baseChange_eq A hA fun i ↦ by
    rw [← toSubmodule_baseChange, ← toSubmodule_baseChange, h i]

end Subalgebra

/-- Let `I` be an ideal of `R` contracted from an `R`-algebra `S`, so that `R ⧸ I → S ⧸ I S` is
injective. For a flat `R`-module `M`, an element `x` lies in `I • M` if `1 ⊗ x` lies in
`I S • (S ⊗[R] M)`. -/
theorem Module.Flat.mem_smul_top_of_one_tmul_mem {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module.Flat R M] {I : Ideal R}
    (hI : (I.map (algebraMap R S)).comap (algebraMap R S) ≤ I) {x : M}
    (hx : (1 : S) ⊗ₜ[R] x ∈ I.map (algebraMap R S) • (⊤ : Submodule S (S ⊗[R] M))) :
    x ∈ I • (⊤ : Submodule R M) := by
  let J := I.map (algebraMap R S)
  let φ : (R ⧸ I) →ₗ[R] S ⧸ J :=
    (Ideal.quotientMapₐ J (Algebra.ofId R S) Ideal.le_comap_map).toLinearMap
  have hφ : Function.Injective φ :=
    Ideal.quotientMap_injective' (f := algebraMap R S) (H := Ideal.le_comap_map) hI
  let π : S ⊗[R] M →ₗ[S] (S ⧸ J) ⊗[R] M :=
    AlgebraTensorModule.rTensor R M (Algebra.linearMap S (S ⧸ J))
  -- `J` kills `(S ⧸ J) ⊗ M`, so `1 ⊗ x` vanishes there.
  have hπ : π (1 ⊗ₜ x) = 0 := by
    have hle : J • (⊤ : Submodule S (S ⊗[R] M)) ≤ LinearMap.ker π :=
      Submodule.smul_le.mpr fun a ha t _ ↦ by
        have h0 (z : (S ⧸ J) ⊗[R] M) : a • z = 0 := by
          induction z using TensorProduct.inductionOn with
          | add _ _ h h' => rw [smul_add, h, h', add_zero]
          | tmul s m =>
            rw [smul_tmul', Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
              Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul, zero_tmul]
        rw [LinearMap.mem_ker, map_smul, h0]
    exact hle hx
  -- By flatness `(R ⧸ I) ⊗ M → (S ⧸ J) ⊗ M` is injective, so `1 ⊗ x` vanishes in the source.
  have h : (1 : R ⧸ I) ⊗ₜ[R] x = 0 :=
    Module.Flat.rTensor_preserves_injective_linearMap φ hφ <| by simpa [φ, π] using hπ
  rwa [← quotTensorEquivQuotSMul_symm_mk, LinearEquiv.map_eq_zero_iff,
    Submodule.Quotient.mk_eq_zero] at h
