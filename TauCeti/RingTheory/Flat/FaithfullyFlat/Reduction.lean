/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.RingTheory.Flat.Pi
import TauCeti.RingTheory.Ideal.Operations

/-!
# Faithful flatness of a finite product of reductions

Let `I` be an ideal of a commutative ring `A` that lies in the Jacobson radical, and let `M i` be
finitely many `A`-modules. Whether the product of the reductions `A/I ⊗ M i` is faithfully flat over
`A/I` can be tested on `A` itself: given that the reductions are flat, their product is faithfully
flat exactly when for every maximal ideal `m` of `A` some factor has `m M i ≠ M i`.

## Main results

* `Ideal.map_smul_top_quotient_tensorProduct_eq_top_iff`: for ideals `I ≤ J`, one has
  `(J/I) (A/I ⊗ M) = A/I ⊗ M` exactly when `J M = M`.
* `Module.faithfullyFlat_pi_quotient_tensorProduct_iff`: the criterion by maximal ideals of `A`.
-/

public section

open TensorProduct

/-- For ideals `I ≤ J` of `A`, the ideal `J/I` of `A/I` satisfies `(J/I) (A/I ⊗ M) = A/I ⊗ M`
exactly when `J M = M`: the map `M → A/I ⊗ M` is surjective with kernel `I M ≤ J M`. -/
theorem Ideal.map_smul_top_quotient_tensorProduct_eq_top_iff {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] {I J : Ideal A} (h : I ≤ J) :
    J.map (Ideal.Quotient.mk I) • (⊤ : Submodule (A ⧸ I) ((A ⧸ I) ⊗[A] M)) = ⊤ ↔
      J • (⊤ : Submodule A M) = ⊤ := by
  let π := TensorProduct.mk A (A ⧸ I) M 1
  have hπ : Function.Surjective π :=
    TensorProduct.mk_surjective A M (A ⧸ I) Ideal.Quotient.mk_surjective
  have hker : LinearMap.ker π ≤ J • (⊤ : Submodule A M) := by
    rw [LinearMap.ker_tensorProductMk]
    exact Submodule.smul_mono_left h
  rw [← Submodule.restrictScalars_eq_top_iff A, ← Ideal.Quotient.algebraMap_eq,
    Ideal.smul_restrictScalars, Submodule.restrictScalars_top, ← LinearMap.range_eq_top.2 hπ,
    LinearMap.range_eq_map, ← Submodule.map_smul'', ← LinearMap.range_eq_map,
    LinearMap.range_eq_top.2 hπ]
  refine ⟨fun hJ ↦ ?_, fun hJ ↦ by rw [hJ, Submodule.map_top, LinearMap.range_eq_top.2 hπ]⟩
  rw [← Submodule.comap_map_eq_self hker, hJ, Submodule.comap_top]

/-- Let `I` be an ideal in the Jacobson radical of `A`. For finitely many `A`-modules `M i` the
product of the reductions `A/I ⊗ M i` is faithfully flat over `A/I` exactly when every reduction is
flat and every maximal ideal `m` of `A` has `m M i ≠ M i` for some `i`. -/
theorem Module.faithfullyFlat_pi_quotient_tensorProduct_iff {A ι : Type*} [CommRing A] [Finite ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)] {I : Ideal A}
    (hI : I ≤ Ring.jacobson A) :
    Module.FaithfullyFlat (A ⧸ I) (∀ i, (A ⧸ I) ⊗[A] M i) ↔
      (∀ i, Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[A] M i)) ∧
        ∀ m : Ideal A, m.IsMaximal → ∃ i, m • (⊤ : Submodule A (M i)) ≠ ⊤ := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun h ↦ ⟨fun i ↦ .of_retract
    (LinearMap.single (A ⧸ I) (fun i ↦ (A ⧸ I) ⊗[A] M i) i) (LinearMap.proj i)
    (LinearMap.proj_comp_single_same _ _ i), fun m hm ↦ ?_⟩, fun ⟨hflat, h⟩ ↦
      .pi_of_exists_submodule_ne_top fun n hn ↦ ?_⟩
  · have hIm : I ≤ m := hI.trans (Ring.jacobson_le_of_isMaximal m)
    by_contra! htop
    have hmax : (m.map (Ideal.Quotient.mk I)).IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        (Ideal.mk_ker.trans_le hIm)
    refine h.submodule_ne_top hmax (top_unique fun x _ ↦ ?_)
    rw [← LinearMap.sum_single_apply _ x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hx : x i ∈ m.map (Ideal.Quotient.mk I) • (⊤ : Submodule (A ⧸ I) ((A ⧸ I) ⊗[A] M i)) := by
      rw [(Ideal.map_smul_top_quotient_tensorProduct_eq_top_iff hIm).2 (htop i)]
      exact Submodule.mem_top
    have := Submodule.mem_map_of_mem (f := LinearMap.single (A ⧸ I) (fun i ↦ (A ⧸ I) ⊗[A] M i) i) hx
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this
  · have hmap := Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective n
    have hle : I ≤ n.comap (Ideal.Quotient.mk I) := by
      simpa using Ideal.ker_le_comap (Ideal.Quotient.mk I) (K := n)
    have hmax : (n.comap (Ideal.Quotient.mk I)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨i, hi⟩ := h _ hmax
    refine ⟨i, fun htop ↦ hi ?_⟩
    rw [← Ideal.map_smul_top_quotient_tensorProduct_eq_top_iff hle, hmap, htop]
