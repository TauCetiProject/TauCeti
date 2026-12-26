/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
import TauCeti.RingTheory.Flat.Pi
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.TensorProduct

/-!
# Faithful flatness of the reduction of a module

Let `I` be an ideal of a commutative ring `A` and `M` an `A`-module. Whether the reduction
`A/I ⊗ M` is faithfully flat over `A/I` can be tested on `A` itself: given that the reduction is
flat, it is faithfully flat exactly when `m M ≠ M` for every maximal ideal `m` of `A` that contains
`I`. For a finite product of reductions `A/I ⊗ M i` the condition is that `m M i ≠ M i` for some
`i`, which may depend on `m`. If `I` lies in the Jacobson radical of `A`, these are conditions on
all maximal ideals of `A`.

## Main results

* `Module.flat_quotient_tensorProduct_pi_iff`,
  `Module.faithfullyFlat_quotient_tensorProduct_pi_iff`: flatness and faithful flatness of
  `A/I ⊗ ∏ i, M i` in terms of the reductions `A/I ⊗ M i`.
* `Module.faithfullyFlat_quotient_tensorProduct_iff`,
  `Module.faithfullyFlat_pi_quotient_tensorProduct_iff`: the criterion by the maximal ideals that
  contain `I`, for one module and for a finite product.
* `Module.faithfullyFlat_quotient_tensorProduct_iff_of_le_jacobson`,
  `Module.faithfullyFlat_pi_quotient_tensorProduct_iff_of_le_jacobson`: the criterion by all maximal
  ideals, for `I` in the Jacobson radical.
-/

public section

open TensorProduct

namespace Module

variable {A : Type*} [CommRing A] {I : Ideal A}

section Single

variable {M : Type*} [AddCommGroup M] [Module A M]

/-- The reduction `A/I ⊗ M` is faithfully flat over `A/I` exactly when it is flat and every maximal
ideal `m` of `A` that contains `I` has `m M ≠ M`. -/
theorem faithfullyFlat_quotient_tensorProduct_iff :
    FaithfullyFlat (A ⧸ I) ((A ⧸ I) ⊗[A] M) ↔ Flat (A ⧸ I) ((A ⧸ I) ⊗[A] M) ∧
      ∀ m : Ideal A, m.IsMaximal → I ≤ m → m • (⊤ : Submodule A M) ≠ ⊤ := by
  refine ⟨fun h ↦ ⟨inferInstance, fun m hm hIm htop ↦ ?_⟩, fun ⟨hflat, h⟩ ↦
    { hflat with submodule_ne_top := fun n hn htop ↦ ?_ }⟩
  · have hmax : (m.map (Ideal.Quotient.mk I)).IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        (Ideal.mk_ker.trans_le hIm)
    exact h.submodule_ne_top hmax
      ((Ideal.map_smul_top_quotient_tensorProduct_eq_top_iff hIm).2 htop)
  · have hle : I ≤ n.comap (Ideal.Quotient.mk I) := by
      simpa using Ideal.ker_le_comap (Ideal.Quotient.mk I) (K := n)
    refine h _ (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective) hle ?_
    rw [← Ideal.map_smul_top_quotient_tensorProduct_eq_top_iff hle,
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective, htop]

/-- Let `I` be an ideal in the Jacobson radical of `A`. The reduction `A/I ⊗ M` is faithfully flat
over `A/I` exactly when it is flat and every maximal ideal `m` of `A` has `m M ≠ M`. -/
theorem faithfullyFlat_quotient_tensorProduct_iff_of_le_jacobson (hI : I ≤ Ring.jacobson A) :
    FaithfullyFlat (A ⧸ I) ((A ⧸ I) ⊗[A] M) ↔ Flat (A ⧸ I) ((A ⧸ I) ⊗[A] M) ∧
      ∀ m : Ideal A, m.IsMaximal → m • (⊤ : Submodule A M) ≠ ⊤ :=
  faithfullyFlat_quotient_tensorProduct_iff.trans <| and_congr_right fun _ ↦
    forall₂_congr fun m _ ↦ forall_prop_of_true (hI.trans (Ring.jacobson_le_of_isMaximal m))

end Single

variable {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]

/-- The reduction `A/I ⊗ ∏ i, M i` of a finite product of `A`-modules is flat over `A/I` exactly
when every reduction `A/I ⊗ M i` is. -/
theorem flat_quotient_tensorProduct_pi_iff :
    Flat (A ⧸ I) ((A ⧸ I) ⊗[A] ∀ i, M i) ↔ ∀ i, Flat (A ⧸ I) ((A ⧸ I) ⊗[A] M i) := by
  classical
  have := Fintype.ofFinite ι
  let e := TensorProduct.piRight A (A ⧸ I) (A ⧸ I) M
  exact ⟨fun _ ↦ have := Flat.of_linearEquiv e.symm; Flat.of_pi (M := fun i ↦ (A ⧸ I) ⊗[A] M i),
    fun _ ↦ .of_linearEquiv e⟩

/-- The reduction `A/I ⊗ ∏ i, M i` of a finite product of `A`-modules is faithfully flat over `A/I`
exactly when the product of the reductions `A/I ⊗ M i` is. -/
theorem faithfullyFlat_quotient_tensorProduct_pi_iff :
    FaithfullyFlat (A ⧸ I) ((A ⧸ I) ⊗[A] ∀ i, M i) ↔
      FaithfullyFlat (A ⧸ I) (∀ i, (A ⧸ I) ⊗[A] M i) := by
  classical
  have := Fintype.ofFinite ι
  let e := TensorProduct.piRight A (A ⧸ I) (A ⧸ I) M
  exact ⟨fun _ ↦ .of_linearEquiv _ _ e.symm, fun _ ↦ .of_linearEquiv _ _ e⟩

/-- For finitely many `A`-modules `M i` the product of the reductions `A/I ⊗ M i` is faithfully flat
over `A/I` exactly when every reduction is flat and every maximal ideal `m` of `A` that contains `I`
has `m M i ≠ M i` for some `i`. -/
theorem faithfullyFlat_pi_quotient_tensorProduct_iff :
    FaithfullyFlat (A ⧸ I) (∀ i, (A ⧸ I) ⊗[A] M i) ↔
      (∀ i, Flat (A ⧸ I) ((A ⧸ I) ⊗[A] M i)) ∧
        ∀ m : Ideal A, m.IsMaximal → I ≤ m → ∃ i, m • (⊤ : Submodule A (M i)) ≠ ⊤ := by
  have htop (m : Ideal A) : m • (⊤ : Submodule A (∀ i, M i)) = ⊤ ↔
      ∀ i, m • (⊤ : Submodule A (M i)) = ⊤ :=
    ⟨fun h i ↦ m.smul_top_eq_top_of_surjective (LinearMap.proj i) (Function.surjective_eval i) h,
      fun h ↦ Submodule.eq_top_iff'.2 fun _ ↦ m.mem_smul_top_pi_iff.2 fun i ↦
        (h i).symm ▸ Submodule.mem_top⟩
  rw [← faithfullyFlat_quotient_tensorProduct_pi_iff, faithfullyFlat_quotient_tensorProduct_iff,
    flat_quotient_tensorProduct_pi_iff]
  simp only [ne_eq, htop, not_forall]

/-- Let `I` be an ideal in the Jacobson radical of `A`. For finitely many `A`-modules `M i` the
product of the reductions `A/I ⊗ M i` is faithfully flat over `A/I` exactly when every reduction is
flat and every maximal ideal `m` of `A` has `m M i ≠ M i` for some `i`. -/
theorem faithfullyFlat_pi_quotient_tensorProduct_iff_of_le_jacobson (hI : I ≤ Ring.jacobson A) :
    FaithfullyFlat (A ⧸ I) (∀ i, (A ⧸ I) ⊗[A] M i) ↔
      (∀ i, Flat (A ⧸ I) ((A ⧸ I) ⊗[A] M i)) ∧
        ∀ m : Ideal A, m.IsMaximal → ∃ i, m • (⊤ : Submodule A (M i)) ≠ ⊤ :=
  faithfullyFlat_pi_quotient_tensorProduct_iff.trans <| and_congr_right fun _ ↦
    forall₂_congr fun m _ ↦ forall_prop_of_true (hI.trans (Ring.jacobson_le_of_isMaximal m))

end Module
