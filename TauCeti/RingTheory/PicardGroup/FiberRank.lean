/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.LocalProperties.Invertible
import TauCeti.LinearAlgebra.TensorProduct.Cyclic
import TauCeti.RingTheory.Finiteness.Nakayama.Basic

/-!
# Invertibility from one-dimensional fibres

A finite module `M` over a commutative ring `R` all of whose fibres have dimension at most one is
locally cyclic, but need not be invertible: `R ⧸ I` is an example. The obstruction is the
annihilator. If the annihilator of `M` dies in an `R`-algebra `A` and the fibres of `A ⊗[R] M` at
the maximal ideals of `A` have dimension at most one, then `A ⊗[R] M` is invertible over `A`. In
particular a faithful finite module with fibres of dimension at most one is invertible. The
annihilator of `M` dies in `A` for instance when `A` acts faithfully on the module of `R`-linear
maps `M → A` (`Module.annihilator_le_ker_algebraMap`).

No flatness is assumed, and `A` may have nilpotents. This is what turns a condition on fibres,
together with the vanishing of an ideal, into a statement about line bundles over a nonreduced base.

## Main results

* `Module.Invertible.tensorProduct_of_annihilator_le_ker`: invertibility of `A ⊗[R] M`.
* `Module.Invertible.of_faithfulSMul_of_finrank_residueField_le_one`: the case `A = R`.
-/

public section

open TensorProduct

namespace Module.Invertible

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Invertibility from one-dimensional fibres.** Let `M` be a finite `R`-module whose annihilator
dies in the `R`-algebra `A`. If the fibres of `A ⊗[R] M` at the maximal ideals of `A` have
dimension at most one, then `A ⊗[R] M` is an invertible `A`-module. -/
theorem tensorProduct_of_annihilator_le_ker {A : Type*} [CommRing A] [Algebra R A]
    [Module.Finite R M] (hM : annihilator R M ≤ RingHom.ker (algebraMap R A))
    (h : ∀ (m : Ideal A) [m.IsMaximal],
      finrank m.ResidueField (m.ResidueField ⊗[R] M) ≤ 1) :
    Module.Invertible A (A ⊗[R] M) := by
  refine .of_localized_maximal fun m _ ↦ ?_
  let C := Localization.AtPrime m
  obtain ⟨v, r, hr, hv⟩ := exists_smul_mem_span_range_of_finrank_le (R := R) (h m)
  have hrC : IsUnit (algebraMap R C r) := by
    rw [IsScalarTower.algebraMap_apply R A C, IsLocalization.AtPrime.isUnit_to_map_iff C m]
    rwa [IsScalarTower.algebraMap_apply R A, ne_eq, Ideal.algebraMap_residueField_eq_zero] at hr
  have hMC : annihilator R M ≤ RingHom.ker (algebraMap R C) := by
    rw [IsScalarTower.algebraMap_eq R A C]
    exact hM.trans fun _ hx ↦ by simp [RingHom.mem_ker.1 hx]
  obtain ⟨e, -⟩ := exists_linearEquiv_tmul_eq_one_of_smul_mem_span_singleton hMC (v := v 0) hrC
    (by simpa [Set.range_unique] using hv)
  exact .congr ((LocalizedModule.equivTensorProduct m.primeCompl (A ⊗[R] M)) ≪≫ₗ
    AlgebraTensorModule.cancelBaseChange R A C C M ≪≫ₗ e).symm

/-- A faithful finite module whose fibres at the maximal ideals have dimension at most one is
invertible. -/
theorem of_faithfulSMul_of_finrank_residueField_le_one [Module.Finite R M] [FaithfulSMul R M]
    (h : ∀ (m : Ideal R) [m.IsMaximal],
      finrank m.ResidueField (m.ResidueField ⊗[R] M) ≤ 1) :
    Module.Invertible R M :=
  have := tensorProduct_of_annihilator_le_ker (R := R) (M := M) (A := R)
    (by rw [annihilator_eq_bot.2 inferInstance]; exact bot_le) h
  .congr (TensorProduct.lid R M)

end Module.Invertible
