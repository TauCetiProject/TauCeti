/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Flat.CompletelyFlat
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.RingTheory.Flat.CompletelyFlat.Torsion

/-!
# Complete faithful flatness modulo ideals containing a power

Let `I` and `J` be ideals of `A` with `I ^ n ≤ J`. Every module killed by `J` is `I`-power
torsion, so `I`-complete flatness implies `J`-complete flatness. Faithfulness passes to the
reduction modulo `J` because each residue field of `A/J` is an `A/I`-module.
-/

public section

open TensorProduct

universe u

namespace TauCeti.DerivedDeRham

variable {A : Type u} [CommRing A] {I J : Ideal A} {M : ModuleCat.{u} A} {n : ℕ}

/-- An `I`-completely flat module is `J`-completely flat if `J` contains a power of `I`. -/
theorem IsCompletelyFlatModule.of_pow_le (h : IsCompletelyFlatModule A I M) (hle : I ^ n ≤ J) :
    IsCompletelyFlatModule A J M := by
  refine isCompletelyFlatModule_iff_forall_isTorsionBySet.2 fun N hN ↦
    (isCompletelyFlatModule_iff_forall_primaryComponent_eq_top.1 h) N ?_
  exact I.primaryComponent_eq_top_of_le_annihilator
    (hle.trans ((Module.isTorsionBySet_iff_subset_annihilator _ _).1 hN))

/-- An `I`-completely faithfully flat module is `J`-completely faithfully flat if `J`
contains a power of `I`. -/
theorem IsCompletelyFaithfullyFlatModule.of_pow_le (h : IsCompletelyFaithfullyFlatModule A I M)
    (hle : I ^ n ≤ J) : IsCompletelyFaithfullyFlatModule A J M := by
  obtain ⟨hflat, hfaithful⟩ := isCompletelyFaithfullyFlatModule_iff.1 h
  have hflatJ := hflat.of_pow_le hle
  have := (isCompletelyFlatModule_iff.1 hflatJ).2
  refine isCompletelyFaithfullyFlatModule_iff.2 ⟨hflatJ, ⟨?_⟩⟩
  intro m hm he
  have hI : I ≤ m.comap (Ideal.Quotient.mk J) :=
    Ideal.IsPrime.le_of_pow_le (hle.trans <| Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _))
  let k := (A ⧸ J) ⧸ m
  have hk : Module.IsTorsionBySet A k I := by
    intro x a
    have ha : Ideal.Quotient.mk J a.val ∈ m := hI a.property
    -- Both quotient actions are multiplication by the corresponding residue class.
    change Ideal.Quotient.mk m (Ideal.Quotient.mk J a.val) * x = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul]
  let := hk.module
  have := hk.isScalarTower (S := A)
  -- Both reductions have the same fibre over k, namely k ⊗[A] M.
  have := (AlgebraTensorModule.cancelBaseChange A (A ⧸ I) (A ⧸ I) k M).toEquiv.symm.nontrivial
  have := (AlgebraTensorModule.cancelBaseChange A (A ⧸ J) (A ⧸ J) k M).toEquiv.nontrivial
  have := (quotTensorEquivQuotSMul ((A ⧸ J) ⊗[A] M) m).toEquiv.symm.nontrivial
  rw [← Submodule.Quotient.subsingleton_iff] at he
  exact not_subsingleton _ he

end TauCeti.DerivedDeRham
