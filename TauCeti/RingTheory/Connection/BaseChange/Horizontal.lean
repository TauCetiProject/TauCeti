/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.Connection.BaseChange.Basic
import TauCeti.RingTheory.Connection.Horizontal
import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Kaehler.BaseChange

/-!
# Horizontal sections under base change

Successive base changes of a Kähler connection identify by a horizontal isomorphism.
An annihilator of the quotient by the span of horizontal sections gives a sufficient
condition for horizontal sections to span after base change.
-/

public section

open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

/-- The canonical identification of two successive scalar extensions preserves the
pulled-back Kähler connection. -/
theorem isHorizontal_cancelBaseChange_symm_kaehler
    {R A S B T C M : Type*}
    [CommRing R] [CommRing A] [CommRing S] [CommRing B] [CommRing T] [CommRing C]
    [Algebra R A] [Algebra R S] [Algebra R B] [Algebra S B] [Algebra A B]
    [IsScalarTower R A B] [IsScalarTower R S B]
    [Algebra S T] [Algebra S C] [Algebra T C] [Algebra B C]
    [IsScalarTower S B C] [IsScalarTower S T C]
    [Algebra R T] [Algebra R C] [Algebra A C]
    [IsScalarTower R A C] [IsScalarTower R T C] [IsScalarTower A B C]
    [AddCommMonoid M] [Module A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) :
    (c.baseChange (KaehlerDifferential.D T C)
      ((KaehlerDifferential.map R T A C).liftBaseChange C)
      (fun a ↦ by simp)).IsHorizontal
      ((c.baseChange (KaehlerDifferential.D S B)
        ((KaehlerDifferential.map R S A B).liftBaseChange B)
        (fun a ↦ by simp)).baseChange (KaehlerDifferential.D T C)
        ((KaehlerDifferential.map S T B C).liftBaseChange C)
        (fun b ↦ by simp))
      (AlgebraTensorModule.cancelBaseChange A B C C M).symm.toLinearMap := by
  let φ := (KaehlerDifferential.map R S A B).liftBaseChange B
  let ψ := (KaehlerDifferential.map S T B C).liftBaseChange C
  have hcomp : ψ ∘ₗ φ.baseChange C ∘ₗ
      (AlgebraTensorModule.cancelBaseChange A B C C Ω[A⁄R]).symm =
      (KaehlerDifferential.map R T A C).liftBaseChange C := by
    apply TauCeti.kaehlerBaseChange_linearMap_ext
    intro a
    simp [φ, ψ, LinearMap.liftBaseChange_tmul, IsScalarTower.algebraMap_apply A B C]
  have he :
      c.baseChange (KaehlerDifferential.D T C)
        ((KaehlerDifferential.map R T A C).liftBaseChange C) (fun a ↦ by simp) =
      c.baseChange (KaehlerDifferential.D T C)
        (ψ ∘ₗ φ.baseChange C ∘ₗ
          (AlgebraTensorModule.cancelBaseChange A B C C Ω[A⁄R]).symm)
        (fun a ↦ by simp [φ, ψ, IsScalarTower.algebraMap_apply A B C]) := by
    apply ModuleConnection.ext_one_tmul
    intro m
    simp only [baseChange_tmul, Derivation.map_one_eq_zero, tmul_zero, add_zero, hcomp]
  rw [he]
  exact c.isHorizontal_cancelBaseChange_symm (KaehlerDifferential.D S B) φ
    (fun a ↦ by simp [φ]) (KaehlerDifferential.D T C) ψ (fun b ↦ by simp [ψ])

/-- Horizontal sections span after scalar extension if a scalar which becomes a unit
carries the original module into the span of its horizontal sections. -/
theorem span_horizontal_eq_top_baseChange_of_isUnit
    {R A S B Ω Ω' M : Type*}
    [CommSemiring R] [CommSemiring A] [Algebra R A]
    [CommSemiring S] [CommSemiring B] [Algebra S B] [Algebra A B]
    [AddCommMonoid Ω] [Module A Ω] [Module R Ω]
    [AddCommMonoid Ω'] [Module B Ω'] [Module S Ω']
    [AddCommMonoid M] [Module A M] {d : Derivation R A Ω}
    (c : ModuleConnection d M) (d' : Derivation S B Ω')
    (φ : B ⊗[A] Ω →ₗ[B] Ω')
    (hφ : ∀ a, φ ((1 : B) ⊗ₜ[A] d a) = d' (algebraMap A B a))
    {s : A} (hu : IsUnit (algebraMap A B s))
    (hs : ∀ m : M, s • m ∈ Submodule.span A {x : M | c x = 0}) :
    Submodule.span B {x : B ⊗[A] M | c.baseChange d' φ hφ x = 0} = ⊤ := by
  let Q := Submodule.span B {x : B ⊗[A] M | c.baseChange d' φ hφ x = 0}
  have hmap : (Submodule.span A {x : M | c x = 0}).baseChange B ≤ Q := by
    rw [Submodule.baseChange_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨m, hm, rfl⟩
    exact Submodule.subset_span (by
      simpa only [Set.mem_ofPred_eq, TensorProduct.mkSemilinear_apply,
        TensorProduct.mk_apply] using
        (c.isSemilinearHorizontal_mkSemilinear d' φ hφ).apply_eq_zero hm)
  refine top_le_iff.mp ?_
  rw [← Submodule.baseChange_top (R := A) (M := M) B]
  apply Submodule.baseChange_le_iff_le_comap.2
  intro m _
  -- The comap tests membership of the image of m under the canonical tensor inclusion.
  change (1 : B) ⊗ₜ[A] m ∈ Q
  have hm : algebraMap A B s • ((1 : B) ⊗ₜ[A] m) ∈ Q := by
    rw [algebraMap_smul B s ((1 : B) ⊗ₜ[A] m), ← TensorProduct.tmul_smul]
    exact hmap (Submodule.tmul_mem_baseChange_of_mem 1 (hs m))
  exact (Submodule.smul_mem_iff_of_isUnit Q hu).mp hm

end TauCeti.ModuleConnection
