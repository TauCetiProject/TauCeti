/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Eigenspace
public import TauCeti.RingTheory.TotallySplit

/-!
# Embedding eigenspaces over a splitting field

Suppose a commutative algebra `A` over `K` becomes a finite product over a splitting field
`Ω`. For any `Ω`-algebra `T`, a module over `T ⊗[K] A` is the internal direct sum of the joint
eigenspaces indexed by the `K`-algebra maps `φ : A →ₐ[K] Ω`. The summand at `φ` consists of
vectors on which `1 ⊗ a` acts by the image of `φ a` in `T`. This applies in particular to
finite separable extensions, and to finite étale algebras over a separably closed extension.

The decomposition is induced by the coordinate idempotents of the split algebra. This gives
the embedding components of a scalar-extended module along with their projections.
The coordinate idempotents themselves are compatible with scalar maps and automorphisms
by `TauCeti.Algebra.IsFiniteSplit.map_tensorProductEquivPiBaseChange_symm_single_one`.

## Main results

* `AlgHom.mem_jointEigenspace_liftEquivRight_iff` tests eigenspace membership on the original
  algebra.
* `LinearMap.map_mem_jointEigenspace_liftEquivRight` transports embedding eigenspaces under
  semilinear maps.
* `TauCeti.Algebra.IsFiniteSplit.jointEigenspace_liftEquivRight_eq_smul_top` computes the
  summand cut out by a coordinate idempotent.
* `TauCeti.Algebra.IsFiniteSplit.isInternal_jointEigenspace_liftEquivRight` gives the internal
  direct sum.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  Invent. Math. 221 (2020), §2.1, proof of Lemma 2.1.
-/

public section

open scoped TensorProduct DirectSum Pointwise
open Algebra.TensorProduct

namespace AlgHom

variable {K A T M : Type*} [CommSemiring K] [CommSemiring A] [CommRing T]
  [Algebra K A] [Algebra K T] [AddCommMonoid M] [Module T M] [Module (T ⊗[K] A) M]
  [IsScalarTower T (T ⊗[K] A) M]

/-- For an augmentation of the tensor algebra induced by `ψ : A →ₐ[K] T`, it suffices to test
the joint eigenvector condition on `1 ⊗ a` for `a : A`. -/
theorem mem_jointEigenspace_liftEquivRight_iff (ψ : A →ₐ[K] T) {x : M} :
    x ∈ (liftEquivRight K T A T ψ).jointEigenspace T M ↔
      ∀ a : A, (1 ⊗ₜ[K] a : T ⊗[K] A) • x = ψ a • x := by
  rw [mem_jointEigenspace]
  refine ⟨fun h a ↦ ?_, fun h t ↦ ?_⟩
  · simpa [liftEquivRight_apply] using h (1 ⊗ₜ[K] a)
  · induction t using TensorProduct.inductionOn with
    | tmul t a =>
      rw [liftEquivRight_apply, lift_tmul, Algebra.ofId_apply]
      calc
        (t ⊗ₜ[K] a) • x = t • ((1 ⊗ₜ[K] a : T ⊗[K] A) • x) := by
          rw [← algebraMap_smul (T ⊗[K] A) t, ← mul_smul, algebraMap_apply, tmul_mul_tmul,
            Algebra.algebraMap_self, RingHom.id_apply, mul_one, one_mul]
        _ = (t * ψ a) • x := by rw [h, mul_smul]
    | add a b ha hb => rw [map_add, add_smul, add_smul, ha, hb]

/-- Under a tensor algebra map induced by a scalar map `f` and an automorphism `σ`, a
semilinear map takes the `ψ`-eigenspace into the `f ∘ ψ ∘ σ⁻¹`-eigenspace. -/
theorem _root_.LinearMap.map_mem_jointEigenspace_liftEquivRight
    {U N : Type*} [CommRing U] [Algebra K U] [AddCommMonoid N] [Module U N]
    [Module (U ⊗[K] A) N] [IsScalarTower U (U ⊗[K] A) N]
    (f : T →ₐ[K] U) (σ : A ≃ₐ[K] A)
    (g : M →ₛₗ[(Algebra.TensorProduct.map f σ.toAlgHom).toRingHom] N)
    {ψ : A →ₐ[K] T} {x : M}
    (hx : x ∈ (liftEquivRight K T A T ψ).jointEigenspace T M) :
    g x ∈ (liftEquivRight K U A U ((f.comp ψ).comp σ.symm.toAlgHom)).jointEigenspace U N := by
  rw [mem_jointEigenspace_liftEquivRight_iff] at hx ⊢
  intro a
  have hscalar (t : T) : Algebra.TensorProduct.map f σ.toAlgHom
      (algebraMap T (T ⊗[K] A) t) = algebraMap U (U ⊗[K] A) (f t) := by
    simp [algebraMap_apply]
  have h := congrArg g (hx (σ.symm a))
  rw [← algebraMap_smul (T ⊗[K] A) (ψ (σ.symm a)), g.map_smulₛₗ, g.map_smulₛₗ] at h
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hscalar, algebraMap_smul,
    map_tmul, map_one, AlgEquiv.toAlgHom_apply, AlgEquiv.apply_symm_apply,
    AlgHom.comp_apply] using h

end AlgHom

namespace TauCeti.Algebra.IsFiniteSplit

variable {K Ω A T : Type*} [CommRing K] [Field Ω] [CommRing A] [CommRing T]
  [Algebra K Ω] [Algebra K A] [Algebra K T] [Algebra Ω T] [IsScalarTower K Ω T]
  [_root_.Algebra.IsFiniteSplit Ω (Ω ⊗[K] A)]

variable {M : Type*} [AddCommMonoid M] [Module T M] [Module (T ⊗[K] A) M]
  [IsScalarTower T (T ⊗[K] A) M]

/-- The embedding eigenspace over `T` is the image of the corresponding coordinate idempotent
of `T ⊗[K] A`. -/
theorem jointEigenspace_liftEquivRight_eq_smul_top [DecidableEq (A →ₐ[K] Ω)]
    (φ : A →ₐ[K] Ω) :
    (liftEquivRight K T A T ((IsScalarTower.toAlgHom K Ω T).comp φ)).jointEigenspace T M =
      (tensorProductEquivPiBaseChange K Ω A T).symm (Pi.single φ 1) •
        (⊤ : Submodule T M) := by
  rw [← evalAlgHom_comp_tensorProductEquivPiBaseChange]
  exact (tensorProductEquivPiBaseChange K Ω A T).jointEigenspace_evalAlgHom_comp_eq_smul_top φ

/-- An arbitrary module over `T ⊗[K] A` decomposes into the embedding eigenspaces indexed by
the geometric points of `A` in its splitting field `Ω`. -/
theorem isInternal_jointEigenspace_liftEquivRight [DecidableEq (A →ₐ[K] Ω)] :
    DirectSum.IsInternal (fun φ : A →ₐ[K] Ω ↦
      (liftEquivRight K T A T ((IsScalarTower.toAlgHom K Ω T).comp φ)).jointEigenspace T M) := by
  classical
  let e := liftEquivRight K Ω A Ω
  have := Finite.of_injective e e.injective
  simp_rw [← evalAlgHom_comp_tensorProductEquivPiBaseChange]
  exact (tensorProductEquivPiBaseChange K Ω A T).isInternal_jointEigenspace_evalAlgHom_comp

end TauCeti.Algebra.IsFiniteSplit
