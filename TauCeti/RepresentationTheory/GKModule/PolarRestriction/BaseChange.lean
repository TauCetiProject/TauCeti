/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import TauCeti.RepresentationTheory.GKModule.PolarRestriction.Basic
public import TauCeti.RepresentationTheory.SymmetricAlgebra.BaseChange
import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.BaseChange

/-!
# Polar restrictions under extension of scalars

Let `A` be a commutative `k`-algebra that is free as a `k`-module, for instance a field extension.
If `r`, `π` is a polar restriction for an action of `K` on a Lie algebra `𝔤` over `k`, then the
extensions of scalars of `r` and `π` form a polar restriction for the action of `K` on `A ⊗ 𝔤`. For
a real reductive group this passes from the real Lie algebra, on which the Cartan decomposition
lives, to the complexified pair `(𝔤, K)`.

## Main statements

* `Representation.IsPolarRestriction.baseChange`: the extension of scalars of a polar restriction.
-/

public section

open TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace Representation

variable {k 𝔤 K : Type*} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} {Q : Type*} [AddCommGroup Q] [Module k Q]
  {r : 𝔤 →ₗ[k] Q} {π : 𝔤 →ₗ[k] 𝔤} (A : Type*) [CommRing A] [Algebra k A]

/-- The extension of scalars of an invariant element is invariant. -/
theorem scalarTensorBialgEquiv_one_tmul_mem_symmetricAlgebraAdjointInvariants
    {p : SymmetricAlgebra k 𝔤} (hp : p ∈ Ad.symmetricAlgebraAdjointInvariants) :
    SymmetricAlgebra.scalarTensorBialgEquiv (k := k) (K := A) (1 ⊗ₜ p) ∈
      (Ad.baseChange A).symmetricAlgebraAdjointInvariants := by
  refine mem_symmetricAlgebraAdjointInvariants.2 ⟨?_, mem_lieInvariants.2 fun x ↦ ?_⟩
  · simpa using Ad.scalarTensorBialgEquiv_lTensor_val_mem_symmetricAlgebraInvariants (S := A)
      (1 ⊗ₜ ⟨p, (mem_symmetricAlgebraAdjointInvariants.1 hp).1⟩)
  · induction x with
    | tmul a y =>
      rw [lieModuleDerivation_scalarTensorBialgEquiv_tmul,
        mem_lieInvariants.1 (mem_symmetricAlgebraAdjointInvariants.1 hp).2, TensorProduct.tmul_zero,
        map_zero]
    | add x y hx hy => rw [map_add, add_apply, hx, hy, add_zero]

/-- **Extension of scalars of a polar restriction.** If `r`, `π` is a polar restriction for the
action `Ad` of `K` on `𝔤`, then the extensions of scalars of `r` and `π` to a commutative algebra
`A` that is free as a `k`-module, for instance a field extension, form a polar restriction for the
action of `K` on `A ⊗ 𝔤`. -/
theorem IsPolarRestriction.baseChange [Module.Free k A] (h : IsPolarRestriction Ad r π) :
    IsPolarRestriction (Ad.baseChange A) (r.baseChange A) (π.baseChange A) := by
  let c := Module.Free.chooseBasis k A
  refine ⟨⟨fun x ↦ ?_⟩, fun p hp ↦ ?_⟩
  · induction x using SymmetricAlgebra.induction with
    | algebraMap a => exact (isIntegral_algebraMap (R := A)).tower_top
    | add x y hx hy => exact hx.add hy
    | mul x y hx hy => exact hx.mul hy
    | ι x =>
      induction x with
      | add x y hx hy => rw [map_add]; exact hx.add hy
      | tmul a q =>
        -- `ι (1 ⊗ q)` is the image of the integral element `ι q` of `S(Q)`.
        let ψ : SymmetricAlgebra k Q →+* SymmetricAlgebra A (A ⊗[k] Q) :=
          (SymmetricAlgebra.scalarTensorBialgEquiv (k := k) (K := A)
            (M := Q)).toAlgEquiv.toAlgHom.toRingHom.comp
            (Algebra.TensorProduct.includeRight : _ →ₐ[k] A ⊗[k] SymmetricAlgebra k Q).toRingHom
        have hψ (x) :
            ψ x = SymmetricAlgebra.scalarTensorBialgEquiv (k := k) (K := A) (1 ⊗ₜ x) := by
          simp [ψ]
        have hJ (x : Ad.symmetricAlgebraAdjointInvariants.map (SymmetricAlgebra.map k r)) :
            ψ x ∈ (Ad.baseChange A).symmetricAlgebraAdjointInvariants.map
              (SymmetricAlgebra.map A (r.baseChange A)) := by
          obtain ⟨_, p, hp, rfl⟩ := x
          exact ⟨_, scalarTensorBialgEquiv_one_tmul_mem_symmetricAlgebraAdjointInvariants A hp,
            LinearMap.map_baseChange_scalarTensorBialgEquiv_tmul r 1 p⟩
        have h1 := (h.isIntegral.isIntegral (SymmetricAlgebra.ι k Q q)).map_of_comp_eq
          ((ψ.comp (algebraMap _ _)).codRestrict _ hJ) ψ
          (RingHom.ext fun _ ↦ rfl) -- Both sides are `ψ` on the image of the invariants.
        have ha : a ⊗ₜ[k] q = a • (1 : A) ⊗ₜ[k] q := by simp [TensorProduct.smul_tmul']
        rw [hψ, SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι] at h1
        rw [ha, map_smul]
        exact h1.smul a
  · -- Every element of `S(A ⊗ 𝔤)` is a combination of a basis of `A` with coefficients in `S(𝔤)`.
    obtain ⟨z, rfl⟩ :=
      EquivLike.surjective (SymmetricAlgebra.scalarTensorBialgEquiv (k := k) (K := A)) p
    obtain ⟨q, rfl⟩ := TensorProduct.eq_repr_basis_left c z
    have hq (i) : SymmetricAlgebra.map k π (q i) = 0 := by
      refine h.map_eq_zero _ fun g ↦ ?_
      have hg := hp g
      simp only [symmetricAlgebra_apply, baseChange_apply, Finsupp.sum, map_sum,
        LinearMap.map_baseChange_scalarTensorBialgEquiv_tmul] at hg
      rw [← map_sum, EmbeddingLike.map_eq_zero_iff] at hg
      have h0 := TensorProduct.sum_tmul_basis_left_eq_zero c
        (q.mapRange (fun x ↦ SymmetricAlgebra.map k r (SymmetricAlgebra.map k (Ad g) x)) (by simp))
        (by rw [Finsupp.sum_mapRange_index (by simp)]; exact hg)
      simpa using DFunLike.congr_fun h0 i
    simp [Finsupp.sum, hq]

end Representation
