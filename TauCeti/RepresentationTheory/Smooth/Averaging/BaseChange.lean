/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.BaseChange
import TauCeti.LinearAlgebra.Projection.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Torsion

/-!
# Scalar extension of smooth invariants at invertible pro-order

For a compact group `K` of invertible pro-order in `A`, taking `K`-fixed vectors in a smooth
representation commutes with extension to any commutative `A`-algebra `B`. In particular this
identifies the fixed vectors after specialization along a quotient of the coefficient ring.
The comparison is the base change of the inclusion of the invariant submodule, and its inverse
is induced by `Representation.smoothAverage` with its codomain restricted to the invariants. Both
come from `LinearMap.IsProj.baseChangeEquiv`.

If the pro-order of `K` is only invertible in `B`, averaging after scalar extension still gives a
map `Representation.coinvariantsAverage` from the coinvariants over `A` to the invariants in
`B ⊗[A] V`. For `A = ℤ` and `B` a field of characteristic zero, its kernel is the torsion of the
integral coinvariants (`Representation.coinvariantsAverage_eq_zero_iff`).
-/

public section

open TensorProduct

namespace Representation

variable {A B K V : Type*} [CommRing A] [CommRing B] [Algebra A B] [Group K]
  [TopologicalSpace K] [SeparatelyContinuousMul K] [CompactSpace K] [AddCommGroup V] [Module A V]
  (σ : Representation A K V) [IsSmooth σ] (hK : TauCeti.HasUnitProOrder A K)

/-- Extending scalars on the averaging projector gives the averaging projector for the
base-changed representation. -/
theorem smoothAverage_baseChange :
    (σ.smoothAverage hK).baseChange B =
      (σ.baseChange B).smoothAverage (hK.map (algebraMap A B)) := by
  apply AlgebraTensorModule.ext
  intro b v
  let avg := (σ.baseChange B).smoothAverage (hK.map (algebraMap A B))
  let f := (avg.restrictScalars A) ∘ₗ TensorProduct.mk A B V b
  have hf (k : K) : f (σ k v) = f v := by
    simpa only [f, avg, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      TensorProduct.mk_apply, baseChange_apply, LinearMap.baseChange_tmul] using
      (σ.baseChange B).smoothAverage_apply_apply (hK.map (algebraMap A B)) k (b ⊗ₜ[A] v)
  have havg := σ.map_smoothAverage_of_forall_apply_eq hK f hf
  simp only [f, avg, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    TensorProduct.mk_apply] at havg
  rw [LinearMap.baseChange_tmul, ← havg]
  exact ((σ.baseChange B).smoothAverage_apply_of_mem_invariants (hK.map (algebraMap A B))
    (mem_invariants _ _ |>.2 fun k ↦ by
      simp only [baseChange_apply, LinearMap.baseChange_tmul, apply_smoothAverage_apply])).symm

/-- For a compact group of invertible pro-order, scalar extension of the invariant submodule is
canonically equivalent to the invariants of the base-changed representation. -/
noncomputable def invariantsBaseChangeEquivOfHasUnitProOrder :
    B ⊗[A] σ.invariants ≃ₗ[B] (σ.baseChange B).invariants :=
  (σ.isProj_smoothAverage hK).baseChangeEquiv <| by
    rw [σ.smoothAverage_baseChange hK]
    exact (σ.baseChange B).isProj_smoothAverage (hK.map (algebraMap A B))

/-- The equivalence on invariants is the canonical comparison map. -/
@[simp] theorem toLinearMap_invariantsBaseChangeEquivOfHasUnitProOrder :
    (σ.invariantsBaseChangeEquivOfHasUnitProOrder (B := B) hK).toLinearMap =
      σ.invariantsBaseChangeMap :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [LinearEquiv.coe_toLinearMap, invariantsBaseChangeEquivOfHasUnitProOrder,
      LinearMap.IsProj.coe_baseChangeEquiv_apply, LinearMap.baseChange_eq_lTensor,
      coe_invariantsBaseChangeMap]

/-- On a pure tensor the comparison takes the invariant vector to the same vector in the
ambient tensor product. -/
theorem coe_invariantsBaseChangeEquivOfHasUnitProOrder_tmul (b : B) (v : σ.invariants) :
    (σ.invariantsBaseChangeEquivOfHasUnitProOrder hK (b ⊗ₜ[A] v) : B ⊗[A] V) =
      b ⊗ₜ[A] (v : V) := by
  rw [← LinearEquiv.coe_toLinearMap, toLinearMap_invariantsBaseChangeEquivOfHasUnitProOrder,
    coe_invariantsBaseChangeMap_tmul]

/-- In the ambient tensor product, the comparison acts by tensoring the inclusion of invariants. -/
@[simp] theorem coe_invariantsBaseChangeEquivOfHasUnitProOrder (x : B ⊗[A] σ.invariants) :
    (σ.invariantsBaseChangeEquivOfHasUnitProOrder hK x : B ⊗[A] V) =
      σ.invariants.subtype.lTensor B x := by
  rw [← LinearEquiv.coe_toLinearMap, toLinearMap_invariantsBaseChangeEquivOfHasUnitProOrder,
    coe_invariantsBaseChangeMap]

/-- The inverse comparison acts by scalar extension of averaging into the invariant submodule. -/
theorem invariantsBaseChangeEquivOfHasUnitProOrder_symm_apply (x : (σ.baseChange B).invariants) :
    (σ.invariantsBaseChangeEquivOfHasUnitProOrder hK).symm x =
      (σ.isProj_smoothAverage hK).codRestrict.baseChange B (x : B ⊗[A] V) :=
  LinearMap.IsProj.baseChangeEquiv_symm_apply ..

include hK in
/-- Taking invariants under a compact group of invertible pro-order commutes with arbitrary
extension of the coefficient ring. -/
theorem invariantsBaseChangeMap_bijective_of_hasUnitProOrder :
    Function.Bijective (σ.invariantsBaseChangeMap (A := B)) := by
  rw [← σ.toLinearMap_invariantsBaseChangeEquivOfHasUnitProOrder hK, LinearEquiv.coe_toLinearMap]
  exact (σ.invariantsBaseChangeEquivOfHasUnitProOrder hK).bijective

/-! ### Averaging coinvariants after scalar extension -/

section Coinvariants

variable (hB : TauCeti.HasUnitProOrder B K)

/-- **Averaging coinvariants after extension of scalars.** If the pro-order of `K` is invertible in
the `A`-algebra `B`, but not necessarily in `A`, the average of `1 ⊗ v` in `B ⊗[A] V` depends only
on the class of `v` in the coinvariants `V_K`. For `A = ℤ` and `B = ℚ` this is rational averaging
of integral coinvariants, which forgets exactly their torsion
(`Representation.coinvariantsAverage_eq_zero_iff`). -/
noncomputable def coinvariantsAverage : Coinvariants σ →ₗ[A] B ⊗[A] V :=
  Coinvariants.lift σ
    (((σ.baseChange B).smoothAverage hB).restrictScalars A ∘ₗ TensorProduct.mk A B V 1) fun k ↦
      LinearMap.ext fun v ↦ by
        simpa using (σ.baseChange B).smoothAverage_apply_apply hB k (1 ⊗ₜ[A] v)

/-- On the class of `v`, `coinvariantsAverage` is the average of `1 ⊗ v`. -/
@[simp]
theorem coinvariantsAverage_mk (v : V) :
    σ.coinvariantsAverage hB (Coinvariants.mk σ v) =
      (σ.baseChange B).smoothAverage hB (1 ⊗ₜ[A] v) :=
  (rfl)

/-- The averages of coinvariants are invariant. -/
theorem coinvariantsAverage_mem_invariants (c : Coinvariants σ) :
    σ.coinvariantsAverage hB c ∈ (σ.baseChange B).invariants := by
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective σ c
  exact (σ.baseChange B).smoothAverage_apply_mem_invariants hB _

/-- Averaging coinvariants is natural in intertwining maps. -/
theorem coinvariantsAverage_map {W : Type*} [AddCommGroup W] [Module A W]
    {ρ : Representation A K W} [IsSmooth ρ] (f : σ.IntertwiningMap ρ) (c : Coinvariants σ) :
    ρ.coinvariantsAverage hB (Coinvariants.map σ ρ f c) =
      f.toLinearMap.baseChange B (σ.coinvariantsAverage hB c) := by
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective σ c
  simpa only [Coinvariants.map_mk, coinvariantsAverage_mk, ← IntertwiningMap.toLinearMap_baseChange,
    IntertwiningMap.coe_toLinearMap, IntertwiningMap.baseChange_tmul] using
    (IntertwiningMap.map_smoothAverage _ hB (f.baseChange B) (1 ⊗ₜ[A] v)).symm

end Coinvariants

/-- **Averaging integral coinvariants over a field of characteristic zero forgets exactly the
torsion.** -/
theorem coinvariantsAverage_eq_zero_iff {F K V : Type*} [Field F] [CharZero F] [Group K]
    [TopologicalSpace K] [SeparatelyContinuousMul K] [CompactSpace K] [AddCommGroup V]
    (σ : Representation ℤ K V) [IsSmooth σ] (hF : TauCeti.HasUnitProOrder F K)
    {c : Coinvariants σ} : σ.coinvariantsAverage hF c = 0 ↔ IsOfFinAddOrder c := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective σ c
    -- Up to an invertible index, the average of `1 ⊗ v` is `1 ⊗ relNorm v`, and the class of
    -- `relNorm v` is that index times the class of `v`.
    have hH := IsSmooth.isOpen_stabilizer (ρ := σ) v
    have := Fintype.ofFinite (K ⧸ σ.stabilizer v)
    have hv : (1 : F) ⊗ₜ[ℤ] relNorm σ (σ.stabilizer v) v =
        relNorm (σ.baseChange F) (σ.stabilizer v) (1 ⊗ₜ[ℤ] v) := by
      simp [relNorm_apply, TensorProduct.tmul_sum]
    rw [coinvariantsAverage_mk, (σ.baseChange F).smoothAverage_apply_eq_relNorm hF hH
      (stabilizer_le_stabilizer_baseChange_tmul _ v), (hF.isUnit_index hH).ringInverse.smul_eq_zero,
      ← hv, TauCeti.one_tmul_eq_zero_iff_isOfFinAddOrder] at h
    have hmk := (Coinvariants.mk_eq_iff σ).mpr (relNorm_sub_index_nsmul_mem (ρ := σ)
      (H := σ.stabilizer v) v)
    have := (Coinvariants.mk σ).toAddMonoidHom.isOfFinAddOrder h
    rw [LinearMap.toAddMonoidHom_coe, hmk, map_nsmul] at this
    exact this.of_nsmul (Subgroup.FiniteIndex.index_ne_zero)
  · obtain ⟨n, hn, hc⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
    have := congrArg (σ.coinvariantsAverage hF) hc
    rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul F, smul_eq_zero] at this
    exact this.resolve_left (Nat.cast_ne_zero.mpr hn.ne')

end Representation
