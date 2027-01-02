/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.BaseChange
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.Projection.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Torsion

/-!
# Scalar extension of smooth invariants at invertible pro-order

For a compact group `K` of invertible pro-order in `A`, taking `K`-fixed vectors in a smooth
representation commutes with extension to any commutative `A`-algebra `B`. In particular this
identifies the fixed vectors after specialization along a quotient of the coefficient ring.
The comparison is the base change of the inclusion of the invariant submodule, and its inverse
is induced by `Representation.smoothAverage` with its codomain restricted to the invariants. Both
come from `LinearMap.IsProj.baseChangeEquiv`. In the other direction, the averaging projector does
not change under restriction of scalars
(`Representation.smoothAverage_restrictScalars_apply`).

If the pro-order of `K` is only invertible in `B`, averaging after scalar extension still gives a
map `Representation.coinvariantsAverage` from the coinvariants over `A` to the invariants in
`B ⊗[A] V`. For `A = ℤ` and `B` a field of characteristic zero, its kernel is the torsion of the
integral coinvariants (`Representation.coinvariantsAverage_eq_zero_iff`). It follows that
taking coinvariants of integral smooth representations preserves injections up to torsion
(`Representation.IntertwiningMap.isOfFinAddOrder_of_coinvariantsMap_eq_zero`).
-/

public section

open TensorProduct

namespace Representation

variable {A B K V : Type*} [CommRing A] [CommRing B] [Algebra A B] [Group K]
  [TopologicalSpace K] [SeparatelyContinuousMul K] [CompactSpace K] [AddCommGroup V] [Module A V]
  (σ : Representation A K V) [IsSmooth σ] (hK : TauCeti.HasUnitProOrder A K)

/-- The averaging projector of a representation over `B` is also the averaging projector of the
representation over `A` obtained by restriction of scalars. -/
theorem smoothAverage_restrictScalars_apply {W : Type*} [AddCommGroup W] [Module A W] [Module B W]
    [IsScalarTower A B W] (τ : Representation B K W) [IsSmooth τ]
    (hKB : TauCeti.HasUnitProOrder B K) (w : W) :
    (τ.restrictScalars A).smoothAverage hK w = τ.smoothAverage hKB w := by
  -- `e_B` is constant on orbits, so `e_B (e_A w) = e_B w`; and `e_A w` is invariant.
  have h := (τ.restrictScalars A).map_smoothAverage_of_forall_apply_eq hK
    ((τ.smoothAverage hKB).restrictScalars A) (v := w) (by simp)
  rw [← LinearMap.restrictScalars_apply A (τ.smoothAverage hKB) w, ← h,
    LinearMap.restrictScalars_apply]
  refine (τ.smoothAverage_apply_of_mem_invariants hKB fun k ↦ ?_).symm
  exact (τ.restrictScalars_apply A k _).symm.trans
    ((τ.restrictScalars A).apply_smoothAverage_apply hK k w)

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
      (σ.baseChange B).smoothAverage hB (1 ⊗ₜ[A] v) := by
  rw [coinvariantsAverage, Coinvariants.lift_mk, LinearMap.comp_apply, TensorProduct.mk_apply,
    LinearMap.restrictScalars_apply]

/-- The averages of coinvariants are invariant. -/
theorem coinvariantsAverage_mem_invariants (c : Coinvariants σ) :
    σ.coinvariantsAverage hB c ∈ (σ.baseChange B).invariants := by
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective σ c
  rw [coinvariantsAverage_mk]
  exact (σ.baseChange B).smoothAverage_apply_mem_invariants hB _

/-- An identity `a ⊗ c = a' ⊗ c'` in the extension `B ⊗[A] V_K` of the coinvariants gives the same
identity `a • e(c) = a' • e(c')` between the averages in `B ⊗[A] V`. -/
theorem smul_coinvariantsAverage_eq_of_tmul_eq {a a' : B} {c c' : Coinvariants σ}
    (h : a ⊗ₜ[A] c = a' ⊗ₜ[A] c') :
    a • σ.coinvariantsAverage hB c = a' • σ.coinvariantsAverage hB c' := by
  simpa only [LinearMap.liftBaseChange_tmul] using
    congrArg ((σ.coinvariantsAverage hB).liftBaseChange B) h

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
  rw [← TauCeti.one_tmul_eq_zero_iff_isOfFinAddOrder (A := F)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective σ c
    -- The class of `1 ⊗ v` does not change on averaging, since it is constant on the orbit.
    have hmk := (σ.baseChange F).map_smoothAverage_of_forall_apply_eq hF
      ((Coinvariants.mk σ).baseChange F) (v := 1 ⊗ₜ[ℤ] v) fun k ↦ by
        rw [baseChange_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
          LinearMap.baseChange_tmul, Coinvariants.mk_self_apply]
    rwa [← coinvariantsAverage_mk, h, map_zero, LinearMap.baseChange_tmul, eq_comm] at hmk
  · rw [← one_smul F (σ.coinvariantsAverage hF c), ← LinearMap.liftBaseChange_tmul]
    -- `h` uses the `ℤ`-action underlying the additive group of coinvariants, which is by definition
    -- the one descended from `V`.
    exact (congrArg _ h).trans (map_zero _)

/-- **Coinvariants preserve injections modulo torsion.** Let `f : V → W` be an injective map of
integral representations of a compact group `K`, with `W` smooth. Then the kernel of `V_K → W_K` is
torsion. It can be nonzero: for the action of `ℤ/2` on `W = ℤ ⊕ ℤ` which exchanges the coordinates
and the antidiagonal `V`, all of `V_K = ℤ/2` maps to zero. -/
theorem IntertwiningMap.isOfFinAddOrder_of_coinvariantsMap_eq_zero {K V W : Type*} [Group K]
    [TopologicalSpace K] [SeparatelyContinuousMul K] [CompactSpace K] [AddCommGroup V]
    [AddCommGroup W] {σ : Representation ℤ K V} {ρ : Representation ℤ K W} [IsSmooth ρ]
    (f : σ.IntertwiningMap ρ) (hf : Function.Injective f) {c : Coinvariants σ}
    (hc : Coinvariants.map σ ρ f c = 0) : IsOfFinAddOrder c := by
  have : IsSmooth σ := .of_injective f hf
  have hK := TauCeti.hasUnitProOrder_of_algebra (A := ℚ) (U := K) ℚ
  have hinj : Function.Injective (f.toLinearMap.baseChange ℚ) :=
    Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf
  have h := σ.coinvariantsAverage_map hK (ρ := ρ) f c
  rwa [hc, map_zero, eq_comm, map_eq_zero_iff _ hinj, coinvariantsAverage_eq_zero_iff] at h

end Representation
