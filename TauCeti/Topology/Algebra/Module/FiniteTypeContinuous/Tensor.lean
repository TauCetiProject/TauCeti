/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Topology.Algebra.Module.FiniteTypeContinuous.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Algebra.Module.AutomaticContinuity
import TauCeti.Topology.Algebra.Module.Submodule

/-!
# Finite-type continuous functions as a tensor product

Let `R` be a noetherian profinite ring, for instance `ℤ_ℓ`, and let `S` be a topological space. A
function from `S` to an `R`-module `M` is finite-type continuous when it takes values in a finitely
generated submodule and is continuous for the module topology of that submodule
(`TauCeti.FiniteTypeContinuous`). This file shows that these functions form the tensor product
`M ⊗[R] C(S, R)`: the module of continuous functions to `R`, with coefficients extended to `M`
without any topology on `M`.

Both halves of the comparison use that a continuous function to a finitely generated Hausdorff
`R`-module has continuous coordinates (`TauCeti.exists_continuousMap_sum_smul_eq`). For
surjectivity, this is applied to a finitely generated submodule that contains the values of the
function. For injectivity, it is applied to the module of relations between finitely many elements
of `M`.

## Main definitions

* `TauCeti.tensorEquivFiniteTypeContinuous`: the linear equivalence from `M ⊗[R] C(S, R)` to the
  finite-type continuous functions `S → M`.
* `TauCeti.tensorAlgEquivFiniteTypeContinuous`: for an `R`-algebra `A`, the same map as an algebra
  equivalence.

## Main results

* `TauCeti.finiteTypeContinuous_iff_exists_sum_smul`: the finite-type continuous functions are the
  finite sums `s ↦ ∑ i, c i s • m i` with `c i` continuous.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (R S : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace S]

section Module

variable (M : Type*) [AddCommGroup M] [Module R M]

/-- The linear map `M ⊗[R] C(S, R) → (S → M)` that sends `m ⊗ c` to `s ↦ c s • m`, with values in
the finite-type continuous functions. -/
noncomputable def tensorToFiniteTypeContinuous :
    M ⊗[R] C(S, R) →ₗ[R] finiteTypeContinuousSubmodule R S M :=
  (TensorProduct.piScalarRightHom R R M S ∘ₗ
    (FunLike.coeLinearMap R C(S, R)).lTensor M).codRestrict _ fun x ↦ by
      induction x with
      | add x y hx hy => simpa only [map_add] using add_mem hx hy
      | tmul m c =>
        simpa using FiniteTypeContinuous.of_continuous c.continuous (.toSpanSingleton R M m)

variable {R S M}

/-- The function defined by a pure tensor. -/
@[simp]
theorem tensorToFiniteTypeContinuous_tmul_apply (m : M) (c : C(S, R)) (s : S) :
    (tensorToFiniteTypeContinuous R S M (m ⊗ₜ c) : S → M) s = c s • m := by
  simp [tensorToFiniteTypeContinuous]

variable [CompactSpace R] [TotallyDisconnectedSpace R] [IsNoetherianRing R]

/-- Over a noetherian profinite ring, an element of `M ⊗[R] C(S, R)` is determined by the function
that it defines. -/
theorem tensorToFiniteTypeContinuous_injective :
    Function.Injective (tensorToFiniteTypeContinuous R S M) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨t, rfl⟩ := TensorProduct.exists_finset x
  rw [← Finset.sum_coe_sort] at hx ⊢
  -- The coefficients define a continuous function to the module `K` of relations between the `m i`.
  let K := LinearMap.ker (Fintype.linearCombination R fun i : t ↦ i.val.1)
  have hc (s : S) : (fun i : t ↦ i.val.2 s) ∈ K := by
    simpa [K, Fintype.linearCombination_apply] using congr_fun (congrArg Subtype.val hx) s
  obtain ⟨k, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := K)
  obtain ⟨d, hd⟩ := exists_continuousMap_sum_smul_eq hv ⟨fun s ↦ ⟨_, hc s⟩, by fun_prop⟩
  -- So `∑ i, m i ⊗ c i` is a combination of relations between the `m i`.
  have h (i : t) : i.val.2 = ∑ j, (v j : t → R) i • d j := by
    ext s
    simpa [mul_comm] using (congr_fun (congrArg Subtype.val (hd s)) i).symm
  simp_rw [h, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul]
  rw [Finset.sum_comm]
  simp_rw [← TensorProduct.sum_tmul]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Fintype.linearCombination_apply, LinearMap.mem_ker.1 (v j).property,
    TensorProduct.zero_tmul]

/-- Over a noetherian profinite ring, the finite-type continuous functions are the finite linear
combinations of elements of the module with continuous coefficients. -/
theorem finiteTypeContinuous_iff_exists_sum_smul {f : S → M} : FiniteTypeContinuous R f ↔
    ∃ (n : ℕ) (m : Fin n → M) (c : Fin n → C(S, R)), ∀ s, f s = ∑ i, c i s • m i := by
  constructor
  · intro hf
    obtain ⟨N, h, hN, hg⟩ := finiteTypeContinuous_iff.1 hf
    let _ : TopologicalSpace N := moduleTopology R N
    have := ModuleTopology.continuousAdd R N
    have : Module.Finite R N := .of_fg hN
    have := Module.finitePresentation_of_finite R N
    have : T2Space N := t2Space_moduleTopology_of_compactSpace (R := R)
    obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := N)
    obtain ⟨c, hc⟩ := exists_continuousMap_sum_smul_eq hv ⟨_, hg⟩
    exact ⟨n, fun i ↦ v i, c, fun s ↦ by simpa using (congrArg Subtype.val (hc s)).symm⟩
  · rintro ⟨n, m, c, h⟩
    rw [funext h]
    exact .of_continuous (g := fun s i ↦ c i s) (by fun_prop) (Fintype.linearCombination R m)

/-- Over a noetherian profinite ring, every finite-type continuous function comes from an element
of `M ⊗[R] C(S, R)`. -/
theorem tensorToFiniteTypeContinuous_surjective :
    Function.Surjective (tensorToFiniteTypeContinuous R S M) := by
  rintro ⟨f, hf⟩
  obtain ⟨n, m, c, h⟩ := finiteTypeContinuous_iff_exists_sum_smul.1
    (mem_finiteTypeContinuousSubmodule.1 hf)
  exact ⟨∑ i, m i ⊗ₜ c i, Subtype.ext (funext fun s ↦ by simp [h])⟩

variable (R S M) in
/-- Over a noetherian profinite ring `R`, such as `ℤ_ℓ`, the finite-type continuous functions from
a topological space `S` to an `R`-module `M` are the elements of `M ⊗[R] C(S, R)`. -/
noncomputable def tensorEquivFiniteTypeContinuous :
    M ⊗[R] C(S, R) ≃ₗ[R] finiteTypeContinuousSubmodule R S M :=
  .ofBijective (tensorToFiniteTypeContinuous R S M)
    ⟨tensorToFiniteTypeContinuous_injective, tensorToFiniteTypeContinuous_surjective⟩

@[simp]
theorem coe_tensorEquivFiniteTypeContinuous :
    ⇑(tensorEquivFiniteTypeContinuous R S M) = tensorToFiniteTypeContinuous R S M := (rfl)

end Module

section Algebra

variable (A : Type*) [Ring A] [Algebra R A]

/-- Constant functions, as an algebra homomorphism to the finite-type continuous functions. -/
def constFiniteTypeContinuous : A →ₐ[R] finiteTypeContinuousSubalgebra R S A :=
  (Pi.constAlgHom R S A).codRestrict _ fun a ↦
    mem_finiteTypeContinuousSubalgebra.2 (.const a)

/-- Continuous functions to `R`, as finite-type continuous functions to an `R`-algebra `A`. -/
def ofContinuousMapFiniteTypeContinuous : C(S, R) →ₐ[R] finiteTypeContinuousSubalgebra R S A :=
  (((Algebra.ofId R A).compLeft S).comp (FunLike.coeAlgHom R C(S, R))).codRestrict _ fun c ↦
    mem_finiteTypeContinuousSubalgebra.2
      (.of_continuous c.continuous (Algebra.linearMap R A))

/-- The algebra homomorphism `A ⊗[R] C(S, R) → (S → A)` that sends `a ⊗ c` to `s ↦ c s • a`, with
values in the finite-type continuous functions. -/
noncomputable def tensorToFiniteTypeContinuousAlgHom :
    A ⊗[R] C(S, R) →ₐ[R] finiteTypeContinuousSubalgebra R S A :=
  Algebra.TensorProduct.lift (constFiniteTypeContinuous R S A)
    (ofContinuousMapFiniteTypeContinuous R S A) fun a c ↦
      (commute_iff_eq _ _).2 (Subtype.ext (funext fun s ↦ (Algebra.commutes (c s) a).symm))

variable {R S A}

@[simp]
theorem constFiniteTypeContinuous_apply (a : A) (s : S) :
    (constFiniteTypeContinuous R S A a : S → A) s = a := (rfl)

@[simp]
theorem ofContinuousMapFiniteTypeContinuous_apply (c : C(S, R)) (s : S) :
    (ofContinuousMapFiniteTypeContinuous R S A c : S → A) s = algebraMap R A (c s) := (rfl)

/-- Restriction of constant functions along a continuous map. -/
theorem finiteTypeContinuousComap_comp_const {T : Type*} [TopologicalSpace T] (π : C(T, S)) :
    (finiteTypeContinuousComap R A π).comp (constFiniteTypeContinuous R S A) =
      constFiniteTypeContinuous R T A := by
  ext; simp

variable (R S) in
/-- The continuous functions to `R` are the finite-type continuous functions to `R`. -/
noncomputable def continuousMapAlgEquivFiniteTypeContinuous :
    C(S, R) ≃ₐ[R] finiteTypeContinuousSubalgebra R S R :=
  .ofBijective (ofContinuousMapFiniteTypeContinuous R S R)
    ⟨fun _ _ h ↦ ContinuousMap.ext fun s ↦ congr_fun (congrArg Subtype.val h) s,
      fun f ↦ ⟨⟨f, finiteTypeContinuous_iff_continuous.1
        (mem_finiteTypeContinuousSubalgebra.1 f.property)⟩, rfl⟩⟩

@[simp]
theorem coe_continuousMapAlgEquivFiniteTypeContinuous :
    ⇑(continuousMapAlgEquivFiniteTypeContinuous R S) =
      ofContinuousMapFiniteTypeContinuous R S R := (rfl)

/-- The algebra homomorphism and the linear map on the tensor product give the same function. -/
theorem coe_tensorToFiniteTypeContinuousAlgHom (x : A ⊗[R] C(S, R)) :
    (tensorToFiniteTypeContinuousAlgHom R S A x : S → A) =
      tensorToFiniteTypeContinuous R S A x := by
  induction x with
  | add x y hx hy => simp [hx, hy]
  | tmul a c =>
    ext s
    rw [tensorToFiniteTypeContinuousAlgHom, Algebra.TensorProduct.lift_tmul]
    simp [Algebra.smul_def, Algebra.commutes]

@[simp]
theorem tensorToFiniteTypeContinuousAlgHom_tmul_apply (a : A) (c : C(S, R)) (s : S) :
    (tensorToFiniteTypeContinuousAlgHom R S A (a ⊗ₜ c) : S → A) s = c s • a := by
  rw [coe_tensorToFiniteTypeContinuousAlgHom, tensorToFiniteTypeContinuous_tmul_apply]

/-- The first inclusion corresponds to the constant functions. -/
theorem tensorToFiniteTypeContinuousAlgHom_tmul_one (a : A) :
    tensorToFiniteTypeContinuousAlgHom R S A (a ⊗ₜ 1) = constFiniteTypeContinuous R S A a := by
  ext; simp

/-- The second inclusion corresponds to the continuous functions to `R`. -/
theorem tensorToFiniteTypeContinuousAlgHom_one_tmul (c : C(S, R)) :
    tensorToFiniteTypeContinuousAlgHom R S A (1 ⊗ₜ c) =
      ofContinuousMapFiniteTypeContinuous R S A c := by
  ext; simp [Algebra.algebraMap_eq_smul_one]

variable [CompactSpace R] [TotallyDisconnectedSpace R] [IsNoetherianRing R]

/-- Over a noetherian profinite ring, the elements of `A ⊗[R] C(S, R)` are the finite-type
continuous functions. -/
theorem tensorToFiniteTypeContinuousAlgHom_bijective :
    Function.Bijective (tensorToFiniteTypeContinuousAlgHom R S A) := by
  constructor
  · intro x y h
    refine tensorToFiniteTypeContinuous_injective (Subtype.ext ?_)
    simp_rw [← coe_tensorToFiniteTypeContinuousAlgHom, h]
  · intro f
    obtain ⟨x, hx⟩ := tensorToFiniteTypeContinuous_surjective (R := R) (S := S) (M := A)
      ⟨f, mem_finiteTypeContinuousSubmodule.2 (mem_finiteTypeContinuousSubalgebra.1 f.property)⟩
    exact ⟨x, Subtype.ext ((coe_tensorToFiniteTypeContinuousAlgHom x).trans
      (congrArg Subtype.val hx))⟩

variable (R S A) in
/-- Over a noetherian profinite ring `R`, such as `ℤ_ℓ`, the algebra of finite-type continuous
functions from a topological space `S` to an `R`-algebra `A` is `A ⊗[R] C(S, R)`. -/
noncomputable def tensorAlgEquivFiniteTypeContinuous :
    A ⊗[R] C(S, R) ≃ₐ[R] finiteTypeContinuousSubalgebra R S A :=
  .ofBijective (tensorToFiniteTypeContinuousAlgHom R S A)
    tensorToFiniteTypeContinuousAlgHom_bijective

@[simp]
theorem coe_tensorAlgEquivFiniteTypeContinuous :
    ⇑(tensorAlgEquivFiniteTypeContinuous R S A) = tensorToFiniteTypeContinuousAlgHom R S A := (rfl)

end Algebra

end TauCeti
