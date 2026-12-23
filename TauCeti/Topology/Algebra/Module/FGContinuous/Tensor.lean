/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Topology.Algebra.Module.FGContinuous.Basic
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Algebra.Module.AutomaticContinuity
import TauCeti.Topology.Algebra.Module.Submodule

/-!
# FG-continuous functions as a tensor product

Let `R` be a noetherian profinite ring, for instance `ℤ_ℓ`, and let `S` be a topological space. A
function from `S` to an `R`-module `M` is FG-continuous when it takes values in a finitely generated
submodule and is continuous for the module topology of that submodule (`TauCeti.FGContinuous`). This
file shows that these functions form the tensor product `M ⊗[R] C(S, R)`: the module of continuous
functions to `R`, with coefficients extended to `M` without any topology on `M`.

Both halves of the comparison use that a continuous function to a finitely generated Hausdorff
`R`-module has continuous coordinates (`TauCeti.exists_continuousMap_sum_smul_eq`). For
surjectivity, this is applied to a finitely generated submodule that contains the values of the
function. For injectivity, it is applied to the module of relations between finitely many elements
of `M`.

## Main definitions

* `TauCeti.tensorEquivFGContinuous`: the linear equivalence from `M ⊗[R] C(S, R)` to the
  FG-continuous functions `S → M`.
* `TauCeti.tensorAlgEquivFGContinuous`: for an `R`-algebra `A`, the same map as an algebra
  equivalence.
* `TauCeti.isColimitFGContinuousCofan`: the algebra of FG-continuous functions `S → A` is the
  coproduct of `A` and `C(S, R)` in the category of commutative `R`-algebras.

## Main results

* `TauCeti.fgContinuous_iff_exists_sum_smul`: the FG-continuous functions are the finite sums
  `s ↦ ∑ i, c i s • m i` with `c i` continuous.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

namespace TauCeti

variable (R S : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace S]

section Module

variable (M : Type*) [AddCommGroup M] [Module R M]

/-- The linear map `M ⊗[R] C(S, R) → (S → M)` that sends `m ⊗ c` to `s ↦ c s • m`, with values in
the FG-continuous functions. -/
noncomputable def tensorToFGContinuous :
    M ⊗[R] C(S, R) →ₗ[R] fgContinuousSubmodule R S M :=
  (TensorProduct.piScalarRightHom R R M S ∘ₗ
    (FunLike.coeLinearMap R C(S, R)).lTensor M).codRestrict _ fun x ↦ by
      induction x with
      | add x y hx hy => simpa only [map_add] using add_mem hx hy
      | tmul m c =>
        simpa using FGContinuous.of_continuous c.continuous (.toSpanSingleton R M m)

variable {R S M}

/-- The function defined by a pure tensor. -/
@[simp]
theorem tensorToFGContinuous_tmul_apply (m : M) (c : C(S, R)) (s : S) :
    (tensorToFGContinuous R S M (m ⊗ₜ c) : S → M) s = c s • m := by
  simp [tensorToFGContinuous]

variable [CompactSpace R] [TotallyDisconnectedSpace R] [IsNoetherianRing R]

/-- Over a noetherian profinite ring, an element of `M ⊗[R] C(S, R)` is determined by the function
that it defines. -/
theorem tensorToFGContinuous_injective :
    Function.Injective (tensorToFGContinuous R S M) := by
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

/-- Over a noetherian profinite ring, the FG-continuous functions are the finite linear combinations
of elements of the module with continuous coefficients. -/
theorem fgContinuous_iff_exists_sum_smul {f : S → M} : FGContinuous R f ↔
    ∃ (n : ℕ) (m : Fin n → M) (c : Fin n → C(S, R)), ∀ s, f s = ∑ i, c i s • m i := by
  constructor
  · intro hf
    obtain ⟨N, h, hN, hg⟩ := fgContinuous_iff.1 hf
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

/-- Over a noetherian profinite ring, every FG-continuous function comes from an element of
`M ⊗[R] C(S, R)`. -/
theorem tensorToFGContinuous_surjective :
    Function.Surjective (tensorToFGContinuous R S M) := by
  rintro ⟨f, hf⟩
  obtain ⟨n, m, c, h⟩ := fgContinuous_iff_exists_sum_smul.1
    (mem_fgContinuousSubmodule.1 hf)
  exact ⟨∑ i, m i ⊗ₜ c i, Subtype.ext (funext fun s ↦ by simp [h])⟩

variable (R S M) in
/-- Over a noetherian profinite ring `R`, such as `ℤ_ℓ`, the FG-continuous functions from a
topological space `S` to an `R`-module `M` are the elements of `M ⊗[R] C(S, R)`. -/
noncomputable def tensorEquivFGContinuous :
    M ⊗[R] C(S, R) ≃ₗ[R] fgContinuousSubmodule R S M :=
  .ofBijective (tensorToFGContinuous R S M)
    ⟨tensorToFGContinuous_injective, tensorToFGContinuous_surjective⟩

@[simp]
theorem coe_tensorEquivFGContinuous :
    ⇑(tensorEquivFGContinuous R S M) = tensorToFGContinuous R S M := (rfl)

end Module

section Algebra

variable (A : Type*) [Ring A] [Algebra R A]

/-- Constant functions, as an algebra homomorphism to the FG-continuous functions. -/
def constFGContinuous : A →ₐ[R] fgContinuousSubalgebra R S A :=
  (Pi.constAlgHom R S A).codRestrict _ fun a ↦
    mem_fgContinuousSubalgebra.2 (.const a)

/-- Continuous functions to `R`, as FG-continuous functions to an `R`-algebra `A`. -/
def ofContinuousMapFGContinuous : C(S, R) →ₐ[R] fgContinuousSubalgebra R S A :=
  (((Algebra.ofId R A).compLeft S).comp (FunLike.coeAlgHom R C(S, R))).codRestrict _ fun c ↦
    mem_fgContinuousSubalgebra.2
      (.of_continuous c.continuous (Algebra.linearMap R A))

/-- The algebra homomorphism `A ⊗[R] C(S, R) → (S → A)` that sends `a ⊗ c` to `s ↦ c s • a`, with
values in the FG-continuous functions. -/
noncomputable def tensorToFGContinuousAlgHom :
    A ⊗[R] C(S, R) →ₐ[R] fgContinuousSubalgebra R S A :=
  Algebra.TensorProduct.lift (constFGContinuous R S A)
    (ofContinuousMapFGContinuous R S A) fun a c ↦
      (commute_iff_eq _ _).2 (Subtype.ext (funext fun s ↦ (Algebra.commutes (c s) a).symm))

variable {R S A}

@[simp]
theorem constFGContinuous_apply (a : A) (s : S) :
    (constFGContinuous R S A a : S → A) s = a := (rfl)

@[simp]
theorem ofContinuousMapFGContinuous_apply (c : C(S, R)) (s : S) :
    (ofContinuousMapFGContinuous R S A c : S → A) s = algebraMap R A (c s) := (rfl)

/-- Restriction of constant functions along a continuous map. -/
@[simp]
theorem fgContinuousComap_comp_const {T : Type*} [TopologicalSpace T] (π : C(T, S)) :
    (fgContinuousComap R A π).comp (constFGContinuous R S A) =
      constFGContinuous R T A := by
  ext; simp

/-- Composition of constant functions with an algebra homomorphism. -/
@[simp]
theorem fgContinuousCompLeft_comp_const {B : Type*} [Ring B] [Algebra R B] (φ : A →ₐ[R] B) :
    (fgContinuousCompLeft R S φ).comp (constFGContinuous R S A) =
      (constFGContinuous R S B).comp φ := by
  ext; simp

/-- Restriction of the continuous functions to `R` along a continuous map. -/
@[simp]
theorem fgContinuousComap_comp_ofContinuousMap {T : Type*} [TopologicalSpace T] (π : C(T, S)) :
    (fgContinuousComap R A π).comp (ofContinuousMapFGContinuous R S A) =
      (ofContinuousMapFGContinuous R T A).comp (π.compRightAlgHom R R) := by
  ext; simp

/-- Composition of the continuous functions to `R` with an algebra homomorphism. -/
@[simp]
theorem fgContinuousCompLeft_comp_ofContinuousMap {B : Type*} [Ring B] [Algebra R B]
    (φ : A →ₐ[R] B) :
    (fgContinuousCompLeft R S φ).comp (ofContinuousMapFGContinuous R S A) =
      ofContinuousMapFGContinuous R S B := by
  ext; simp

variable (R S) in
/-- The continuous functions to `R` are the FG-continuous functions to `R`. -/
noncomputable def continuousMapAlgEquivFGContinuous :
    C(S, R) ≃ₐ[R] fgContinuousSubalgebra R S R :=
  .ofBijective (ofContinuousMapFGContinuous R S R)
    ⟨fun _ _ h ↦ ContinuousMap.ext fun s ↦ congr_fun (congrArg Subtype.val h) s,
      fun f ↦ ⟨⟨f, fgContinuous_iff_continuous.1
        (mem_fgContinuousSubalgebra.1 f.property)⟩, rfl⟩⟩

@[simp]
theorem coe_continuousMapAlgEquivFGContinuous :
    ⇑(continuousMapAlgEquivFGContinuous R S) =
      ofContinuousMapFGContinuous R S R := (rfl)

/-- The algebra homomorphism and the linear map on the tensor product give the same function. -/
theorem coe_tensorToFGContinuousAlgHom (x : A ⊗[R] C(S, R)) :
    (tensorToFGContinuousAlgHom R S A x : S → A) =
      tensorToFGContinuous R S A x := by
  induction x with
  | add x y hx hy => simp [hx, hy]
  | tmul a c =>
    ext s
    rw [tensorToFGContinuousAlgHom, Algebra.TensorProduct.lift_tmul]
    simp [Algebra.smul_def, Algebra.commutes]

@[simp]
theorem tensorToFGContinuousAlgHom_tmul_apply (a : A) (c : C(S, R)) (s : S) :
    (tensorToFGContinuousAlgHom R S A (a ⊗ₜ c) : S → A) s = c s • a := by
  rw [coe_tensorToFGContinuousAlgHom, tensorToFGContinuous_tmul_apply]

/-- The first inclusion corresponds to the constant functions. -/
@[simp]
theorem tensorToFGContinuousAlgHom_tmul_one (a : A) :
    tensorToFGContinuousAlgHom R S A (a ⊗ₜ 1) = constFGContinuous R S A a := by
  ext; simp

/-- The second inclusion corresponds to the continuous functions to `R`. -/
@[simp]
theorem tensorToFGContinuousAlgHom_one_tmul (c : C(S, R)) :
    tensorToFGContinuousAlgHom R S A (1 ⊗ₜ c) =
      ofContinuousMapFGContinuous R S A c := by
  ext; simp [Algebra.algebraMap_eq_smul_one]

variable [CompactSpace R] [TotallyDisconnectedSpace R] [IsNoetherianRing R]

/-- Over a noetherian profinite ring, the elements of `A ⊗[R] C(S, R)` are the FG-continuous
functions. -/
theorem tensorToFGContinuousAlgHom_bijective :
    Function.Bijective (tensorToFGContinuousAlgHom R S A) := by
  constructor
  · intro x y h
    refine tensorToFGContinuous_injective (Subtype.ext ?_)
    simp_rw [← coe_tensorToFGContinuousAlgHom, h]
  · intro f
    obtain ⟨x, hx⟩ := tensorToFGContinuous_surjective (R := R) (S := S) (M := A)
      ⟨f, mem_fgContinuousSubmodule.2 (mem_fgContinuousSubalgebra.1 f.property)⟩
    exact ⟨x, Subtype.ext ((coe_tensorToFGContinuousAlgHom x).trans
      (congrArg Subtype.val hx))⟩

variable (R S A) in
/-- Over a noetherian profinite ring `R`, such as `ℤ_ℓ`, the algebra of FG-continuous functions from
a topological space `S` to an `R`-algebra `A` is `A ⊗[R] C(S, R)`. -/
noncomputable def tensorAlgEquivFGContinuous :
    A ⊗[R] C(S, R) ≃ₐ[R] fgContinuousSubalgebra R S A :=
  .ofBijective (tensorToFGContinuousAlgHom R S A)
    tensorToFGContinuousAlgHom_bijective

@[simp]
theorem coe_tensorAlgEquivFGContinuous :
    ⇑(tensorAlgEquivFGContinuous R S A) = tensorToFGContinuousAlgHom R S A := (rfl)

end Algebra

section Coproduct

universe u v

/-- Over a noetherian profinite ring `R`, the algebra of FG-continuous functions from `S` to a
commutative `R`-algebra `A` is the coproduct of `A` and `C(S, R)` in commutative `R`-algebras. The
inclusions are the constant functions and the composition with the structure map `R → A`. -/
noncomputable def isColimitFGContinuousCofan (R : Type max u v) (S : Type u) [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R]
    [IsNoetherianRing R] [TopologicalSpace S] (A : CommAlgCat.{max u v} R) :
    IsColimit (BinaryCofan.mk (CommAlgCat.ofHom (constFGContinuous R S A))
      (CommAlgCat.ofHom (ofContinuousMapFGContinuous R S A))) :=
  (CommAlgCat.binaryCofanIsColimit A (.of R C(S, R))).ofIsoColimit <|
    BinaryCofan.ext (CommAlgCat.isoMk (tensorAlgEquivFGContinuous R S A))
      ((Iso.eq_comp_inv _).2 <| by ext a : 2; simp) ((Iso.eq_comp_inv _).2 <| by ext c : 2; simp)

end Coproduct

end TauCeti
