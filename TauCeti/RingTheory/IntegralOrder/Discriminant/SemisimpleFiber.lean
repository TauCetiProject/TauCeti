/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.IntegralOrder.Discriminant.ReducedTrace
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Artinian.Ring
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Henselian.SemisimpleFiber
import TauCeti.RingTheory.Semisimple.BaseChange
import TauCeti.RingTheory.Semisimple.Trace.Reduced.Representation

/-!
# Orders at the maximal ideals not containing the discriminant ideal

Let `R` be an integrally closed domain with fraction field `F`, and `Λ` an `R`-order in a
semisimple `F`-algebra. Let `𝔪` be a maximal ideal of `R` which does not contain the discriminant
ideal of `Λ` for the reduced trace form, and `k = R ⧸ 𝔪`. Then the fibre `k ⊗[R] Λ` is a semisimple
ring (`TauCeti.IntegralOrder.IsOrder.isSemisimpleRing_tensorProduct_of_not_discrIdeal_le`).

Hence, over a Henselian local `R`-algebra `A` with finite residue field, such that the kernel of the
map from `R` to this field does not contain the discriminant ideal, the order becomes a product of
matrix algebras over finite étale local `A`-algebras. An example of `A` is the completion of a
Dedekind domain `R` at a maximal ideal `𝔪` as above with finite residue field
(`TauCeti.IntegralOrder.IsOrder.exists_algEquiv_pi_matrix_etale_of_not_discrIdeal_le`).

An element `x` of `Λ` whose image in `k ⊗[R] Λ` lies in the radical has `x y` nilpotent modulo `𝔪`
for every `y` in `Λ`, so `Trd(x y)` lies in `𝔪`. The discriminant ideal multiplies such an `x`
into `𝔪 Λ`, and contains an element prime to `𝔪`, so `x` lies in `𝔪 Λ` and has image zero.

The discriminant ideal is the classical one if the degrees of the simple factors of the algebra are
nonzero in `F`. These degrees may be zero in `k`, for instance for `M_p(ℤ)` at the prime `p`. If the
degree of some simple factor is zero in `F`, then `TauCeti.Algebra.semisimpleReducedTrace` vanishes
on that factor, so the discriminant ideal is zero and the results below do not apply. For instance,
they say nothing about `M_p(𝔽_p[t])`, although its classical discriminant is a unit.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Proposition 1.1.1.17.
* I. Reiner, *Maximal Orders*, §25.
-/

public section

open IsLocalRing Module Polynomial
open TauCeti.Algebra (semisimpleReducedTrace)
open scoped TensorProduct

namespace TauCeti.IntegralOrder.IsOrder

universe u v

variable {R F : Type*} {B : Type v} [CommRing R] [IsIntegrallyClosed R] [Field F] [Ring B]
  [Algebra R F] [IsFractionRing R F] [Algebra F B] [Algebra R B] [IsScalarTower R F B]
  [IsSemisimpleRing B] {Λ : Subalgebra R B}

/-- If a power of an element `x` of an order `Λ` lies in `I Λ`, for a radical ideal `I` of `R`, then
the reduced trace of `x` lies in `I`. -/
theorem exists_mem_algebraMap_eq_semisimpleReducedTrace_of_pow_mem (hΛ : IsOrder F Λ) {I : Ideal R}
    (hI : I.IsRadical) {x : Λ} {n : ℕ} (h : x ^ n ∈ I • (⊤ : Submodule R Λ)) :
    ∃ t ∈ I, algebraMap R F t = semisimpleReducedTrace F B x := by
  have := hΛ.finite
  have := hΛ.finiteDimensional
  have hx : x ^ (n + 1) ∈ I • (⊤ : Submodule R Λ) := by
    rw [pow_succ]
    exact Submodule.smul_top_le_comap_smul_top I (LinearMap.mulRight R x) h
  -- Left multiplication by `x ^ (n + 1)` maps `Λ` into `I Λ`. Apply the Cayley-Hamilton theorem.
  obtain ⟨p, hp, -, hpI, hpx⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R
      (Algebra.lmul R Λ (x ^ (n + 1))) I <| by
        rintro _ ⟨y, rfl⟩
        exact Submodule.smul_top_le_comap_smul_top I (LinearMap.mulRight R y) hx
  have hpx' : aeval (x ^ (n + 1)) p = 0 := by
    have := aeval_algHom_apply (Algebra.lmul R Λ) (x ^ (n + 1)) p
    rw [hpx] at this
    simpa using (congrArg (fun f : Module.End R Λ ↦ f 1) this).symm
  refine Algebra.exists_mem_algebraMap_eq_semisimpleReducedTrace hI (hp.expand n.succ_pos)
    (by
      rw [← expand_aeval] at hpx'
      have := aeval_algHom_apply Λ.val x (expand R (n + 1) p)
      rwa [hpx', map_zero] at this) fun i hi ↦ ?_
  rw [natDegree_expand] at hi
  rw [coeff_expand n.succ_pos]
  split_ifs with hni
  · obtain ⟨j, rfl⟩ := hni
    rw [Nat.mul_div_cancel_left _ n.succ_pos]
    by_cases hj : j < p.natDegree
    · exact Ideal.pow_le_self (Nat.sub_ne_zero_of_lt hj) (hpI j)
    · rw [coeff_eq_zero_of_natDegree_lt]
      · exact I.zero_mem
      · exact lt_of_le_of_ne (not_lt.mp hj) fun h ↦ hi (by rw [h, mul_comm])
  · exact I.zero_mem

/-- **An order has semisimple fibres away from its discriminant ideal.** Let `k` be a field which is
a quotient of `R` by an ideal not containing the discriminant ideal of the `R`-order `Λ`. Then
`k ⊗[R] Λ` is a semisimple ring. -/
theorem isSemisimpleRing_tensorProduct_of_not_discrIdeal_le (hΛ : IsOrder F Λ) (k : Type*) [Field k]
    [Algebra R k] (hk : Function.Surjective (algebraMap R k))
    (h : ¬ discrIdeal F Λ ≤ RingHom.ker (algebraMap R k)) : IsSemisimpleRing (k ⊗[R] Λ) := by
  have := hΛ.finite
  have := hΛ.finiteDimensional
  have hmk (x : Λ) : (1 : k) ⊗ₜ[R] x = 0 ↔
      x ∈ RingHom.ker (algebraMap R k) • (⊤ : Submodule R Λ) := by
    rw [← TensorProduct.ker_mk_one_of_surjective hk, LinearMap.mem_ker, TensorProduct.mk_apply]
  have hrad : (RingHom.ker (algebraMap R k)).IsRadical :=
    (RingHom.ker_isPrime (algebraMap R k)).isRadical
  have : IsArtinianRing (k ⊗[R] Λ) := .of_finite k _
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson (k ⊗[R] Λ)
  intro j hj
  obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective R Λ k hk j
  rw [TensorProduct.mk_apply] at hj ⊢
  rw [Ideal.mem_bot]
  -- The reduced trace of `x y` lies in the kernel of `R → k` for every `y` in `Λ`.
  have htr : ∀ y ∈ Subalgebra.toSubmodule Λ, ∃ t ∈ RingHom.ker (algebraMap R k),
      algebraMap R F t = Algebra.semisimpleReducedTraceForm F B x y := fun y hy ↦ by
    have hnil : (1 : k) ⊗ₜ[R] ((x * ⟨y, hy⟩ : Λ) ^ N) = 0 := by
      have hxy : (1 : k) ⊗ₜ[R] (x * ⟨y, hy⟩ : Λ) ∈ Ring.jacobson (k ⊗[R] Λ) := by
        have := (Ring.jacobson (k ⊗[R] Λ)).mul_mem_right ((1 : k) ⊗ₜ[R] (⟨y, hy⟩ : Λ)) hj
        rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at this
      have := Ideal.pow_mem_pow hxy N
      rwa [hN, Algebra.TensorProduct.tmul_pow, one_pow] at this
    rw [Algebra.semisimpleReducedTraceForm_apply]
    exact hΛ.exists_mem_algebraMap_eq_semisimpleReducedTrace_of_pow_mem hrad ((hmk _).mp hnil)
  -- So an element `d` of the discriminant ideal with nonzero image in `k` annihilates `1 ⊗ x`.
  obtain ⟨d, hd, hdk⟩ := Set.not_subset.mp h
  have hdx : d • x ∈ RingHom.ker (algebraMap R k) • (⊤ : Submodule R Λ) := by
    have := LinearMap.BilinForm.smul_mem_smul_of_mem_discrIdeal
      (hΛ.toSubmodule_le_inverseDifferent.trans_eq (inverseDifferent_def F Λ))
      (discrIdeal_def F Λ ▸ hd) htr
    rw [← Submodule.range_subtype (Subalgebra.toSubmodule Λ), ← Submodule.map_top,
      ← Submodule.map_smul''] at this
    obtain ⟨y, hy, hyx⟩ := this
    have hxy : d • x = y := Subtype.ext hyx.symm
    rwa [hxy]
  have hdx' := (hmk _).mpr hdx
  rw [← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one] at hdx'
  have := congrArg ((algebraMap R k d)⁻¹ • ·) hdx'
  simpa only [TensorProduct.smul_tmul', smul_eq_mul, inv_mul_cancel₀ hdk, smul_zero] using this

/-- **The structure of an order away from its discriminant ideal.** Let `A` be a Henselian local
`R`-algebra with finite residue field `k`, such that the kernel of the map from `R` to `k` does not
contain the discriminant ideal of the `R`-order `Λ`; for instance the completion of a Dedekind
domain `R` at a prime with finite residue field, or the integral closure of this completion in a
finite extension of its fraction field. Then `A ⊗[R] Λ` is a finite product of matrix algebras over
finite étale local `A`-algebras. -/
theorem exists_algEquiv_pi_matrix_etale_of_not_discrIdeal_le (hΛ : IsOrder F Λ) (A : Type u)
    [CommRing A] [IsLocalRing A] [HenselianRing A (maximalIdeal A)] [Finite (ResidueField A)]
    [Algebra R A] (h : ¬ discrIdeal F Λ ≤ RingHom.ker (algebraMap R (ResidueField A))) :
    ∃ (r : ℕ) (n : Fin r → ℕ) (S : Fin r → Type (max u v)) (_ : ∀ i, CommRing (S i))
      (_ : ∀ i, Algebra A (S i)),
      (∀ i, NeZero (n i)) ∧ (∀ i, IsLocalRing (S i)) ∧ (∀ i, Module.Finite A (S i)) ∧
        (∀ i, Algebra.Etale A (S i)) ∧
        Nonempty (A ⊗[R] Λ ≃ₐ[A] ∀ i, Matrix (Fin (n i)) (Fin (n i)) (S i)) := by
  have := hΛ.finite
  -- The image of `R` in the residue field `k` of `A` is a finite field `κ`. The fibre over `κ` is
  -- semisimple, and remains so over `k` since `κ` is perfect.
  have : IsSemisimpleRing (ResidueField A ⊗[R] Λ) := by
    let κ := R ⧸ RingHom.ker (algebraMap R (ResidueField A))
    let : Algebra κ (ResidueField A) := (RingHom.kerLift (algebraMap R (ResidueField A))).toAlgebra
    have : IsScalarTower R κ (ResidueField A) := .of_algebraMap_eq fun _ ↦ rfl
    have : Finite κ := .of_injective _ (RingHom.kerLift_injective (algebraMap R (ResidueField A)))
    have := RingHom.ker_isPrime (algebraMap R (ResidueField A))
    let : Field κ := (Finite.isField_of_domain κ).toField
    have := hΛ.isSemisimpleRing_tensorProduct_of_not_discrIdeal_le κ Ideal.Quotient.mk_surjective
      (by rwa [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker])
    exact (Algebra.TensorProduct.baseChangeTowerAlgEquiv R κ Λ (ResidueField A)).toRingEquiv
      |>.isSemisimpleRing
  have : Module.Free A (A ⊗[R] Λ) := by
    refine hΛ.free_tensorProduct_of_map_discrIdeal_eq_top A ?_
    obtain ⟨d, hd, hdk⟩ := Set.not_subset.mp h
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hd) ?_
    rwa [← notMem_maximalIdeal, ← residue_eq_zero_iff, ← ResidueField.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, ← RingHom.mem_ker]
  have : IsSemisimpleRing (ResidueField A ⊗[A] (A ⊗[R] Λ)) :=
    (Algebra.TensorProduct.baseChangeTowerAlgEquiv R A Λ (ResidueField A)).symm.toRingEquiv
      |>.isSemisimpleRing
  exact exists_algEquiv_pi_matrix_etale_of_isSemisimpleRing (A ⊗[R] Λ)

end TauCeti.IntegralOrder.IsOrder
