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
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.ScaledInverse
import TauCeti.RingTheory.Henselian.SemisimpleFiber
import TauCeti.RingTheory.Semisimple.Trace.Reduced.Representation

/-!
# Orders at the maximal ideals not containing the discriminant ideal

Let `R` be an integrally closed domain with fraction field `F`, and `Λ` an `R`-order in a
semisimple `F`-algebra. Let `𝔪` be a maximal ideal of `R` which does not contain the discriminant
ideal of `Λ` for the reduced trace form, and `k = R ⧸ 𝔪`. Then the fibre `k ⊗[R] Λ` is a semisimple
ring (`TauCeti.IntegralOrder.IsOrder.isSemisimpleRing_tensorProduct_of_not_discrIdeal_le`).

Hence, over a Henselian local `R`-algebra `A` with finite residue field `k`, such as the completion
of a Dedekind domain `R` at `𝔪`, the order becomes a product of matrix algebras over finite étale
local `A`-algebras
(`TauCeti.IntegralOrder.IsOrder.exists_algEquiv_pi_matrix_etale_of_not_discrIdeal_le`).

An element `x` of `Λ` whose image in `k ⊗[R] Λ` lies in the radical has `x y` nilpotent modulo `𝔪`
for every `y` in `Λ`, so `Trd(x y)` lies in `𝔪`. This holds even if the degrees of the simple
factors are divisible by the characteristic of `k`. The discriminant ideal multiplies such an `x`
into `𝔪 Λ`, and contains an element prime to `𝔪`, so `x` lies in `𝔪 Λ` and has image zero.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Proposition 1.1.1.17.
* I. Reiner, *Maximal Orders*, §22 and §25.
-/

public section

open IsLocalRing Module Polynomial
open TauCeti.Algebra (semisimpleReducedTrace semisimpleReducedTraceDiscr)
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
    rw [pow_succ, ← LinearMap.mulRight_apply (R := R)]
    have := Submodule.mem_map_of_mem (f := LinearMap.mulRight R x) h
    rw [Submodule.map_smul''] at this
    exact smul_mono_right I (le_top (a := Submodule.map _ _)) this
  -- Left multiplication by `x ^ (n + 1)` maps `Λ` into `I Λ`. Apply the Cayley-Hamilton theorem.
  obtain ⟨p, hp, -, hpI, hpx⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R
      (Algebra.lmul R Λ (x ^ (n + 1))) I <| by
        rintro _ ⟨y, rfl⟩
        have := Submodule.mem_map_of_mem (f := LinearMap.mulRight R y) hx
        rw [Submodule.map_smul''] at this
        exact smul_mono_right I (le_top (a := Submodule.map _ _)) this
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

/-- If the discriminant `d` of a family `v` of `finrank F B` elements of an order `Λ` lies in `R`,
then multiplication by `d` maps `Λ` into the span of `v`. -/
theorem smul_mem_span_of_algebraMap_eq_semisimpleReducedTraceDiscr (hΛ : IsOrder F Λ) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = finrank F B) {v : ι → Λ} {d : R}
    (hd : algebraMap R F d = semisimpleReducedTraceDiscr F (fun i ↦ (v i : B))) (x : Λ) :
    d • x ∈ Submodule.span R (Set.range v) := by
  have := hΛ.finiteDimensional
  have hmap : (Submodule.span R (Set.range v)).map Λ.val.toLinearMap =
      Submodule.span R (Set.range fun i ↦ (v i : B)) := by
    rw [Submodule.map_span, ← Set.range_comp, AlgHom.coe_toLinearMap, Subalgebra.coe_val,
      Function.comp_def]
  rw [← Submodule.comap_map_eq_of_injective (f := Λ.val.toLinearMap) Subtype.val_injective
    (Submodule.span R (Set.range v)), Submodule.mem_comap, hmap, map_smul]
  have hM : Submodule.span R (Set.range fun i ↦ (v i : B)) ≤ Subalgebra.toSubmodule Λ :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (v i).property)
  have hle := (hΛ.toSubmodule_le_inverseDifferent.trans_eq (inverseDifferent_def F Λ)).trans
    (LinearMap.BilinForm.dualSubmodule_anti _ hM)
  rw [Algebra.semisimpleReducedTraceDiscr_eq_gramDet] at hd
  exact LinearMap.BilinForm.smul_mem_of_mem_discrIdeal (hM.trans hle)
    (LinearMap.BilinForm.mem_discrIdeal_of_algebraMap_eq_gramDet hι
      (fun i ↦ Submodule.subset_span (Set.mem_range_self i)) hd) (hle x.property)

/-- **An order is free where its discriminant ideal is the unit ideal.** Let `A` be a local
`R`-algebra in which the discriminant ideal of the `R`-order `Λ` generates the unit ideal. Then
`A ⊗[R] Λ` is a free `A`-module. The order need not be flat over `R`. -/
theorem free_tensorProduct_of_map_discrIdeal_eq_top (hΛ : IsOrder F Λ) (A : Type*) [CommRing A]
    [IsLocalRing A] [Algebra R A] (h : (discrIdeal F Λ).map (algebraMap R A) = ⊤) :
    Module.Free A (A ⊗[R] Λ) := by
  have := hΛ.finiteDimensional
  -- The discriminant `d` of some family `v` in `Λ` is a unit of `A`.
  obtain ⟨v, d, hd, hdA⟩ : ∃ (v : Fin (finrank F B) → Λ) (d : R),
      algebraMap R F d = semisimpleReducedTraceDiscr F (fun i ↦ (v i : B)) ∧
        IsUnit (algebraMap R A d) := by
    by_contra! hcon
    have hle : discrIdeal F Λ ≤ (maximalIdeal A).comap (algebraMap R A) :=
      discrIdeal_le_iff.mpr fun v d hd ↦ (mem_maximalIdeal _).mpr (hcon v d hd)
    exact (maximalIdeal.isMaximal A).ne_top
      (top_unique (h.ge.trans (Ideal.map_le_iff_le_comap.mpr hle)))
  have hd0 : semisimpleReducedTraceDiscr F (fun i ↦ (v i : B)) ≠ 0 := by
    rw [← hd, map_ne_zero_iff _ (IsFractionRing.injective R F)]
    rintro rfl
    simp at hdA
  rw [Algebra.semisimpleReducedTraceDiscr_eq_gramDet, LinearMap.BilinForm.gramDet_def] at hd0
  have hli : LinearIndependent F (fun i ↦ (v i : B)) :=
    (Algebra.semisimpleReducedTraceForm F B).linearIndependent_of_det_ne_zero hd0
  have hliR : LinearIndependent R v := by
    refine .of_comp Λ.val.toLinearMap ?_
    exact hli.restrict_scalars' R
  have hfree : Module.Free R (Submodule.span R (Set.range v)) := .of_basis (Basis.span hliR)
  -- As `d` maps `Λ` into the span of `v`, the inclusion of the span is an isomorphism over `A`.
  have hbij := LinearMap.baseChange_bijective_of_forall_smul_mem_range
    (f := (Submodule.span R (Set.range v)).subtype) (r := d)
    (fun m hm ↦ by rw [(Submodule.subtype_injective _) (hm.trans (map_zero _).symm), smul_zero])
    (fun x ↦ by
      rw [Submodule.range_subtype]
      exact hΛ.smul_mem_span_of_algebraMap_eq_semisimpleReducedTraceDiscr (Fintype.card_fin _) hd x)
    A hdA
  exact .of_equiv (LinearEquiv.ofBijective _ hbij)

/-- **The structure of an order away from its discriminant ideal.** Let `A` be a Henselian local
`R`-algebra with finite residue field `k`, such that the map from `R` to `k` is surjective and its
kernel does not contain the discriminant ideal of the `R`-order `Λ`; for instance the completion of
a Dedekind domain `R` at a prime with finite residue field. Then `A ⊗[R] Λ` is a finite product of
matrix algebras over finite étale local `A`-algebras. -/
theorem exists_algEquiv_pi_matrix_etale_of_not_discrIdeal_le (hΛ : IsOrder F Λ) (A : Type u)
    [CommRing A] [IsLocalRing A] [HenselianRing A (maximalIdeal A)] [Finite (ResidueField A)]
    [Algebra R A] (hA : Function.Surjective (algebraMap R (ResidueField A)))
    (h : ¬ discrIdeal F Λ ≤ RingHom.ker (algebraMap R (ResidueField A))) :
    ∃ (r : ℕ) (n : Fin r → ℕ) (S : Fin r → Type (max u v)) (_ : ∀ i, CommRing (S i))
      (_ : ∀ i, Algebra A (S i)),
      (∀ i, NeZero (n i)) ∧ (∀ i, IsLocalRing (S i)) ∧ (∀ i, Module.Finite A (S i)) ∧
        (∀ i, Algebra.Etale A (S i)) ∧
        Nonempty (A ⊗[R] Λ ≃ₐ[A] ∀ i, Matrix (Fin (n i)) (Fin (n i)) (S i)) := by
  have := hΛ.finite
  have := hΛ.isSemisimpleRing_tensorProduct_of_not_discrIdeal_le (ResidueField A) hA h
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
