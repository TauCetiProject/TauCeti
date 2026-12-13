/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
public import TauCeti.RingTheory.LaurentSeries.Rescale
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Vec
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries
import TauCeti.Topology.Algebra.Nonarchimedean.Pi
import TauCeti.Topology.Algebra.Valued.Nonarchimedean

/-!
# Formal difference equations over the Laurent field

On a finite tuple of Laurent series, an additive operator that raises the lower bound on
exponents has iterates tending to zero. The nonarchimedean Neumann series
(`NonarchimedeanAddGroup.tsum_iterate_sub_apply_tsum_iterate`) then solves the inhomogeneous
difference equation, with uniqueness from the Hausdorff topology.
It suffices for one positive iterate to raise the bound, by the finite geometric-sum identity.

In particular, for a matrix `B` with entries of positive order and the dilation `σ`, the equation
`σ(x) - Bx = y` has a unique formal Laurent solution. This is the formal calculation used for
nonzero slopes in Ramis, Sauloy and Zhang, *Local analytic classification of q-difference
equations*, §3.1.1 and Appendix A.7.
-/

public section

open Filter Module Topology
open scoped LaurentSeries Kronecker

namespace TauCeti.LaurentSeries

variable {K ι : Type*} [Field K] [Finite ι]

private theorem tendsto_pow_zero_of_mem_lattice_succ (T : Module.End ℤ (ι → K⸨X⸩))
    (hT : ∀ (a : ℤ) (x : ι → K⸨X⸩), (∀ i, x i ∈ lattice K K a) →
      ∀ i, T x i ∈ lattice K K (a + 1)) (x : ι → K⸨X⸩) :
    Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := exists_forall_mem_lattice K x
  have hg (n : ℕ) : ∀ i, (T ^ n) x i ∈ lattice K K (b + n) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      simpa only [pow_succ', mul_apply_eq_comp, Nat.cast_succ, ← add_assoc] using
        hT _ _ ih
  refine tendsto_zero_iff_eventually_mem_lattice.mpr fun a ↦ ?_
  filter_upwards [eventually_ge_atTop (a - b).toNat] with n hn i
  exact lattice_antitone (by omega : a ≤ b + (n : ℤ)) (hg n i)

private theorem sub_one_bijective_of_mem_lattice_succ (T : Module.End ℤ (ι → K⸨X⸩))
    (hT : ∀ (a : ℤ) (x : ι → K⸨X⸩), (∀ i, x i ∈ lattice K K a) →
      ∀ i, T x i ∈ lattice K K (a + 1)) :
    Function.Bijective ⇑(T - 1) := by
  have hcont : Continuous T := by
    apply continuous_of_continuousAt_zero T
    rw [ContinuousAt, map_zero, tendsto_zero_iff_eventually_mem_lattice]
    intro a
    filter_upwards [(tendsto_zero_iff_eventually_mem_lattice.mp tendsto_id) (a - 1)] with x hx
    simpa only [sub_add_cancel] using hT (a - 1) x hx
  have hdiff : ⇑(T.toAddMonoidHom - AddMonoidHom.id (ι → K⸨X⸩)) = ⇑(T - 1) := by
    funext x
    simp only [AddMonoidHom.sub_apply, LinearMap.toAddMonoidHom_coe, AddMonoidHom.id_apply,
      LinearMap.sub_apply, one_apply_eq_self]
  rw [← hdiff]
  exact T.toAddMonoidHom.sub_id_bijective_of_tendsto_iterate_zero hcont fun x ↦ by
    simpa only [LinearMap.toAddMonoidHom_coe, pow_apply_eq_iterate] using
      tendsto_pow_zero_of_mem_lattice_succ T hT x

/-- If a positive iterate of a Laurent-series operator raises every lower bound on exponents,
subtracting the identity from the operator gives a bijection. -/
theorem _root_.Module.End.sub_one_bijective_of_pow_mem_lattice_succ
    (T : Module.End ℤ (ι → K⸨X⸩)) (r : ℕ)
    (hT : ∀ (a : ℤ) (x : ι → K⸨X⸩), (∀ i, x i ∈ lattice K K a) →
      ∀ i, (T ^ r) x i ∈ lattice K K (a + 1)) :
    Function.Bijective ⇑(T - 1) :=
  T.sub_one_bijective_of_pow_sub_one_bijective (sub_one_bijective_of_mem_lattice_succ (T ^ r) hT)

/-- If an iterate of an additive endomorphism raises Laurent order in a finite basis,
subtracting the identity from the endomorphism gives a bijection. -/
theorem _root_.AddMonoidHom.sub_id_bijective_of_iterate_mem_lattice_succ
    {V : Type*} [AddCommGroup V] [Module K⸨X⸩ V]
    (F : V →+ V) (b : Basis ι K⸨X⸩ V) (r : ℕ)
    (h : ∀ (a : ℤ) (x : V), (∀ i, b.equivFun x i ∈ lattice K K a) →
      ∀ i, b.equivFun (F^[r] x) i ∈ lattice K K (a + 1)) :
    Function.Bijective ⇑(F - AddMonoidHom.id V) := by
  let e : V ≃ₗ[ℤ] (ι → K⸨X⸩) := b.equivFun.restrictScalars ℤ
  let U : Module.End ℤ V := F.toIntLinearMap
  let T := e.conjRingEquiv U
  have hU : ⇑U = ⇑F := AddMonoidHom.coe_toIntLinearMap F
  have he (x : V) : e x = b.equivFun x := LinearEquiv.restrictScalars_apply ℤ _ x
  have hT (a : ℤ) (x : ι → K⸨X⸩) (hx : ∀ i, x i ∈ lattice K K a) (i : ι) :
      (T ^ r) x i ∈ lattice K K (a + 1) := by
    have hx' : ∀ j, b.equivFun (e.symm x) j ∈ lattice K K a := by
      rw [← he, e.apply_symm_apply]
      exact hx
    rw [← (e.conjRingEquiv).map_pow]
    simpa only [LinearEquiv.conjRingEquiv_apply_apply, pow_apply_eq_iterate, hU, he] using
      h a (e.symm x) hx' i
  have hunit := (Module.End.isUnit_iff (T - 1)).mpr
    (T.sub_one_bijective_of_pow_mem_lattice_succ r hT)
  have hunit' : IsUnit (U - 1) := by
    simpa only [T, map_sub, map_one, RingEquiv.symm_apply_apply] using
      hunit.map e.conjRingEquiv.symm
  have hdiff : ⇑(U - 1) = ⇑(F - AddMonoidHom.id V) := by
    funext x
    simp only [LinearMap.sub_apply, one_apply_eq_self, hU, AddMonoidHom.sub_apply,
      AddMonoidHom.id_apply]
  rw [← hdiff]
  exact (Module.End.isUnit_iff _).mp hunit'

end TauCeti.LaurentSeries

namespace Matrix

open TauCeti.LaurentSeries

variable {K ι : Type*} [Field K]

variable [Fintype ι]

/-- A matrix with entries in `X K[[X]]`, followed in its argument by dilation, is a contracting
Laurent-series operator. Subtracting the identity gives a bijection. -/
theorem mulVec_rescale_sub_bijective (B : Matrix ι ι K⸨X⸩) (q : Kˣ)
    (hB : ∀ i j, B i j ∈ lattice K K 1) :
    Function.Bijective (fun x : ι → K⸨X⸩ ↦ B *ᵥ (fun j ↦ rescale q (x j)) - x) := by
  let σ : (ι → K⸨X⸩) ≃+ (ι → K⸨X⸩) :=
    AddEquiv.piCongrRight fun _ ↦ ((rescale q : K⸨X⸩ ≃+* K⸨X⸩) : K⸨X⸩ ≃+ K⸨X⸩)
  let T : Module.End ℤ (ι → K⸨X⸩) :=
    (B.mulVecLin.toAddMonoidHom.comp σ.toAddMonoidHom).toIntLinearMap
  have hσ (x : ι → K⸨X⸩) : σ x = fun j ↦ rescale q (x j) := by
    funext j
    simp only [σ, AddEquiv.piCongrRight_apply, RingEquiv.coe_toAddEquiv, AlgEquiv.coe_toRingEquiv]
  have hTx (x : ι → K⸨X⸩) : T x = B *ᵥ (fun j ↦ rescale q (x j)) := by
    simp only [T, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, AddEquiv.coe_toAddMonoidHom, Matrix.mulVecLin_apply, hσ]
  have hT (a : ℤ) (x : ι → K⸨X⸩) (hx : ∀ i, x i ∈ lattice K K a) (i : ι) :
      T x i ∈ lattice K K (a + 1) := by
    rw [hTx, Matrix.mulVec, dotProduct, add_comm a 1]
    refine Submodule.sum_mem _ fun j _ ↦ mul_mem_lattice (hB i j) ?_
    simpa only [mem_lattice_iff_le_orderTop, orderTop_rescale] using hx j
  have hdiff : ⇑(T - 1) = fun x ↦ B *ᵥ (fun j ↦ rescale q (x j)) - x := by
    funext x
    rw [LinearMap.sub_apply, one_apply_eq_self, hTx]
  rw [← hdiff]
  exact sub_one_bijective_of_mem_lattice_succ T hT

/-- If the entries of `B` have positive order, the inhomogeneous equation
`σ(x) - Bx = y` has a unique Laurent-series solution for every right-hand side. -/
theorem rescale_sub_mulVec_bijective (B : Matrix ι ι K⸨X⸩) (q : Kˣ)
    (hB : ∀ i j, B i j ∈ lattice K K 1) :
    Function.Bijective (fun x : ι → K⸨X⸩ ↦ (fun j ↦ rescale q (x j)) - B *ᵥ x) := by
  have hσ : Function.Bijective (Pi.map fun _ : ι ↦ rescale q) :=
    Function.Bijective.piMap fun _ ↦ (rescale q).bijective
  have hmap (x : ι → K⸨X⸩) :
      Pi.map (fun _ : ι ↦ rescale q) x = fun j ↦ rescale q (x j) :=
    funext (Pi.map_apply _ x)
  have h := (B.mulVec_rescale_sub_bijective q⁻¹ hB).comp hσ
  have hneg : Function.Bijective (fun x : ι → K⸨X⸩ ↦ -x) := neg_involutive.bijective
  have hinv (x : ι → K⸨X⸩) (j : ι) : rescale q⁻¹ (rescale q (x j)) = x j := by
    rw [map_inv, AlgEquiv.coe_inv, AlgEquiv.symm_apply_apply]
  simpa only [Function.comp_def, hmap, neg_sub, hinv] using hneg.comp h

/-- The normalized formal block equation `σ(X) - A X B = Y` has a unique solution if
`A` has entries of positive order and `B` has entries of nonnegative order. -/
theorem rescale_map_sub_mul_mul_bijective {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K⸨X⸩) (B : Matrix κ κ K⸨X⸩) (q : Kˣ)
    (hA : ∀ i j, A i j ∈ lattice K K 1) (hB : ∀ i j, B i j ∈ lattice K K 0) :
    Function.Bijective (fun X : Matrix ι κ K⸨X⸩ ↦ X.map (rescale q) - A * X * B) := by
  have hK : ∀ i j, (Bᵀ ⊗ₖ A) i j ∈ lattice K K 1 := by
    rintro ⟨i, k⟩ ⟨j, l⟩
    rw [kronecker_apply, transpose_apply]
    exact mul_mem_lattice (hB j i) (hA k l)
  have he (X : Matrix ι κ K⸨X⸩) :
      (X.map (rescale q) - A * X * B).vec =
        (fun j ↦ rescale q (X.vec j)) - (Bᵀ ⊗ₖ A) *ᵥ X.vec := by
    simp only [vec_sub, kronecker_mulVec_vec, transpose_transpose, vec_map, Function.comp_def]
  have h := ((Bᵀ ⊗ₖ A).rescale_sub_mulVec_bijective q hK).comp
    (Matrix.vec_bijective (m := ι) (n := κ) (R := K⸨X⸩))
  apply (Matrix.vec_bijective.of_comp_iff' _).mp
  simpa only [Function.comp_def, ← he] using h

end Matrix
