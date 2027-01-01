/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import TauCeti.RingTheory.Coherent.Basic
public import TauCeti.RingTheory.Flat.Balanced.Basic

import TauCeti.Algebra.Module.Opposite
import TauCeti.LinearAlgebra.FreeModule.RegularRightModule
import TauCeti.LinearAlgebra.Span.Pi
import TauCeti.RingTheory.Flat.Balanced.Projective

/-!
# Products of flat modules over noncommutative coherent rings

Chase's theorem characterizes coherence of a ring by flatness of products. Over a ring `A` which is
right coherent, every product of flat left `A`-modules is flat
(`TauCeti.Module.BalancedFlat.pi_of_isCoherentRing_mulOpposite`). Symmetrically, over a left
coherent ring every product of flat right modules is flat
(`TauCeti.Module.BalancedFlat.pi_of_isCoherentRing`), and `A` is left coherent as soon as every
power `A^I` is flat as a right module (`TauCeti.isCoherentRing_iff_forall_balancedFlat_pi`). If a
ring `R` is flat as a right module over a left coherent ring `A`, through a ring homomorphism
`A →+* R`, then so are its powers `R^I` (`TauCeti.Module.BalancedFlat.pi_of_scalars`).

Flatness is `TauCeti.Module.BalancedFlat`, for modules over a possibly noncommutative ring; a right
`A`-module is a module over `Aᵐᵒᵖ`. The commutative case of the first statement is
`Module.Flat.pi_of_isCoherentRing`. The noncommutative converse is a practical test for coherence,
since flatness, unlike finite presentation of ideals, can be checked by exactness arguments.

## References

* S. U. Chase, *Direct products of modules*, Trans. Amer. Math. Soc. 97 (1960), 457–473,
  Theorem 2.1.
* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  Theorem (4.47).
-/

public section

open MulOpposite

universe u

namespace TauCeti

namespace Module.BalancedFlat

variable {A : Type*} [Ring A] {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)]

/-- **Chase's theorem for left modules.** Over a right coherent ring, an arbitrary product of flat
left modules is flat. -/
instance pi_of_isCoherentRing_mulOpposite [IsCoherentRing Aᵐᵒᵖ] [∀ i, Module A (M i)]
    [∀ i, BalancedFlat A (M i)] : BalancedFlat A (∀ i, M i) := by
  refine (balancedFlat_iff_equational_criterion A _).mpr fun {n a x} hx ↦ ?_
  -- The coefficient vectors `b` with `∑ j, a j * b j = 0` form a finitely generated right module.
  obtain ⟨r, k, hk⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    ((_root_.Module.isCoherent_iff_forall_fg_ker.mp ‹IsCoherentRing Aᵐᵒᵖ›).2 n
      (Fintype.linearCombination Aᵐᵒᵖ fun j ↦ op (a j)))
  have hmem (b : Fin n → Aᵐᵒᵖ) :
      b ∈ Submodule.span Aᵐᵒᵖ (Set.range k) ↔ ∑ j, a j * unop (b j) = 0 := by
    rw [hk, LinearMap.mem_ker, Fintype.linearCombination_apply, ← unop_inj]
    simp
  -- Solve the relation in each component, over the common generators `k` of these vectors.
  have hsol (i : ι) : ∃ z : Fin r → M i, ∀ j, x j i = ∑ s, unop (k s j) • z s := by
    have hxi : ∑ j, a j • x j i = 0 := by simpa using congrFun hx i
    obtain ⟨m, b, z, hz, hb⟩ :=
      (balancedFlat_iff_equational_criterion A (M i)).mp inferInstance hxi
    let _ : Module Aᵐᵒᵖᵐᵒᵖ (M i) := opOpModule A (M i)
    simpa only [opOpModule_smul, unop_op] using
      exists_forall_eq_sum_op_smul_of_mem_span (x := (x · i)) (y := z) (b := fun l j ↦ op (b j l))
        (by simpa only [opOpModule_smul, unop_op] using hz)
        fun l ↦ (hmem _).mpr (by simpa using hb l)
  choose z hz using hsol
  refine ⟨r, fun j s ↦ unop (k s j), fun s i ↦ z i s, fun j ↦ funext fun i ↦ ?_, fun s ↦
    (hmem (k s)).mp (Submodule.subset_span ⟨s, rfl⟩)⟩
  simp [hz i j]

/-- **Chase's theorem for right modules.** Over a left coherent ring, an arbitrary product of flat
right modules is flat. -/
instance pi_of_isCoherentRing [IsCoherentRing A] [∀ i, Module Aᵐᵒᵖ (M i)]
    [∀ i, BalancedFlat Aᵐᵒᵖ (M i)] : BalancedFlat Aᵐᵒᵖ (∀ i, M i) :=
  have := (RingEquiv.opOp A).isCoherentRing_iff.mp ‹_›
  pi_of_isCoherentRing_mulOpposite

/-- Over a left coherent ring `A`, if `R` is flat as a right `A`-module through `i : A →+* R`, then
so is every power `R^I`, for the right action of `A` restricted along `i`. -/
theorem pi_of_scalars [IsCoherentRing A] {R : Type*} [Ring R] {i : A →+* R}
    [BalancedFlat Aᵐᵒᵖ (BalancedExtension.Scalars i)] (I : Type*) [Module Aᵐᵒᵖ (I → R)]
    (hN : ∀ (a : A) (n : I → R), op a • n = op (i a) • n) : BalancedFlat Aᵐᵒᵖ (I → R) :=
  .of_linearEquiv (M := I → BalancedExtension.Scalars i)
    { AddEquiv.piCongrRight fun _ : I ↦ BalancedExtension.Scalars.of i with
      map_smul' := fun a n ↦ funext fun k ↦ by
        induction a using MulOpposite.rec' with
        | _ a => simp [hN, BalancedExtension.Scalars.op_smul_of] }

end Module.BalancedFlat

/-- **Chase's characterization of coherent rings.** A ring `A` is left coherent if and only if
every power `A^I` is flat as a right `A`-module. It is enough to consider index sets `I` in the
universe of `A`. -/
theorem isCoherentRing_iff_forall_balancedFlat_pi {A : Type u} [Ring A] :
    IsCoherentRing A ↔ ∀ I : Type u, Module.BalancedFlat Aᵐᵒᵖ (I → A) := by
  refine ⟨fun _ I ↦ inferInstance, fun h ↦ ?_⟩
  rw [isCoherentRing_iff, _root_.Module.isCoherent_iff_forall_fg_ker]
  refine ⟨inferInstance, fun n f ↦ ?_⟩
  -- The tautological vector `x` in `A^(ker f)` satisfies the relation given by `f`.
  let x (j : Fin n) (v : LinearMap.ker f) : A := v.val j
  have hf (v : Fin n → A) : f v = ∑ j, v j * f (Pi.single j 1) := by
    have hs (j : Fin n) : (fun k ↦ if j = k then (1 : A) else 0) = Pi.single j 1 :=
      funext fun k ↦ by simp [Pi.single_apply, eq_comm]
    simpa only [hs, smul_eq_mul] using f.pi_apply_eq_sum_univ v
  have hx : ∑ j, op (f (Pi.single j 1)) • x j = 0 :=
    funext fun v ↦ by simpa [x] using (hf v).symm.trans v.property
  obtain ⟨m, b, z, hz, hb⟩ :=
    (Module.balancedFlat_iff_equational_criterion Aᵐᵒᵖ _).mp (h (LinearMap.ker f)) hx
  -- The finitely many coefficient vectors trivializing it generate `ker f`.
  refine Submodule.fg_iff_exists_fin_generating_family.mpr
    ⟨m, fun l j ↦ unop (b j l), le_antisymm (Submodule.span_le.mpr ?_) fun v hv ↦ ?_⟩
  · rintro _ ⟨l, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hf, ← op_inj]
    simpa using hb l
  · refine (Submodule.mem_span_range_iff_exists_fun A).mpr ⟨fun l ↦ z l ⟨v, hv⟩, funext fun j ↦ ?_⟩
    simpa [x] using (congrFun (hz j) ⟨v, hv⟩).symm

end TauCeti
