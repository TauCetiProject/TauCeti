/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Submodule
public import TauCeti.LinearAlgebra.Pi.BlockTuple
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.Topology.LocallyConstant.Algebra

/-!
# Continuous additive homomorphisms out of a finite product

The coordinate decomposition `Pi.addMonoidHomAddEquiv` restricts to an `R`-linear equivalence
on continuous homomorphisms. It detects local constancy coordinatewise. For a product of copies
of a single monoid, summing inputs along the fibres of an index map pulls a homomorphism back
by repeating its coordinates. In multiplicative notation these sums are the block determinants
on a diagonal torus.
-/

public section

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (A : ι → Type*) [∀ i, AddCommMonoid (A i)] [∀ i, TopologicalSpace (A i)]
  (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [ContinuousAdd M] [ContinuousConstSMul R M]

/-- Restrict a continuous additive homomorphism on a finite product to its coordinate axes.
The inverse sums the coordinate homomorphisms. -/
def continuousAddHomPiEquiv :
    continuousAddHom (∀ i, A i) R M ≃ₗ[R] ∀ i, continuousAddHom (A i) R M where
  toFun f i := ⟨Pi.addMonoidHomAddEquiv A M f.val i, by
    rw [mem_continuousAddHom, funext (Pi.addMonoidHomAddEquiv_apply f.val i)]
    exact (mem_continuousAddHom.mp f.property).comp (continuous_single i)⟩
  invFun g := ⟨(Pi.addMonoidHomAddEquiv A M).symm (fun i ↦ (g i).val), by
    rw [mem_continuousAddHom, funext (Pi.addMonoidHomAddEquiv_symm_apply (fun i ↦ (g i).val))]
    exact continuous_finsetSum _ fun i _ ↦
      (mem_continuousAddHom.mp (g i).property).comp (continuous_apply i)⟩
  left_inv f := Subtype.ext ((Pi.addMonoidHomAddEquiv A M).symm_apply_apply f.val)
  right_inv g := funext fun i ↦ Subtype.ext (congrFun
    ((Pi.addMonoidHomAddEquiv A M).apply_symm_apply (fun j ↦ (g j).val)) i)
  map_add' f g := funext fun i ↦ Subtype.ext (congrFun
    (map_add (Pi.addMonoidHomAddEquiv A M) f.val g.val) i)
  map_smul' r f := by
    ext i x
    simp

variable {A R M}

/-- The coordinate homomorphism is evaluation on a single axis. -/
@[simp]
theorem continuousAddHomPiEquiv_apply (f : continuousAddHom (∀ i, A i) R M) (i : ι) (x : A i) :
    (continuousAddHomPiEquiv A R M f i).val x = f.val (Pi.single i x) :=
  Pi.addMonoidHomAddEquiv_apply f.val i x

/-- The homomorphism associated to a tuple evaluates by summing over the coordinates. -/
@[simp]
theorem continuousAddHomPiEquiv_symm_apply (g : ∀ i, continuousAddHom (A i) R M) (x : ∀ i, A i) :
    ((continuousAddHomPiEquiv A R M).symm g).val x = ∑ i, (g i).val (x i) :=
  Pi.addMonoidHomAddEquiv_symm_apply _ _

/-- A continuous additive homomorphism on a finite product is locally constant exactly when
each of its coordinate homomorphisms is locally constant. -/
@[simp]
theorem isLocallyConstant_continuousAddHomPiEquiv_symm_iff
    (g : ∀ i, continuousAddHom (A i) R M) :
    IsLocallyConstant ((continuousAddHomPiEquiv A R M).symm g).val ↔
      ∀ i, IsLocallyConstant (g i).val := by
  constructor
  · intro h i
    rw [← (continuousAddHomPiEquiv A R M).apply_symm_apply g,
      funext (continuousAddHomPiEquiv_apply _ i)]
    exact h.comp_continuous (continuous_single i)
  · intro h
    rw [funext (continuousAddHomPiEquiv_symm_apply g)]
    exact IsLocallyConstant.finsetSum _ fun i _ ↦ (h i).comp_continuous (continuous_apply i)

/-- Repeating the coordinate homomorphisms along `b` pulls back their sum along the map
which adds the inputs in each fibre of `b`. -/
theorem continuousAddHomPiEquiv_symm_funLeft_apply {κ B : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommMonoid B] [TopologicalSpace B] (b : ι → κ) (g : κ → continuousAddHom B R M)
    (x : ι → B) :
    ((continuousAddHomPiEquiv (fun _ : ι ↦ B) R M).symm (LinearMap.funLeft R _ b g)).val x =
      ((continuousAddHomPiEquiv (fun _ : κ ↦ B) R M).symm g).val
        (fun k ↦ ∑ i with b i = k, x i) := by
  simp only [continuousAddHomPiEquiv_symm_apply, LinearMap.funLeft_apply, map_sum]
  rw [← Finset.sum_fiberwise Finset.univ b (fun i ↦ (g (b i)).val (x i))]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ by
    rw [(Finset.mem_filter.mp hi).2]

/-- A character given by a block tuple evaluates on the two block determinants. The
formula includes the empty blocks at either end. -/
theorem continuousAddHomPiEquiv_symm_blockTuple_apply {G : Type*} [CommMonoid G]
    [TopologicalSpace G] {n j : ℕ}
    (a c : continuousAddHom (Additive G) R M) (t : Fin n → G) :
    ((continuousAddHomPiEquiv (fun _ : Fin n ↦ Additive G) R M).symm
        (blockTuple R _ n j (a, c))).val (fun i ↦ Additive.ofMul (t i)) =
      a.val (Additive.ofMul (∏ i with i.val < j, t i)) +
        c.val (Additive.ofMul (∏ i with j ≤ i.val, t i)) := by
  rw [blockTuple_eq_funLeft, continuousAddHomPiEquiv_symm_funLeft_apply,
    continuousAddHomPiEquiv_symm_apply, Fintype.sum_bool]
  simp [ofMul_prod]

end TauCeti
