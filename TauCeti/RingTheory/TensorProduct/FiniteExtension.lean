/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.LinearAlgebra.Basis.Submodule
import TauCeti.Algebra.Algebra.Subalgebra.Basic
import TauCeti.FieldTheory.IntermediateField.Algebraic
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Finite fields of definition for finite-dimensional algebras

Let `L / K` be an algebraic extension of fields. A finite-dimensional `L`-algebra, which need not
be commutative, is defined over a finite subextension of `L / K`: the coordinates of `1` and of the
products of basis vectors are finitely many elements of `L`.

## Main result

* `Algebra.exists_finiteDimensional_subalgebra_baseChange`: for `L / K` algebraic, a
  finite-dimensional `L`-algebra `A` has a finite-dimensional `E`-subalgebra `B` whose inclusion
  in `A` is the base change to `L`, for some intermediate field `E` of `L / K` that is finite over
  `K`. In particular `L ⊗[E] B ≃ₐ[L] A`, by `IsBaseChange.algEquiv`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV₃*, §8, for the descent of finitely
  presented objects along a filtered colimit of rings.
-/

public section

open Module

namespace Algebra

/-- **A finite-dimensional algebra over an algebraic extension is defined over a finite
subextension.** If `L / K` is algebraic and `A` is a finite-dimensional `L`-algebra, then there are
an intermediate field `E` of `L / K`, finite over `K`, and a finite-dimensional `E`-subalgebra `B`
of `A` whose inclusion `B → A` is the base change to `L`. -/
theorem exists_finiteDimensional_subalgebra_baseChange (K L A : Type*) [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] [Ring A] [Algebra L A] [FiniteDimensional L A] :
    ∃ (E : IntermediateField K L) (B : Subalgebra E A), FiniteDimensional K E ∧
      FiniteDimensional E B ∧ IsBaseChange L B.val.toLinearMap := by
  let b := finBasis L A
  -- `E` contains the coordinates of `1` and of the products of basis vectors.
  let x : ((Fin _ × Fin _) × Fin _) ⊕ Fin _ → L :=
    Sum.elim (fun p ↦ b.repr (b p.1.1 * b p.1.2) p.2) (b.repr 1)
  obtain ⟨E, hE, y, hy⟩ := IntermediateField.exists_finiteDimensional_val_comp_eq (F := K) x
    fun i ↦ (Algebra.IsAlgebraic.isAlgebraic (x i)).isIntegral
  -- The `E`-span of the basis is a subalgebra.
  let M := Submodule.span E (Set.range b)
  have hone : (1 : A) ∈ M := (b.mem_span_iff_repr_mem E 1).mpr fun i ↦
    ⟨y (.inr i), congrFun hy (.inr i)⟩
  have hmul : M * M ≤ M := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact (b.mem_span_iff_repr_mem E _).mpr fun k ↦
      ⟨y (.inl ((i, j), k)), congrFun hy (.inl ((i, j), k))⟩
  let B := M.toSubalgebra hone fun _ _ hx hy ↦ hmul (Submodule.mul_mem_mul hx hy)
  -- The same vectors are a basis of `B` over `E` and of `A` over `L`.
  have hB : M = Subalgebra.toSubmodule B := (M.toSubalgebra_toSubmodule hone _).symm
  let c : Basis _ E B := (b.restrictScalars E).map
    ((LinearEquiv.ofEq _ _ hB).trans B.toSubmoduleEquiv)
  have hc (i) : B.val (c i) = b i := by simp [c]
  exact ⟨E, B, hE, .of_basis c, c.isBaseChange_of_map_basis b B.val.toLinearMap hc⟩

end Algebra
