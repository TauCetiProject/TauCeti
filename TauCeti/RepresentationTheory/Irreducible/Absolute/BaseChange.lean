/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.MonoidAlgebra.Center
import TauCeti.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.LinearAlgebra.Matrix.Spanning

/-!
# Absolute irreducibility under extension of scalars

Let `ρ` be a representation of a monoid on a finite free module over a commutative ring `A`. If
the fibre of `ρ` over some field `k` is absolutely irreducible, so is its fibre over every field
`K` into which `A` embeds: in coordinates, some `n²` of the matrices `ρ g` have a determinant that
is nonzero in `k`, hence in `K`. Over a field `A = k`, applied to `k` itself, this says that
absolute irreducibility is unchanged by extension of scalars to any field.

Conversely, when the operators `ρ g` span the endomorphisms of the generic fibre `K ⊗_A V`, for
`K` the fraction field of `A`, their `A`-span need not be all of `End_A(V)`, but it contains
`d • End_A(V)` for a single nonzero divisor `d` of `A`: the quotient of `End_A(V)` by this span is
finitely generated and vanishes after inverting the nonzero divisors. For a lattice over a discrete
valuation ring this bounds, uniformly in `m`, how far the reductions modulo `ϖ ^ m` are from being
absolutely irreducible.

## Main results

* `Representation.isAbsolutelyIrreducible_baseChange_of_baseChange`: absolute irreducibility of one
  fibre of a representation on a finite free module passes to every field containing the ring.
* `Representation.asAlgebraHom_eq_zero_or_eq_one_of_isAbsolutelyIrreducible_baseChange`: a central
  idempotent of the monoid algebra over `A` acts as `0` or `1` when some fibre over a field
  containing `A` is absolutely irreducible.
* `Representation.asAlgebraHom_baseChange_mapRingHom_eq_one`: such an idempotent acting nontrivially
  acts as the identity after every extension of scalars.
* `Representation.isAbsolutelyIrreducible_baseChange_iff`: over a field, a representation is
  absolutely irreducible exactly when its extension of scalars to a field is.
* `Representation.exists_mem_nonZeroDivisors_smul_top_le_span_range`: if the operators `ρ g` span
  the endomorphisms of the generic fibre, then their `A`-span contains `d • End_A(V)` for some
  nonzero divisor `d`.
-/

public section

open TensorProduct
open scoped Pointwise

namespace Representation

section Ring

variable {A G V : Type*} [CommRing A] [Monoid G] [AddCommGroup V] [Module A V]
  {ρ : Representation A G V}

/-- After extending scalars to a field `L`, the operators `ρ g` span the endomorphisms exactly
when their matrix coordinates in a basis `b`, read in `L`, span the coordinate space. -/
private theorem span_range_baseChange_eq_top_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι A V) (L : Type*) [Field L] [Algebra A L] :
    Submodule.span L (Set.range (baseChange L ρ)) = ⊤ ↔
      Submodule.span L (Set.range fun g ↦ algebraMap A L ∘ fun ij : ι × ι ↦
        LinearMap.toMatrix b b (ρ g) ij.1 ij.2) = ⊤ := by
  -- Matrices on `End_L(L ⊗ V)` in the basis extended from `b`.
  let M := LinearMap.toMatrix (Algebra.TensorProduct.basis L b) (Algebra.TensorProduct.basis L b)
  rw [← Submodule.map_eq_top_iff (e := M), ← Submodule.span_image, ← Set.range_comp,
    Matrix.span_range_eq_top_iff_span_range_uncurry]
  refine Eq.congr_left (congrArg _ (congrArg Set.range (funext fun g ↦ funext fun ij ↦ ?_)))
  simp [M, LinearMap.toMatrix_baseChange]

/-- **Absolute irreducibility spreads from one fibre to the generic fibre.** For a representation
of a monoid on a finite free module over a commutative ring `A`, if the fibre over some field `k`
is absolutely irreducible, then so is the fibre over every field `K` into which `A` embeds. -/
theorem isAbsolutelyIrreducible_baseChange_of_baseChange [Module.Free A V] [Module.Finite A V]
    {k K : Type*} [Field k] [Field K] [Algebra A k] [Algebra A K] [FaithfulSMul A K]
    (h : (baseChange k ρ).IsAbsolutelyIrreducible) : (baseChange K ρ).IsAbsolutelyIrreducible := by
  classical
  have : Nontrivial A := (algebraMap A k).domain_nontrivial
  have hpos := h.finrank_pos
  rw [Module.finrank_baseChange] at hpos
  refine ⟨by rwa [Module.finrank_baseChange], ?_⟩
  have h' := h.span_range_eq_top
  rw [span_range_baseChange_eq_top_iff (Module.Free.chooseBasis A V)] at h' ⊢
  exact TauCeti.span_range_algebraMap_comp_eq_top_of_span_eq_top h'

/-- **Central idempotents act as `0` or `1`.** Let `ρ` be a representation of a monoid on a free
module over a commutative ring `A` whose fibre over a field `K` containing `A` is absolutely
irreducible. Then a central idempotent of `A[G]` acts on it as `0` or as `1`. -/
theorem asAlgebraHom_eq_zero_or_eq_one_of_isAbsolutelyIrreducible_baseChange [Module.Free A V]
    (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K]
    (hρ : (baseChange K ρ).IsAbsolutelyIrreducible) {f : MonoidAlgebra A G}
    (hf : IsIdempotentElem f) (hfc : f ∈ Subalgebra.center A (MonoidAlgebra A G)) :
    ρ.asAlgebraHom f = 0 ∨ ρ.asAlgebraHom f = 1 := by
  rcases asAlgebraHom_eq_zero_or_eq_one_of_span_range_eq_top hρ.span_range_eq_top
    (hf.map (MonoidAlgebra.mapRingHom G (algebraMap A K)))
    (MonoidAlgebra.mapRingHom_mem_center G (algebraMap A K) hfc) with h | h
  · exact .inl ((LinearMap.baseChange_inj (R := A) (S := K) (M := V) (N := V)).1
      (by rw [← asAlgebraHom_baseChange_mapRingHom, h, LinearMap.baseChange_zero]))
  · exact .inr ((LinearMap.baseChange_inj (R := A) (S := K) (M := V) (N := V)).1
      (by rw [← asAlgebraHom_baseChange_mapRingHom, h, LinearMap.baseChange_one]))

/-- **A central idempotent acting nontrivially acts as `1` after every extension of scalars.** Let
`ρ` be a representation of a monoid on a free module over a commutative ring `A` whose fibre over a
field `K` containing `A` is absolutely irreducible. A central idempotent of `A[G]` that does not act
on `ρ` as `0` acts as the identity on `B ⊗_A V` for every commutative `A`-algebra `B`. -/
theorem asAlgebraHom_baseChange_mapRingHom_eq_one [Module.Free A V] (K : Type*) [Field K]
    [Algebra A K] [FaithfulSMul A K] (hρ : (baseChange K ρ).IsAbsolutelyIrreducible)
    {f : MonoidAlgebra A G} (hf : IsIdempotentElem f)
    (hfc : f ∈ Subalgebra.center A (MonoidAlgebra A G)) (hfρ : ρ.asAlgebraHom f ≠ 0)
    (B : Type*) [CommRing B] [Algebra A B] :
    (baseChange B ρ).asAlgebraHom (MonoidAlgebra.mapRingHom G (algebraMap A B) f) = 1 := by
  have hone : ρ.asAlgebraHom f = 1 :=
    (asAlgebraHom_eq_zero_or_eq_one_of_isAbsolutelyIrreducible_baseChange K hρ hf
      hfc).resolve_left hfρ
  rw [asAlgebraHom_baseChange_mapRingHom, hone, Module.End.one_eq_id, LinearMap.baseChange_id,
    Module.End.one_eq_id]

/-- **The span of a representation with spanning generic fibre has bounded index.** Let `ρ` be a
representation on a finite free module `V` over a commutative ring `A` with fraction field `K`. If
the operators of the generic fibre `K ⊗_A V` span `End_K(K ⊗_A V)`, for instance when it is
absolutely irreducible, then some nonzero divisor `d` of `A` multiplies every endomorphism of `V`
into the `A`-span of the operators `ρ g`. -/
theorem exists_mem_nonZeroDivisors_smul_top_le_span_range [Module.Free A V] [Module.Finite A V]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (h : Submodule.span K (Set.range (baseChange K ρ)) = ⊤) :
    ∃ d ∈ nonZeroDivisors A, d • (⊤ : Submodule A (Module.End A V)) ≤
      Submodule.span A (Set.range ρ) := by
  -- Extension of scalars `End_A(V) → End_K(K ⊗_A V)` is a localization at the nonzero divisors.
  have j := TensorProduct.isBaseChange A V K
  have he (f : Module.End A V) : j.endHom f = f.baseChange K := by
    refine TensorProduct.AlgebraTensorModule.ext fun a v ↦ ?_
    have hf := j.endHom_comp_apply f v
    simp only [TensorProduct.mk_apply] at hf
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', LinearMap.map_smul, hf,
      LinearMap.map_smul, LinearMap.baseChange_tmul]
  have : IsLocalizedModule (nonZeroDivisors A) j.endHom :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors A) K _).mpr j.end
  -- So the quotient of `End_A(V)` by the span is torsion, and, being finite, has a single
  -- nonzero annihilator.
  have htop : (Submodule.span A (Set.range ρ)).localized' K (nonZeroDivisors A) j.endHom = ⊤ := by
    rw [Submodule.localized'_span, ← Set.range_comp, ← h]
    congr 2
    ext g : 1
    simp [he]
  obtain ⟨d, hd, hd0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
    (((Submodule.span A (Set.range ρ)).isTorsion'_quotient_iff_localized'_eq_top (A := K)
      (N := K ⊗[A] V →ₗ[K] K ⊗[A] V) (nonZeroDivisors A) j.endHom).mpr htop)
  refine ⟨d, hd0, fun x hx ↦ ?_⟩
  obtain ⟨y, -, rfl⟩ := hx
  rw [← Submodule.Quotient.mk_eq_zero, DistribSMul.toLinearMap_apply,
    Submodule.Quotient.mk_smul]
  exact Submodule.mem_annihilator.mp hd _ Submodule.mem_top

end Ring

section Field

variable {k K G V : Type*} [Field k] [Field K] [Algebra k K] [Monoid G] [AddCommGroup V]
  [Module k V]

/-- **Absolute irreducibility is invariant under extension of scalars.** A representation over a
field `k` is absolutely irreducible exactly when its extension of scalars to a field `K` is. -/
@[simp]
theorem isAbsolutelyIrreducible_baseChange_iff {ρ : Representation k G V} :
    (baseChange K ρ).IsAbsolutelyIrreducible ↔ ρ.IsAbsolutelyIrreducible := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : FiniteDimensional k V := Module.finite_of_finrank_pos <| by
      simpa only [Module.finrank_baseChange] using h.finrank_pos
    exact ρ.baseChangeSelfEquiv.isAbsolutelyIrreducible_iff.mp
      (isAbsolutelyIrreducible_baseChange_of_baseChange (K := k) h)
  · have := h.finiteDimensional
    exact isAbsolutelyIrreducible_baseChange_of_baseChange (k := k)
      (ρ.baseChangeSelfEquiv.isAbsolutelyIrreducible_iff.mpr h)

end Field

end Representation
