/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.LinearAlgebra.Matrix.Spanning
import TauCeti.RepresentationTheory.Irreducible

/-!
# Absolute irreducibility under extension of scalars

Let `ρ` be a representation of a monoid on a finite free module over a commutative ring `A`. If
the fibre of `ρ` over some field `k` is absolutely irreducible, so is its fibre over every field
`K` into which `A` embeds: in coordinates, some `n²` of the matrices `ρ g` have a determinant that
is nonzero in `k`, hence in `K`. Over a field `A = k`, applied to `k` itself, this says that
absolute irreducibility is unchanged by extension of scalars to any field.

## Main results

* `Representation.isAbsolutelyIrreducible_baseChange_of_baseChange`: absolute irreducibility of one
  fibre of a representation on a finite free module passes to every field containing the ring.
* `Representation.asAlgebraHom_eq_zero_or_one_of_mem_center`: a central idempotent of the monoid
  algebra over `A` acts as `0` or `1` when some fibre over a field containing `A` is absolutely
  irreducible.
* `Representation.isAbsolutelyIrreducible_baseChange_iff`: over a field, a representation is
  absolutely irreducible exactly when its extension of scalars to a field is.
-/

public section

open TensorProduct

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
theorem asAlgebraHom_eq_zero_or_one_of_mem_center [Module.Free A V] (K : Type*) [Field K]
    [Algebra A K] [FaithfulSMul A K] (hρ : (baseChange K ρ).IsAbsolutelyIrreducible)
    {f : MonoidAlgebra A G} (hf : IsIdempotentElem f)
    (hfc : f ∈ Subalgebra.center A (MonoidAlgebra A G)) :
    ρ.asAlgebraHom f = 0 ∨ ρ.asAlgebraHom f = 1 := by
  have := hρ.isIrreducible.nontrivial
  have hcomm (g : G) : Commute ((ρ.asAlgebraHom f).baseChange K) (baseChange K ρ g) := by
    have h : Commute (ρ.asAlgebraHom f) (ρ g) := by
      rw [← ρ.asAlgebraHom_of g]
      exact Commute.map (show Commute f (.of A G g) from (Subalgebra.mem_center_iff.1 hfc _).symm) _
    rw [baseChange_apply]
    exact h.map (Module.End.baseChangeHom A K V)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_commute_of_span_range_eq_top hρ.span_range_eq_top hcomm
  have hidem : IsIdempotentElem ((ρ.asAlgebraHom f).baseChange K) :=
    (hf.map ρ.asAlgebraHom).map (Module.End.baseChangeHom A K V)
  have hcc : IsIdempotentElem c := by
    rw [← hc, IsIdempotentElem, smul_mul_smul_comm, one_mul] at hidem
    exact smul_left_injective K (M := Module.End K (TensorProduct A K V)) one_ne_zero hidem
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hcc with rfl | rfl
  · exact .inl ((LinearMap.baseChange_inj (R := A) (S := K) (M := V) (N := V)).1
      (by simpa using hc.symm))
  · exact .inr ((LinearMap.baseChange_inj (R := A) (S := K) (M := V) (N := V)).1
      (by simpa [Module.End.one_eq_id] using hc.symm))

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
