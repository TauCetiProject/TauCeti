/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Jacobson.Semiprimary
import TauCeti.LinearAlgebra.Trace.Nilpotent
import TauCeti.RepresentationTheory.Semisimple

/-!
# Matrix coefficients of a semisimple representation from its trace

Let `ρ` be a semisimple representation of a monoid `G` on a finite-dimensional vector space over a
field `k` of characteristic zero. This file proves that each matrix coefficient of `ρ` is a finite
linear combination of right translates of the trace: there are `h₁, …, hₙ` in `G` and `c₁, …, cₙ`
in `k` with

  `f (ρ g) = c₁ tr ρ (g h₁) + ⋯ + cₙ tr ρ (g hₙ)` for all `g`.

The reason is that the trace form on the image of the monoid algebra is nondegenerate. Thus the
regularity of the trace passes to the representation. If the trace is continuous, then `ρ` is
continuous. If the translates of the trace take values in finitely generated submodules of `k` over
a subring, then the matrix coefficients do so as well.

This is the argument that gives the continuity of the Langlands parameters of Lafforgue and of
Fargues and Scholze: the values of the excursion operators determine the parameter, and they are
continuous. For the general linear group the excursion operators give the trace.

## Main results

* `Representation.nondegenerate_trace_range_asAlgebraHom`: the trace form on the image of the
  monoid algebra is nondegenerate.
* `Representation.exists_forall_apply_eq_sum_trace`: the formula for the matrix coefficients.
* `Representation.mem_of_trace_mem`: a space of functions that is stable under right translations
  and contains the trace contains the matrix coefficients.
* `Representation.continuous_toMatrix_iff_continuous_trace`: continuity.
* `Representation.exists_fg_forall_apply_mem`: values in finitely generated submodules.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.3.8](https://arxiv.org/abs/2102.13459)
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, Proposition 11.7.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {k G V : Type*} [Field k] [CharZero k] [Monoid G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation]

/-- **The trace form on the image of the monoid algebra is nondegenerate**, for a semisimple
representation in characteristic zero: an element `a` of the monoid algebra acts by zero if the
trace of `b a` is zero for each `b`. -/
theorem nondegenerate_trace_range_asAlgebraHom {a : k[G]}
    (ha : ∀ b : k[G], LinearMap.trace k V (ρ.asAlgebraHom (b * a)) = 0) :
    ρ.asAlgebraHom a = 0 := by
  have := isSemisimpleRing_range_asAlgebraHom ρ
  let x : ρ.asAlgebraHom.range := ρ.asAlgebraHom.rangeRestrict a
  have hx : x ∈ Ideal.jacobson (⊥ : Ideal ρ.asAlgebraHom.range) := by
    refine Ideal.mem_jacobson_iff.mpr fun y ↦ ?_
    obtain ⟨b, rfl⟩ := ρ.asAlgebraHom.rangeRestrict_surjective y
    have hnil : IsNilpotent (ρ.asAlgebraHom.rangeRestrict b * x) := by
      refine (IsNilpotent.map_iff (f := ρ.asAlgebraHom.range.val) Subtype.val_injective).mp ?_
      have hba : ρ.asAlgebraHom.range.val (ρ.asAlgebraHom.rangeRestrict b * x) =
          ρ.asAlgebraHom (b * a) := (map_mul ρ.asAlgebraHom b a).symm
      rw [hba, LinearMap.isNilpotent_iff_forall_trace_pow_eq_zero]
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [← map_pow, pow_succ, ← mul_assoc]
      exact ha _
    obtain ⟨u, hu⟩ := hnil.isUnit_add_one
    refine ⟨(u⁻¹ : _ˣ), ?_⟩
    rw [Ideal.mem_bot, mul_assoc, ← mul_add_one, ← hu, Units.inv_mul, sub_self]
  rw [Ideal.jacobson_bot, IsSemisimpleRing.jacobson_eq_bot, Ideal.mem_bot] at hx
  exact congrArg Subtype.val hx

/-- Each linear form on the endomorphisms is, on the image of the monoid algebra, the trace of the
product with a fixed element of the monoid algebra. -/
theorem exists_forall_apply_asAlgebraHom_eq_trace (f : Module.End k V →ₗ[k] k) :
    ∃ a : k[G], ∀ b : k[G], f (ρ.asAlgebraHom b) =
      LinearMap.trace k V (ρ.asAlgebraHom (b * a)) := by
  let A := ρ.asAlgebraHom.range
  let T : A →ₗ[k] Module.Dual k A :=
    (LinearMap.mul k A).flip.compr₂ ((LinearMap.trace k V).comp A.val.toLinearMap)
  have hT (a b : k[G]) : T (ρ.asAlgebraHom.rangeRestrict a) (ρ.asAlgebraHom.rangeRestrict b) =
      LinearMap.trace k V (ρ.asAlgebraHom (b * a)) :=
    congrArg (LinearMap.trace k V) (map_mul ρ.asAlgebraHom b a).symm
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun x hx ↦ ?_
    obtain ⟨a, rfl⟩ := ρ.asAlgebraHom.rangeRestrict_surjective x
    exact Subtype.ext (ρ.nondegenerate_trace_range_asAlgebraHom fun b ↦ by
      rw [← hT, hx, LinearMap.zero_apply])
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := k) (V := A)).symm).mp hinj (f.comp A.val.toLinearMap)
  obtain ⟨a, rfl⟩ := ρ.asAlgebraHom.rangeRestrict_surjective x
  exact ⟨a, fun b ↦ by
    rw [← hT, hx]
    rfl⟩

/-- **The matrix coefficients are linear combinations of translates of the trace**, for a semisimple
representation in characteristic zero. -/
theorem exists_forall_apply_eq_sum_trace (f : Module.End k V →ₗ[k] k) :
    ∃ c : G →₀ k, ∀ g, f (ρ g) = c.sum fun h r ↦ r * LinearMap.trace k V (ρ (g * h)) := by
  obtain ⟨a, ha⟩ := ρ.exists_forall_apply_asAlgebraHom_eq_trace f
  refine ⟨a.coeff, fun g ↦ ?_⟩
  have h := ha (MonoidAlgebra.of k G g)
  rw [asAlgebraHom_of, map_mul, asAlgebraHom_of, ρ.asAlgebraHom_def, MonoidAlgebra.lift_apply] at h
  rw [h, Finsupp.sum, Finsupp.sum, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun h' _ ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul, map_mul ρ]

/-- A space of functions on `G` that is stable under right translations and contains the trace of a
semisimple representation contains each matrix coefficient of the representation. -/
theorem mem_of_trace_mem {S : Submodule k (G → k)}
    (hS : ∀ φ ∈ S, ∀ h, (fun g ↦ φ (g * h)) ∈ S) (hρ : (fun g ↦ LinearMap.trace k V (ρ g)) ∈ S)
    (f : Module.End k V →ₗ[k] k) : (fun g ↦ f (ρ g)) ∈ S := by
  obtain ⟨c, hc⟩ := ρ.exists_forall_apply_eq_sum_trace f
  have h : (fun g ↦ f (ρ g)) =
      ∑ h ∈ c.support, c h • fun g ↦ LinearMap.trace k V (ρ (g * h)) := by
    ext g
    rw [hc, Finsupp.sum, Finset.sum_apply]
    rfl
  rw [h]
  exact S.sum_mem fun h _ ↦ S.smul_mem _ (hS _ hρ h)

section Continuity

variable [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace k] [IsTopologicalRing k]

/-- Each matrix coefficient of a semisimple representation is continuous if the trace is
continuous. -/
theorem continuous_apply_of_continuous_trace (hρ : Continuous fun g ↦ LinearMap.trace k V (ρ g))
    (f : Module.End k V →ₗ[k] k) : Continuous fun g ↦ f (ρ g) := by
  obtain ⟨c, hc⟩ := ρ.exists_forall_apply_eq_sum_trace f
  simp only [hc, Finsupp.sum]
  exact continuous_finsetSum _ fun h _ ↦
    continuous_const.mul (hρ.comp (continuous_id.mul continuous_const))

/-- **A semisimple representation is continuous if and only if its trace is continuous**, in
characteristic zero. -/
theorem continuous_toMatrix_iff_continuous_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k V) : (Continuous fun g ↦ LinearMap.toMatrix b b (ρ g)) ↔
      Continuous fun g ↦ LinearMap.trace k V (ρ g) := by
  refine ⟨fun h ↦ ?_, fun h ↦ continuous_matrix fun i j ↦
    ρ.continuous_apply_of_continuous_trace h
      ((Matrix.entryLinearMap k k i j).comp (LinearMap.toMatrix b b).toLinearMap)⟩
  simp only [LinearMap.trace_eq_matrix_trace k b]
  exact h.matrix_trace

end Continuity

/-- **Values in finitely generated submodules.** Let `R` be a ring with a map to `k`, and let `U` be
a subset of `G`. If each right translate of the trace sends `U` to a finitely generated
`R`-submodule of `k`, then each matrix coefficient sends `U` to such a submodule. -/
theorem exists_fg_forall_apply_mem (R : Type*) [CommRing R] [Algebra R k] {U : Set G}
    (hU : ∀ h, ∃ M : Submodule R k, M.FG ∧ ∀ g ∈ U, LinearMap.trace k V (ρ (g * h)) ∈ M)
    (f : Module.End k V →ₗ[k] k) : ∃ N : Submodule R k, N.FG ∧ ∀ g ∈ U, f (ρ g) ∈ N := by
  classical
  obtain ⟨c, hc⟩ := ρ.exists_forall_apply_eq_sum_trace f
  choose M hM hUM using hU
  refine ⟨c.support.sup fun h ↦ Submodule.span R {c h} * M h,
    Submodule.fg_finset_sup _ _ fun h _ ↦ (Submodule.fg_span_singleton _).mul (hM h),
    fun g hg ↦ ?_⟩
  rw [hc, Finsupp.sum]
  exact Submodule.sum_mem _ fun h hh ↦
    (Finset.le_sup (f := fun h ↦ Submodule.span R {c h} * M h) hh)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (hUM h g hg))

end Representation
