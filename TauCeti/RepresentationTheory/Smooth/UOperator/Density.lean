/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Invariants.Scalar
import TauCeti.RingTheory.Semisimple.Burnside

/-!
# Density of the operators `U_g` on the invariants of irreducible representations

Let `K` be a compact subgroup of a topological group `G`, of pro-order invertible in the field `k`,
and let `U_g = e_K ∘ ρ(g)` be the operators on the invariants `V^K` of a smooth representation `ρ`
(`Representation.invariantsUOperator`). Let `V_i` be finitely many pairwise non-isomorphic
irreducible smooth representations. This file describes the linear span of the families `(U_g)_i`
in `∏ i, End_k(V_i^K)`: it carries a family of nonzero vectors `v_i ∈ V_i^K` to every family of
vectors of the `V_i^K`. If the `V_i^K` are finite-dimensional and the intertwining endomorphisms of
the `V_i` with `V_i^K ≠ 0` are scalars, for instance because `k` is algebraically closed, it is
everything. The subgroup `K` need not be open, and the Hecke algebra is not used.

For the proof, let `a = ∑ g, a_g g` be an element of the group algebra. For `v ∈ V_i^K` the average
`e_K (a v)` is `∑ g, a_g U_g v`. Jacobson density, applied to the simple modules `V_i` over the
group algebra (`IsSemisimpleModule.exists_forall_mem_smul_eq`), provides elements `a` with given
values at finitely many vectors, subject to linearity over the endomorphisms of the `V_i`.

## Main results

* `Representation.exists_mem_span_invariantsUOperator_forall_apply_eq`: the span of the `(U_g)_i`
  carries a family `(v_i)_i` to every family `(w_i)_i` with `w_i = 0` whenever `v_i = 0`.
* `Representation.span_range_invariantsUOperator_eq_top_of_algebraMap_intertwiningMap_surjective`:
  if the `V_i^K` are finite-dimensional and the intertwining endomorphisms of the `V_i` with
  `V_i^K ≠ 0` are scalars, then the families `(U_g)_i` span `∏ i, End_k(V_i^K)`.
* `Representation.span_range_invariantsUOperator_eq_top`: the case of an algebraically closed field,
  where Schur's lemma provides the hypothesis on the endomorphisms of the `V_i` with `V_i^K ≠ 0`.

## References

* J. N. Bernstein, *Representations of `p`-adic groups* (lectures at Harvard University, written by
  K. E. Rumelhart, 1992), Chapter II, §1.4.
-/

public section

open Module
open scoped MonoidAlgebra

namespace Representation

variable {k G : Type*} [Field k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {K : Subgroup G} [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K)

variable {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {ρ : ∀ i, Representation k G (V i)} [∀ i, IsSmooth (ρ i)]

/-- For `a` in the group algebra, the operators `v ↦ e_K (a v)` on the `V_i^K` are a linear
combination of the operators `U_g`. -/
private theorem exists_mem_span_coe_apply_eq_smoothAverage (a : k[G]) :
    ∃ e ∈ Submodule.span k (Set.range fun g i ↦ (ρ i).invariantsUOperator K hK g),
      ∀ i, ∀ v : invariants ((ρ i).comp K.subtype),
        (e i v : V i) = smoothAverage ((ρ i).comp K.subtype) hK ((ρ i).asAlgebraHom a v) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add a b ha hb =>
    obtain ⟨e, he, h⟩ := ha
    obtain ⟨e', he', h'⟩ := hb
    exact ⟨e + e', add_mem he he', fun i v ↦ by simp [h, h']⟩
  | single g c =>
    exact ⟨_, Submodule.smul_mem _ c (Submodule.subset_span ⟨g, rfl⟩), fun i v ↦ by
      simp [uOperator_apply]⟩

variable [Finite ι] [∀ i, (ρ i).IsIrreducible]
  (hne : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))

include hne

/-- **Interpolation.** For each `i` let `f_i` be an endomorphism of `V_i` that commutes with
`End_{k[G]}(V_i)`, and let `s_i` be a finite subset of `V_i^K`. Then one element of the span of the
families `(U_g)_i` agrees with `f_i` at all vectors of `s_i` that `f_i` carries into `V_i^K`. -/
private theorem exists_mem_span_forall_mem_apply_eq
    (f : ∀ i, Module.End (Module.End k[G] (ρ i).asModule) (ρ i).asModule)
    (s : ∀ i, Finset (invariants ((ρ i).comp K.subtype))) :
    ∃ e ∈ Submodule.span k (Set.range fun g i ↦ (ρ i).invariantsUOperator K hK g),
      ∀ i, ∀ v ∈ s i, ∀ w : invariants ((ρ i).comp K.subtype),
        f i ((ρ i).asModuleEquiv.symm v) = (ρ i).asModuleEquiv.symm w → e i v = w := by
  classical
  obtain ⟨a, ha⟩ := IsSemisimpleModule.exists_forall_mem_smul_eq
    (hne.mono fun _ _ h ↦ TauCeti.subsingleton_linearMap_of_isEmpty_linearEquiv
      (TauCeti.Representation.isEmpty_equiv_iff.mp h)) f
    fun i ↦ (s i).image fun v : invariants ((ρ i).comp K.subtype) ↦ (ρ i).asModuleEquiv.symm v
  obtain ⟨e, he, h⟩ := exists_mem_span_coe_apply_eq_smoothAverage (ρ := ρ) hK a
  refine ⟨e, he, fun i v hv w hw ↦ Subtype.ext ?_⟩
  have hav := congrArg (ρ i).asModuleEquiv ((ha i _ (Finset.mem_image_of_mem _ hv)).trans hw)
  rw [asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hav
  rw [h, hav, smoothAverage_apply_of_mem_invariants _ hK w.property]

/-- **The operators `U_g` act cyclically on the invariants of several irreducible representations.**
Let `V_i` be finitely many pairwise non-isomorphic irreducible smooth representations, and let `v_i`
and `w_i` be vectors of `V_i^K` with `w_i = 0` whenever `v_i = 0`. Then one linear combination of
the families `(U_g)_i` carries every `v_i` to `w_i`. -/
theorem exists_mem_span_invariantsUOperator_forall_apply_eq
    (v w : ∀ i, invariants ((ρ i).comp K.subtype)) (hvw : ∀ i, v i = 0 → w i = 0) :
    ∃ e ∈ Submodule.span k (Set.range fun g i ↦ (ρ i).invariantsUOperator K hK g),
      ∀ i, e i (v i) = w i := by
  have hr (i : ι) : ∃ r : k[G],
      r • (ρ i).asModuleEquiv.symm (v i) = (ρ i).asModuleEquiv.symm (w i) := by
    by_cases hv : v i = 0
    · exact ⟨0, by rw [hvw i hv, zero_smul, ZeroMemClass.coe_zero, map_zero]⟩
    · exact IsSimpleModule.toSpanSingleton_surjective k[G]
        ((ρ i).asModuleEquiv.symm.map_ne_zero_iff.2 fun h ↦ hv (Subtype.ext h)) _
  choose r hr using hr
  obtain ⟨e, he, h⟩ := exists_mem_span_forall_mem_apply_eq hK hne
    (fun i ↦ Module.toModuleEnd (Module.End k[G] (ρ i).asModule) (ρ i).asModule (r i))
    fun i ↦ {v i}
  exact ⟨e, he, fun i ↦ h i _ (Finset.mem_singleton_self _) _ (hr i)⟩

/-- **Burnside's theorem for the operators `U_g`.** Let `V_i` be finitely many pairwise
non-isomorphic irreducible smooth representations with finite-dimensional invariants `V_i^K`, such
that the intertwining endomorphisms of each `V_i` with `V_i^K ≠ 0` are scalars. Then the families
`(U_g)_i` span `∏ i, End_k(V_i^K)`. -/
theorem span_range_invariantsUOperator_eq_top_of_algebraMap_intertwiningMap_surjective
    [∀ i, FiniteDimensional k (invariants ((ρ i).comp K.subtype))]
    (hEnd : ∀ i, Nontrivial (invariants ((ρ i).comp K.subtype)) →
      Function.Surjective (algebraMap k (IntertwiningMap (ρ i) (ρ i)))) :
    Submodule.span k (Set.range fun g i ↦ (ρ i).invariantsUOperator K hK g) = ⊤ := by
  classical
  refine eq_top_iff.2 fun φ _ ↦ ?_
  -- `φ i` extends to an endomorphism of `V_i`, which is linear over the scalars `End_{k[G]}(V_i)`.
  have hφ (i : ι) : ∃ F : Module.End (Module.End k[G] (ρ i).asModule) (ρ i).asModule,
      ∀ v : invariants ((ρ i).comp K.subtype),
        F ((ρ i).asModuleEquiv.symm v) = (ρ i).asModuleEquiv.symm (φ i v) := by
    rcases subsingleton_or_nontrivial (invariants ((ρ i).comp K.subtype)) with _ | h
    · exact ⟨0, fun v ↦ by simp only [Subsingleton.elim v 0, map_zero, ZeroMemClass.coe_zero]⟩
    obtain ⟨f, hf⟩ := (Submodule.subtype _ ∘ₗ φ i).exists_extend
    obtain ⟨F, hF⟩ := exists_end_asModule_apply_eq (hEnd i h) f
    exact ⟨F, fun v ↦ (hF v).trans (congrArg (ρ i).asModuleEquiv.symm (LinearMap.congr_fun hf v))⟩
  choose f hf using hφ
  let b (i : ι) := finBasis k (invariants ((ρ i).comp K.subtype))
  obtain ⟨e, he, h⟩ := exists_mem_span_forall_mem_apply_eq hK hne f fun i ↦ Finset.univ.image (b i)
  suffices e = φ from this ▸ he
  exact funext fun i ↦ (b i).ext fun j ↦
    h i _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) _ (hf i (b i j))

/-- **Burnside's theorem for the operators `U_g` over an algebraically closed field.** Let `V_i` be
finitely many pairwise non-isomorphic irreducible smooth representations over an algebraically
closed field. If the invariants `V_i^K` are finite-dimensional, then the families `(U_g)_i` span
`∏ i, End_k(V_i^K)`. -/
theorem span_range_invariantsUOperator_eq_top [IsAlgClosed k]
    [∀ i, FiniteDimensional k (invariants ((ρ i).comp K.subtype))] :
    Submodule.span k (Set.range fun g i ↦ (ρ i).invariantsUOperator K hK g) = ⊤ :=
  span_range_invariantsUOperator_eq_top_of_algebraMap_intertwiningMap_surjective hK hne fun i _ ↦
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_finiteDimensional_invariants
      (ρ := ρ i) K.subtype).surjective

end Representation
