/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
import Mathlib.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RingTheory.Length

/-!
# Compact induction quotients of finite-type representations

Using `Representation.compactInduction` and `Module.IsTorsion.isFiniteLength`, we construct
a compact induction quotient with finite-length coefficients in
`Representation.exists_compactInduction_surjective_of_finite`.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *On the cohomology of the p-adic analytic
  Drinfeld tower, II: representation-theoretic properties*, §1.1.2.
-/

public section

namespace Representation

open scoped MonoidAlgebra

variable {A G V : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V]
  [TopologicalSpace G] [SeparatelyContinuousMul G] {ρ : Representation A G V}

/-- If `G` admits a compact open subgroup, a smooth torsion representation of finite type
over the group algebra of a Noetherian ring of dimension at most one is a quotient of
compact induction from a compact open subgroup acting trivially on a finite-length module. -/
theorem exists_compactInduction_surjective_of_finite [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [IsSmooth ρ] [Module.Finite A[G] ρ.asModule]
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G)) (ht : Module.IsTorsion A V) :
    ∃ (U : OpenSubgroup G) (S : Submodule A V), IsCompact (U : Set G) ∧ IsFiniteLength A S ∧
      ∃ f : IntertwiningMap (trivial A (U : Subgroup G) S).compactInduction.toRepresentation ρ,
        Function.Surjective f := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := A[G]) (M := ρ.asModule)
  let v (i : Fin n) : V := ρ.asModuleEquiv (s i)
  let K := ⨅ i, ρ.stabilizer (v i)
  have hK : IsOpen (K : Set G) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i ↦ IsSmooth.isOpen_stabilizer (v i)
  obtain ⟨U₀, hU₀⟩ := hG
  let K₀ : OpenSubgroup G := ⟨K, hK⟩
  let U := U₀ ⊓ K₀
  have hU : IsCompact (U : Set G) := hU₀.inter_right K₀.isClosed
  have hUK : (U : Subgroup G) ≤ K := inf_le_right
  let S := Submodule.span A (Set.range v)
  have hS : S ≤ invariants (ρ.comp (U : Subgroup G).subtype) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (mem_invariants _ _).2 fun g ↦
      mem_stabilizer.1 (Subgroup.mem_iInf.1 (hUK g.property) i)
  have : Module.Finite A S := Module.Finite.span_of_finite A (Set.finite_range v)
  have htS : Module.IsTorsion A S := fun x ↦ by
    obtain ⟨a, ha⟩ := ht (x := (x : V))
    exact ⟨a, Subtype.ext ha⟩
  let f : IntertwiningMap (trivial A (U : Subgroup G) S) (ρ.comp (U : Subgroup G).subtype) :=
    S.subtype.intertwiningMap_of_isIntertwiningMap _ _ fun g x ↦
      ((mem_invariants _ _).1 (hS x.property) g).symm
  let F := f.compactInductionLift U.isOpen
  refine ⟨U, S, hU, htS.isFiniteLength, F, (F.equivLinearMapAsModule_surjective_iff).1 ?_⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hi : v i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨x, hx⟩ := f.mem_range_compactInductionLift_of_trivial U.isOpen ⟨v i, hi⟩
  refine ⟨(trivial A (U : Subgroup G) S).compactInduction.toRepresentation.asModuleEquiv.symm x, ?_⟩
  apply ρ.asModuleEquiv.injective
  rw [asModuleEquiv_apply, IntertwiningMap.equivLinearMapAsModule_apply, asModuleEquiv_symm_apply]
  exact hx

end Representation
