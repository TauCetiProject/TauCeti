/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Commensurated
public import TauCeti.RepresentationTheory.HeckeAlgebra.Convolution
public import TauCeti.RepresentationTheory.HeckeAlgebra.Level
public import TauCeti.RepresentationTheory.Smooth.Hecke.Corner
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution
public import TauCeti.RingTheory.Semisimple.Trace.Basic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Linear independence of trace distributions

Let `G` be a topological group in which the compact open subgroups of pro-order invertible in
an algebraically closed field `k` form a neighbourhood basis of `1`
(`TauCeti.HasCofinalUnitProOrder k G`); over `k = ℂ` this says that `G` is locally profinite.
This file proves that the trace distributions `Θ_π(f) = tr(π(f))` of pairwise non-isomorphic
irreducible smooth representations, whose invariants under compact open subgroups of invertible
pro-order are finite-dimensional, are linearly independent
(`Representation.linearIndependent_traceDistribution_flip`). These are the distribution characters
of irreducible admissible representations; their independence makes the coefficients of a finite
linear combination of characters well defined.

The proof is that of Casselman. Given finitely many such representations `π_i`, choose a compact
open subgroup `K` of invertible pro-order fixing a nonzero vector of each. The invariants `π_i^K`
are then pairwise non-isomorphic simple right modules over the Hecke algebra `H(G, K; k)`
(`TauCeti.HeckeAlgebraLevel.isSimpleModule_invariants` and
`TauCeti.HeckeAlgebraLevel.nonempty_equiv_iff_nonempty_invariants_equiv`), finite-dimensional over
`k`, so their trace functionals on `H(G, K; k)` are linearly independent by Burnside's theorem
(`IsSemisimpleModule.linearIndependent_trace_lsmul`). These functionals are read off from the
trace distributions: on the test function of a Hecke function `f` at level `K`, the trace
distribution is `μ(K)` times the trace on `V^K` of the Hecke operator of `f`
(`Representation.traceDistribution_toCompactlySupported`), and a nonzero Haar measure gives `K`
nonzero volume.

## Main results

* `Representation.traceDistribution_toCompactlySupported`: over any commutative ring, the trace
  distribution at the test function of a Hecke function `f` at a compact open level `K` is
  `μ(K)` times the trace of the Hecke operator `v ↦ ∑_{gK ∈ G/K} f g • ρ g v` on `V^K`.
* `Representation.linearIndependent_traceDistribution_flip`: **linear independence of
  characters.** For a nonzero Haar measure `μ`, the trace distributions `f ↦ Θ_{ρ_i}(f, μ)` of
  pairwise non-isomorphic irreducible smooth representations with finite-dimensional invariants
  at every level of invertible pro-order are linearly independent.
* `Representation.linearIndependent_traceDistribution`: the same for the trace distributions as
  bilinear forms in the test function and the Haar measure.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, 1995 draft, §2.3, Proposition 2.3.1, p. 25.
* H. Jacquet and R. P. Langlands, *Automorphic forms on GL(2)*, Lecture Notes in Mathematics
  114, Springer, 1970, Lemma 7.1.
-/

public section

noncomputable section

open MulOpposite TauCeti TauCeti.HaarMeasureWithValues Subgroup.HeckeFunctionAlgebra

namespace Representation

/-! ### The trace distribution at a Hecke function -/

section Level

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommGroup V] [Module A V] (ρ : Representation A G V) [ρ.IsSmooth]
  [ρ.HasFiniteProjectiveInvariants] (hG : HasCofinalUnitProOrder A G)

/-- **The trace distribution at a Hecke function.** For a compact open subgroup `K` whose
invariants `V^K` are finitely generated projective and a Hecke function `f` at level `K`, the
trace distribution at the test function of `f` is `μ(K)` times the trace on `V^K` of the Hecke
operator `v ↦ ∑_{gK ∈ G/K} f g • ρ g v`, which is the right action of the kernel of
`f^ι x = f x⁻¹` (`Subgroup.HeckeFunctionAlgebra.coe_rightAction_toLevelAlgEquiv_compInv`). The
instance `FiniteStabilizerOrbits G (G ⧸ K)` holds for every compact open `K`, by
`IsHeckeTriple.top_of_isCompact_of_isOpen`. -/
theorem traceDistribution_toCompactlySupported (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    [FiniteStabilizerOrbits G (G ⧸ (K : Subgroup G))]
    [Module.Finite A (invariants (ρ.comp (K : Subgroup G).subtype))]
    [Module.Projective A (invariants (ρ.comp (K : Subgroup G).subtype))]
    (f : (K : Subgroup G).HeckeFunctionAlgebra A) (μ : HaarMeasureWithValues A G) :
    ρ.traceDistribution hG (toCompactlySupported K hK f) μ =
      μ (K.toCompactOpens hK) * LinearMap.projectiveTrace A _
        (HeckeAlgebraLevel.rightAction ρ
          (op (toLevelAlgEquiv (K : Subgroup G) A (compInv (K : Subgroup G) A f)))) := by
  -- The test function of a Hecke function is invariant under left translation by `K`.
  have hf : toCompactlySupported K hK f ∈
      invariants ((compactlySupportedRep A G G A).comp (K : Subgroup G).subtype) := by
    intro x
    ext y
    simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
      compactlySupportedRep_apply_coe, smul_eq_mul, coe_toCompactlySupported]
    exact f.isHeckeFunction.mul_left y (K.inv_mem x.property)
  rw [traceDistribution_eq_projectiveTrace ρ hG K hf, ← smul_eq_mul, ← map_smul]
  congr 1
  ext v
  simp only [coe_integratedActionInvariants_apply, LinearMap.smul_apply, Submodule.coe_smul,
    coe_rightAction_toLevelAlgEquiv_compInv]
  exact integratedAction_toCompactlySupported K hK μ ρ f fun u hu ↦ v.property ⟨u, hu⟩

end Level

/-! ### Linear independence -/

section LinearIndependent

variable {k G : Type*} [Field k] [Group G] [TopologicalSpace G] (hG : HasCofinalUnitProOrder k G)
  {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsSmooth]

include hG in
/-- Finitely many smooth representations with nonzero carriers have nonzero invariants under a
common compact open subgroup of invertible pro-order. -/
private theorem exists_level_nontrivial (s : Finset ι) (hV : ∀ i ∈ s, Nontrivial (V i)) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ HasUnitProOrder k K ∧
      ∀ i ∈ s, Nontrivial (invariants ((ρ i).comp (K : Subgroup G).subtype)) := by
  classical
  choose v hv using fun i (hi : i ∈ s) ↦ haveI := hV i hi; exists_ne (0 : V i)
  -- The common stabilizer of the chosen vectors is an open subgroup.
  let W : OpenSubgroup G := s.attach.inf fun i ↦
    ⟨(ρ i).stabilizer (v i i.property), IsSmooth.isOpen_stabilizer _⟩
  obtain ⟨K, hKc, hKu, hKW⟩ := hG.exists_le W
  refine ⟨K, hKc, hKu, fun i hi ↦ nontrivial_of_ne ⟨v i hi, fun x ↦ ?_⟩ 0
    fun h ↦ hv i hi (congrArg Subtype.val h)⟩
  exact mem_stabilizer.1 (OpenSubgroup.toSubgroup_le.2
    (Finset.inf_le (Finset.mem_attach s ⟨i, hi⟩)) (hKW x.property))

variable {ρ} [IsAlgClosed k] [IsTopologicalGroup G] [T2Space G] [∀ i, (ρ i).IsIrreducible]
  [∀ i, (ρ i).HasFiniteProjectiveInvariants]

/-- **Linear independence of characters.** Over an algebraically closed field `k`, for a nonzero
`k`-valued Haar measure `μ`, the trace distributions `f ↦ Θ_{ρ_i}(f, μ)` of pairwise
non-isomorphic irreducible smooth representations `ρ_i`, whose invariants under compact open
subgroups of invertible pro-order are finite-dimensional, are linearly independent. -/
theorem linearIndependent_traceDistribution_flip
    (hρ : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) {μ : HaarMeasureWithValues k G}
    (hμ : μ ≠ 0) :
    LinearIndependent k fun i ↦ ((ρ i).traceDistribution hG).flip μ := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  obtain ⟨K, hKc, hKu, hK⟩ := exists_level_nontrivial hG ρ s fun j _ ↦
    IsIrreducible.nontrivial (ρ := ρ j) inferInstance
  have : CompactSpace (K : Subgroup G) := isCompact_iff_compactSpace.1 hKc
  have := IsHeckeTriple.top_of_isCompact_of_isOpen hKc K.isOpen
  -- The invariants of the `ρ j`, `j ∈ s`, are pairwise non-isomorphic simple finite-dimensional
  -- right `H(G, K; k)`-modules.
  let T : s → Type _ := fun j ↦ invariants ((ρ j).comp (K : Subgroup G).subtype)
  have : ∀ j : s, IsSimpleModule (HeckeAlgebraLevel G K k)ᵐᵒᵖ (T j) := fun j ↦
    have := hK j j.property
    HeckeAlgebraLevel.isSimpleModule_invariants K.isOpen hKu
  have : ∀ j : s, FiniteDimensional k (T j) := fun j ↦
    HasFiniteProjectiveInvariants.finite_invariants K hKc hKu
  have hT : Pairwise fun j j' : s ↦
      IsEmpty (T j ≃ₗ[(HeckeAlgebraLevel G K k)ᵐᵒᵖ] T j') := fun j j' hjj' ↦ by
    have := hK j j.property
    refine ⟨fun e ↦ (hρ (Subtype.coe_ne_coe.2 hjj')).false ?_⟩
    exact ((HeckeAlgebraLevel.nonempty_equiv_iff_nonempty_invariants_equiv K.isOpen hKu).2
      ⟨e⟩).some
  have hlin := Fintype.linearIndependent_iff.1
    (IsSemisimpleModule.linearIndependent_trace_lsmul (k := k) hT) (fun j ↦ c j) ?_
  · simpa using hlin ⟨i, hi⟩
  -- Evaluate the vanishing combination of trace distributions at Hecke functions of level `K`.
  ext h
  have hμK := apply_toCompactOpens_ne_zero hKc hKu hμ
  have hf := LinearMap.congr_fun hc
    (toCompactlySupported K hKc (compInv (K : Subgroup G) k
      ((toLevelAlgEquiv (K : Subgroup G) k).symm h.unop)))
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.flip_apply,
    LinearMap.zero_apply, smul_eq_mul] at hf
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, LinearMap.zero_apply, smul_eq_mul]
  rw [← Finset.sum_attach s] at hf
  refine (mul_eq_zero.1 ((Finset.mul_sum _ _ _).trans (Eq.trans ?_ hf))).resolve_left hμK
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have := HasFiniteProjectiveInvariants.projective_invariants (ρ := ρ j) K hKc hKu
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := ρ j) K hKc hKu
  -- `H(G, K; k)ᵐᵒᵖ` acts on `T j` through `HeckeAlgebraLevel.rightAction`.
  have hsmul : Algebra.lsmul k k (T j) h = HeckeAlgebraLevel.rightAction (ρ j) h :=
    LinearMap.ext fun v ↦ HeckeAlgebraLevel.smul_def (ρ j) h v
  rw [traceDistribution_toCompactlySupported, compInv_compInv, AlgEquiv.apply_symm_apply,
    op_unop, LinearMap.projectiveTrace_eq_trace, hsmul, mul_left_comm]

/-- **Linear independence of characters as bilinear forms.** Over an algebraically closed field,
the trace distributions of pairwise non-isomorphic irreducible smooth representations, whose
invariants under compact open subgroups of invertible pro-order are finite-dimensional, are
linearly independent as bilinear forms in the test function and the Haar measure. -/
theorem linearIndependent_traceDistribution
    (hρ : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) :
    LinearIndependent k fun i ↦ (ρ i).traceDistribution hG := by
  obtain ⟨K, hKc, hKu, -⟩ := hG.exists_openSubgroup_subset Filter.univ_mem
  have hμ : normalized k K hKc hKu ≠ 0 := fun h ↦ by
    simpa [h] using normalized_apply_self (A := k) (U₀ := K) hKc hKu
  refine LinearIndependent.of_comp (LinearMap.applyₗ (normalized k K hKc hKu) ∘ₗ
    LinearMap.lflip.toLinearMap) ?_
  simpa [Function.comp_def] using linearIndependent_traceDistribution_flip hG hρ hμ

end LinearIndependent

end Representation
