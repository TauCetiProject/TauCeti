/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Commensurated
public import TauCeti.RepresentationTheory.Smooth.Hecke.Corner
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.Hecke
public import TauCeti.RingTheory.Semisimple.Trace.Basic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Linear independence of trace distributions

Let `G` be a topological group in which the compact open subgroups of pro-order invertible in
a field `k` form a neighbourhood basis of `1` (`TauCeti.HasCofinalUnitProOrder k G`); over `k = ℂ`
this says that `G` is locally profinite. This file studies the trace distributions
`Θ_π(f) = tr(π(f))` of irreducible smooth representations whose invariants under compact open
subgroups of invertible pro-order are finite-dimensional. These are the distribution characters of
irreducible admissible representations.

* If `k` is algebraically closed, the trace distributions of pairwise non-isomorphic representations
  are linearly independent (`TauCeti.linearIndependent_traceDistribution_flip`). This makes the
  coefficients of a finite linear combination of characters well defined.
* If `k` has characteristic zero, and is not necessarily algebraically closed, two representations
  with the same trace distribution are equivalent
  (`TauCeti.nonempty_equiv_of_traceDistribution_eq`).

The proof of linear independence is that of Casselman. Given finitely many such representations
`π_i`, choose a compact open subgroup `K` of invertible pro-order fixing a nonzero vector of each.
The invariants `π_i^K` are then pairwise non-isomorphic simple right modules over the Hecke algebra
`H(G, K; k)` (`TauCeti.HeckeAlgebraLevel.isSimpleModule_invariants` and
`TauCeti.HeckeAlgebraLevel.nonempty_equiv_iff_nonempty_invariants_equiv`), finite-dimensional over
`k`, so their trace functionals on `H(G, K; k)` are linearly independent by Burnside's theorem
(`IsSemisimpleModule.linearIndependent_trace_lsmul`). These functionals are read off from the trace
distributions: on the test function of a Hecke function `f` at level `K`, the trace distribution is
`μ(K)` times the trace on `V^K` of the Hecke operator of `f`
(`Representation.traceDistribution_toCompactlySupported`), and a nonzero Haar measure gives `K`
nonzero volume.

For the second statement, choose `K` fixing a nonzero vector of each of the two representations.
Their invariants under `K` are simple modules over `H(G, K; k)` with the same trace functional, and
in characteristic zero this makes them isomorphic
(`IsSemisimpleModule.nonempty_linearEquiv_of_trace_eq`).

## Main results

* `TauCeti.linearIndependent_traceDistribution_flip`: **linear independence of
  characters.** For a nonzero Haar measure `μ`, the trace distributions `f ↦ Θ_{ρ_i}(f, μ)` of
  pairwise non-isomorphic irreducible smooth representations with finite-dimensional invariants
  at every level of invertible pro-order are linearly independent.
* `TauCeti.linearIndependent_traceDistribution`: the same for the trace distributions as
  bilinear forms in the test function and the Haar measure.
* `TauCeti.nonempty_equiv_of_traceDistribution_eq`: over a field of characteristic zero, two such
  representations with the same trace distribution are equivalent.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, 1995 draft, §2.3, Proposition 2.3.1, p. 25.
* H. Jacquet and R. P. Langlands, *Automorphic forms on GL(2)*, Lecture Notes in Mathematics
  114, Springer, 1970, Lemma 7.1.
-/

public section

noncomputable section

open MulOpposite Representation TauCeti.HaarMeasureWithValues Subgroup.HeckeFunctionAlgebra

namespace TauCeti

/-! ### Linear independence -/

section LinearIndependent

variable {k G : Type*} [Field k] [Group G] [TopologicalSpace G] (hG : HasCofinalUnitProOrder k G)
  {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsSmooth]

include hG in
/-- Finitely many smooth representations with nonzero carriers have nonzero invariants under all
small enough open subgroups: under those contained in some compact open subgroup of invertible
pro-order, which can be taken inside a given open subgroup `U`. -/
private theorem exists_level_nontrivial (s : Finset ι) (hV : ∀ i ∈ s, Nontrivial (V i))
    (U : OpenSubgroup G) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ HasUnitProOrder k K ∧ K ≤ U ∧
      ∀ i ∈ s, ∀ L ≤ K, Nontrivial (invariants ((ρ i).comp (L : Subgroup G).subtype)) := by
  classical
  choose v hv using fun i (hi : i ∈ s) ↦ haveI := hV i hi; exists_ne (0 : V i)
  -- The common stabilizer of the chosen vectors is an open subgroup.
  let W : OpenSubgroup G := s.attach.inf fun i ↦
    ⟨(ρ i).stabilizer (v i i.property), IsSmooth.isOpen_stabilizer _⟩
  obtain ⟨K, hKc, hKu, hKW⟩ := hG.exists_le (U ⊓ W)
  refine ⟨K, hKc, hKu, hKW.trans inf_le_left, fun i hi L hL ↦
    nontrivial_of_ne ⟨v i hi, fun x ↦ ?_⟩ 0 fun h ↦ hv i hi (congrArg Subtype.val h)⟩
  exact mem_stabilizer.1 (OpenSubgroup.toSubgroup_le.2
    (Finset.inf_le (Finset.mem_attach s ⟨i, hi⟩)) (hKW (hL x.property)).2)

/-- The trace of a Hecke operator on the invariants under `K`, multiplied by the volume of `K`, is a
value of the trace distribution. -/
private theorem mul_trace_lsmul_invariants [IsTopologicalGroup G] [T2Space G] {V : Type*}
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} [ρ.IsSmooth]
    [ρ.HasFiniteProjectiveInvariants] {K : OpenSubgroup G} (hKc : IsCompact (K : Set G))
    [Module.Finite k (invariants (ρ.comp (K : Subgroup G).subtype))]
    [IsHeckeTriple (⊤ : Submonoid G) (K : Subgroup G) (K : Subgroup G)]
    (μ : HaarMeasureWithValues k G) (h : (HeckeAlgebraLevel G (K : Subgroup G) k)ᵐᵒᵖ) :
    μ (K.toCompactOpens hKc) * LinearMap.trace k _
        (Algebra.lsmul k k (invariants (ρ.comp (K : Subgroup G).subtype)) h) =
      ρ.traceDistribution hG (toCompactlySupported K hKc (compInv (K : Subgroup G) k
        ((toLevelAlgEquiv (K : Subgroup G) k).symm h.unop))) μ := by
  -- `H(G, K; k)ᵐᵒᵖ` acts on the invariants through `HeckeAlgebraLevel.rightAction`
  have hsmul : Algebra.lsmul k k _ h = HeckeAlgebraLevel.rightAction ρ h :=
    LinearMap.ext fun v ↦ HeckeAlgebraLevel.smul_def ρ h v
  rw [traceDistribution_toCompactlySupported, compInv_compInv, AlgEquiv.apply_symm_apply,
    op_unop, LinearMap.projectiveTrace_eq_trace, hsmul]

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
  obtain ⟨K, hKc, hKu, -, hK⟩ := exists_level_nontrivial hG ρ s
    (fun j _ ↦ IsIrreducible.nontrivial (ρ := ρ j) inferInstance) ⊤
  replace hK := fun j hj ↦ hK j hj K le_rfl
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
  rw [mul_left_comm, mul_trace_lsmul_invariants hG hKc]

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

/-! ### Characters determine irreducible representations -/

section Determine

variable {k G V W : Type*} [Field k] [CharZero k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W} [ρ.IsSmooth] [σ.IsSmooth]
  [ρ.IsIrreducible] [σ.IsIrreducible] [ρ.HasFiniteProjectiveInvariants]
  [σ.HasFiniteProjectiveInvariants]

/-- **An irreducible representation is determined by its character.** Over a field of characteristic
zero, two irreducible smooth representations, whose invariants under compact open subgroups of
invertible pro-order are finite-dimensional, are equivalent if their trace distributions agree for
one nonzero Haar measure. The field need not be algebraically closed. -/
theorem nonempty_equiv_of_traceDistribution_eq (hG : HasCofinalUnitProOrder k G)
    {μ : HaarMeasureWithValues k G} (hμ : μ ≠ 0)
    (h : ∀ f, ρ.traceDistribution hG f μ = σ.traceDistribution hG f μ) :
    Nonempty (ρ.Equiv σ) := by
  -- a level `K` at which both representations have nonzero invariants
  have := IsIrreducible.nontrivial (ρ := ρ) inferInstance
  have := IsIrreducible.nontrivial (ρ := σ) inferInstance
  obtain ⟨K₁, -, -, -, hρK⟩ := exists_level_nontrivial hG (fun _ : Unit ↦ ρ) {()}
    (fun _ _ ↦ inferInstance) ⊤
  obtain ⟨K, hKc, hKu, hK, hσK⟩ := exists_level_nontrivial hG (fun _ : Unit ↦ σ) {()}
    (fun _ _ ↦ inferInstance) K₁
  have := hρK () (Finset.mem_singleton_self _) K hK
  have := hσK () (Finset.mem_singleton_self _) K le_rfl
  have : CompactSpace (K : Subgroup G) := isCompact_iff_compactSpace.1 hKc
  have := IsHeckeTriple.top_of_isCompact_of_isOpen hKc K.isOpen
  have := HeckeAlgebraLevel.isSimpleModule_invariants (ρ := ρ) K.isOpen hKu
  have := HeckeAlgebraLevel.isSimpleModule_invariants (ρ := σ) K.isOpen hKu
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := ρ) K hKc hKu
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := σ) K hKc hKu
  -- the invariants have the same trace functional, so they are isomorphic Hecke modules
  refine (HeckeAlgebraLevel.nonempty_equiv_iff_nonempty_invariants_equiv K.isOpen hKu).2 <|
    IsSemisimpleModule.nonempty_linearEquiv_of_trace_eq (k := k) _ _ fun a ↦
      mul_left_cancel₀ (apply_toCompactOpens_ne_zero hKc hKu hμ) ?_
  rw [mul_trace_lsmul_invariants hG, mul_trace_lsmul_invariants hG, h]

end Determine

end TauCeti
