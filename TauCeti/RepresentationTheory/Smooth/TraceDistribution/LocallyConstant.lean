/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.LocallyConstant
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.CharacterValue
import Mathlib.LinearAlgebra.Trace
import TauCeti.Topology.Algebra.Group.FiniteType

/-!
# The character of the locally constant functions on a compact homogeneous space

Let `H` be a closed subgroup of `G` with `G ⧸ H` compact, for instance a parabolic subgroup of a
reductive group over a local field. The space `LC(G ⧸ H, A)` of locally constant functions on
`G ⧸ H`, with `G` acting by translation, is the representation induced from the trivial
representation of `H`. Its character is supported on the elements with a fixed point on `G ⧸ H`,
that is, on the conjugates of elements of `H`.

For an open subgroup `K` the `K`-invariants are the functions on the finite set `K \ G / H`, hence
finite free. If `f` is a test function which is invariant under left translation by `K`, then the
diagonal entry of `f` at the orbit of `x` is `∫ f(h) 1_{Kx}(h⁻¹x) dμ(h)`. The integrand vanishes
unless `f` is nonzero at an element fixing a point of the orbit.

## Main results

* `TauCeti.hasFiniteProjectiveInvariants_locallyConstantRep`: the invariants under compact open
  subgroups are finite projective.
* `TauCeti.traceDistribution_locallyConstantRep_eq_zero`: the trace distribution vanishes on test
  functions supported on elements without fixed points.
* `TauCeti.hasCharacterValueAt_locallyConstantRep_zero`: the character has the value `0` at every
  element without fixed points.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §56.9.
* W. Casselman, *Characters and Jacquet modules*, Math. Ann. 230 (1977), 101–105.
-/

public section

open Function Filter Topology MulAction Representation LocallyConstant TauCeti.HaarMeasureWithValues

namespace TauCeti

variable {A G : Type*} [CommRing A] [Group G] [TopologicalSpace G] {H : Subgroup G}

variable (A H) in
/-- The locally constant functions on a compact homogeneous space have finite projective
invariants under compact open subgroups: they are functions on the finite set of orbits. -/
instance hasFiniteProjectiveInvariants_locallyConstantRep [SeparatelyContinuousMul G]
    [CompactSpace (G ⧸ H)] :
    (locallyConstantRep A G (G ⧸ H) A).HasFiniteProjectiveInvariants where
  finite_invariants K _ _ := .equiv (locallyConstantRepInvariantsEquiv A A H K).symm
  projective_invariants K _ _ := .of_equiv (locallyConstantRepInvariantsEquiv A A H K).symm

variable [IsTopologicalGroup G] [T2Space G]

/-- **The trace distribution of `LC(G ⧸ H, A)` vanishes away from the elements with fixed points.**
If no element of the support of `f` fixes a point of `G ⧸ H`, then `tr.dist(f, μ) = 0`. -/
theorem traceDistribution_locallyConstantRep_eq_zero [CompactSpace (G ⧸ H)]
    (hG : HasCofinalUnitProOrder A G) (f : compactlySupported A G A)
    (hf : ∀ g ∈ support f.val, ∀ x : G ⧸ H, g • x ≠ x) (μ : HaarMeasureWithValues A G) :
    (locallyConstantRep A G (G ⧸ H) A).traceDistribution hG f μ = 0 := by
  classical
  obtain ⟨K, hKc, hKu, -, hfK⟩ :=
    (compactlySupportedRep A G G A).exists_le_mem_invariants hG ⊤ f
  obtain ⟨_, _, htr⟩ := (locallyConstantRep A G (G ⧸ H) A)
    |>.traceDistribution_eq_projectiveTrace_of_isCompact hG hKc hKu hfK μ
  have := Fintype.ofFinite (orbitRel.Quotient (K : Subgroup G) (G ⧸ H))
  rw [htr, ← LinearMap.projectiveTrace_conj _ (locallyConstantRepInvariantsEquiv A A H K),
    LinearMap.projectiveTrace_eq_trace, LinearMap.trace_eq_matrix_trace A (Pi.basisFun A _),
    Matrix.trace]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  -- The diagonal entry at the orbit `q` of `x` is `∫ f(h) φ(h⁻¹ x) dμ(h)`, for `φ` the indicator
  -- function of `q`.
  set φ := (locallyConstantRepInvariantsEquiv A A H K).symm (Pi.single q 1) with hφ
  let ev := FunLike.evalLinearMap A (LocallyConstant (G ⧸ H) A) q.out
  have hdiag : LinearMap.toMatrix (Pi.basisFun A _) (Pi.basisFun A _)
      ((locallyConstantRepInvariantsEquiv A A H K).conj
        ((locallyConstantRep A G (G ⧸ H) A).integratedActionInvariants K ⟨f, hfK⟩ μ)) q q =
      ev (μ.integratedAction (locallyConstantRep A G (G ⧸ H) A) f φ) := by
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
      LinearEquiv.conj_apply_apply, locallyConstantRepInvariantsEquiv_apply,
      coe_integratedActionInvariants_apply, FunLike.evalLinearMap_apply]
  rw [Matrix.diag_apply, hdiag, integratedAction_apply, ← CompactOpensAddContent.integral_comp_comm]
  refine (congrArg μ.integral (Subtype.ext <| LocallyConstant.ext fun h ↦ ?_)).trans (map_zero _)
  by_contra hne
  have hfh : f.val h ≠ 0 := fun h0 ↦ hne (by simp [orbitIntegrand_apply, h0])
  have hφh : (φ : LocallyConstant (G ⧸ H) A) (h⁻¹ • q.out) ≠ 0 := fun h0 ↦
    hne (by simp [orbitIntegrand_apply, ev, h0])
  -- So `h⁻¹ x = k x` for some `k ∈ K`. Then `k h` fixes `k x`, and `f (k h) = f h ≠ 0`.
  have hq : (Quotient.mk'' (h⁻¹ • q.out) : orbitRel.Quotient (K : Subgroup G) (G ⧸ H)) = q := by
    by_contra hq
    exact hφh (by rw [hφ, coe_locallyConstantRepInvariantsEquiv_symm_apply, Pi.single_eq_of_ne hq])
  obtain ⟨k, hk⟩ : h⁻¹ • q.out ∈ orbit (K : Subgroup G) q.out :=
    Quotient.exact' (hq.trans q.out_eq'.symm)
  have hk' : (k : G) • q.out = h⁻¹ • q.out := by simpa [Subgroup.smul_def] using hk
  refine hf (k * h) ?_ ((k : G) • q.out) ?_
  · have : f.val (k * h) = f.val h := by simpa using congr(($(hfK k⁻¹)).val h)
    rwa [mem_support, this]
  · rw [hk', mul_smul, smul_inv_smul, hk']

/-- **The character of `LC(G ⧸ H, A)` vanishes at every element without fixed points** on the
compact Hausdorff space `G ⧸ H`. -/
theorem hasCharacterValueAt_locallyConstantRep_zero [IsClosed (H : Set G)] [CompactSpace (G ⧸ H)]
    (hG : HasCofinalUnitProOrder A G) {g : G} (hg : ∀ x : G ⧸ H, g • x ≠ x) :
    (locallyConstantRep A G (G ⧸ H) A).HasCharacterValueAt hG g 0 := by
  -- The elements with a fixed point form a closed set, by compactness of `G ⧸ H`.
  have hopen : IsOpen {g : G | ∀ x : G ⧸ H, g • x ≠ x} := by
    have hc : IsClosed {p : G × (G ⧸ H) | p.1 • p.2 = p.2} :=
      isClosed_eq continuous_smul continuous_snd
    convert (isClosedMap_fst_of_compactSpace _ hc).isOpen_compl using 1
    ext; simp
  exact (hasCharacterValueAt_iff _ hG).2 ⟨_, hopen.mem_nhds hg, fun f hf μ ↦ by
    rw [traceDistribution_locallyConstantRep_eq_zero hG f hf μ, zero_mul]⟩

end TauCeti
