/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Induction.Invariants
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.CharacterValue
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.RepresentationTheory.Induction.Mackey.Topology
import TauCeti.Topology.Algebra.Group.FiniteType
import TauCeti.Topology.Algebra.GroupAction.Stabilizer
import TauCeti.LinearAlgebra.Trace.Projective

/-!
# The character of an induced representation at elements without fixed points

Let `H` be a closed subgroup of `G` with `G ⧸ H` compact, for instance a parabolic subgroup of a
reductive group over a local field, and let `σ` be a representation of `H`. The character of the
smooth induction `Ind_H^G σ` is supported on the elements with a fixed point on `G ⧸ H`, that is, on
the conjugates of elements of `H`.

For an open subgroup `K` the `K`-invariants of `Ind_H^G σ` are the finite product, over the double
cosets `H c K`, of the invariants of `σ` under `H ∩ c K c⁻¹`
(`Representation.invariantsSmoothVectorsCoindEquiv`). If `f` is a test function which is invariant
under left translation by `K`, then the block of `f` at the double coset `H c K` sends `w` to
`∫ f(h) φ(c h) dμ(h)`, where `φ` is the `K`-invariant function supported on `H c K` with `φ(c) = w`.
If the integrand does not vanish at `h`, then `f` is nonzero at an element of `K h` with a fixed
point on `G ⧸ H`.

## Main results

* `Representation.hasFiniteProjectiveInvariants_smoothVectors_coind`: smooth induction from `H`
  preserves finite projective invariants.
* `Representation.traceDistribution_smoothVectors_coind_eq_zero`: the trace distribution of
  `Ind_H^G σ` vanishes on test functions supported on elements without fixed points.
* `Representation.hasCharacterValueAt_smoothVectors_coind_zero`: the character of `Ind_H^G σ` has
  the value `0` at every element without fixed points.

## References

* W. Casselman, *Characters and Jacquet modules*, Math. Ann. 230 (1977), 101–105.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §56.
-/

public section

open Function LocallyConstant TauCeti TauCeti.HaarMeasureWithValues

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [AddCommGroup V]
  [Module A V] {H : Subgroup G} (σ : Representation A H V)

/-- **Smooth induction preserves finite projective invariants**, for a closed subgroup `H` with
`G ⧸ H` compact. -/
instance hasFiniteProjectiveInvariants_smoothVectors_coind [NonarchimedeanGroup G]
    [IsClosed (H : Set G)] [CompactSpace (G ⧸ H)] [σ.HasFiniteProjectiveInvariants] :
    HasFiniteProjectiveInvariants (V := (σ.coind H.subtype).smoothVectors.toSubmodule)
      (σ.coind H.subtype).smoothVectors.toRepresentation := by
  have key (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hKA : HasUnitProOrder A K)
      (q : DoubleCoset.Quotient (H : Set G) K) :
      Module.Finite A (invariants
        (σ.comp ((mackeySubgroup q.out (K : Subgroup G) H).subgroupOf H).subtype)) ∧
      Module.Projective A (invariants
        (σ.comp ((mackeySubgroup q.out (K : Subgroup G) H).subgroupOf H).subtype)) := by
    -- The subgroup of `H` is the preimage of `K` under the embedding `x ↦ c⁻¹ x c`.
    let L : OpenSubgroup H :=
      ⟨_, (K : Subgroup G).isOpen_mackeySubgroup_subgroupOf H K.isOpen q.out⟩
    have hL : IsCompact (L : Set H) :=
      (K : Subgroup G).isCompact_mackeySubgroup_subgroupOf H ‹_› hK q.out
    have : NonarchimedeanGroup K := inferInstanceAs (NonarchimedeanGroup (K : Subgroup G))
    have he : Topology.IsEmbedding ((MulAut.conj q.out⁻¹).toMonoidHom.comp H.subtype) :=
      ((Homeomorph.mulLeft q.out⁻¹).trans (Homeomorph.mulRight q.out⁻¹⁻¹)).isEmbedding.comp
        .subtypeVal
    have hmem (x : H) : x ∈ L ↔ x ∈ (mackeySubgroup q.out (K : Subgroup G) H).subgroupOf H := .rfl
    have hLA : HasUnitProOrder A L := by
      rw [show L = K.comap _ he.continuous from OpenSubgroup.ext fun x ↦ by
        simp [hmem, Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff]]
      exact hKA.comap hK he
    exact ⟨HasFiniteProjectiveInvariants.finite_invariants (ρ := σ) L hL hLA,
      HasFiniteProjectiveInvariants.projective_invariants (ρ := σ) L hL hLA⟩
  refine ⟨fun K hK hKA ↦ ?_, fun K hK hKA ↦ ?_⟩ <;>
    have := H.finite_doubleCoset_of_compactSpace_quotient (K : Subgroup G) K.isOpen <;>
    have := fun q ↦ (key K hK hKA q).1 <;>
    have := fun q ↦ (key K hK hKA q).2
  · exact .equiv (σ.invariantsSmoothVectorsCoindEquiv _ K.isOpen DoubleCoset.out_eq').symm
  · exact .of_equiv (σ.invariantsSmoothVectorsCoindEquiv _ K.isOpen DoubleCoset.out_eq').symm

/-- Let `φ` be the `K`-invariant function in `Ind_H^G σ` supported on the double coset `q` with the
value `w` at the representative `c q`. If `φ (c q * h) ≠ 0`, then `k⁻¹ * h` has a fixed point on
`G ⧸ H` for some `k ∈ K`. -/
private theorem exists_inv_mul_smul_eq_self [SeparatelyContinuousMul G] {K : Subgroup G}
    (hK : IsOpen (K : Set G)) {c : DoubleCoset.Quotient (H : Set G) K → G}
    (hc : ∀ q, DoubleCoset.mk H K (c q) = q) [DecidableEq (DoubleCoset.Quotient (H : Set G) K)]
    {q : DoubleCoset.Quotient (H : Set G) K}
    (w : invariants (σ.comp ((mackeySubgroup (c q) K H).subgroupOf H).subtype)) {h : G}
    (hh : ((σ.invariantsSmoothVectorsCoindEquiv K hK hc).symm (Pi.single q w)).val.val.val
      (c q * h) ≠ 0) : ∃ k ∈ K, ∃ x : G ⧸ H, (k⁻¹ * h) • x = x := by
  -- The point `c q * h` lies in the double coset `q`.
  obtain ⟨p, hp, k, hk, e⟩ := DoubleCoset.eq.1 (hc (DoubleCoset.mk H K (c q * h)))
  have hq : DoubleCoset.mk H K (c q * h) = q := by
    by_contra hq
    refine hh ?_
    rw [σ.invariantsSmoothVectorsCoindEquiv_symm_apply hK hc _ (h := ⟨p, hp⟩)
      (q := DoubleCoset.mk H K (c q * h)), Pi.single_eq_of_ne hq]
    · simp
    · exact (QuotientGroup.mk_mul_of_mem _ hk).symm.trans (congrArg _ e.symm)
  rw [hq] at e
  refine ⟨k, hk, ((c q * k)⁻¹ : G), (smul_quotientGroup_mk_eq_self_iff _ _ _).2 ?_⟩
  have hp' : p = c q * h * (c q * k)⁻¹ := by rw [e]; group
  convert hp using 1
  rw [hp']
  group

variable [T2Space G]

/-- The operator of a `K`-invariant test function `f` on `(Ind_H^G σ)^K` has trace `0` if no element
of the support of `f` has a fixed point on `G ⧸ H`. -/
private theorem projectiveTrace_integratedActionInvariants_coind_eq_zero [IsTopologicalGroup G]
    {K : Subgroup G} (hK : IsOpen (K : Set G)) {c : DoubleCoset.Quotient (H : Set G) K → G}
    (hc : ∀ q, DoubleCoset.mk H K (c q) = q) [Finite (DoubleCoset.Quotient (H : Set G) K)]
    [Module.Finite A (invariants (V := (σ.coind H.subtype).smoothVectors.toSubmodule)
      ((σ.coind H.subtype).smoothVectors.toRepresentation.comp K.subtype))]
    [Module.Projective A (invariants (V := (σ.coind H.subtype).smoothVectors.toSubmodule)
      ((σ.coind H.subtype).smoothVectors.toRepresentation.comp K.subtype))]
    (f : invariants ((compactlySupportedRep A G G A).comp K.subtype))
    (hf : ∀ g ∈ support f.val.val, ∀ x : G ⧸ H, g • x ≠ x) (μ : HaarMeasureWithValues A G) :
    LinearMap.projectiveTrace A _
      (integratedActionInvariants (V := (σ.coind H.subtype).smoothVectors.toSubmodule)
        (σ.coind H.subtype).smoothVectors.toRepresentation K f μ) = 0 := by
  classical
  have := Fintype.ofFinite (DoubleCoset.Quotient (H : Set G) K)
  let e := σ.invariantsSmoothVectorsCoindEquiv K hK hc
  -- The factors of the product are retracts of the finite projective module `(Ind_H^G σ)^K`.
  have := Module.Finite.equiv e
  have := Module.Projective.of_equiv e
  have (q : DoubleCoset.Quotient (H : Set G) K) : Module.Finite A
      (invariants (σ.comp ((mackeySubgroup (c q) K H).subgroupOf H).subtype)) :=
    .of_surjective (LinearMap.proj q : (∀ q, invariants (σ.comp
      ((mackeySubgroup (c q) K H).subgroupOf H).subtype)) →ₗ[A] _) (LinearMap.proj_surjective q)
  have (q : DoubleCoset.Quotient (H : Set G) K) : Module.Projective A
      (invariants (σ.comp ((mackeySubgroup (c q) K H).subgroupOf H).subtype)) :=
    .of_split (LinearMap.single A (fun q ↦ invariants (σ.comp
      ((mackeySubgroup (c q) K H).subgroupOf H).subtype)) q) (LinearMap.proj q)
      (LinearMap.proj_comp_single_same A _ q)
  rw [← LinearMap.projectiveTrace_conj _ e, LinearMap.projectiveTrace_pi]
  refine Finset.sum_eq_zero fun q _ ↦
    (congrArg _ (LinearMap.ext fun w ↦ Subtype.ext ?_)).trans (map_zero _)
  -- The value at `c q` of `f · φ`, where `φ` is supported on the double coset `q`.
  let φ := e.symm (Pi.single q w)
  let ev : (σ.coind H.subtype).smoothVectors.toSubmodule →ₗ[A] V :=
    LinearMap.proj (c q) ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _
  have hdiag : ((LinearMap.proj q ∘ₗ e.conj (integratedActionInvariants
      (V := (σ.coind H.subtype).smoothVectors.toSubmodule)
      (σ.coind H.subtype).smoothVectors.toRepresentation K f μ) ∘ₗ LinearMap.single A _ q) w).val =
      ev (μ.integratedAction (V := (σ.coind H.subtype).smoothVectors.toSubmodule)
        (σ.coind H.subtype).smoothVectors.toRepresentation f φ) := by
    simp [e, φ, ev, LinearEquiv.conj_apply]
  rw [hdiag, integratedAction_apply, ← CompactOpensAddContent.integral_comp_comm]
  refine (congrArg μ.integral (Subtype.ext <| LocallyConstant.ext fun h ↦ ?_)).trans (map_zero _)
  by_contra hne
  have hfh : f.val.val h ≠ 0 := fun h0 ↦ hne (by simp [orbitIntegrand_apply, h0])
  have hφh : φ.val.val.val (c q * h) ≠ 0 := fun h0 ↦
    hne (by simp [orbitIntegrand_apply, ev, h0])
  obtain ⟨k, hk, x, hx⟩ := σ.exists_inv_mul_smul_eq_self hK hc w hφh
  refine hf _ ?_ x hx
  have : f.val.val (k⁻¹ * h) = f.val.val h := by simpa using congr(($(f.property ⟨k, hk⟩)).val h)
  rwa [mem_support, this]

/-- **The trace distribution of an induced representation vanishes away from the elements with fixed
points.** If no element of the support of `f` fixes a point of the compact space `G ⧸ H`, then
`tr.dist(Ind_H^G σ)(f, μ) = 0`. -/
theorem traceDistribution_smoothVectors_coind_eq_zero [IsTopologicalGroup G] [CompactSpace (G ⧸ H)]
    [HasFiniteProjectiveInvariants (V := (σ.coind H.subtype).smoothVectors.toSubmodule)
      (σ.coind H.subtype).smoothVectors.toRepresentation]
    (hG : HasCofinalUnitProOrder A G) (f : compactlySupported A G A)
    (hf : ∀ g ∈ support f.val, ∀ x : G ⧸ H, g • x ≠ x) (μ : HaarMeasureWithValues A G) :
    traceDistribution (V := (σ.coind H.subtype).smoothVectors.toSubmodule)
      (σ.coind H.subtype).smoothVectors.toRepresentation hG f μ = 0 := by
  obtain ⟨K, hKc, hKu, -, hfK⟩ :=
    (compactlySupportedRep A G G A).exists_le_mem_invariants hG ⊤ f
  have := H.finite_doubleCoset_of_compactSpace_quotient (K : Subgroup G) K.isOpen
  obtain ⟨_, _, htr⟩ := traceDistribution_eq_projectiveTrace_of_isCompact
    (V := (σ.coind H.subtype).smoothVectors.toSubmodule)
    (σ.coind H.subtype).smoothVectors.toRepresentation hG hKc hKu hfK μ
  rw [htr, projectiveTrace_integratedActionInvariants_coind_eq_zero σ K.isOpen DoubleCoset.out_eq'
    ⟨f, hfK⟩ hf]

/-- **The character of an induced representation vanishes at every element without fixed points** on
the compact Hausdorff space `G ⧸ H`. -/
theorem hasCharacterValueAt_smoothVectors_coind_zero [IsTopologicalGroup G] [IsClosed (H : Set G)]
    [CompactSpace (G ⧸ H)]
    [HasFiniteProjectiveInvariants (V := (σ.coind H.subtype).smoothVectors.toSubmodule)
      (σ.coind H.subtype).smoothVectors.toRepresentation]
    (hG : HasCofinalUnitProOrder A G) {g : G} (hg : ∀ x : G ⧸ H, g • x ≠ x) :
    HasCharacterValueAt (V := (σ.coind H.subtype).smoothVectors.toSubmodule)
      (σ.coind H.subtype).smoothVectors.toRepresentation hG g 0 := by
  -- The elements with a fixed point form a closed set, by compactness of `G ⧸ H`.
  have hopen := (isClosed_setOf_exists_smul_eq_self (M := G) (X := G ⧸ H)).isOpen_compl
  refine (hasCharacterValueAt_iff _ hG).2
    ⟨_, hopen.mem_nhds fun ⟨x, hx⟩ ↦ hg x hx, fun f hf μ ↦ ?_⟩
  rw [σ.traceDistribution_smoothVectors_coind_eq_zero hG f (fun h hh x hx ↦ hf hh ⟨x, hx⟩) μ,
    zero_mul]

end Representation
