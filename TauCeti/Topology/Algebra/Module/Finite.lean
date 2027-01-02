/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.Projective
import TauCeti.Topology.Algebra.IsUniformGroup.Quotient
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.Nonarchimedean.Pi

/-!
# The module topology on a finite module

Let `M` be a finite module over a topological ring `A`. Choosing a finite spanning family of `M`
presents it as an open quotient of `Aⁿ`, by Mathlib's
`IsModuleTopology.isOpenQuotientMap_of_surjective`, and so five properties of `A` descend to
`moduleTopology A M`: first and second countability, local compactness, nonarchimedeanness, and —
for the canonical right uniformity, by `IsOpenQuotientMap.completeSpace` — completeness.

Each theorem asks of `A` exactly what its proof consumes, and none of them needs `A` to be a
Huber or a Tate ring. Separatedness is different: it is equivalent to closedness of the kernel of
the presentation (`TauCeti.t2Space_moduleTopology_iff_isClosed_ker` in
`TauCeti.Topology.Algebra.Module.ModuleTopology`), which is a genuinely arithmetic condition,
and it is proved for a complete noetherian Tate ring in
`TauCeti.RingTheory.Huber.FiniteModuleTopology`. Over a compact Hausdorff ring this kernel is closed
for every finitely *presented* module, because a finitely generated submodule of `Aⁿ` is compact.
For a finite *projective* module no arithmetic is needed: `M` is a direct summand of some `Aⁿ`, the
section `M → Aⁿ` is a continuous injection, and so `M` is Hausdorff as soon as `A` is (compare
Kedlaya–Liu, Lemma 2.2.12(a), where the module topology of a finite projective module is
identified with the subspace topology from such a summand embedding).

The theorems named `_moduleTopology` keep the topology as the explicit expression
`moduleTopology A M`: these are theorem constructors for local instances, rather than global
instances whose heads would hide the topology on `M` from typeclass search. The theorems named
`_of_isModuleTopology` apply to any topology on `M` with `IsModuleTopology A M`.

## Main results

* `TauCeti.firstCountableTopology_moduleTopology`: the module topology on a finite module over a
  first-countable topological ring is first countable.
* `TauCeti.locallyCompactSpace_of_isModuleTopology` and
  `TauCeti.secondCountableTopology_of_isModuleTopology`: over a locally compact, or second
  countable, topological ring a finite module with the module topology is so too.
* `TauCeti.nonarchimedeanAddGroup_moduleTopology`: over a nonarchimedean topological ring it makes
  the additive group of the module nonarchimedean.
* `TauCeti.nonarchimedeanRing_of_isModuleTopology`: a finite algebra over a nonarchimedean ring,
  with its module topology, is a nonarchimedean ring.
* `TauCeti.completeSpace_of_isModuleTopology` and `TauCeti.completeSpace_moduleTopology`: over a
  complete first-countable ring it is complete for every uniform additive group structure inducing
  it, in particular for its canonical right uniformity.
* `TauCeti.t2Space_moduleTopology_of_projective`: over a Hausdorff topological ring the module
  topology on a finite projective module is Hausdorff.
* `TauCeti.moduleTopology_eq_iInf_induced_dual`: over a topological semiring the module topology on
  a finite projective module is the coarsest one for which all linear functionals are continuous.
* `TauCeti.t2Space_moduleTopology_of_compactSpace`: over a compact Hausdorff topological ring the
  module topology on a finitely presented module is Hausdorff.
* `TauCeti.t2Space_of_isModuleTopology_of_isNoetherianRing`: over a noetherian compact Hausdorff
  topological ring a finitely generated module with the module topology is Hausdorff.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §2.2, Lemma 2.2.12.
-/

public section

open Filter Topology

namespace TauCeti

variable {A : Type*} [Ring A]
  {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- **The module topology on a finite module over a first-countable topological ring is first
countable.** -/
theorem firstCountableTopology_moduleTopology [TopologicalSpace A]
    [IsTopologicalRing A] [FirstCountableTopology A] :
    @FirstCountableTopology M (moduleTopology A M) := by
  let _ : TopologicalSpace M := moduleTopology A M
  have _ : IsModuleTopology A M := inferInstance
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A M
  have hquot : IsOpenQuotientMap f := IsModuleTopology.isOpenQuotientMap_of_surjective hf
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  rw [← hquot.map_nhds_eq x]
  infer_instance

variable (A) in
/-- **A finite module with its module topology over a locally compact topological ring is locally
compact.** -/
theorem locallyCompactSpace_of_isModuleTopology [TopologicalSpace A] [IsTopologicalRing A]
    [LocallyCompactSpace A] [TopologicalSpace M] [IsModuleTopology A M] :
    LocallyCompactSpace M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A M
  exact (IsModuleTopology.isOpenQuotientMap_of_surjective hf).locallyCompactSpace

variable (A) in
/-- **A finite module with its module topology over a second countable topological ring is second
countable.** -/
theorem secondCountableTopology_of_isModuleTopology [TopologicalSpace A] [IsTopologicalRing A]
    [SecondCountableTopology A] [TopologicalSpace M] [IsModuleTopology A M] :
    SecondCountableTopology M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A M
  exact (IsModuleTopology.isOpenQuotientMap_of_surjective hf).secondCountableTopology

/-- **The additive group of a finite module over a nonarchimedean topological ring, with its
module topology, is nonarchimedean.** -/
theorem nonarchimedeanAddGroup_moduleTopology [TopologicalSpace A]
    [IsTopologicalRing A] [NonarchimedeanAddGroup A] :
    @NonarchimedeanAddGroup M _ (moduleTopology A M) := by
  let _ : TopologicalSpace M := moduleTopology A M
  have _ : IsModuleTopology A M := inferInstance
  let _ : IsTopologicalAddGroup M := IsModuleTopology.isTopologicalAddGroup A M
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A M
  exact NonarchimedeanAddGroup.nonarchimedean_of_isOpenMap f
    (IsModuleTopology.continuous_of_linearMap f).continuousAt
    (IsModuleTopology.isOpenQuotientMap_of_surjective hf).isOpenMap

/-- **A finite algebra over a nonarchimedean ring is a nonarchimedean ring** in its module
topology. The algebra need not be commutative. -/
theorem nonarchimedeanRing_of_isModuleTopology (A : Type*) [CommRing A] [TopologicalSpace A]
    [NonarchimedeanRing A] (B : Type*) [Ring B] [Algebra A B] [Module.Finite A B]
    [TopologicalSpace B] [IsModuleTopology A B] : NonarchimedeanRing B := by
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
  have h := nonarchimedeanAddGroup_moduleTopology (A := A) (M := B)
  rw [← eq_moduleTopology A B] at h
  exact { is_nonarchimedean := h.is_nonarchimedean }

/-- **A finite module with its module topology over a complete first-countable ring is complete**,
for any uniform additive group structure inducing that topology. -/
theorem completeSpace_of_isModuleTopology [UniformSpace A] [IsTopologicalRing A]
    [IsUniformAddGroup A] [CompleteSpace A] [FirstCountableTopology A] [UniformSpace M]
    [IsUniformAddGroup M] [IsModuleTopology A M] : CompleteSpace M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A M
  exact (IsModuleTopology.isOpenQuotientMap_of_surjective hf).completeSpace

/-- **The canonical right uniformity of the module topology on a finite module over a complete
first-countable ring is complete.** -/
theorem completeSpace_moduleTopology [UniformSpace A] [IsTopologicalRing A]
    [IsUniformAddGroup A] [CompleteSpace A] [FirstCountableTopology A] :
    letI : TopologicalSpace M := moduleTopology A M
    letI : IsTopologicalAddGroup M := IsModuleTopology.isTopologicalAddGroup A M
    letI : UniformSpace M := IsTopologicalAddGroup.rightUniformSpace M
    CompleteSpace M := by
  let _ : TopologicalSpace M := moduleTopology A M
  let _ : IsTopologicalAddGroup M := IsModuleTopology.isTopologicalAddGroup A M
  let _ : UniformSpace M := IsTopologicalAddGroup.rightUniformSpace M
  have _ : IsModuleTopology A M := inferInstance
  have _ : IsUniformAddGroup M := isUniformAddGroup_of_addCommGroup
  exact completeSpace_of_isModuleTopology (A := A)

/-- **The module topology on a finite projective module over a Hausdorff topological ring is
Hausdorff.** -/
theorem t2Space_moduleTopology_of_projective [TopologicalSpace A] [IsTopologicalRing A]
    [T2Space A] [Module.Projective A M] : @T2Space M (moduleTopology A M) := by
  let _ : TopologicalSpace M := moduleTopology A M
  have _ : IsModuleTopology A M := inferInstance
  obtain ⟨n, -, g, -, hg, -⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  exact .of_injective_continuous hg (IsModuleTopology.continuous_of_linearMap g)

/-- **The module topology on a finite projective module is the initial topology of its linear
functionals**: the coarsest topology for which all of them are continuous. -/
theorem moduleTopology_eq_iInf_induced_dual (S M : Type*) [Semiring S] [tS : TopologicalSpace S]
    [IsTopologicalSemiring S] [AddCommMonoid M] [Module S M] [Module.Finite S M]
    [Module.Projective S M] :
    moduleTopology S M = ⨅ φ : Module.Dual S M, tS.induced φ := by
  let _ := moduleTopology S M
  have : IsModuleTopology S M := ⟨rfl⟩
  refine le_antisymm (le_iInf fun φ ↦ (IsModuleTopology.continuous_of_linearMap φ).le_induced) ?_
  -- The topology of the source gets a name, since below the source is `M` with another topology.
  have key {X : Type _} [tX : TopologicalSpace X] {f : X → M} :
      Continuous f ↔ ∀ φ : Module.Dual S M, Continuous fun x ↦ φ (f x) :=
    IsModuleTopology.continuous_iff_forall_dual S
  exact continuous_id_iff_le.mp <| (key (tX := ⨅ φ : Module.Dual S M, tS.induced φ)).mpr
    fun φ ↦ continuous_iInf_dom (i := φ) continuous_induced_dom

omit [Module.Finite A M] in
/-- **The module topology on a finitely presented module over a compact Hausdorff topological ring
is Hausdorff.** -/
theorem t2Space_moduleTopology_of_compactSpace [TopologicalSpace A] [IsTopologicalRing A]
    [CompactSpace A] [T2Space A] [Module.FinitePresentation A M] :
    @T2Space M (moduleTopology A M) := by
  -- The relations between finitely many generators form a finitely generated, hence compact and
  -- closed, submodule of a finite power of `A`.
  obtain ⟨n, m, f, g, hf, hfg⟩ := Module.FinitePresentation.exists_fin' A M
  rw [t2Space_moduleTopology_iff_isClosed_ker hf, hfg.linearMap_ker_eq, LinearMap.coe_range]
  exact (isCompact_range g.continuous_on_pi).isClosed

variable (A) in
/-- **A finitely generated module with the module topology over a noetherian compact Hausdorff
topological ring is Hausdorff.** -/
theorem t2Space_of_isModuleTopology_of_isNoetherianRing [TopologicalSpace A] [IsTopologicalRing A]
    [CompactSpace A] [T2Space A] [IsNoetherianRing A] [TopologicalSpace M] [IsModuleTopology A M] :
    T2Space M := by
  have := Module.finitePresentation_of_finite A M
  exact eq_moduleTopology A M ▸ t2Space_moduleTopology_of_compactSpace (A := A)

end TauCeti

end
