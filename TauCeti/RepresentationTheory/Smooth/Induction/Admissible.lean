/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import TauCeti.RepresentationTheory.Coinduced.Reciprocity
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Induction.Parabolic
import TauCeti.RepresentationTheory.Induction.Mackey.Topology
import TauCeti.RepresentationTheory.Smooth.Induction.Invariants
import TauCeti.Topology.Algebra.Group.FiniteType

/-!
# Admissibility of smooth induction

Let `G` be a group with separately continuous multiplication and `H` a closed subgroup
with compact `G ⧸ H`. Smooth induction from `H` to `G` preserves admissibility, over any commutative
coefficient ring. By Frobenius reciprocity, a smooth representation of `G` is then admissible if its
restriction to `H` has a suitable map to an admissible representation: over a noetherian ring, a map
that does not vanish on any nonzero `G`-orbit, and over a field, for an irreducible representation,
any nonzero map.

## Main results

* `Representation.isAdmissible_smoothVectors_coind_of_isClosed`: the smooth vectors of the
  coinduction of an admissible representation of `H` form an admissible representation of `G`.
* `Representation.IsAdmissible.of_forall_intertwiningMap_apply_eq_zero`: over a noetherian ring, a
  smooth representation of `G` is admissible if its restriction to `H` has a map to an admissible
  representation of `H` that does not vanish on any nonzero orbit.
* `Representation.IsIrreducible.isAdmissible_of_intertwiningMap_ne_zero`: over a field, an
  irreducible smooth representation of `G` is admissible as soon as its restriction to `H` has a
  nonzero map to an admissible representation of `H`.
* `TauCeti.SmoothRep.isAdmissible_indFunctor_obj`: smooth induction from `H` to `G`
  preserves admissibility.
* `TauCeti.SmoothRep.isAdmissible_parabolicInd_obj`: unnormalised parabolic induction
  preserves admissibility when the continuous homomorphism from `H` is open.

## References

* I. Bernstein and A. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  §1.9(a),(e), p. 445.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, §2.4, pp. 18–19.
* The proof follows [`ind_adm`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Functoriality/SmallRank/PadicGroups/JacquetModules/CuspidalSupport.lean#L193-L212)
  in the repository `constantterm/gln` (anonymous authors, Apache License 2.0), commit
  `2e2c0bf`. We replace evaluation using an Iwasawa decomposition over ℂ by
  `Representation.invariantsSmoothVectorsCoindEquiv` for closed cocompact subgroups
  over arbitrary commutative rings.
-/

public section

namespace Representation

variable {A G V W : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  {H : Subgroup G} [CompactSpace (G ⧸ H)]

/-- **Smooth induction preserves admissibility.** If `H` is a closed subgroup of `G` with compact
quotient `G ⧸ H` and `σ` is an admissible representation of `H`, then the representation of `G` on
the smooth vectors of the coinduction of `σ` is admissible. -/
theorem isAdmissible_smoothVectors_coind_of_isClosed (σ : Representation A H W)
    [IsAdmissible σ] (hH : IsClosed (H : Set G)) :
    IsAdmissible (V := (σ.coind H.subtype).smoothVectors.toSubmodule)
      (σ.coind H.subtype).smoothVectors.toRepresentation where
  finite_invariants U hU := by
    let K : Subgroup G := U
    have hK : IsOpen (K : Set G) := U.isOpen
    have := H.finite_doubleCoset_of_compactSpace_quotient K hK
    have (q : DoubleCoset.Quotient (H : Set G) K) :
        Module.Finite A (invariants (σ.comp
          ((TauCeti.mackeySubgroup q.out K H).subgroupOf H).subtype)) :=
      IsAdmissible.finite_invariants (ρ := σ)
        ⟨_, K.isOpen_mackeySubgroup_subgroupOf H hK q.out⟩
        (K.isCompact_mackeySubgroup_subgroupOf H hH hU q.out)
    exact Module.Finite.equiv
      (σ.invariantsSmoothVectorsCoindEquiv K hK DoubleCoset.out_eq').symm

variable {ρ : Representation A G V} {σ : Representation A H W}

/-- **Admissibility from a quotient of the restriction to a cocompact subgroup.** Let `H` be a
closed subgroup of `G` with compact quotient `G ⧸ H` and `f` a map from the restriction to `H` of a
smooth representation `ρ` of `G` to an admissible representation of `H`. If `v = 0` whenever `f`
vanishes on the whole orbit of `v`, then `ρ` is admissible. -/
theorem IsAdmissible.of_forall_intertwiningMap_apply_eq_zero [IsNoetherianRing A] [IsSmooth ρ]
    [IsAdmissible σ] (hH : IsClosed (H : Set G)) (f : IntertwiningMap (ρ.comp H.subtype) σ)
    (hf : ∀ v, (∀ g, f (ρ g v) = 0) → v = 0) : IsAdmissible ρ := by
  have := isAdmissible_smoothVectors_coind_of_isClosed σ hH
  have hmem (v : V) : f.coindLift v ∈ (σ.coind H.subtype).smoothVectors :=
    f.coindLift.apply_mem_smoothVectors (IsSmooth.mem_smoothVectors v)
  refine IsAdmissible.of_injective (W := (σ.coind H.subtype).smoothVectors.toSubmodule)
    (f.coindLift.codRestrict _ hmem) ((injective_iff_map_eq_zero _).2 fun v hv ↦ hf v fun g ↦ ?_)
  rw [← f.coindLift_apply_apply, ← IntertwiningMap.codRestrict_apply_coe _ _ hmem, hv]
  simp

/-- **Irreducible representations with a nonzero admissible quotient over a cocompact subgroup.**
Let `H` be a closed subgroup of `G` with compact quotient `G ⧸ H`. An irreducible smooth
representation of `G` whose restriction to `H` has a nonzero map to an admissible representation of
`H` is admissible. -/
theorem IsIrreducible.isAdmissible_of_intertwiningMap_ne_zero {k : Type*} [Field k] [Module k V]
    [Module k W] {ρ : Representation k G V} {σ : Representation k H W} [IsSmooth ρ]
    [ρ.IsIrreducible] [IsAdmissible σ] (hH : IsClosed (H : Set G))
    {f : IntertwiningMap (ρ.comp H.subtype) σ} (hf : f ≠ 0) : IsAdmissible ρ := by
  have hinj : Function.Injective f.coindLift :=
    (IsIrreducible.injective_or_eq_zero _).resolve_right fun h ↦
      hf <|
      (coindLiftEquiv H.subtype ρ σ).map_eq_zero_iff.1 ((coindLiftEquiv_apply f).trans h)
  refine .of_forall_intertwiningMap_apply_eq_zero hH f fun v hv ↦ hinj ?_
  ext g
  simpa using hv g

end Representation

open Representation

namespace TauCeti.SmoothRep

universe u v v' w

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {H : Subgroup G} [CompactSpace (G ⧸ H)]

/-- Smooth induction from a closed subgroup with compact quotient preserves admissibility. -/
theorem isAdmissible_indFunctor_obj (σ : SmoothRep.{max v w} A H) [IsAdmissible σ.obj.ρ]
    (hH : IsClosed (H : Set G)) :
    IsAdmissible ((indFunctor.{u, v, w} A H).obj σ).obj.ρ :=
  -- `indFunctor` is defined by the smooth vectors of the coinduction.
  isAdmissible_smoothVectors_coind_of_isClosed σ.obj.ρ hH

/-- Unnormalised parabolic induction from a closed subgroup with compact quotient preserves
admissibility when the continuous homomorphism to the inducing group is open. -/
theorem isAdmissible_parabolicInd_obj {M : Type v'} [Group M] [TopologicalSpace M]
    (W : SmoothRep.{max v w} A M) [IsAdmissible W.obj.ρ] (hH : IsClosed (H : Set G))
    {φ : H →ₜ* M} (hφ : IsOpenMap φ) :
    IsAdmissible ((parabolicInd.{u, v, v', w} A H φ).obj W).obj.ρ := by
  have : IsAdmissible ((resFunctor A φ).obj W).obj.ρ :=
    IsAdmissible.comp (ρ := W.obj.ρ) (φ := φ.toMonoidHom) φ.continuous hφ
  exact isAdmissible_indFunctor_obj ((resFunctor A φ).obj W) hH

end TauCeti.SmoothRep
