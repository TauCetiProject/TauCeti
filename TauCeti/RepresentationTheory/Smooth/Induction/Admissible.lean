/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Induction.Parabolic
import TauCeti.RepresentationTheory.Induction.Mackey.Topology
import TauCeti.RepresentationTheory.Smooth.Induction.Invariants
import TauCeti.Topology.Algebra.Group.FiniteType

/-!
# Admissibility of smooth induction

Let `G` be a group with separately continuous multiplication and `H` a closed subgroup
with compact `G ⧸ H`.
The coefficient ring may be any commutative ring.

## Main results

* `TauCeti.SmoothRep.isAdmissible_indFunctor_obj`: smooth induction from `H` to `G`
  preserves admissibility.
* `TauCeti.SmoothRep.free_invariants_indFunctor_obj`: if the invariants of a representation under
  the compact open subgroups of `H` are free modules, so are those of its smooth induction.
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

open Representation

namespace TauCeti.SmoothRep

universe u v v' w

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {H : Subgroup G} [CompactSpace (G ⧸ H)]

/-- Smooth induction from a closed subgroup with compact quotient preserves admissibility. -/
theorem isAdmissible_indFunctor_obj (σ : SmoothRep.{max v w} A H) [IsAdmissible σ.obj.ρ]
    (hH : IsClosed (H : Set G)) :
    IsAdmissible ((indFunctor.{u, v, w} A H).obj σ).obj.ρ where
  finite_invariants U hU := by
    let K : Subgroup G := U
    have hK : IsOpen (K : Set G) := U.isOpen
    have := H.finite_doubleCoset_of_compactSpace_quotient K hK
    have (q : DoubleCoset.Quotient (H : Set G) K) :
        Module.Finite A (invariants (σ.obj.ρ.comp
          ((mackeySubgroup q.out K H).subgroupOf H).subtype)) :=
      IsAdmissible.finite_invariants (ρ := σ.obj.ρ)
        ⟨_, K.isOpen_mackeySubgroup_subgroupOf H hK q.out⟩
        (K.isCompact_mackeySubgroup_subgroupOf H hH hU q.out)
    exact Module.Finite.equiv
      (σ.obj.ρ.invariantsSmoothVectorsCoindEquiv K hK DoubleCoset.out_eq').symm

/-- **Freeness of the invariants of an induced representation.** Let `H` be closed with compact
quotient `G ⧸ H`. If the invariants of `σ` under every compact open subgroup of `H` are free
modules, then so are the invariants of the smooth induction of `σ` under every compact open
subgroup of `G`. -/
theorem free_invariants_indFunctor_obj (σ : SmoothRep.{max v w} A H) (hH : IsClosed (H : Set G))
    (hσ : ∀ U : OpenSubgroup H, IsCompact (U : Set H) →
      Module.Free A (invariants (σ.obj.ρ.comp (U : Subgroup H).subtype)))
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    Module.Free A (invariants
      (((indFunctor.{u, v, w} A H).obj σ).obj.ρ.comp (K : Subgroup G).subtype)) :=
  have := H.finite_doubleCoset_of_compactSpace_quotient (K : Subgroup G) K.isOpen
  have (q : DoubleCoset.Quotient (H : Set G) (K : Subgroup G)) := hσ
    ⟨_, (K : Subgroup G).isOpen_mackeySubgroup_subgroupOf H K.isOpen q.out⟩
    ((K : Subgroup G).isCompact_mackeySubgroup_subgroupOf H hH hK q.out)
  Module.Free.of_equiv
    (σ.obj.ρ.invariantsSmoothVectorsCoindEquiv (K : Subgroup G) K.isOpen DoubleCoset.out_eq').symm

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
