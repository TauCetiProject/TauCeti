/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized
import TauCeti.RepresentationTheory.Induction.Mackey.Topology
import TauCeti.RepresentationTheory.Smooth.Admissible.CharTwist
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
* `TauCeti.SmoothRep.isAdmissible_parabolicInd_obj`: unnormalised parabolic induction
  preserves admissibility when the continuous homomorphism from `H` is open.
* `TauCeti.SmoothRep.isAdmissible_twistedParabolicInd_obj`,
  `TauCeti.SmoothRep.isAdmissible_normalizedParabolicInd_obj`: the same for parabolic induction
  twisted by a character that is trivial on compact open subgroups, in particular for normalized
  parabolic induction.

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
open scoped NNRat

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

/-- Unnormalised parabolic induction from a closed subgroup with compact quotient preserves
admissibility when the continuous homomorphism to the inducing group is open. -/
theorem isAdmissible_parabolicInd_obj {M : Type v'} [Group M] [TopologicalSpace M]
    (W : SmoothRep.{max v w} A M) [IsAdmissible W.obj.ρ] (hH : IsClosed (H : Set G))
    {φ : H →ₜ* M} (hφ : IsOpenMap φ) :
    IsAdmissible ((parabolicInd.{u, v, v', w} A H φ).obj W).obj.ρ := by
  have : IsAdmissible ((resFunctor A φ).obj W).obj.ρ :=
    IsAdmissible.comp (ρ := W.obj.ρ) (φ := φ.toMonoidHom) φ.continuous hφ
  exact isAdmissible_indFunctor_obj ((resFunctor A φ).obj W) hH

/-- Parabolic induction twisted by a smooth character `δ` preserves admissibility if `δ` is trivial
on every compact open subgroup of the inducing group, under the same hypotheses as for the
unnormalised functor. -/
theorem isAdmissible_twistedParabolicInd_obj {M : Type v'} [Group M] [TopologicalSpace M]
    (W : SmoothRep.{max v w} A M) [IsAdmissible W.obj.ρ] (hH : IsClosed (H : Set G))
    {φ : H →ₜ* M} (hφ : IsOpenMap φ) {δ : H →* Aˣ} (hδ : IsSmoothCharacter δ)
    (h : ∀ U : OpenSubgroup H, IsCompact (U : Set H) → (U : Subgroup H) ≤ δ.ker) :
    IsAdmissible ((twistedParabolicInd.{u, v, v', w} A H φ hδ).obj W).obj.ρ := by
  have : IsAdmissible ((resFunctor A φ).obj W).obj.ρ :=
    IsAdmissible.comp (ρ := W.obj.ρ) (φ := φ.toMonoidHom) φ.continuous hφ
  have : IsAdmissible ((twist δ hδ).obj ((resFunctor A φ).obj W)).obj.ρ :=
    hδ.isAdmissible_charTwist h _
  exact isAdmissible_indFunctor_obj ((twist δ hδ).obj ((resFunctor A φ).obj W)) hH

/-- **Normalized parabolic induction preserves admissibility**, over every commutative ring of
coefficients, if the inducing group is closed with compact quotient and its homomorphism to the Levi
quotient is open. -/
theorem isAdmissible_normalizedParabolicInd_obj {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {P N : Subgroup G} [CompactSpace (G ⧸ P)] [NonarchimedeanGroup N]
    [WeaklyLocallyCompactSpace N] {M : Type v'} [Group M] [TopologicalSpace M]
    (W : SmoothRep.{max v w} A M) [IsAdmissible W.obj.ρ] (hPc : IsClosed (P : Set G))
    {φ : P →ₜ* M} (hφ : IsOpenMap φ) (hP : P ≤ Subgroup.normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
    (h : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hP p) = (q : ℚ≥0) ^ k) (r : Aˣ) :
    IsAdmissible ((normalizedParabolicInd.{u, v, v', w} A φ hP hq h r).obj W).obj.ρ :=
  isAdmissible_twistedParabolicInd_obj W hPc hφ _ fun _ hU _ hp ↦
    Subgroup.modulusChar_apply_eq_one_of_isCompact hP hq h r hU hp

end TauCeti.SmoothRep
