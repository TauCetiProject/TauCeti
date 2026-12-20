/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Constructions
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Open kernels from finitely many discrete coordinates

A homomorphism `ρ` out of a topological group `W` is trivial near `1` when finitely many
functions of `ρ w` into discrete spaces separate `ρ w` from `1` and are continuous on an open
set `I`. The topology of the target of `ρ` plays no role. This is the last step in the proof that a
semisimple Langlands parameter reconstructed from its invariants is continuous for discrete
coefficients: `W` is the Weil group, `I` is inertia and the `f j` are generators of the algebra of
invariants.

## Main results

* `MonoidHom.isOpen_inter_ker_of_discrete_coordinates`: if finitely many discrete coordinates
  `f j (ρ w)` are continuous on an open set `I`, and they detect `ρ w = 1` for `w ∈ I`, then
  `I ∩ ker ρ` is open.
* `MonoidHom.continuous_of_discrete_coordinates`: if in addition `1 ∈ I`, then `ρ` is
  continuous for every topology on its target.
* `MonoidHom.finite_image_of_isOpen_inter_ker`: if `I` is a compact subgroup and `I ∩ ker ρ` is
  open, then `ρ '' I` is finite.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition VIII.3.8.
* G. Böckle, M. Harris, C. Khare and J. Thorne, *`Ĝ`-local systems on smooth projective curves are
  potentially automorphic*, Acta Math. 223 (2019), 1–111, Proposition 4.7.
-/

public section

namespace MonoidHom

variable {W J : Type*} [Group W] [TopologicalSpace W] [MulOneClass J]

/-- Let `ρ : W →* J` and let `I` be an open subset of `W`. Let `f j : J → X j` be finitely many
functions into discrete spaces such that each `w ↦ f j (ρ w)` is continuous on `I`. If
`f j (ρ w) = f j 1` for all `j` forces `ρ w = 1` for `w ∈ I`, then `I ∩ ker ρ` is open. The
index type is finite and there is no topology on `J`. -/
@[to_additive /-- Let `ρ : W →+ J` and let `I` be an open subset of `W`. Let `f j : J → X j` be
finitely many functions into discrete spaces such that each `w ↦ f j (ρ w)` is continuous on `I`.
If `f j (ρ w) = f j 0` for all `j` forces `ρ w = 0` for `w ∈ I`, then `I ∩ ker ρ` is open.
The index type is finite and there is no topology on `J`. -/]
theorem isOpen_inter_ker_of_discrete_coordinates {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ j, TopologicalSpace (X j)] [∀ j, DiscreteTopology (X j)] (ρ : W →* J) {I : Set W}
    (hI : IsOpen I) (f : ∀ j, J → X j) (hcont : ∀ j, ContinuousOn (fun w ↦ f j (ρ w)) I)
    (hsep : ∀ w ∈ I, (∀ j, f j (ρ w) = f j 1) → ρ w = 1) :
    IsOpen (I ∩ (ρ.ker : Set W)) := by
  have hF : ContinuousOn (fun w j ↦ f j (ρ w)) I := continuousOn_pi.2 hcont
  convert hF.isOpen_inter_preimage hI (isOpen_discrete {fun j ↦ f j 1}) using 1
  refine Set.ext fun w ↦ and_congr_right fun hw ↦ ⟨fun hk ↦ ?_, fun h ↦ hsep w hw (congrFun h)⟩
  exact funext fun j ↦ congrArg (f j) (MonoidHom.mem_ker.1 hk)

/-- Let `ρ : W →* J` be a homomorphism from a topological group, and let `I` be an open
neighbourhood of `1`. If finitely many discrete coordinates `f j (ρ w)` are continuous on
`I` and detect `ρ w = 1` for `w ∈ I`, then `ρ` is continuous on all of `W`, for
every topology on `J`. -/
@[to_additive /-- Let `ρ : W →+ J` be a homomorphism from a topological additive group, and
let `I` be an open neighbourhood of `0`. If finitely many discrete coordinates
`f j (ρ w)` are continuous on `I` and detect `ρ w = 0` for `w ∈ I`, then `ρ` is continuous on all
of `W`, for every topology on `J`. -/]
theorem continuous_of_discrete_coordinates [IsTopologicalGroup W] [TopologicalSpace J]
    {ι : Type*} [Finite ι] {X : ι → Type*} [∀ j, TopologicalSpace (X j)]
    [∀ j, DiscreteTopology (X j)] (ρ : W →* J) {I : Set W} (hI : IsOpen I) (h1 : 1 ∈ I)
    (f : ∀ j, J → X j) (hcont : ∀ j, ContinuousOn (fun w ↦ f j (ρ w)) I)
    (hsep : ∀ w ∈ I, (∀ j, f j (ρ w) = f j 1) → ρ w = 1) : Continuous ρ :=
  continuous_of_isOpen_ker ρ <| ρ.ker.isOpen_of_mem_nhds <|
    Filter.mem_of_superset ((ρ.isOpen_inter_ker_of_discrete_coordinates hI f hcont hsep).mem_nhds
      ⟨h1, one_mem ρ.ker⟩) Set.inter_subset_right

/-- Let `I` be a compact subgroup of a topological group `W` and let `ρ : W →* J`. If
`I ∩ ker ρ` is open, then `ρ '' I` is finite. -/
@[to_additive /-- Let `I` be a compact additive subgroup of a topological additive group `W` and
let `ρ : W →+ J`. If `I ∩ ker ρ` is open, then `ρ '' I` is finite. -/]
theorem finite_image_of_isOpen_inter_ker [IsTopologicalGroup W] (ρ : W →* J) {I : Subgroup W}
    (hI : IsCompact (I : Set W)) (hK : IsOpen ((I : Set W) ∩ (ρ.ker : Set W))) :
    (ρ '' (I : Set W)).Finite := by
  have : CompactSpace I := isCompact_iff_compactSpace.1 hI
  have hker : IsOpen ((ρ.domRestrict I).ker : Set I) := by
    convert hK.preimage continuous_subtypeVal using 1
    exact Set.ext fun i ↦ (and_iff_right i.property).symm
  refine ((ρ.domRestrict I).finite_range_of_isOpen_ker hker).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨⟨w, hw⟩, rfl⟩

end MonoidHom
