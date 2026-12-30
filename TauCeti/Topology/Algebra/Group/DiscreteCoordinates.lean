/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Open kernels from finitely many discrete coordinates

Let `ρ` be a homomorphism out of a topological group `W`, and let `I` be an open set. Finitely many
functions of `ρ w` into discrete spaces that are continuous on `I`, and that separate `ρ w` from `1`
for `w ∈ I`, make `I ∩ ker ρ` open. So `ker ρ` is open and `ρ` is continuous when `1 ∈ I`. The
topology of the target of `ρ` plays no role. Typical use: `W` is the Weil group, `I` is inertia and
the `f j` are invariant functions with values in a discrete coefficient ring.

## Main results

* `MonoidHom.isOpen_inter_ker_of_discrete_coordinates`: if finitely many discrete coordinates
  `f j (ρ w)` are continuous on an open set `I`, and they detect `ρ w = 1` for `w ∈ I`, then
  `I ∩ ker ρ` is open.
* `MonoidHom.continuous_of_discrete_coordinates`: if in addition `1 ∈ I`, then `ρ` is
  continuous for every topology on its target.
* `MonoidHom.isOpen_ker_of_discrete_coordinate`: if a single discrete-valued map `a` continuous at
  `1` and a neighbourhood `s` of `1` separate `ρ g` from `ρ 1`, then `ker ρ` is open.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition VIII.3.8.
* G. Böckle, M. Harris, C. Khare and J. Thorne, *$\hat{G}$-local systems on smooth projective
  curves are potentially automorphic*, Acta Math. 223 (2019), 1–111, Proposition 4.7.
-/

public section

namespace MonoidHom

variable {W J : Type*} [TopologicalSpace W] [MulOneClass J]

/-- Let `ρ : W →* J` and let `I` be an open subset of `W`. Let `f j : J → X j` be finitely many
functions into discrete spaces such that each `w ↦ f j (ρ w)` is continuous on `I`. If
`f j (ρ w) = f j 1` for all `j` forces `ρ w = 1` for `w ∈ I`, then `I ∩ ker ρ` is open. The
index type is finite and there is no topology on `J`. -/
@[to_additive /-- Let `ρ : W →+ J` and let `I` be an open subset of `W`. Let `f j : J → X j` be
finitely many functions into discrete spaces such that each `w ↦ f j (ρ w)` is continuous on `I`.
If `f j (ρ w) = f j 0` for all `j` forces `ρ w = 0` for `w ∈ I`, then `I ∩ ker ρ` is open.
The index type is finite and there is no topology on `J`. -/]
theorem isOpen_inter_ker_of_discrete_coordinates [Group W] {ι : Type*} [Finite ι]
    {X : ι → Type*} [∀ j, TopologicalSpace (X j)] [∀ j, DiscreteTopology (X j)] (ρ : W →* J)
    {I : Set W}
    (hI : IsOpen I) (f : ∀ j, J → X j) (hcont : ∀ j, ContinuousOn (fun w ↦ f j (ρ w)) I)
    (hsep : ∀ w ∈ I, (∀ j, f j (ρ w) = f j 1) → ρ w = 1) :
    IsOpen (I ∩ (ρ.ker : Set W)) := by
  have hF : ContinuousOn (fun w j ↦ f j (ρ w)) I := continuousOn_pi.2 hcont
  convert hF.isOpen_inter_preimage hI (isOpen_discrete {fun j ↦ f j 1}) using 1
  refine Set.ext fun w ↦ and_congr_right fun hw ↦ ⟨fun hk ↦ ?_, fun h ↦ hsep w hw (congrFun h)⟩
  exact funext fun j ↦ congrArg (f j) (MonoidHom.mem_ker.1 hk)

/-- Let `ρ : W →* J` be a homomorphism from a group with separately continuous multiplication, and
let `I` be an open neighbourhood of `1`. If finitely many discrete coordinates `f j (ρ w)` are
continuous on `I` and detect `ρ w = 1` for `w ∈ I`, then `ρ` is continuous on all of `W`, for every
topology on `J`. -/
@[to_additive /-- Let `ρ : W →+ J` be a homomorphism from an additive group with separately
continuous addition, and let `I` be an open neighbourhood of `0`. If finitely many discrete
coordinates `f j (ρ w)` are continuous on `I` and detect `ρ w = 0` for `w ∈ I`, then `ρ` is
continuous on all of `W`, for every topology on `J`. -/]
theorem continuous_of_discrete_coordinates [Group W] [SeparatelyContinuousMul W]
    [TopologicalSpace J] {ι : Type*} [Finite ι] {X : ι → Type*} [∀ j, TopologicalSpace (X j)]
    [∀ j, DiscreteTopology (X j)] (ρ : W →* J) {I : Set W} (hI : IsOpen I) (h1 : 1 ∈ I)
    (f : ∀ j, J → X j) (hcont : ∀ j, ContinuousOn (fun w ↦ f j (ρ w)) I)
    (hsep : ∀ w ∈ I, (∀ j, f j (ρ w) = f j 1) → ρ w = 1) : Continuous ρ :=
  continuous_of_isOpen_ker ρ <| ρ.ker.isOpen_of_mem_nhds <|
    Filter.mem_of_superset ((ρ.isOpen_inter_ker_of_discrete_coordinates hI f hcont hsep).mem_nhds
      ⟨h1, one_mem ρ.ker⟩) Set.inter_subset_right

/-- A homomorphism `ρ : W →* J` out of a group with separately continuous multiplication has open
kernel whenever a function `a : W → R` into a discrete space that is continuous at `1` and a
neighbourhood `s` of `1` detect `ρ g = ρ 1`. -/
@[to_additive /-- A homomorphism `ρ : W →+ J` out of an additive group with separately continuous
addition has open kernel whenever a function `a : W → R` into a discrete space that is continuous
at `0` and a neighbourhood `s` of `0` detect `ρ g = ρ 0`. -/]
theorem isOpen_ker_of_discrete_coordinate [Group W] [SeparatelyContinuousMul W]
    {R : Type*} [TopologicalSpace R] [DiscreteTopology R] (ρ : W →* J) {a : W → R}
    (ha : ContinuousAt a 1) {s : Set W} (hs : s ∈ nhds (1 : W))
    (hconst : ∀ g ∈ s, a g = a 1 → ρ g = ρ 1) : IsOpen (ρ.ker : Set W) :=
  Subgroup.isOpen_of_mem_nhds ρ.ker (Filter.mem_of_superset
    (Filter.inter_mem (ha.preimage_mem_nhds ((isOpen_discrete {a 1}).mem_nhds rfl)) hs)
    fun g ⟨hag, hgs⟩ ↦ (hconst g hgs hag).trans ρ.map_one)

end MonoidHom
