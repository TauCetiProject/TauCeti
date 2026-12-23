/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.RepresentationTheory.Finsupp
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle

/-!
# First cohomology of a finitely generated group with coefficients in a direct sum

For a finitely generated group `G`, the vanishing of `H¹(G, V)` passes to every direct sum of
copies of `V`: `groupCohomology.subsingleton_H1_finsupp`. The direct sum can be infinite, because a
cocycle of `G` is determined by its values on a finite generating set, so it has only finitely many
nonzero coordinates. `groupCohomology.exists_finsupp_eq_sub_of_subsingleton_H1` is the form for a
family of cocycles with values in `V`: they are the coboundaries of finitely many nonzero vectors.

## References

* K. S. Brown, *Cohomology of Groups*, §VIII.4.
-/

public section

universe u

namespace groupCohomology

/-- If `G` is finitely generated and `H¹(G, V) = 0`, then `H¹` of `G` with coefficients in the
direct sum of copies of `V` indexed by any type `ι` vanishes. -/
theorem subsingleton_H1_finsupp {k G V : Type u} [CommRing k] [Group G] [Group.FG G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    [Subsingleton (H1 (Rep.of ρ))] (ι : Type u) :
    Subsingleton (H1 (Rep.of (ρ.finsupp ι))) := by
  classical
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction x using H1_induction_on with
  | h f =>
    rw [H1π_eq_zero_iff]
    have hf (g h : G) : f (g * h) = ρ.finsupp ι g (f h) + f g :=
      (mem_cocycles₁_iff (A := Rep.of (ρ.finsupp ι)) f).1 f.property g h
    -- Each coordinate of `f` is a cocycle with values in `V`, hence a coboundary.
    let z (i : ι) : cocycles₁ (Rep.of ρ) := ⟨fun g => f g i, (mem_cocycles₁_iff (A := Rep.of ρ) _).2
      fun g h => show f (g * h) i = ρ g (f h i) + f g i by
        rw [hf, add_apply, Representation.finsupp_apply_apply]⟩
    have h1 (i : ι) : ∃ a : V, ∀ g, f g i = ρ g a - a := by
      obtain ⟨a, ha⟩ := (H1π_eq_zero_iff (z i)).1 (Subsingleton.elim _ _)
      exact ⟨a, fun g => (congrFun ha g).symm⟩
    choose a ha using h1
    -- Outside the finite set `S`, the coordinates vanish on generators, hence everywhere.
    obtain ⟨T, hT, hTf⟩ := Group.fg_iff.1 (inferInstance : Group.FG G)
    let S : Finset ι := hTf.toFinset.biUnion fun t => (f t).support
    have hS (i : ι) (hi : i ∉ S) (g : G) : f g i = 0 := by
      have hz : z i = 0 := cocycles₁_ext_of_closure_eq_top hT fun t ht => by_contra fun h =>
        hi (Finset.mem_biUnion.2 ⟨t, hTf.mem_toFinset.2 ht, Finsupp.mem_support_iff.2 h⟩)
      exact DFunLike.congr_fun hz g
    let b : ι →₀ V := Finsupp.onFinset S (fun i => if i ∈ S then a i else 0) fun i hi => by
      by_contra h
      exact hi (by simp [h])
    refine ⟨b, funext fun g => Finsupp.ext fun i => ?_⟩
    change ρ.finsupp ι g b i - b i = f g i
    rw [Representation.finsupp_apply_apply]
    by_cases hi : i ∈ S
    · simp [b, hi, ha]
    · simp [b, hi, hS i hi]

/-- Let `G` be finitely generated with `H¹(G, V) = 0`, and let `f · i` be a family of cocycles of
`G` with values in `V` such that, for each `g`, only finitely many `f g i` are nonzero. Then there
are vectors `a i`, almost all zero, such that `f · i` is the coboundary of `a i`. -/
theorem exists_finsupp_eq_sub_of_subsingleton_H1 {k G V ι : Type u} [CommRing k] [Group G]
    [Group.FG G] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    [Subsingleton (H1 (Rep.of ρ))] (f : G → ι → V) (hfin : ∀ g, (Function.support (f g)).Finite)
    (hf : ∀ g h i, f (g * h) i = ρ g (f h i) + f g i) :
    ∃ a : ι →₀ V, ∀ g i, f g i = ρ g (a i) - a i := by
  have := subsingleton_H1_finsupp ρ ι
  let F (g : G) : ι →₀ V := Finsupp.ofSupportFinite (f g) (hfin g)
  have hF (g h : G) : F (g * h) = ρ.finsupp ι g (F h) + F g := Finsupp.ext fun i => by
    rw [add_apply, Representation.finsupp_apply_apply]
    exact hf g h i
  let z : cocycles₁ (Rep.of (ρ.finsupp ι)) :=
    ⟨F, (mem_cocycles₁_iff (A := Rep.of (ρ.finsupp ι)) F).2 hF⟩
  obtain ⟨(a : ι →₀ V), ha⟩ := (H1π_eq_zero_iff z).1 (Subsingleton.elim _ _)
  refine ⟨a, fun g i => ?_⟩
  have h : ρ.finsupp ι g a - a = F g := congrFun ha g
  have hi : ρ.finsupp ι g a i - a i = f g i := DFunLike.congr_fun h i
  rw [← hi, Representation.finsupp_apply_apply]

end groupCohomology
