/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.Topology.Sheaves.Exact
import TauCeti.Topology.Sheaves.Flasque.Basic

/-!
# Acyclicity of direct images

Let `f : X ⟶ Y` be a continuous map and let `F` be a sheaf of abelian groups on `X` without
cohomology in positive degrees on the preimages of the members of a basis of `Y`. Then `f_* F` has
no cohomology in positive degrees on any open `U` of `Y` for which `F` has none on the preimage of
`U`. This passes acyclicity from `X` to `Y` without higher direct images.

## Main results

* `TauCeti.Topology.shortExact_map_pushforward`: the direct image of a short exact sequence
  `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` is short exact, if `H¹(f⁻¹ V, F₁) = 0` for the members `V` of a
  basis of `Y`.
* `TauCeti.Topology.subsingleton_H'_succ_pushforward`: `Hⁿ⁺¹(U, f_* F) = 0` for all `n`, if
  `Hⁿ⁺¹(f⁻¹ U, F) = 0` for all `n` and `Hⁿ⁺¹(f⁻¹ V, F) = 0` for all `n` and all members `V` of a
  basis of `Y`.

## References

* The Stacks Project, Lemma 20.13.6 (tag 01F4), which compares the cohomology of `F` and of `f_* F`
  when the higher direct images of `F` vanish.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TauCeti.Topology

variable {X Y : TopCat.{u}}

/-- The direct image of a short exact sequence of abelian sheaves is short exact if the first sheaf
has no first cohomology on the preimages of the members of a basis of the target. -/
theorem shortExact_map_pushforward (f : X ⟶ Y) {B : Set (Opens Y)} (hB : Opens.IsBasis B)
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)} (hS : S.ShortExact)
    (h : ∀ V ∈ B, Subsingleton (Sheaf.H'.{u} S.X₁ 1 ((Opens.map f).obj V))) :
    (S.map (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f)).ShortExact :=
  have := hS.mono_f
  have : (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).isRightAdjoint
  .mk' (hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance)
    (Functor.map_mono (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f) S.f)
    (TopCat.Sheaf.epi_of_isBasis hB _ fun V hV ↦ Sheaf.H'.g_hom_app_surjective hS _ (h V hV))

/-- Let `F` be a sheaf of abelian groups on `X` and `f : X ⟶ Y` a continuous map such that `F` has
no cohomology in positive degrees on the preimages of the members of a basis of `Y`. If `F` has no
cohomology in positive degrees on the preimage of an open `U` of `Y`, then `f_* F` has none on
`U`. -/
theorem subsingleton_H'_succ_pushforward (f : X ⟶ Y) {B : Set (Opens Y)} (hB : Opens.IsBasis B)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (hF : ∀ V ∈ B, ∀ n : ℕ, Subsingleton (Sheaf.H'.{u} F (n + 1) ((Opens.map f).obj V)))
    {U : Opens Y} (hU : ∀ n : ℕ, Subsingleton (Sheaf.H'.{u} F (n + 1) ((Opens.map f).obj U)))
    (n : ℕ) :
    Subsingleton (Sheaf.H'.{u} ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F)
      (n + 1) U) := by
  -- the direct image of an injective sheaf is flasque, so it is acyclic
  have hI (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
      TopCat.Presheaf.IsFlasque (Injective.under F).obj := isFlasque_of_injective _
  have hfI (F : TopCat.Sheaf AddCommGrpCat.{u} X) (n : ℕ) : Subsingleton (Sheaf.H'.{u}
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj (Injective.under F)) (n + 1) U) :=
    have : TopCat.Presheaf.IsFlasque
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj (Injective.under F)).obj :=
      TopCat.Presheaf.IsFlasque.pushforward_isFlasque (Injective.under F).obj f
    subsingleton_H'_succ_of_isFlasque _ n U
  induction n generalizing F with
  | zero =>
    have hS := injectiveCokernelSequence_shortExact F
    exact Sheaf.H'.subsingleton_X₁_one (shortExact_map_pushforward f hB hS fun V hV ↦ hF V hV 0)
      U (Sheaf.H'.g_hom_app_surjective hS _ (hU 0)) (hfI F 0)
  | succ n ih =>
    have hS := injectiveCokernelSequence_shortExact F
    -- the positive cohomology of `Q = I / F` is that of `F` one degree higher
    have hQ {V : Opens X} (hV : ∀ n : ℕ, Subsingleton (Sheaf.H'.{u} F (n + 1) V)) (n : ℕ) :
        Subsingleton (Sheaf.H'.{u} (cokernel (Injective.ι F)) (n + 1) V) :=
      Sheaf.H'.subsingleton_X₃ hS V (n + 1)
        (subsingleton_H'_succ_of_isFlasque (Injective.under F) n V) (hV (n + 1))
    exact Sheaf.H'.subsingleton_X₁ (shortExact_map_pushforward f hB hS fun V hV ↦ hF V hV 0)
      U (n + 1) (ih _ (fun V hV ↦ hQ (hF V hV)) (hQ hU)) (hfI F (n + 1))

end TauCeti.Topology
