/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.StoneWeierstrass
public import TauCeti.Topology.Separation.CompletelyRegular

/-!
# Density of products of pullbacks

For two observables on a Tychonoff space, products of functions of the individual observables
span a dense subspace precisely when the pair determines the input. This is the form of
Stone–Weierstrass used to read cancellation laws from spans of functions on a semigroup.
-/

public section

namespace ContinuousMap

open Submodule

variable {X Y Z 𝕜 : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [T35Space X] [T35Space Y] [T35Space Z] [RCLike 𝕜]

/-- The products of pullbacks along two continuous maps span a dense subspace if and only
if the two maps jointly separate points. Density uses uniform convergence on compact sets. -/
theorem dense_span_mul_comp_iff (p : C(X, Y)) (q : C(X, Z)) :
    Dense (span 𝕜 {u : C(X, 𝕜) | ∃ f : C(Y, 𝕜), ∃ g : C(Z, 𝕜),
      u = f.comp p * g.comp q} : Set C(X, 𝕜)) ↔ Function.Injective (p.prodMk q) := by
  constructor
  · intro hd x y hxy
    by_contra hne
    obtain ⟨f, hf⟩ := exists_apply_ne_of_ne (𝕜 := 𝕜) hne
    have he : (evalCLM 𝕜 x : C(X, 𝕜) →L[𝕜] 𝕜) = evalCLM 𝕜 y := by
      refine ContinuousLinearMap.ext_on hd ?_
      rintro _ ⟨v, w, rfl⟩
      have hp : p x = p y := congrArg Prod.fst hxy
      have hq : q x = q y := congrArg Prod.snd hxy
      simp [hp, hq]
    exact hf (DFunLike.congr_fun he f)
  · intro hinj
    let S : Submonoid C(X, 𝕜) :=
      { carrier := {u | ∃ f : C(Y, 𝕜), ∃ g : C(Z, 𝕜), u = f.comp p * g.comp q}
        one_mem' := ⟨1, 1, by ext; simp⟩
        mul_mem' := by
          rintro _ _ ⟨f, g, rfl⟩ ⟨v, w, rfl⟩
          exact ⟨f * v, g * w, by rw [mul_comp, mul_comp, mul_mul_mul_comm]⟩ }
    have hs : ∀ u ∈ S, star u ∈ S := by
      rintro _ ⟨f, g, rfl⟩
      exact ⟨star f, star g, by ext; simp⟩
    have hsep : ∀ x y : X, x ≠ y → ∃ u ∈ S, u x ≠ u y := by
      intro x y hne
      by_cases hp : p x = p y
      · have hq : q x ≠ q y := fun h ↦ hne (hinj (Prod.ext hp h))
        obtain ⟨g, hg⟩ := exists_apply_ne_of_ne (𝕜 := 𝕜) hq
        exact ⟨_, ⟨1, g, rfl⟩, by simpa using hg⟩
      · obtain ⟨f, hf⟩ := exists_apply_ne_of_ne (𝕜 := 𝕜) hp
        exact ⟨_, ⟨f, 1, rfl⟩, by simpa using hf⟩
    exact S.dense_span_of_separatesPoints hs hsep

end ContinuousMap
