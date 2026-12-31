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

For two continuous maps from a Tychonoff space to Tychonoff spaces, products of pullbacks
span a dense subspace precisely when the pair determines the input. For a continuous
multiplication, pairing the product with the first or second projection characterizes left
or right cancellation respectively by density of the corresponding span.
-/

public section

open ContinuousMap
open Submodule (span)

variable {X Y Z 𝕜 : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [T35Space X] [T35Space Y] [T35Space Z] [RCLike 𝕜]

/-- When the domain and both codomains are Tychonoff, products of pullbacks span a dense
subspace for uniform convergence on compact sets if and only if the two continuous maps
jointly separate points. -/
theorem ContinuousMap.dense_span_mul_comp_iff (p : C(X, Y)) (q : C(X, Z)) :
    Dense (span 𝕜 {u : C(X, 𝕜) | ∃ f : C(Y, 𝕜), ∃ g : C(Z, 𝕜),
      u = f.comp p * g.comp q} : Set C(X, 𝕜)) ↔ Function.Injective (p.prodMk q) := by
  constructor
  · intro hd x y hxy
    by_contra hne
    obtain ⟨f, hf⟩ := Ne.exists_continuousMap_apply_ne (𝕜 := 𝕜) hne
    have he : (evalCLM 𝕜 x : C(X, 𝕜) →L[𝕜] 𝕜) = evalCLM 𝕜 y := by
      refine ContinuousLinearMap.ext_on hd ?_
      rintro _ ⟨v, w, rfl⟩
      simp only [prod_eval, Prod.mk.injEq] at hxy
      obtain ⟨hp, hq⟩ := hxy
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
      · have hq : q x ≠ q y := fun h ↦ hne (hinj (by simp only [prod_eval, hp, h]))
        obtain ⟨g, hg⟩ := hq.exists_continuousMap_apply_ne (𝕜 := 𝕜)
        exact ⟨_, ⟨1, g, rfl⟩, by simpa using hg⟩
      · obtain ⟨f, hf⟩ := Ne.exists_continuousMap_apply_ne (𝕜 := 𝕜) hp
        exact ⟨_, ⟨f, 1, rfl⟩, by simpa using hf⟩
    exact S.dense_span_of_separatesPoints hs hsep

namespace TauCeti

variable [Mul X] [ContinuousMul X]

/-- Density of the span of `f(xy) g(x)` is equivalent to left cancellation. -/
theorem dense_span_mul_comp_fst_iff :
    Dense (span 𝕜 {u : C(X × X, 𝕜) | ∃ f g : C(X, 𝕜),
      u = f.comp (fst * snd) * g.comp fst} : Set C(X × X, 𝕜)) ↔ IsLeftCancelMul X := by
  rw [dense_span_mul_comp_iff]
  simp only [Function.Injective, Prod.forall, prod_eval, mul_apply, fst_apply, snd_apply,
    Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨fun a b c hbc ↦ (h a b a c ⟨hbc, rfl⟩).2⟩
  · rintro h a b c d ⟨he, rfl⟩
    exact ⟨rfl, h.mul_left_cancel a he⟩

/-- Density of the span of `f(xy) g(y)` is equivalent to right cancellation. -/
theorem dense_span_mul_comp_snd_iff :
    Dense (span 𝕜 {u : C(X × X, 𝕜) | ∃ f g : C(X, 𝕜),
      u = f.comp (fst * snd) * g.comp snd} : Set C(X × X, 𝕜)) ↔ IsRightCancelMul X := by
  rw [dense_span_mul_comp_iff]
  simp only [Function.Injective, Prod.forall, prod_eval, mul_apply, fst_apply, snd_apply,
    Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨fun a b c hbc ↦ (h b a c a ⟨hbc, rfl⟩).1⟩
  · rintro h a b c d ⟨he, rfl⟩
    exact ⟨h.mul_right_cancel b he, rfl⟩

end TauCeti
