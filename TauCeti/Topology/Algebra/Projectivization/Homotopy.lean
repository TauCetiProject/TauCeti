/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.Algebra.Projectivization
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Connected
import TauCeti.LinearAlgebra.FiniteDimensional.Extension

/-!
# Maps of complex projective spaces induced by injective linear maps are homotopic

Let `V` and `W` be finite-dimensional complex normed spaces. An injective linear map
`A : V → W` induces the map `Projectivization.map A : ℙ ℂ V → ℙ ℂ W`, `[x] ↦ [A x]`. Any two such
maps are homotopic (`Projectivization.homotopic_of_forall_eq_map`).

For two injective linear maps `A` and `B`, some automorphism `g` of `W` satisfies `g A = B`
(`TauCeti.exists_linearEquiv_comp_eq_of_injective`). The automorphisms of `W` form a path connected
group (`ContinuousLinearEquiv.exists_continuous_path_refl`), so a path `γ` from the identity to `g`
gives the family `γ(t) A` of injective linear maps from `A` to `B`. The map `(t, [x]) ↦ [γ(t) A x]`
depends jointly continuously on `t` and `[x]` (`Projectivization.continuousAt_linearProjection`),
and it is the homotopy.

## Main results

* `Projectivization.homotopic_of_forall_eq_map`: the maps of complex projective spaces induced by
  two injective linear maps are homotopic.
-/

public section

open Function
open scoped LinearAlgebra.Projectivization unitInterval

namespace Projectivization

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- **Maps of complex projective spaces induced by injective linear maps are homotopic.** For
finite-dimensional complex normed spaces `V` and `W`, continuous maps `f g : ℙ ℂ V → ℙ ℂ W` that are
the maps `[x] ↦ [A x]` and `[x] ↦ [B x]` of injective linear maps `A, B : V → W` are homotopic. -/
theorem homotopic_of_forall_eq_map {f g : C(ℙ ℂ V, ℙ ℂ W)} {A B : V →ₗ[ℂ] W}
    (hA : Injective A) (hB : Injective B) (hf : ∀ y, f y = map A hA y)
    (hg : ∀ y, g y = map B hB y) : f.Homotopic g := by
  cases isEmpty_or_nonempty (ℙ ℂ V) with
  | inl _ =>
    obtain rfl : f = g := ContinuousMap.ext isEmptyElim
    exact .refl f
  | inr hV =>
  have : Nonempty (ℙ ℂ W) := hV.map (map A hA)
  -- A path `P` of automorphisms of `W` from the identity to an automorphism `e` with `e A = B`
  -- gives the path `G t = P(t) A` of injective linear maps from `A` to `B`.
  obtain ⟨e, he⟩ := TauCeti.exists_linearEquiv_comp_eq_of_injective hA hB
  obtain ⟨P, hPc, hP0, hP1⟩ :=
    ContinuousLinearEquiv.exists_continuous_path_refl e.toContinuousLinearEquiv
  let G (t : I) : V →ₗ[ℂ] W := ((P t : W →L[ℂ] W) : W →ₗ[ℂ] W) ∘ₗ A
  have hG : Continuous fun p : I × V ↦ G p.1 p.2 :=
    (hPc.comp continuous_fst).clm_apply (A.continuous_of_finiteDimensional.comp continuous_snd)
  have hinj (t : I) : Injective (G t) := (P t).injective.comp hA
  have h0 : G 0 = A := by
    ext
    simp [G, hP0]
  have h1 : G 1 = B := by
    rw [← he]
    ext
    simp [G, hP1]
  -- The family `(t, y) ↦ [G t y]` is jointly continuous, as every `G t` is injective.
  have hcont : Continuous fun p : I × ℙ ℂ V ↦ linearProjection (G p.1) p.2 :=
    continuous_iff_continuousAt.2 fun p ↦ continuousAt_linearProjection hG
      ((mem_linearProjectionDomain_iff _).2 ((map_ne_zero_iff _ (hinj p.1)).2 p.2.rep_ne_zero))
  have hend {t : I} {D : V →ₗ[ℂ] W} (hD : Injective D) (ht : G t = D) {h : C(ℙ ℂ V, ℙ ℂ W)}
      (hh : ∀ y, h y = map D hD y) (y : ℙ ℂ V) : linearProjection (G t) y = h y := by
    rw [ht, linearProjection_eq_map D hD, hh]
  exact ⟨{
    toFun p := linearProjection (G p.1) p.2
    continuous_toFun := hcont
    map_zero_left := hend hA h0 hf
    map_one_left := hend hB h1 hg }⟩

end Projectivization
