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
depends jointly continuously on `t` and `[x]` (`Projectivization.continuous_map_family`), and it
is the homotopy.

In particular the projective transformation of `ℙ ℂ V` induced by an automorphism of `V` is
homotopic to the identity (`ContinuousLinearEquiv.homotopic_id_mapProjectivization`). Over `ℝ`
this fails: the reflection of `ℝ²` induces a map of degree `-1` on the circle `ℙ ℝ ℝ²`.

## Main results

* `Projectivization.homotopic_of_forall_eq_map`: the maps of complex projective spaces induced by
  two injective linear maps are homotopic.
* `ContinuousLinearEquiv.homotopic_id_mapProjectivization`: the homeomorphism of `ℙ ℂ V` induced
  by an automorphism of a finite-dimensional complex normed space `V` is homotopic to the identity.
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
  -- A path `P` of automorphisms of `W` from the identity to an automorphism `e` with `e A = B`
  -- gives the path `G t = P(t) A` of injective linear maps from `A` to `B`.
  obtain ⟨e, he⟩ := TauCeti.exists_linearEquiv_comp_eq_of_injective hA hB
  obtain ⟨P, hPc, hP0, hP1⟩ :=
    ContinuousLinearEquiv.exists_continuous_path_refl e.toContinuousLinearEquiv
  let G (t : I) : V →ₗ[ℂ] W := ((P t : W →L[ℂ] W) : W →ₗ[ℂ] W) ∘ₗ A
  have hinj (t : I) : Injective (G t) := (P t).injective.comp hA
  -- The family `(t, y) ↦ [G t y]` is jointly continuous, as every `G t` is injective.
  have hcont : Continuous fun p : I × ℙ ℂ V ↦ map (G p.1) (hinj p.1) p.2 :=
    continuous_map_family hinj
      ((hPc.comp continuous_fst).clm_apply (A.continuous_of_finiteDimensional.comp continuous_snd))
  refine ⟨{
    toFun p := map (G p.1) (hinj p.1) p.2
    continuous_toFun := hcont
    map_zero_left y := ?_
    map_one_left y := ?_ }⟩ <;>
  induction y using ind with | h v hv => simp [G, hf, hg, hP0, hP1, map_mk, ← he]

end Projectivization

namespace ContinuousLinearEquiv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- **Projective transformations of a complex projective space are homotopic to the identity.**
The homeomorphism of `ℙ ℂ V` induced by an automorphism `g` of a finite-dimensional complex
normed space `V` is homotopic to the identity. Over `ℝ` this fails: the reflection of `ℝ²` induces
a map of degree `-1` on the circle `ℙ ℝ ℝ²`. -/
theorem homotopic_id_mapProjectivization (g : V ≃L[ℂ] V) :
    (ContinuousMap.id (ℙ ℂ V)).Homotopic g.mapProjectivization.toContinuousMap :=
  -- The case `A = id`, `B = g` of `Projectivization.homotopic_of_forall_eq_map`.
  Projectivization.homotopic_of_forall_eq_map (A := LinearMap.id)
    (B := ((g : V →L[ℂ] V) : V →ₗ[ℂ] V)) injective_id g.injective
    (fun y ↦ by simp) fun y ↦ by simp [coe_mapProjectivization]

end ContinuousLinearEquiv
