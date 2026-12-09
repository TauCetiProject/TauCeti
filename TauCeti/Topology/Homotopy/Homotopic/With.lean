/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Connected.PathConnected

/-!
# Homotopy with a predicate is path connectedness

Mathlib's `ContinuousMap.HomotopicWith f g P` asks for a homotopy from `f` to `g` all of whose
stages satisfy `P`. This file proves that, under `LocallyCompactPair X Y` (for instance, when the
domain is locally compact), this is exactly path connectedness of `f` and `g` in the subspace
`{h : C(X, Y) // P h}` of the compact-open topology: currying a homotopy gives the path, and
uncurrying a path gives the homotopy.

## Main declarations

* `Path.toHomotopyWith`: a path in `C(X, Y)` through maps satisfying `P` is a homotopy through maps
  satisfying `P`.
* `ContinuousMap.homotopicWith_iff_joined`: `f.HomotopicWith g P` holds exactly when `f` and `g`
  are joined by a path in `{h : C(X, Y) // P h}`.
* `ContinuousMap.homotopic_iff_joined`: `f.Homotopic g` holds exactly when `f` and `g` are joined
  by a path in `C(X, Y)`.
-/

public section

open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {P : C(X, Y) → Prop}

namespace Path

variable [LocallyCompactPair X Y] {f₀ f₁ : C(X, Y)}

/-- **A path of maps is a homotopy.** A path `p` in `C(X, Y)` from `f₀` to `f₁`, for a locally
compact pair `X`, `Y`, through maps with a property `P`, is the homotopy `(τ, x) ↦ p τ x` from `f₀`
to `f₁` through maps with property `P`. -/
def toHomotopyWith (p : Path f₀ f₁) (hp : ∀ τ, P (p τ)) : ContinuousMap.HomotopyWith f₀ f₁ P where
  toFun x := p x.1 x.2
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by simp
  prop' τ := hp τ

@[simp]
theorem toHomotopyWith_apply (p : Path f₀ f₁) (hp : ∀ τ, P (p τ)) (x : I × X) :
    p.toHomotopyWith hp x = p x.1 x.2 :=
  (rfl)

end Path

namespace ContinuousMap

/-- **Homotopy through maps satisfying `P` is path connectedness in `{h : C(X, Y) // P h}`**,
under `LocallyCompactPair X Y` (for instance, for a locally compact domain). -/
theorem homotopicWith_iff_joined [LocallyCompactPair X Y] {f g : C(X, Y)} (hf : P f)
    (hg : P g) : f.HomotopicWith g P ↔ Joined (⟨f, hf⟩ : {h // P h}) ⟨g, hg⟩ := by
  refine ⟨fun ⟨F⟩ => ⟨?_⟩, fun ⟨γ⟩ => ⟨?_⟩⟩
  · exact
      { toFun t := ⟨F.toHomotopy.curry t, F.prop t⟩
        continuous_toFun := (map_continuous F.toHomotopy.curry).subtype_mk _
        source' := Subtype.ext F.toHomotopy.curry_zero
        target' := Subtype.ext F.toHomotopy.curry_one }
  · exact (γ.map continuous_subtypeVal).toHomotopyWith fun t => (γ t).property

/-- **Homotopy is path connectedness in `C(X, Y)`**, under `LocallyCompactPair X Y` (for instance,
for a locally compact domain). -/
theorem homotopic_iff_joined [LocallyCompactPair X Y] {f g : C(X, Y)} :
    f.Homotopic g ↔ Joined f g := by
  have h : f.Homotopic g ↔ f.HomotopicWith g (fun _ ↦ True) :=
    ⟨fun ⟨F⟩ ↦ ⟨⟨F, fun _ ↦ trivial⟩⟩, fun ⟨F⟩ ↦ ⟨F.toHomotopy⟩⟩
  rw [h, homotopicWith_iff_joined trivial trivial]
  exact ⟨fun hp ↦ hp.map continuous_subtypeVal,
    fun hp ↦ hp.map (continuous_id.subtype_mk fun _ ↦ trivial)⟩

end ContinuousMap
