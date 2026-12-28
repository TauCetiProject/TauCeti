/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.ContinuousMap.CodRestrict
import Mathlib.Topology.Algebra.Algebra
import TauCeti.Topology.Homotopy.Trans

/-!
# Families of homotopies

Let `F l : f₀ l ≃ f₁ l` be homotopies between maps `X → Y`, depending on a parameter `l` in a space
`Λ` in such a way that `(l, t, x) ↦ F l (t, x)` is continuous. Concatenation of homotopies preserves
this condition (`Continuous.homotopy_trans`), without any assumption on `X`, so in particular when
`Λ × X` does not have the exponential property.

As an application, for homotopies `H₀ : g ≃ f₀` and `H₁ : g ≃ f₁` the homotopy `H₀⁻¹ · H₁` from `f₀`
to `f₁`, as a map `[0, 1] × X → Y`, is homotopic to `(t, x) ↦ g x`, by shrinking both homotopies
towards their common start. The homotopy can be chosen to restrict to `H₀` and to `H₁` at the two
ends of `H₀⁻¹ · H₁` (`ContinuousMap.Homotopy.exists_homotopy_symm_trans`). It fills the triangle
with edges `H₀`, `H₁` and `H₀⁻¹ · H₁`.

The file also restricts a homotopy between maps `X → Y` which sends `s` into `t` at every time to a
homotopy between maps `s → t` (`ContinuousMap.Homotopy.mapsToRestrict`).

## Main definitions

* `ContinuousMap.Homotopy.mapsToRestrict`: the restriction of a homotopy to subsets of the source
  and of the target.

## Main results

* `Continuous.homotopy_trans`: a family of concatenations of homotopies is continuous.
* `ContinuousMap.Homotopy.exists_homotopy_symm_trans`: the filling of the triangle of `H₀`, `H₁` and
  `H₀⁻¹ · H₁`.
-/

public section

open Set unitInterval

variable {Λ X Y : Type*} [TopologicalSpace Λ] [TopologicalSpace X] [TopologicalSpace Y]

/-- **A family of concatenations of homotopies is continuous.** If two families of homotopies
`F l : f₀ l ≃ f₁ l` and `G l : f₁ l ≃ f₂ l` are continuous in the parameter `l`, the time and the
point, then so are their concatenations. -/
theorem Continuous.homotopy_trans {f₀ f₁ f₂ : Λ → C(X, Y)} {F : ∀ l, (f₀ l).Homotopy (f₁ l)}
    {G : ∀ l, (f₁ l).Homotopy (f₂ l)} (hF : Continuous fun p : Λ × (I × X) ↦ F p.1 p.2)
    (hG : Continuous fun p : Λ × (I × X) ↦ G p.1 p.2) :
    Continuous fun p : Λ × (I × X) ↦ ((F p.1).trans (G p.1)) p.2 := by
  -- The families are homotopies between maps `Λ × X → Y`, whose concatenation is continuous.
  let F' : (⟨fun q ↦ f₀ q.1 q.2, by
        simpa [Function.comp_def] using
          hF.comp (f := fun q : Λ × X ↦ (q.1, ((0 : I), q.2))) (by fun_prop)⟩ :
      C(Λ × X, Y)).Homotopy ⟨fun q ↦ f₁ q.1 q.2, by
        simpa [Function.comp_def] using
          hF.comp (f := fun q : Λ × X ↦ (q.1, ((1 : I), q.2))) (by fun_prop)⟩ :=
    { toFun p := F p.2.1 (p.1, p.2.2)
      continuous_toFun := hF.comp (f := fun p : I × (Λ × X) ↦ (p.2.1, (p.1, p.2.2))) (by fun_prop)
      map_zero_left q := by simp
      map_one_left q := by simp }
  let G' : (⟨fun q ↦ f₁ q.1 q.2, by
        simpa [Function.comp_def] using
          hG.comp (f := fun q : Λ × X ↦ (q.1, ((0 : I), q.2))) (by fun_prop)⟩ :
      C(Λ × X, Y)).Homotopy ⟨fun q ↦ f₂ q.1 q.2, by
        simpa [Function.comp_def] using
          hG.comp (f := fun q : Λ × X ↦ (q.1, ((1 : I), q.2))) (by fun_prop)⟩ :=
    { toFun p := G p.2.1 (p.1, p.2.2)
      continuous_toFun := hG.comp (f := fun p : I × (Λ × X) ↦ (p.2.1, (p.1, p.2.2))) (by fun_prop)
      map_zero_left q := by simp
      map_one_left q := by simp }
  refine ((F'.trans G').continuous.comp
    (f := fun p : Λ × (I × X) ↦ (p.2.1, (p.1, p.2.2))) (by fun_prop)).congr fun p ↦ ?_
  simp only [Function.comp_apply, ContinuousMap.Homotopy.trans_apply]
  rfl

namespace ContinuousMap.Homotopy

variable {f₀ f₁ g : C(X, Y)}

/-- **The restriction of a homotopy to subsets** `s` of the source and `t` of the target, when it
sends `s` into `t` at every time. -/
def mapsToRestrict {s : Set X} {t : Set Y} (H : f₀.Homotopy f₁) (h₀ : MapsTo f₀ s t)
    (h₁ : MapsTo f₁ s t) (hH : ∀ r, ∀ x ∈ s, H (r, x) ∈ t) :
    (f₀.mapsToRestrict h₀).Homotopy (f₁.mapsToRestrict h₁) where
  toFun p := ⟨H (p.1, p.2), hH _ _ p.2.property⟩
  map_zero_left x := Subtype.ext (by simp)
  map_one_left x := Subtype.ext (by simp)

@[simp]
theorem coe_mapsToRestrict_apply {s : Set X} {t : Set Y} (H : f₀.Homotopy f₁)
    (h₀ : MapsTo f₀ s t) (h₁ : MapsTo f₁ s t) (hH : ∀ r, ∀ x ∈ s, H (r, x) ∈ t) (p : I × s) :
    (H.mapsToRestrict h₀ h₁ hH p : Y) = H (p.1, p.2) :=
  (rfl)

/-- **Filling the triangle of two homotopies with the same start.** For homotopies `H₀` from `g` to
`f₀` and `H₁` from `g` to `f₁`, the homotopy `H₀⁻¹ · H₁`, as a map `[0, 1] × X → Y`, is the end of a
homotopy `Q` which starts at `(l, x) ↦ g x` and restricts to `H₀` for `l = 0` and to `H₁` for
`l = 1`. The track of a point `x` under `Q` consists of points of its tracks under `H₀` and
`H₁`. -/
theorem exists_homotopy_symm_trans (H₀ : g.Homotopy f₀) (H₁ : g.Homotopy f₁) :
    ∃ Q : (g.comp .snd : C(I × X, Y)).Homotopy (H₀.symm.trans H₁).toContinuousMap,
      (∀ s x, Q (s, (0, x)) = H₀ (s, x)) ∧ (∀ s x, Q (s, (1, x)) = H₁ (s, x)) ∧
        ∀ s l x, ∃ r, Q (s, (l, x)) = H₀ (r, x) ∨ Q (s, (l, x)) = H₁ (r, x) := by
  -- At time `s`, the homotopies `H₀` and `H₁` are only run up to time `s`.
  let A (s : I) : (H₀.curry s).Homotopy g :=
    { toFun p := H₀ (σ p.1 * s, p.2)
      map_zero_left x := by simp
      map_one_left x := by simp }
  let B (s : I) : g.Homotopy (H₁.curry s) :=
    { toFun p := H₁ (p.1 * s, p.2)
      map_zero_left x := by simp
      map_one_left x := by simp }
  have hA (s : I) (p : I × X) : A s p = H₀ (σ p.1 * s, p.2) := rfl
  have hB (s : I) (p : I × X) : B s p = H₁ (p.1 * s, p.2) := rfl
  have hAB : Continuous fun p : I × (I × X) ↦ ((A p.1).trans (B p.1)) p.2 :=
    Continuous.homotopy_trans
      (H₀.continuous.comp (f := fun p : I × (I × X) ↦ (σ p.2.1 * p.1, p.2.2)) (by fun_prop))
      (H₁.continuous.comp (f := fun p : I × (I × X) ↦ (p.2.1 * p.1, p.2.2)) (by fun_prop))
  refine ⟨⟨⟨fun p ↦ ((A p.1).trans (B p.1)) p.2, hAB⟩, fun p ↦ ?_, fun p ↦ ?_⟩, fun s x ↦ ?_,
    fun s x ↦ ?_, fun s l x ↦ ?_⟩
  · simp only [trans_apply]
    split_ifs <;> simp [hA, hB]
  · simp only [coe_toContinuousMap, trans_apply]
    split_ifs <;> simp [hA, hB]
  · exact ((A s).trans (B s)).apply_zero x
  · exact ((A s).trans (B s)).apply_one x
  · exact trans_apply_mem (S := fun x ↦ {y | ∃ r, y = H₀ (r, x) ∨ y = H₁ (r, x)})
      (F := A s) (G := B s) (fun _ _ ↦ ⟨_, .inl rfl⟩) (fun _ _ ↦ ⟨_, .inr rfl⟩) l x

end ContinuousMap.Homotopy
