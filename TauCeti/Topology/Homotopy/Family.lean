/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Algebra.Algebra
import TauCeti.Topology.Homotopy.Path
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
  -- The tracks of the points form families of paths parametrized by `Λ × X`.
  have h := Path.trans_continuous_family (fun q : Λ × X ↦ (F q.1).evalAt q.2)
    (hF.comp (f := fun w : (Λ × X) × I ↦ (w.1.1, (w.2, w.1.2))) (by fun_prop))
    (fun q ↦ (G q.1).evalAt q.2)
    (hG.comp (f := fun w : (Λ × X) × I ↦ (w.1.1, (w.2, w.1.2))) (by fun_prop))
  refine (h.comp (f := fun p : Λ × (I × X) ↦ ((p.1, p.2.2), p.2.1)) (by fun_prop)).congr fun p ↦ ?_
  exact congrArg (· p.2.1) (ContinuousMap.Homotopy.evalAt_trans (F p.1) (G p.1) p.2.2).symm

namespace ContinuousMap.Homotopy

variable {f₀ f₁ g : C(X, Y)}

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
