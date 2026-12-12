/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Circle.Degree
public import TauCeti.Topology.Homotopy.AddCircle

/-!
# Angle change and degree under reparametrization and reversal

The degree of a loop of planar directions is invariant under a continuous reparametrization
fixing the endpoints. Reversing the traversal and negating the directions changes the sign
of the degree. Both statements apply to completed tangent loops, with no restriction on
the lengths of their parameter circles.
-/

public section

open Set
open scoped Real unitInterval

namespace ContinuousMap

/-- Changing the parameter of a loop on an additive circle by a continuous map between the
parameter intervals that fixes the corresponding endpoints preserves its degree. -/
theorem degree_toLoop_eq_of_reparam {p q : ℝ} (f : C(AddCircle p, Circle))
    (g : C(AddCircle q, Circle)) (hp : 0 < p) (hq : 0 < q) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 q)) (hmap : MapsTo ψ (Icc 0 q) (Icc 0 p))
    (h₀ : ψ 0 = 0) (h₁ : ψ q = p)
    (h : ∀ t ∈ Icc 0 q, g (t : AddCircle q) = f (ψ t : AddCircle p)) :
    Circle.degree g.toLoop = Circle.degree f.toLoop := by
  have hmem (t : I) : (t : ℝ) * q ∈ Icc 0 q :=
    ⟨mul_nonneg t.property.1 hq.le, mul_le_of_le_one_left hq.le t.property.2⟩
  have hdiv (t : I) : ψ (t * q) / p ∈ I :=
    ⟨div_nonneg (hmap (hmem t)).1 hp.le, (div_le_one hp).2 (hmap (hmem t)).2⟩
  have hcont : Continuous fun t : I ↦ ψ (t * q) :=
    hψ.comp_continuous (by fun_prop) hmem
  let φ : C(I, I) := ⟨fun t ↦ ⟨ψ (t * q) / p, hdiv t⟩,
    (hcont.div_const p).subtype_mk _⟩
  refine Circle.degree_eq_of_reparam f.toLoop g.toLoop φ
    (Subtype.ext (by simp [φ, h₀])) (Subtype.ext (by simp [φ, h₁, hp.ne'])) ?_
  intro t
  simpa only [toLoop_apply, φ, coe_mk, div_mul_cancel₀ _ hp.ne'] using h (t * q) (hmem t)

/-- Reversing a loop on an additive circle and taking the opposite directions negates its
degree, with the two parameter periods allowed to differ. -/
theorem degree_toLoop_eq_neg_of_reverse {p q : ℝ} (f : C(AddCircle p, Circle))
    (g : C(AddCircle q, Circle))
    (h : ∀ t : I, g (((t : ℝ) * q : ℝ) : AddCircle q) =
      -f (((1 - (t : ℝ)) * p : ℝ) : AddCircle p)) :
    Circle.degree g.toLoop = -Circle.degree f.toLoop := by
  apply Circle.degree_eq_neg_of_forall_eq_neg_symm f.toLoop g.toLoop
  simpa only [toLoop_apply, unitInterval.coe_symm_eq] using h

end ContinuousMap
