/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Topology.Homotopy.MappingPath.Fiber
public import TauCeti.Topology.PathSpace.Loop

/-!
# The loop space of a homotopy fibre

Let `f : B → K` be a continuous map, `k` a point of `K` and `b` a point of the fibre `f⁻¹(k)`. The
homotopy fibre `MappingPathFiber f k` consists of the pairs `(x, γ)` of a point `x` of `B` and a
path `γ` in `K` from `f x` to `k`; it is based at `b` with the constant path. A loop in it is a loop
`ℓ` in `B` at `b` together with a map `γ : I × I → K`, and exchanging the two coordinates of the
square turns `γ` into a path in the loop space `Ω K` from `f ∘ ℓ` to the constant loop. So taking
loops commutes with taking homotopy fibres: `Ω (Fib f) ≃ₜ Fib (Ω f)`
(`TauCeti.MappingPathFiber.loopHomeomorph`), a homeomorphism and not only a homotopy equivalence.

## Main declarations

* `TauCeti.MappingPathFiber.loopHomeomorph`: the loop space of the homotopy fibre of `f` is
  homeomorphic to the homotopy fibre of `Ω f` over the constant loop.
* `TauCeti.MappingPathFiber.loopHomeomorph_refl`: it preserves the base points.

## References

* A. Hatcher, *Algebraic Topology*, Section 4.3, on fibration sequences.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter III.6.
-/

public section
open scoped Topology Topology.Homotopy unitInterval
universe u v

namespace TauCeti.MappingPathFiber

variable {B : Type u} {K : Type v} [TopologicalSpace B] [TopologicalSpace K] (f : C(B, K))
  {b : B} {k : K} (hb : f b = k) {e : MappingPathFiber f k}

/-- **The loop space of a homotopy fibre is the homotopy fibre of the loop map**: a loop
`t ↦ (ℓ t, γₜ)` in the homotopy fibre of `f` over `k`, based at the point `e` given by a point `b`
of the fibre with the constant path, corresponds to the loop `ℓ` in `B` with the path
`s ↦ (t ↦ γₜ s)` of loops in `K` from `f ∘ ℓ` to the constant loop. -/
def loopHomeomorph (he : e.val = (b, .const I k)) :
    Ω (MappingPathFiber f k) e ≃ₜ MappingPathFiber (f.loopMap hb) (Path.refl k) where
  toFun ℓ := ⟨((proj f k).loopMap ((proj_apply f k e).trans (congrArg Prod.fst he)) ℓ,
      ⟨fun s ↦ ⟨⟨fun t ↦ (ℓ t).val.2 s, by fun_prop⟩, by simp [he], by simp [he]⟩, by
        refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
        dsimp [Function.uncurry_def]; fun_prop⟩),
      Path.ext (funext fun t ↦ by simpa using (ℓ t).property.1),
      Path.ext (funext fun t ↦ (ℓ t).property.2)⟩
  invFun q := ⟨⟨fun t ↦ ⟨(q.val.1 t, ⟨fun s ↦ q.val.2 s t, by fun_prop⟩),
      by simpa using congrArg (· t) q.property.1, by simpa using congrArg (· t) q.property.2⟩, by
        refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
          (ContinuousMap.continuous_of_continuous_uncurry _ ?_)) _
        dsimp [Function.uncurry_def]; fun_prop⟩,
      Subtype.ext ((Prod.ext q.val.1.source
        (ContinuousMap.ext fun s ↦ (q.val.2 s).source)).trans he.symm),
      Subtype.ext ((Prod.ext q.val.1.target
        (ContinuousMap.ext fun s ↦ (q.val.2 s).target)).trans he.symm)⟩
  left_inv ℓ := Path.ext (funext fun t ↦ Subtype.ext (Prod.ext (by simp) rfl))
  right_inv q := Subtype.ext (Prod.ext (Path.ext (funext fun t ↦ by simp)) rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
      (ContinuousMap.continuous_of_continuous_uncurry _ (continuous_induced_rng.2
        (ContinuousMap.continuous_of_continuous_uncurry _ ?_)))) _
    dsimp [Function.uncurry_def]; fun_prop
  continuous_invFun := by
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _
      (Continuous.subtype_mk (Continuous.prodMk ?_
        (ContinuousMap.continuous_of_continuous_uncurry _ ?_)) _))
    · fun_prop
    · dsimp [Function.uncurry_def]; fun_prop

@[simp]
theorem loopHomeomorph_val_fst (he : e.val = (b, .const I k))
    (ℓ : Ω (MappingPathFiber f k) e) :
    (loopHomeomorph f hb he ℓ).val.1 =
      (proj f k).loopMap ((proj_apply f k e).trans (congrArg Prod.fst he)) ℓ := (rfl)

@[simp]
theorem loopHomeomorph_val_snd_apply (he : e.val = (b, .const I k))
    (ℓ : Ω (MappingPathFiber f k) e) (s t : I) :
    (loopHomeomorph f hb he ℓ).val.2 s t = (ℓ t).val.2 s := (rfl)

@[simp]
theorem loopHomeomorph_symm_apply_val_fst (he : e.val = (b, .const I k))
    (q : MappingPathFiber (f.loopMap hb) (Path.refl k)) (t : I) :
    ((loopHomeomorph f hb he).symm q t).val.1 = q.val.1 t := (rfl)

@[simp]
theorem loopHomeomorph_symm_apply_val_snd_apply (he : e.val = (b, .const I k))
    (q : MappingPathFiber (f.loopMap hb) (Path.refl k)) (s t : I) :
    ((loopHomeomorph f hb he).symm q t).val.2 s = q.val.2 s t := (rfl)

/-- The constant loop corresponds to the constant loop with the constant path. -/
@[simp]
theorem loopHomeomorph_refl (he : e.val = (b, .const I k)) :
    loopHomeomorph f hb he (Path.refl _) =
      ofFiber _ (Path.refl k) ⟨Path.refl b, f.loopMap_refl _⟩ := by
  refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun s ↦ Path.ext (funext fun t ↦ ?_)))
  · ext t; simp
  · simp [he]

end TauCeti.MappingPathFiber
