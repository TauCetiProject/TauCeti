/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Borel
public import TauCeti.Topology.FiberBundle.Associated.Lift

/-!
# The finite Borel constructions of a principal torus space

Let `T = (S¹)^ι` be the torus of a finite type `ι`, let `M` be a space with a continuous action of
`T`, and let `p : M → B` be a continuous map invariant under the torus. Every finite Borel
construction `ETₙ ×_T M` (`TauCeti.ComplexProjectiveSpace.TorusBorel`) then maps to `B` by
`[x, v] ↦ p v` (`TauCeti.ComplexProjectiveSpace.torusBorelLift`), compatibly with the stage
inclusions (`TauCeti.ComplexProjectiveSpace.torusBorelLift_torusBorelInclusion`).

Now let `p` be a principal `T`-bundle given by its total space: suppose that `e` is a
trivialization of `p` over an open set `U ⊆ B` which intertwines the action on `M` with
multiplication on the torus, `e (t • v) = (p v, (e v).2 * t)` over `U`. This is the condition on
the charts of `TauCeti.MapFiber.Atlas.principalBundle`, for the torus acting on the right through
its commutativity. Then the map `[x, v] ↦ p v` is trivial over `U` with fibre
`ETₙ = (S²ⁿ⁺¹)^ι`: the map

`[x, v] ↦ (p v, x · (e v).2)`

is a well-defined trivialization over `U`
(`TauCeti.ComplexProjectiveSpace.torusBorelTrivialization`), with inverse
`(b, y) ↦ [y, e⁻¹(b, 1)]`. It is well defined because `[x · t, v] = [x, t • v]` and
`(e (t • v)).2 = (e v).2 * t`, the torus being commutative. These are the specializations to the
Borel construction of `TauCeti.AssociatedBundle.totalSpaceLift` and
`TauCeti.AssociatedBundle.totalSpaceLiftTrivialization`, the latter with its fibre, the total space
of the fibres of the finite torus model, identified with `ETₙ`. So `ETₙ ×_T M → B` is locally
trivial with fibre `ETₙ` as soon as `B` is covered by the base sets of such trivializations
(`TauCeti.ComplexProjectiveSpace.exists_trivialization_torusBorelLift`). Since `ETₙ` is
`2n`-connected, the stages of the Borel construction then approximate the quotient `B` in a range
of degrees growing with `n`; this comparison of the equivariant cohomology of a free torus space
with the cohomology of its quotient is drawn in
`TauCeti.AlgebraicTopology.Cohomology.TorusBorel.Free`.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.torusBorelLift n p hp`: the map `[x, v] ↦ p v` from
  `ETₙ ×_T M` to `B`.
* `TauCeti.ComplexProjectiveSpace.torusBorelTrivialization n hp e he`: its trivialization with
  fibre `ETₙ` over the base set of an equivariant trivialization `e` of `p`.

## Main results

* `TauCeti.ComplexProjectiveSpace.torusBorelLift_torusBorelMk`: the map sends `[x, v]` to `p v`.
* `TauCeti.ComplexProjectiveSpace.torusBorelTrivialization_apply`,
  `TauCeti.ComplexProjectiveSpace.torusBorelTrivialization_symm_apply`: the trivialization sends
  `[x, v]` to `(p v, x · (e v).2)`, and its inverse sends `(b, y)` to `[y, e⁻¹(b, 1)]`.
* `TauCeti.ComplexProjectiveSpace.exists_trivialization_torusBorelLift`: if every point of `B` lies
  in the base set of an equivariant trivialization of `p`, then so it does for `[x, v] ↦ p v`.

## References

* A. Borel, *Seminar on Transformation Groups*, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §5 (the bundle `P ×_G F` associated with a principal bundle).
-/

public section

noncomputable section

open Bundle Metric MulOpposite Set Topology

namespace TauCeti.ComplexProjectiveSpace

/-- The total space `(S²ⁿ⁺¹)^ι` of the finite torus model. -/
local notation "ET" ι:max n:max => ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

variable {ι : Type*} [Finite ι] {n : ℕ} {M : Type*} [TopologicalSpace M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]
  {B : Type*} [TopologicalSpace B] {p : C(M, B)}

/-! ### The map induced by an invariant map -/

variable (n) in
/-- The map `ETₙ ×_T M → B`, `[x, v] ↦ p v`, induced by a continuous map `p : M → B` invariant
under the torus: the map `TauCeti.AssociatedBundle.totalSpaceLift` of the Borel construction. -/
abbrev torusBorelLift (p : C(M, B))
    (hp : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), p (t • v) = p v) :
    C(TotalSpace M (TorusBorel ι n M), B) :=
  AssociatedBundle.totalSpaceLift (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) p hp

/-- The class `[x, v]` is the associated-bundle class of `x`, read as a point of its fibre. -/
private theorem torusBorelMk_eq_mk (x : ET ι n) (v : M) :
    torusBorelMk x v = ⟨torusModelProj ι n x, AssociatedBundle.mk (ι → sphere (0 : ℂ) 1)
      (⟨x, rfl⟩ : MapFiber (torusModelProj ι n) (torusModelProj ι n x)) v⟩ :=
  torusBorelMk_val ⟨x, rfl⟩ v

/-- The map induced by an invariant map `p` sends the class `[x, v]` to `p v`. -/
@[simp]
theorem torusBorelLift_torusBorelMk (hp : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), p (t • v) = p v)
    (x : ET ι n) (v : M) : torusBorelLift n p hp (torusBorelMk x v) = p v := by
  rw [torusBorelMk_eq_mk]
  exact AssociatedBundle.totalSpaceLift_mk (P := MapFiber (torusModelProj ι n)) hp _ v

/-- The maps induced by an invariant map commute with the stage inclusions. -/
@[simp]
theorem torusBorelLift_torusBorelInclusion
    (hp : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), p (t • v) = p v)
    (z : TotalSpace M (TorusBorel ι n M)) :
    torusBorelLift (n + 1) p hp (torusBorelInclusion ι n M z) = torusBorelLift n p hp z := by
  obtain ⟨x, v, rfl⟩ := exists_torusBorelMk z
  simp [torusBorelInclusion_torusBorelMk]

/-! ### Trivializations over equivariant charts -/

section Trivialization

variable (hp : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), p (t • v) = p v)
  (e : Trivialization (ι → sphere (0 : ℂ) 1) p)
  (he : ∀ v, p v ∈ e.baseSet → ∀ t : ι → sphere (0 : ℂ) 1, (e (t • v)).2 = (e v).2 * t)

variable (n) in
/-- **The Borel construction of a principal torus space is locally trivial over its quotient.**
Over the base set of a trivialization `e` of `p` intertwining the action with multiplication on the
torus, the map `ETₙ ×_T M → B`, `[x, v] ↦ p v`, is trivial with fibre `ETₙ = (S²ⁿ⁺¹)^ι`: the
trivialization sends `[x, v]` to `(p v, x · (e v).2)`, and its inverse sends `(b, y)` to
`[y, e⁻¹(b, 1)]`. It is `TauCeti.AssociatedBundle.totalSpaceLiftTrivialization`, with its fibre,
the total space of the fibres of the finite torus model, identified with `ETₙ`. -/
def torusBorelTrivialization : Trivialization (ET ι n) (torusBorelLift n p hp) :=
  (AssociatedBundle.totalSpaceLiftTrivialization (MapFiber (torusModelProj ι n)) hp e
    fun v hv t ↦ (he v hv t).trans (mul_comm _ _)).transFiberHomeomorph
    (MapFiber.totalSpaceHomeomorph (ι → sphere (0 : ℂ) 1) (torusModelProj ι n))

/-- The base set of `torusBorelTrivialization` is that of `e`. -/
@[simp]
theorem torusBorelTrivialization_baseSet :
    (torusBorelTrivialization n hp e he).baseSet = e.baseSet :=
  AssociatedBundle.totalSpaceLiftTrivialization_baseSet (P := MapFiber (torusModelProj ι n)) hp e _

/-- Over the base set of `e`, the trivialization sends `[x, v]` to `(p v, x · (e v).2)`. -/
@[simp]
theorem torusBorelTrivialization_apply {x : ET ι n} {v : M} (hv : p v ∈ e.baseSet) :
    torusBorelTrivialization n hp e he (torusBorelMk x v) = (p v, op (e v).2 • x) := by
  rw [torusBorelTrivialization, Trivialization.transFiberHomeomorph_apply, torusBorelMk_eq_mk,
    AssociatedBundle.totalSpaceLiftTrivialization_mk _ _ _ _ hv,
    MapFiber.totalSpaceHomeomorph_apply, TotalSpace.snd_smul, coe_torusModelFiberAction_smul]

/-- The inverse of the trivialization sends `(b, y)` to `[y, e⁻¹(b, 1)]`. -/
@[simp]
theorem torusBorelTrivialization_symm_apply (q : B × ET ι n) :
    (torusBorelTrivialization n hp e he).toOpenPartialHomeomorph.symm q =
      torusBorelMk q.2 (e.toOpenPartialHomeomorph.symm (q.1, 1)) := by
  -- The inverse of `transFiberHomeomorph` first undoes the homeomorphism of fibres.
  change (AssociatedBundle.totalSpaceLiftTrivialization _ hp e _).toOpenPartialHomeomorph.symm
    (q.1, (MapFiber.totalSpaceHomeomorph _ (torusModelProj ι n)).symm q.2) = _
  rw [AssociatedBundle.totalSpaceLiftTrivialization_symm_apply,
    MapFiber.totalSpaceHomeomorph_symm_apply, torusBorelMk_eq_mk]

end Trivialization

variable (n) in
/-- **The Borel construction of a principal torus space is locally trivial over its quotient.** If
every point of `B` lies in the base set of a trivialization of `p` intertwining the action with
multiplication on the torus, then every point of `B` lies in the base set of a trivialization of
`ETₙ ×_T M → B`, `[x, v] ↦ p v`, with fibre `ETₙ = (S²ⁿ⁺¹)^ι`. -/
theorem exists_trivialization_torusBorelLift
    (hp : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), p (t • v) = p v)
    (htriv : ∀ b, ∃ e : Trivialization (ι → sphere (0 : ℂ) 1) p, b ∈ e.baseSet ∧
      ∀ v, p v ∈ e.baseSet → ∀ t : ι → sphere (0 : ℂ) 1, (e (t • v)).2 = (e v).2 * t) (b : B) :
    ∃ e : Trivialization (ET ι n) (torusBorelLift n p hp), b ∈ e.baseSet := by
  obtain ⟨e, hb, he⟩ := htriv b
  exact ⟨torusBorelTrivialization n hp e he, (torusBorelTrivialization_baseSet hp e he).symm ▸ hb⟩

end TauCeti.ComplexProjectiveSpace
