/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Constructions.ReducedSuspension
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map

/-!
# The suspension homomorphism on homotopy groups

Let `(X, x₀)` be a pointed space and `ΣX` its reduced suspension, the quotient of the cylinder
`X × I` collapsing both ends and the segment over the basepoint (`TauCeti.ReducedSuspension`),
with `[x, s]` the image of `(x, s)`. The **suspension** of a generalized loop `p : Iⁿ → X` at `x₀`
is the generalized loop

`Σp : Iⁿ⁺¹ → ΣX`, `(y, s) ↦ [p y, s]`

of `ΣX`, the suspension coordinate `s` appended last (`GenLoop.suspension`). It is a generalized
loop because `[x₀, s]`, `[x, 0]` and `[x, 1]` are all the basepoint. On homotopy classes it is the
**suspension homomorphism**

`E : πₙ₊₁(X, x₀) →* πₙ₊₂(ΣX)`

(`HomotopyGroup.suspension`). It is the map induced by the meridians `X → Ω(ΣX)`,
`x ↦ (s ↦ [x, s])`, the unit of the suspension–loop adjunction, followed by the loop-space shift
`πₙ₊₁(Ω(ΣX)) ≅ πₙ₊₂(ΣX)` (`HomotopyGroup.pathLoopSpaceMulEquiv`), whose last cube coordinate is the
loop parameter; so it is a group homomorphism. It is natural in based maps `f : X → Y`:
`E ∘ f_* = (Σf)_* ∘ E` (`HomotopyGroup.suspension_map`).

For spheres, `ΣSⁿ ≅ Sⁿ⁺¹` (`TauCeti.sphereReducedSuspensionHomeomorph`) turns `E` into the maps
`πₙ₊ₖ(Sⁿ) → πₙ₊ₖ₊₁(Sⁿ⁺¹)` whose colimit is the stable stem; Freudenthal's theorem says these are
isomorphisms for `k ≤ n - 2`, and the suspension is the map `E` of the EHP sequence.

## Main declarations

* `GenLoop.suspension`: the suspension `(y, s) ↦ [p y, s]` of a generalized loop, with
  `GenLoop.suspension_apply` and its naturality `GenLoop.suspension_map`.
* `HomotopyGroup.suspension`: the suspension homomorphism `πₙ₊₁(X, x₀) →* πₙ₊₂(ΣX)`, computed on
  representatives by `HomotopyGroup.suspension_mk`.
* `HomotopyGroup.suspension_eq_pathLoopSpaceMulEquiv_comp_mapHom`: it is the map induced by the
  meridians followed by the loop-space shift.
* `HomotopyGroup.suspension_map`: naturality of the suspension homomorphism in based maps.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.2 (the
  suspension map `πᵢ(X) → πᵢ₊₁(SX)` and the Freudenthal suspension theorem).
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VII.
-/

public section

noncomputable section

open scoped unitInterval Topology Topology.Homotopy
open Topology.Homotopy TauCeti

namespace GenLoop

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {Y : Type*} [TopologicalSpace Y] {y₀ : Y}

/-- The **suspension** of a generalized loop `p : Iⁿ → X` at `x₀`: the generalized loop
`(y, s) ↦ [p y, s]` of the reduced suspension `ΣX`, with the suspension coordinate `s` last
(`GenLoop.suspension_apply`). It is the family of meridians `y ↦ (s ↦ [p y, s])` read as a cube
whose last coordinate is the loop parameter. -/
def suspension {n : ℕ} (p : Ω^ (Fin n) X x₀) :
    Ω^ (Fin (n + 1)) (ReducedSuspension X x₀) ReducedSuspension.basepoint :=
  genLoopLoopHomeomorph _ n
    (map ReducedSuspension.meridian ReducedSuspension.meridian_basepoint p)

/-- The suspension of `p` sends `(y, s)` to `[p y, s]`, where `y` is the first `n` coordinates
and `s` the last one. -/
@[simp]
theorem suspension_apply {n : ℕ} (p : Ω^ (Fin n) X x₀) (t : I^(Fin (n + 1))) :
    suspension p t = ReducedSuspension.mk (p (Fin.init t), t (Fin.last n)) := by
  rw [suspension, genLoopLoopHomeomorph_apply, map_apply, ReducedSuspension.meridian_apply]
  rfl

/-- The suspension of the constant generalized loop is constant. -/
@[simp]
theorem suspension_const {n : ℕ} :
    suspension (const : Ω^ (Fin n) X x₀) = const :=
  ext _ _ fun t ↦ by simp

/-- **Naturality of the suspension**: suspending the image of `p` under a based map `f` is
applying the suspension `Σf` to the suspension of `p`. -/
theorem suspension_map {n : ℕ} (f : C(X, Y)) (hf : f x₀ = y₀) (p : Ω^ (Fin n) X x₀) :
    suspension (map f hf p) =
      map (ReducedSuspension.map f hf) (ReducedSuspension.map_basepoint f hf) (suspension p) :=
  ext _ _ fun t ↦ by simp

end GenLoop

namespace HomotopyGroup

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {Y : Type*} [TopologicalSpace Y] {y₀ : Y}

variable (X x₀) in
/-- The **suspension homomorphism** `E : πₙ₊₁(X, x₀) →* πₙ₊₂(ΣX)`, sending the class of a
generalized loop `p` to the class of its suspension `(y, s) ↦ [p y, s]`
(`HomotopyGroup.suspension_mk`). It is the map induced by the meridians `X → Ω(ΣX)` followed by
the loop-space shift `πₙ₊₁(Ω(ΣX)) ≃* πₙ₊₂(ΣX)`. -/
def suspension (n : ℕ) :
    π_ (n + 1) X x₀ →* π_ (n + 2) (ReducedSuspension X x₀) ReducedSuspension.basepoint :=
  (pathLoopSpaceMulEquiv n).toMonoidHom.comp
    (mapHom ReducedSuspension.meridian ReducedSuspension.meridian_basepoint)

/-- The suspension homomorphism is the map induced by the meridians `X → Ω(ΣX)` followed by the
loop-space shift `πₙ₊₁(Ω(ΣX)) ≃* πₙ₊₂(ΣX)`. -/
theorem suspension_eq_pathLoopSpaceMulEquiv_comp_mapHom (n : ℕ) :
    suspension X x₀ n = (pathLoopSpaceMulEquiv n).toMonoidHom.comp
      (mapHom ReducedSuspension.meridian ReducedSuspension.meridian_basepoint) :=
  (rfl)

/-- The suspension homomorphism sends the class of `p` to the class of its suspension
`(y, s) ↦ [p y, s]`. -/
@[simp]
theorem suspension_mk (n : ℕ) (p : Ω^ (Fin (n + 1)) X x₀) :
    suspension X x₀ n (⟦p⟧ : π_ (n + 1) X x₀) =
      (⟦GenLoop.suspension p⟧ :
        π_ (n + 2) (ReducedSuspension X x₀) ReducedSuspension.basepoint) := by
  -- `suspension` applies the meridians and then the loop-space shift
  exact (congrArg (pathLoopSpaceMulEquiv n) (map_mk _ _ p)).trans
    (pathLoopSpaceMulEquiv_mk_eq_genLoopLoopHomeomorph n _)

/-- **Naturality of the suspension homomorphism**: for a based map `f : X → Y`, suspending the
image of a class under `f` is applying `Σf` to its suspension, `E ∘ f_* = (Σf)_* ∘ E`. -/
theorem suspension_map (n : ℕ) (f : C(X, Y)) (hf : f x₀ = y₀) (a : π_ (n + 1) X x₀) :
    suspension Y y₀ n (map f hf a) =
      map (ReducedSuspension.map f hf) (ReducedSuspension.map_basepoint f hf)
        (suspension X x₀ n a) := by
  induction a using Quotient.inductionOn with
  | h p => rw [map_mk, suspension_mk, suspension_mk, map_mk, GenLoop.suspension_map]

/-- Naturality of the suspension homomorphism, as an equality of homomorphisms:
`E ∘ f_* = (Σf)_* ∘ E`. -/
theorem suspension_comp_mapHom (n : ℕ) (f : C(X, Y)) (hf : f x₀ = y₀) :
    (suspension Y y₀ n).comp (mapHom f hf) =
      (mapHom (ReducedSuspension.map f hf) (ReducedSuspension.map_basepoint f hf)).comp
        (suspension X x₀ n) :=
  MonoidHom.ext fun a ↦ suspension_map n f hf a

end HomotopyGroup
