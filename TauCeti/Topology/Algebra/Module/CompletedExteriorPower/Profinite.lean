/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Topology.Algebra.Module.CompletedExteriorPower.Basic
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# The profinite exterior square of a profinite abelian group

Let `A` be a profinite abelian group. A **profinite exterior square** of `A` is a continuous
alternating map `b : A × A → W` to a topological abelian group `W` through which every continuous
alternating map from `A` to a profinite abelian group factors by a unique continuous homomorphism.
This is a mapping property only: that `W` is itself profinite is assumed separately where it is
needed. The inverse limit `lim_U ∧² (A ⧸ U)` over the open subgroups `U` of `A`, which is
`CompletedExteriorPower ℤ 2 A`, is profinite and has this property, and any two profinite groups
with it are canonically isomorphic. So the profinite exterior square may be recognized by its
universal property, without reference to the inverse limit.

An alternating map of two variables is written as an element of `A [⋀^Fin 2]→L[ℤ] W`. The group `A`
only needs to be compact, since every continuous alternating map to a profinite group factors
through its largest profinite quotient.

## Main definitions

* `TauCeti.IsProfiniteExteriorSquare`: the universal property.

## Main results

* `TauCeti.isProfiniteExteriorSquare_ιMulti`: the inverse limit `lim_U ∧² (A ⧸ U)` has the universal
  property.
* `TauCeti.exists_isProfiniteExteriorSquare`: a profinite exterior square exists, with `W`
  profinite.
* `TauCeti.IsProfiniteExteriorSquare.existsUnique_continuousLinearEquiv`: among profinite `W` it
  is unique up to a unique isomorphism.

## References

* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. 306 (2024),
  art. 31, arXiv:2301.10342, Proposition 4.3.
-/

public section

universe u

namespace TauCeti

variable {A W W' : Type u} [AddCommGroup A] [TopologicalSpace A]
  [AddCommGroup W] [TopologicalSpace W]
  [AddCommGroup W'] [TopologicalSpace W']

/-- A continuous alternating map `b : A × A → W` is a **profinite exterior square** of `A` if every
continuous alternating map from `A` to a profinite abelian group `B` factors through `b` by a unique
continuous homomorphism `W → B`. Only this mapping property is asserted. That `W` is itself a
profinite group is a separate hypothesis, which is made where it is needed, as in
`TauCeti.IsProfiniteExteriorSquare.existsUnique_continuousLinearEquiv`. -/
def IsProfiniteExteriorSquare (b : A [⋀^Fin 2]→L[ℤ] W) : Prop :=
  ∀ (B : Type u) [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [CompactSpace B]
    [TotallyDisconnectedSpace B] (c : A [⋀^Fin 2]→L[ℤ] B),
    ∃! φ : W →ₜ+ B, ∀ a a', φ (b ![a, a']) = c ![a, a']

/-- The universal property of a profinite exterior square, stated with `ℤ`-linear maps. -/
theorem isProfiniteExteriorSquare_iff {b : A [⋀^Fin 2]→L[ℤ] W} :
    IsProfiniteExteriorSquare b ↔ ∀ (B : Type u) [AddCommGroup B] [TopologicalSpace B]
      [IsTopologicalAddGroup B] [CompactSpace B] [TotallyDisconnectedSpace B]
      (c : A [⋀^Fin 2]→L[ℤ] B), ∃! φ : W →L[ℤ] B, ∀ v, φ (b v) = c v := by
  have hv (v : Fin 2 → A) : ![v 0, v 1] = v := FinVec.etaExpand_eq v
  refine forall_congr' fun B ↦ forall₅_congr fun _ _ _ _ _ ↦ forall_congr' fun c ↦ ?_
  let toCLM (φ : W →ₜ+ B) : W →L[ℤ] B := ⟨φ.toAddMonoidHom.toIntLinearMap, φ.continuous_toFun⟩
  have toCLM_apply (φ : W →ₜ+ B) (x : W) : toCLM φ x = φ x := rfl
  constructor
  · rintro ⟨φ, hφ, huniq⟩
    refine ⟨toCLM φ, fun v ↦ ?_, fun ψ hψ ↦ ContinuousLinearMap.ext fun x ↦ ?_⟩
    · rw [toCLM_apply, ← hv v, hφ]
    · rw [toCLM_apply, ← huniq ψ.toContinuousAddMonoidHom fun a a' ↦ by simp [hψ],
        ContinuousLinearMap.coe_toContinuousAddMonoidHom]
  · rintro ⟨φ, hφ, huniq⟩
    refine ⟨φ.toContinuousAddMonoidHom, fun a a' ↦ by simp [hφ], fun ψ hψ ↦ ?_⟩
    ext x
    rw [ContinuousLinearMap.coe_toContinuousAddMonoidHom, ← toCLM_apply,
      huniq (toCLM ψ) fun v ↦ by rw [toCLM_apply, ← hv v, hψ]]

/-- **The universal property of the profinite exterior square.** For a compact abelian group `A`, in
particular a profinite one, the inverse limit `lim_U ∧² (A ⧸ U)` over the open subgroups of `A`,
with the map `(a, a') ↦ a ∧ a'`, is a profinite exterior square of `A`. Addition on `A` only needs
to be separately continuous. -/
theorem isProfiniteExteriorSquare_ιMulti [SeparatelyContinuousAdd A] [CompactSpace A] :
    IsProfiniteExteriorSquare (CompletedExteriorPower.ιMulti ℤ 2 A) :=
  isProfiniteExteriorSquare_iff.2 fun _ ↦ CompletedExteriorPower.existsUnique_forall_apply_ιMulti

/-- Every profinite abelian group has a profinite exterior square. More generally this holds for a
compact `A` with separately continuous addition. -/
theorem exists_isProfiniteExteriorSquare (A : Type u) [AddCommGroup A] [TopologicalSpace A]
    [SeparatelyContinuousAdd A] [CompactSpace A] :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : TopologicalSpace W) (_ : IsTopologicalAddGroup W)
      (_ : CompactSpace W) (_ : TotallyDisconnectedSpace W) (b : A [⋀^Fin 2]→L[ℤ] W),
      IsProfiniteExteriorSquare b :=
  ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, isProfiniteExteriorSquare_ιMulti⟩

/-- Two profinite exterior squares of `A` with profinite targets `W` and `W'` are isomorphic by a
unique isomorphism compatible with the alternating maps. -/
theorem IsProfiniteExteriorSquare.existsUnique_continuousLinearEquiv [IsTopologicalAddGroup W]
    [CompactSpace W] [TotallyDisconnectedSpace W] [IsTopologicalAddGroup W'] [CompactSpace W']
    [TotallyDisconnectedSpace W'] {b : A [⋀^Fin 2]→L[ℤ] W} {b' : A [⋀^Fin 2]→L[ℤ] W'}
    (hb : IsProfiniteExteriorSquare b) (hb' : IsProfiniteExteriorSquare b') :
    ∃! e : W ≃L[ℤ] W', ∀ v, e (b v) = b' v := by
  rw [isProfiniteExteriorSquare_iff] at hb hb'
  obtain ⟨φ, hφ, hφu⟩ := hb W' b'
  obtain ⟨ψ, hψ, -⟩ := hb' W b
  have h₁ : φ ∘L ψ = .id ℤ W' :=
    (hb' W' b').unique (fun v ↦ by simp [hφ, hψ]) fun v ↦ by simp
  have h₂ : ψ ∘L φ = .id ℤ W :=
    (hb W b).unique (fun v ↦ by simp [hφ, hψ]) fun v ↦ by simp
  refine ⟨.ofContinuousLinearMap φ ψ h₁ h₂, fun v ↦ by simp [hφ], fun e he ↦ ?_⟩
  ext x
  rw [ContinuousLinearEquiv.coe_ofContinuousLinearMap,
    ← hφu e.toContinuousLinearMap fun v ↦ by simp [he], ContinuousLinearEquiv.coe_coe]

end TauCeti
