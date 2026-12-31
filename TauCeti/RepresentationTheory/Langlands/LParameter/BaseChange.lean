/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.RepresentationTheory.Langlands.LParameter.Basic

/-!
# Gauge on the L-parameters of a base change

Let a discrete group `Q` act on an affine group `Spec H` over a commutative ring `k`, and let the
topological ring `R` be a `k`-algebra. This file gives the gauge action of the points of the base
change of `Spec H` to `R` on the L-parameters with values in this base change. It is the action of
`TauCeti.RepresentationTheory.Langlands.LParameter.Basic`, which instance search does not find for a
base change.

Like instance search, `simp` does not apply the lemmas on gauge of that file to `baseChange H`. So
they are stated here again for this case. They are `simp↓` lemmas, because `simp` otherwise first
rewrites the underlying type of `baseChange H` in the type of the point.

## Main definitions

* `TauCeti.LParameter.instMulActionBaseChange`: the gauge action for a base change.
-/

public section

open CategoryTheory WithConv
open TauCeti.CommHopfAlgCat (pointsAction)

namespace TauCeti.LParameter

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {k : Type*} [CommRing k] [Algebra k R] {H : _root_.CommHopfAlgCat k}
  {Γ Δ Q : Type*} [Group Γ] [TopologicalSpace Γ] [Group Δ] [TopologicalSpace Δ]
  [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
  {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {ρ : Q →* Aut H} {η : Γ →ₜ* Q}

/-- Gauge by a point of the base change of an affine group `Spec H` over `k` to `R`. This is
`TauCeti.LParameter.instMulAction` for the Hopf algebra `baseChange H`. Instance search does not
find it, because it is stated for the underlying type of a bundled Hopf algebra, and that of
`baseChange H` reduces to a tensor product. -/
noncomputable instance instMulActionBaseChange :
    MulAction (WithConv (CommHopfAlgCat.baseChange (K := R) H →ₐ[R] A))
      (LParameter (CommHopfAlgCat.baseChangeAction R ρ) η A) :=
  instMulAction (H := CommHopfAlgCat.baseChange (K := R) H)

variable (g : WithConv (CommHopfAlgCat.baseChange (K := R) H →ₐ[R] A))
  (φ : LParameter (CommHopfAlgCat.baseChangeAction R ρ) η A)

/-- The case of `TauCeti.LParameter.toCrossedCocycle_smul` for a base change. -/
@[simp↓]
theorem toCrossedCocycle_smul_baseChange :
    (g • φ).toCrossedCocycle = g • φ.toCrossedCocycle :=
  toCrossedCocycle_smul (H := CommHopfAlgCat.baseChange (K := R) H) g φ

/-- The case of `TauCeti.LParameter.smul_apply` for a base change. -/
@[simp↓]
theorem smul_apply_baseChange (γ : Γ) :
    (g • φ) γ =
      g * φ γ * (pointsAction (CommHopfAlgCat.baseChangeAction R ρ) A (η γ) g)⁻¹ :=
  smul_apply (H := CommHopfAlgCat.baseChange (K := R) H) g φ γ

/-- The case of `TauCeti.LParameter.map_smul` for a base change. -/
@[simp↓]
theorem map_smul_baseChange (f : A →ₐ[R] B) :
    (g • φ).map f = AlgHom.mapValue f g • φ.map f :=
  map_smul (H := CommHopfAlgCat.baseChange (K := R) H) f g φ

/-- The case of `TauCeti.LParameter.comap_smul` for a base change. -/
@[simp↓]
theorem comap_smul_baseChange (f : Δ →ₜ* Γ) : (g • φ).comap f = g • φ.comap f :=
  comap_smul (H := CommHopfAlgCat.baseChange (K := R) H) f g φ

end TauCeti.LParameter
