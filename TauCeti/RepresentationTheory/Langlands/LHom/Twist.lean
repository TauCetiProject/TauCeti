/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.RepresentationTheory.Langlands.LHom.GeneralLinear
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Center
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Scalar

/-!
# Twists of L-homomorphisms

Let `W` act on an affine group `G` over `E`, and let `z : W → G(E)` be a continuous crossed cocycle
whose values are central points of `G`. Then `(g, w) ↦ (g z(w), w)` is an L-homomorphism from the
L-group of `G` to itself. Composing with it twists an L-homomorphism or an L-parameter by `z`.

The L-group of `GL_n` is `GL_n(E) × W`, and a continuous character `χ : W → Eˣ` gives the
L-homomorphism `(t, w) ↦ (χ(w) t, w)`. On the automorphic side it corresponds to twisting
representations of `GL_n` by the Hecke character attached to `χ`.

An L-homomorphism `φ` between the L-groups of `GL_n` and `GL_m` has *central weight* `k` if it sends
the scalar matrix `z` to the scalar matrix `z ^ k`. The determinant has central weight `n`, a
symmetric power `Sym^k` of the standard representation of `GL₂` has central weight `k`, and the
homomorphism `z ↦ diag(z, …, z)` from `GL₁` has central weight `1`. Such a `φ` turns twists by `χ`
into twists by `χ ^ k`.

## Main definitions

* `TauCeti.Langlands.LHom.centralTwist`: the L-homomorphism of a central cocycle.
* `TauCeti.Langlands.LHom.scalarTwist`: the L-homomorphism `(t, w) ↦ (χ(w) t, w)` for `GL_n`.
* `TauCeti.Langlands.LHom.HasCentralWeight`: central weights.

## Main results

* `TauCeti.Langlands.LHom.pointHom_centralTwist_apply`: the point homomorphism of a central cocycle.
* `TauCeti.Langlands.LHom.scalarTwist_one`, `TauCeti.Langlands.LHom.scalarTwist_comp_scalarTwist`,
  `TauCeti.Langlands.LHom.scalarTwist_comap`: twists by the trivial character, by products and
  pull-backs.
* `TauCeti.Langlands.LHom.HasCentralWeight.comp_scalarTwist`: an L-homomorphism of central weight
  `k` turns twists by `χ` into twists by `χ ^ k`.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§8.5 and 10.2.
-/

public section

noncomputable section

open CategoryTheory Matrix SemidirectProduct TauCeti.CommHopfAlgCat WithConv
open TauCeti.GeneralLinear (pointsMulEquiv)

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [CommRing E] [TopologicalSpace E] {W : Type*} [Group W] [TopologicalSpace W]

/-! ### Central cocycles -/

section CentralTwist

variable {B : _root_.CommHopfAlgCat.{u} E} {τ : W →* Aut B}

/-- **The L-homomorphism of a central cocycle.** For a continuous crossed cocycle `z` whose values
are central points of the affine group, `(1, z)` is an L-homomorphism from the L-group to itself. On
points it is `(g, w) ↦ (g z(w), w)`. -/
def centralTwist (z : CrossedCocycle (pointsAction τ E)) (hz : Continuous z)
    (hc : ∀ w, HopfAlgebra.IsCentralPoint (z w)) : LHom τ τ where
  hom := 𝟙 B
  cocycle := z
  continuous_cocycle := hz
  cocycle_smul w := by rw [(hc w).smul_hom, Category.comp_id, Category.id_comp]

variable {z : CrossedCocycle (pointsAction τ E)} {hz : Continuous z}
  {hc : ∀ w, HopfAlgebra.IsCentralPoint (z w)}

@[simp]
theorem centralTwist_hom : (centralTwist z hz hc).hom = 𝟙 B :=
  (rfl)

@[simp]
theorem centralTwist_cocycle : (centralTwist z hz hc).cocycle = z :=
  (rfl)

/-- The point homomorphism of a central cocycle `z` is `(g, w) ↦ (g z(w), w)`. -/
@[simp]
theorem pointHom_centralTwist_apply [IsTopologicalSemiring E] (x : LGroup τ E) :
    (centralTwist z hz hc).pointHom x = ⟨x.left * z x.right, x.right⟩ :=
  SemidirectProduct.ext (by simp) (by simp)

end CentralTwist

/-! ### Twists by characters for `GL_n` -/

variable [IsTopologicalRing E] {l m n : ℕ}

variable (n) in
/-- **The twist by a character** `χ : W → Eˣ`: the L-homomorphism `(t, w) ↦ (χ(w) t, w)` from the
L-group of `GL_n` to itself. -/
def scalarTwist (χ : W →ₜ* Eˣ) :
    LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))
      (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n)) :=
  let r : W →ₜ* GL (Fin n) E :=
    ⟨(GeneralLinearGroup.scalar (Fin n)).comp χ.toMonoidHom,
      GeneralLinearGroup.continuous_scalar.comp (map_continuous χ)⟩
  centralTwist (ofContinuousMonoidHom n r).cocycle (ofContinuousMonoidHom n r).continuous_cocycle
    fun w ↦ by
      -- The point of the scalar matrix `χ w` is the image of a point of the multiplicative group.
      have h : (pointsMulEquiv n).symm (GeneralLinearGroup.scalar (Fin n) (χ w)) =
          GeneralLinear.scalarTorusPoints (R := E) n
            ((MultiplicativeGroup.pointsMulEquiv (R := E)).symm (χ w)) :=
        (pointsMulEquiv n).symm_apply_eq.2 (by simp)
      rw [ofContinuousMonoidHom_cocycle_apply]
      exact h ▸ GeneralLinear.scalarTorusPoints_isCentralPoint n _

@[simp]
theorem scalarTwist_hom (χ : W →ₜ* Eˣ) :
    (scalarTwist n χ).hom = 𝟙 (GeneralLinear.coordinateHopfAlgebra E n) := by
  rw [scalarTwist, centralTwist_hom]

@[simp]
theorem scalarTwist_cocycle_apply (χ : W →ₜ* Eˣ) (w : W) :
    (scalarTwist n χ).cocycle w =
      (pointsMulEquiv n).symm (GeneralLinearGroup.scalar (Fin n) (χ w)) := by
  rw [scalarTwist, centralTwist_cocycle, ofContinuousMonoidHom_cocycle_apply]
  rfl

/-- **The twist by `χ` on points** is `(t, w) ↦ χ(w) t`. -/
@[simp]
theorem generalLinearHom_scalarTwist_apply (χ : W →ₜ* Eˣ) (x : GL (Fin n) E × W) :
    (scalarTwist n χ).generalLinearHom x = GeneralLinearGroup.scalar (Fin n) (χ x.2) * x.1 := by
  simp [generalLinearHom_apply, GeneralLinearGroup.scalar_commute (χ x.2) x.1]

/-- The twist by the trivial character is the identity. -/
@[simp]
theorem scalarTwist_one :
    scalarTwist n (1 : W →ₜ* Eˣ) =
      LHom.id (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n)) :=
  ext_generalLinearHom (by simp) fun w ↦ by simp

/-- **Twists compose**: the twist by `ψ`, followed by the twist by `χ`, is the twist by `χ ψ`. -/
@[simp]
theorem scalarTwist_comp_scalarTwist (χ ψ : W →ₜ* Eˣ) :
    (scalarTwist n χ).comp (scalarTwist n ψ) = scalarTwist n (χ * ψ) :=
  ext_generalLinearHom (by simp) fun w ↦ by simp

/-- The pull-back of the twist by `χ` along `ι : W' → W` is the twist by `χ ∘ ι`. -/
@[simp]
theorem scalarTwist_comap {W' : Type*} [Group W'] [TopologicalSpace W'] (χ : W →ₜ* Eˣ)
    (ι : W' →ₜ* W) :
    -- The trivial action of `W` pulls back to the trivial action of `W'` by definition.
    (scalarTwist n χ).comap ι = scalarTwist n (χ.comp ι) :=
  ext_generalLinearHom (by rw [comap_hom, scalarTwist_hom, scalarTwist_hom]) fun w ↦ by
    rw [generalLinearHom_comap_apply, generalLinearHom_scalarTwist_apply,
      generalLinearHom_scalarTwist_apply, ContinuousMonoidHom.comp_toFun]

/-! ### Central weights -/

variable
  {φ : LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))
    (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E m))}
  {ψ : LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E m))
    (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E l))} {j k : ℤ}

/-- **Central weights.** An L-homomorphism from the L-group of `GL_n` to that of `GL_m` has central
weight `k` if it sends the scalar matrix `z` to the scalar matrix `z ^ k`. -/
def HasCentralWeight
    (φ : LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))
      (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E m))) (k : ℤ) : Prop :=
  ∀ z : Eˣ, φ.generalLinearHom (GeneralLinearGroup.scalar (Fin n) z, 1) =
    GeneralLinearGroup.scalar (Fin m) (z ^ k)

/-- The definition of a central weight. -/
theorem hasCentralWeight_iff :
    φ.HasCentralWeight k ↔ ∀ z : Eˣ,
      φ.generalLinearHom (GeneralLinearGroup.scalar (Fin n) z, 1) =
        GeneralLinearGroup.scalar (Fin m) (z ^ k) :=
  .rfl

/-- An L-homomorphism of central weight `k` satisfies `φ(z t, w) = z ^ k φ(t, w)`. -/
theorem HasCentralWeight.generalLinearHom_scalar_mul (h : φ.HasCentralWeight k) (z : Eˣ)
    (t : GL (Fin n) E) (w : W) :
    φ.generalLinearHom (GeneralLinearGroup.scalar (Fin n) z * t, w) =
      GeneralLinearGroup.scalar (Fin m) (z ^ k) * φ.generalLinearHom (t, w) := by
  rw [← h z, ← map_mul, Prod.mk_mul_mk, one_mul]

/-- The identity has central weight `1`. -/
theorem hasCentralWeight_id :
    (LHom.id (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))).HasCentralWeight 1 :=
  fun z ↦ by simp

/-- Central weights multiply under composition. -/
theorem HasCentralWeight.comp (hψ : ψ.HasCentralWeight j) (hφ : φ.HasCentralWeight k) :
    (ψ.comp φ).HasCentralWeight (k * j) := fun z ↦ by
  rw [generalLinearHom_comp_apply, hφ z, hψ, _root_.zpow_mul]

/-- The central weight does not change under pull-back along `ι : W' → W`. -/
theorem HasCentralWeight.comap (h : φ.HasCentralWeight k) {W' : Type*} [Group W']
    [TopologicalSpace W'] (ι : W' →ₜ* W) :
    -- The trivial action of `W` pulls back to the trivial action of `W'` by definition.
    HasCentralWeight (φ.comap ι) k := fun z ↦ by
  rw [generalLinearHom_comap_apply, map_one, h z]

/-- The central weight does not change under conjugation by a point of `GL_m`. -/
@[simp]
theorem hasCentralWeight_smul_iff
    [SeparatelyContinuousMul (LGroup (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E m)) E)]
    (g : WithConv (GeneralLinear.coordinateHopfAlgebra E m →ₐ[E] E)) :
    (g • φ).HasCentralWeight k ↔ φ.HasCentralWeight k := by
  refine forall_congr' fun z ↦ ?_
  rw [generalLinearHom_smul_apply, mul_inv_eq_iff_eq_mul, GeneralLinearGroup.scalar_commute,
    mul_right_inj]

/-- The L-homomorphism of `r : W → GL_m(E)` has central weight `0`. -/
theorem hasCentralWeight_ofContinuousMonoidHom (r : W →ₜ* GL (Fin m) E) :
    (ofContinuousMonoidHom n r).HasCentralWeight 0 := fun z ↦ by simp

/-- The L-homomorphism `det ^ k` on `GL_n` has central weight `n k`. -/
theorem hasCentralWeight_determinantZPow (n : ℕ) (k : ℤ) :
    (determinantZPow E W n k).HasCentralWeight (n * k) := fun z ↦
  GeneralLinearGroup.det_injective_of_subsingleton <| by simp [_root_.zpow_mul]

/-- The twist by a character has central weight `1`. -/
theorem hasCentralWeight_scalarTwist (χ : W →ₜ* Eˣ) : (scalarTwist n χ).HasCentralWeight 1 :=
  fun z ↦ by simp

/-- **Central weights and twists**: an L-homomorphism of central weight `k` turns the twist by `χ`
into the twist by `χ ^ k`. -/
theorem HasCentralWeight.comp_scalarTwist (h : φ.HasCentralWeight k)
    (χ : W →ₜ* Eˣ) :
    φ.comp (scalarTwist n χ) = (scalarTwist m (χ ^ k)).comp φ :=
  ext_generalLinearHom (by simp) fun w ↦ by
    simpa [ContinuousMonoidHom.zpow_apply] using h.generalLinearHom_scalar_mul (χ w) 1 w

end TauCeti.Langlands.LHom
