/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.HeckeSum
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.Map
import TauCeti.RepresentationTheory.OfMulAction.Hecke.OrbitBasis

/-!
# Coefficient change for Hecke algebras of level `U`

For the Hecke algebra `H(G, U; A)` of level `U` and an `A`-algebra `B`, the right action of `H` on
`U`-invariant vectors (`TauCeti.HeckeAlgebraLevel.rightAction`) commutes with extension of
scalars along the coefficient change `TauCeti.PermutationHecke.map`: if `w` is the `U`-invariant
vector `1 ⊗ v` of the base change `B ⊗[A] V`, then `w * map h = 1 ⊗ (v * h)`. Combined with the
comparison `TauCeti.HeckeAlgebraLevel.heckeSum_heckeTestMap_single_one`, the Hecke sum of the
double-coset Hecke ring applied to `q_w`, evaluated on `δ_1`, is `1 ⊗ (v * [UgU])`: the comparison
of the right action with the Hecke sum is compatible with every commutative coefficient change
`A → B`.

For a representation `σ` over `B`, restricting the right action of `H(G, U; B)` on `W^U` along the
coefficient change makes the monoid of `H(G, U; A)` act on `W^U` by `B`-linear operators
(`TauCeti.HeckeAlgebraLevel.rightActionOver`). Since `H(G, U; B)` is spanned over `B` by the image
of `H(G, U; A)`, the two actions have the same stable `B`-submodules.

## Main definitions

* `TauCeti.HeckeAlgebraLevel.rightActionOver A σ`: the right action of `H(G, U; A)` on the
  `U`-invariants of a representation over an `A`-algebra `B`.
* `TauCeti.HeckeAlgebraLevel.rightActionOverMap U A f`: the map on `U`-invariants induced by an
  intertwining map, which commutes with these actions.

## Main results

* `TauCeti.HeckeAlgebraLevel.coe_rightAction_map_baseChange`: the right action commutes with
  extension of scalars.
* `TauCeti.HeckeAlgebraLevel.heckeSum_heckeTestMap_baseChange_single_one`: the Hecke sum of
  `q_{1 ⊗ v}` at `δ_1` is `1 ⊗ (v * [UgU])`.
* `TauCeti.HeckeAlgebraLevel.coe_rightAction_restrictScalars`: the same action from restriction of
  scalars of the representation.
* `TauCeti.HeckeAlgebraLevel.rightActionOver_apply_mem`: an `A`-submodule stable under
  `H(G, U; A₀)`, for `A₀ → A`, is stable under `H(G, U; A)`.

## References

* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §2.10, (2.10.1)–(2.10.3), pp. 187–188 (arXiv:1407.2346v1 §2.10).
-/

public section
noncomputable section

open MulAction Representation DoubleCoset TensorProduct

namespace TauCeti

namespace HeckeAlgebraLevel

variable {G : Type*} [Group G] {U : Subgroup G} {A B : Type*} [CommRing A] [CommRing B]
  [Algebra A B] {V : Type*} [AddCommGroup V] [Module A V] (ρ : Representation A G V)
  [FiniteStabilizerOrbits G (G ⧸ U)]

/-- **The right action commutes with extension of scalars.** If `w` is the `U`-invariant vector
`1 ⊗ v` of the base change `B ⊗[A] V` (for instance
`invariantsBaseChangeMap (ρ.comp U.subtype) (1 ⊗ₜ v)`), then the right action of the coefficient
change of `h ∈ H(G, U; A)` sends `w` to `1 ⊗ (v * h)`. -/
theorem coe_rightAction_map_baseChange (h : HeckeAlgebraLevel G U A)
    (v : invariants (ρ.comp U.subtype)) (w : invariants ((ρ.baseChange B).comp U.subtype))
    (hw : (w : B ⊗[A] V) = 1 ⊗ₜ (v : V)) :
    (rightAction (ρ.baseChange B)
        (MulOpposite.op (PermutationHecke.map (algebraMap A B) h)) w : B ⊗[A] V) =
      1 ⊗ₜ (rightAction ρ (MulOpposite.op h) v : V) := by
  rw [coe_rightAction_apply, coe_rightAction_apply, PermutationHecke.column_map,
    Finsupp.sum_mapRange_index (by simp), hw, Finsupp.sum, Finsupp.sum, tmul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [baseChange_apply, LinearMap.baseChange_tmul, tmul_smul, algebraMap_smul]

/-- **The Hecke-sum comparison under coefficient change.** For an `A`-algebra `B`, a double coset
`D = U g U` and a `U`-invariant `v`, the Hecke sum of `q_{1 ⊗ v}` for the base change
`B ⊗[A] V`, evaluated on `δ_1`, is `1 ⊗ (v * [UgU])`. -/
theorem heckeSum_heckeTestMap_baseChange_single_one (D : HeckeCoset (⊤ : Submonoid G) U U)
    [Finite (DecompQuotient U U (D.out : G)⁻¹)] (v : invariants (ρ.comp U.subtype))
    (w : invariants ((ρ.baseChange B).comp U.subtype))
    (hw : (w : B ⊗[A] V) = 1 ⊗ₜ (v : V)) :
    HeckeCoset.heckeSum D ((leftRegular B G).comp (⊤ : Submonoid G).subtype)
        (Submonoid.mem_top _) le_top (heckeTestMap (ρ.baseChange B) w)
        (MonoidAlgebra.single 1 1) =
      1 ⊗ₜ (rightAction ρ (MulOpposite.op ⟨_, PermutationHecke.indicator_orbit_mem
        (((1 : G) : G ⧸ U), ((D.out : G) : G ⧸ U))⟩) v : V) := by
  rw [heckeSum_heckeTestMap_single_one, ← coe_rightAction_map_baseChange ρ _ v w hw,
    PermutationHecke.map_indicator_orbit]

section RightActionOver

variable {W : Type*} [AddCommGroup W] [Module B W] (σ : Representation B G W)

variable (A) in
/-- **The right action of `H(G, U; A)` over an `A`-algebra `B`.** For a representation `σ` over
`B`, the right action of `H(G, U; B)` on `W^U` restricts along the coefficient change
`H(G, U; A) → H(G, U; B)` to an action of the multiplicative monoid of `H(G, U; A)` by `B`-linear
operators. -/
def rightActionOver :
    Representation B (HeckeAlgebraLevel G U A)ᵐᵒᵖ (invariants (σ.comp U.subtype)) :=
  ((rightAction σ).toRingHom.comp (PermutationHecke.mapRingHom (algebraMap A B)).op).toMonoidHom

/-- `h ∈ H(G, U; A)` acts as its image in `H(G, U; B)`. -/
@[simp]
theorem rightActionOver_op (h : HeckeAlgebraLevel G U A) :
    rightActionOver A σ (MulOpposite.op h) =
      rightAction σ (MulOpposite.op (PermutationHecke.map (algebraMap A B) h)) := by
  simp [rightActionOver]

variable {σ} in
variable (U A) in
/-- An intertwining map `f : W → W'` over `B` restricts to a map `W^U → W'^U` commuting with the
right actions of `H(G, U; A)`. -/
def rightActionOverMap {W' : Type*} [AddCommGroup W'] [Module B W'] {σ' : Representation B G W'}
    (f : σ.IntertwiningMap σ') :
    (rightActionOver (U := U) A σ).IntertwiningMap (rightActionOver A σ') where
  toLinearMap := (invariantsMap U f).restrictScalars B
  isIntertwining' h := by
    induction h using MulOpposite.rec' with | h h => ?_
    ext v
    simpa [smul_def] using congrArg Subtype.val ((invariantsMap U f).map_smul
      (MulOpposite.op (PermutationHecke.map (algebraMap A B) h)) v)

variable {σ} in
/-- `rightActionOverMap U A f` is `f` on underlying vectors. -/
@[simp]
theorem coe_rightActionOverMap_apply {W' : Type*} [AddCommGroup W'] [Module B W']
    {σ' : Representation B G W'} (f : σ.IntertwiningMap σ') (v : invariants (σ.comp U.subtype)) :
    (rightActionOverMap U A f v : W') = f v := by
  simp [rightActionOverMap]

/-- Over `B` itself, `rightActionOver B σ` is the right action of `H(G, U; B)`. -/
theorem rightActionOver_self_apply (h : (HeckeAlgebraLevel G U B)ᵐᵒᵖ)
    (w : invariants (σ.comp U.subtype)) : rightActionOver B σ h w = h • w := by
  induction h using MulOpposite.rec' with | h h => ?_
  rw [rightActionOver_op, Algebra.algebraMap_self, PermutationHecke.map_id, smul_def]

/-- For `A₀ → A → B`, the action of `H(G, U; A₀)` factors through that of `H(G, U; A)`. -/
theorem rightActionOver_op_map {A₀ : Type*} [CommRing A₀] [Algebra A₀ A] [Algebra A₀ B]
    [IsScalarTower A₀ A B] (h : HeckeAlgebraLevel G U A₀) :
    rightActionOver A σ (MulOpposite.op (PermutationHecke.map (algebraMap A₀ A) h)) =
      rightActionOver A₀ σ (MulOpposite.op h) := by
  rw [rightActionOver_op, rightActionOver_op, PermutationHecke.map_map,
    ← IsScalarTower.algebraMap_eq A₀ A B]

section Tower

variable [Module A W] [IsScalarTower A B W]

variable (A) in
/-- On a representation over `B`, the right action of `H(G, U; A)` is the right action for the
representation over `A` obtained by restriction of scalars. -/
theorem coe_rightAction_restrictScalars (h : HeckeAlgebraLevel G U A)
    (v : invariants ((σ.restrictScalars A).comp U.subtype)) (w : invariants (σ.comp U.subtype))
    (hw : (w : W) = v) :
    (rightAction (σ.restrictScalars A) (MulOpposite.op h) v : W) =
      rightActionOver A σ (MulOpposite.op h) w := by
  rw [rightActionOver_op, coe_rightAction_apply, coe_rightAction_apply, PermutationHecke.column_map,
    Finsupp.sum_mapRange_index (by simp), hw]
  simp

/-- An `A`-submodule of `W^U` stable under the right action of `H(G, U; A₀)`, for `A₀ → A → B`, is
stable under the right action of `H(G, U; A)`. -/
theorem rightActionOver_apply_mem {A₀ : Type*} [CommRing A₀] [Algebra A₀ A] [Algebra A₀ B]
    [IsScalarTower A₀ A B] {N : Submodule A (invariants (σ.comp U.subtype))}
    (hN : ∀ h, ∀ w ∈ N, rightActionOver A₀ σ h w ∈ N) (h : (HeckeAlgebraLevel G U A)ᵐᵒᵖ)
    {w : invariants (σ.comp U.subtype)} (hw : w ∈ N) : rightActionOver A σ h w ∈ N := by
  induction h using MulOpposite.rec' with | h h => ?_
  rw [rightActionOver_op]
  have hh := (PermutationHecke.span_range_map_eq_top G (G ⧸ U) (algebraMap A₀ A)).ge
    (Submodule.mem_top (x := h))
  induction hh using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨h₀, rfl⟩ := hx
    rw [← rightActionOver_op, rightActionOver_op_map]
    exact hN _ w hw
  | zero => simp
  | add x y _ _ hx hy => simpa using N.add_mem hx hy
  | smul a x _ hx =>
    rw [map_smulₛₗ, MulOpposite.op_smul, map_smul, LinearMap.smul_apply, algebraMap_smul]
    exact N.smul_mem a hx

end Tower

end RightActionOver

end HeckeAlgebraLevel

end TauCeti
