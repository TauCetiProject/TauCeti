/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Evaluation maps from the regular semilinear representation

Let a finite group `G` act on a semiring `K` by ring automorphisms, and semilinearly on `K`-modules.
The regular semilinear representation is the space `G → K`, where `g` sends `f` to the function
`h ↦ g • f (g⁻¹ * h)`. A vector `v` of a semilinear representation `V` gives the `K`-linear
evaluation map `f ↦ ∑ h, f h • h • v` from `G → K` to `V`. This map is equivariant, and its image is
the smallest invariant subspace that contains `v`. Thus an irreducible semilinear representation is
a quotient of the regular one. When the order of `G` is invertible in `K`, an averaging argument
makes it a direct summand. That last step is not in this file.

## Main definitions

* `TauCeti.GaloisDescent.leftRegularAct`: the semilinear action of `g` on the functions `G → K`.

## Main results

* `TauCeti.GaloisDescent.leftRegularAct_one`, `TauCeti.GaloisDescent.leftRegularAct_mul_apply`: the
  laws of a group action.
* `TauCeti.GaloisDescent.linearCombination_leftRegularAct`: the evaluation map is equivariant.
* `TauCeti.GaloisDescent.smul_mem_range_linearCombination`,
  `TauCeti.GaloisDescent.mem_range_linearCombination_self`: the image of the evaluation map at `v`
  is an invariant subspace that contains `v`.
* `TauCeti.GaloisDescent.range_linearCombination_smul_le`: an invariant subspace that contains `v`
  contains the image of the evaluation map at `v`.
* `TauCeti.GaloisDescent.linearCombination_smul_surjective_of_ne_zero`: if `⊥` and `⊤` are the only
  invariant subspaces of `V`, then the evaluation map at `v ≠ 0` is surjective.

## References

* K. S. Kedlaya, *Local monodromy of p-adic differential equations: an overview* (2005),
  Section 4.2 and Lemma 4.3.2.
-/

public section

namespace TauCeti.GaloisDescent

variable {G K V : Type*} [Group G] [Semiring K] [MulSemiringAction G K]

/-- The action of `g` on the regular semilinear representation `G → K`. It sends `f` to
`h ↦ g • f (g⁻¹ * h)` and is semilinear along the action of `g` on `K`. -/
def leftRegularAct (K : Type*) [Semiring K] [MulSemiringAction G K] (g : G) :
    (G → K) →ₛₗ[MulSemiringAction.toRingHom G K g] (G → K) where
  toFun f h := g • f (g⁻¹ * h)
  map_add' f₁ f₂ := funext fun h ↦ smul_add g (f₁ (g⁻¹ * h)) (f₂ (g⁻¹ * h))
  map_smul' c f := funext fun h ↦ smul_mul' g c (f (g⁻¹ * h))

/-- The pointwise formula for the regular semilinear action. -/
@[simp]
theorem leftRegularAct_apply (g h : G) (f : G → K) :
    leftRegularAct K g f h = g • f (g⁻¹ * h) :=
  (rfl)

/-- The identity of `G` acts as the identity on the regular semilinear representation. -/
@[simp]
theorem leftRegularAct_one (f : G → K) : leftRegularAct K (1 : G) f = f :=
  funext fun h ↦ by simp

/-- A product in `G` acts as the composite on the regular semilinear representation. -/
theorem leftRegularAct_mul_apply (g h : G) (f : G → K) :
    leftRegularAct K (g * h) f = leftRegularAct K g (leftRegularAct K h f) :=
  funext fun x ↦ by simp [mul_smul, mul_assoc]

/-- The action of `g` moves the coordinate function at `h` to the one at `g * h`. -/
@[simp]
theorem leftRegularAct_single [DecidableEq G] (g h : G) (c : K) :
    leftRegularAct K g (Pi.single h c) = Pi.single (g * h) (g • c) := by
  ext x
  simp [Pi.single_apply, inv_mul_eq_iff_eq_mul, apply_ite (g • ·)]

variable [Fintype G] [AddCommMonoid V] [Module K V] [DistribMulAction G V] [SMulDistribClass G K V]

/-- The evaluation map `f ↦ ∑ h, f h • h • v` is equivariant from the regular semilinear
representation to `V`. -/
theorem linearCombination_leftRegularAct (v : V) (g : G) (f : G → K) :
    Fintype.linearCombination K (fun h : G ↦ h • v) (leftRegularAct K g f) =
      g • Fintype.linearCombination K (fun h : G ↦ h • v) f := by
  simp only [Fintype.linearCombination_apply, Finset.smul_sum, leftRegularAct_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun x ↦ by simp [smul_distrib_smul, mul_smul]

/-- The image of the evaluation map at `v` is invariant. -/
theorem smul_mem_range_linearCombination (v : V) (g : G) {w : V}
    (hw : w ∈ LinearMap.range (Fintype.linearCombination K (fun h : G ↦ h • v))) :
    g • w ∈ LinearMap.range (Fintype.linearCombination K (fun h : G ↦ h • v)) := by
  obtain ⟨f, rfl⟩ := hw
  exact ⟨leftRegularAct K g f, linearCombination_leftRegularAct v g f⟩

omit [MulSemiringAction G K] [SMulDistribClass G K V] in
variable (G K) in
/-- The image of the evaluation map at `v` contains `v`. -/
theorem mem_range_linearCombination_self (v : V) :
    v ∈ LinearMap.range (Fintype.linearCombination K (fun h : G ↦ h • v)) := by
  classical
  exact ⟨Pi.single 1 1, by simp⟩

omit [MulSemiringAction G K] [SMulDistribClass G K V] in
/-- An invariant subspace that contains `v` contains the image of the evaluation map at `v`. -/
theorem range_linearCombination_smul_le {v : V} {W : Submodule K V}
    (hW : ∀ (g : G), ∀ w ∈ W, g • w ∈ W) (hv : v ∈ W) :
    LinearMap.range (Fintype.linearCombination K (fun h : G ↦ h • v)) ≤ W := by
  rintro _ ⟨f, rfl⟩
  rw [Fintype.linearCombination_apply]
  exact W.sum_mem fun h _ ↦ W.smul_mem _ (hW h v hv)

/-- If `⊥` and `⊤` are the only invariant subspaces of `V`, and `v ≠ 0`, then the evaluation map
`f ↦ ∑ h, f h • h • v` from the regular semilinear representation to `V` is surjective. -/
theorem linearCombination_smul_surjective_of_ne_zero
    (hirr : ∀ W : Submodule K V, (∀ (g : G), ∀ w ∈ W, g • w ∈ W) → W = ⊥ ∨ W = ⊤)
    {v : V} (hv : v ≠ 0) :
    Function.Surjective (Fintype.linearCombination K (fun h : G ↦ h • v)) := by
  rw [← LinearMap.range_eq_top]
  refine (hirr _ fun g _ ↦ smul_mem_range_linearCombination v g).resolve_left fun hbot ↦ hv ?_
  rw [← Submodule.mem_bot K, ← hbot]
  exact mem_range_linearCombination_self G K v

end TauCeti.GaloisDescent
