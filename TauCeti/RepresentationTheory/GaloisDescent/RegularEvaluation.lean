/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Evaluation maps from the regular semilinear representation

Let `G` be a finite group and let each `g : G` act on a semiring `K` by a ring
homomorphism `σ g`. The regular semilinear representation is the space `G → K`
with the action `(regularAct σ g f) h = σ g (f (g⁻¹ * h))`. Let each `g : G` act
on a `K`-module `V` by an additive map `φ g`, which is semilinear along `σ`. For
`v : V`, the map `Fintype.linearCombination K (fun h ↦ φ h v)` sends `f` to
`∑ h, f h • φ h v`. This map is `K`-linear and equivariant. It sends the coordinate
function `Pi.single g 1` to `φ g v`.

## Main definitions

* `TauCeti.GaloisDescent.regularAct`: the action of `G` on the functions `G → K`.

## Main results

* `TauCeti.GaloisDescent.regularAct_apply`: the pointwise formula for `regularAct`.
* `TauCeti.GaloisDescent.regularAct_linearCombination`: the evaluation map intertwines
  `regularAct` with `φ`.
* `TauCeti.GaloisDescent.surjective_linearCombination_of_isIrreducible`: if the only
  invariant subspaces of `V` are `⊥` and `⊤`, and `v ≠ 0`, then the evaluation map at `v`
  is surjective.

## References

* K. S. Kedlaya, *Local monodromy of p-adic differential equations: an overview* (2015),
  Section 4.2 and Lemma 4.3.2.
-/

@[expose] public section

namespace TauCeti.GaloisDescent

variable {G : Type*} [Group G]
variable {K : Type*} [Semiring K] {V : Type*} [AddCommMonoid V] [Module K V]

/-- The action of `g` on the regular semilinear representation `G → K`:
`regularAct σ g f h = σ g (f (g⁻¹ * h))`. -/
def regularAct (σ : G → K →+* K) (g : G) (f : G → K) : G → K :=
  fun h ↦ σ g (f (g⁻¹ * h))

/-- The pointwise formula for the regular semilinear action `regularAct σ g f`. -/
@[simp]
theorem regularAct_apply (σ : G → K →+* K) (g h : G) (f : G → K) :
    regularAct σ g f h = σ g (f (g⁻¹ * h)) :=
  -- The unfolding of `regularAct` to its body holds by definition.
  rfl

/-- The evaluation map intertwines the regular action with `φ`:
`Fintype.linearCombination K (fun h ↦ φ h v) (regularAct σ g f)` equals
`φ g (Fintype.linearCombination K (fun h ↦ φ h v) f)`.
The action `φ` is semilinear along `σ` and satisfies the composition law of `G`. -/
theorem regularAct_linearCombination [Fintype G] (σ : G → K →+* K) (φ : G → V →+ V)
    (hsmul : ∀ (g : G) (c : K) (w : V), φ g (c • w) = σ g c • φ g w)
    (hmul : ∀ (g h : G) (w : V), φ (g * h) w = φ g (φ h w)) (v : V) (g : G)
    (f : G → K) :
    Fintype.linearCombination K (fun h ↦ φ h v) (regularAct σ g f) =
      φ g (Fintype.linearCombination K (fun h ↦ φ h v) f) := by
  -- The two sums below are the unfolded forms of both sides, by definition.
  have hsum := Fintype.sum_equiv (Equiv.mulLeft g⁻¹)
    (fun h => σ g (f (g⁻¹ * h)) • φ h v) (fun h => φ g (f h • φ h v))
    (fun x => by simp [hsmul, ← hmul, Equiv.coe_mulLeft])
  -- Push `φ g` through the right sum, then match the two sums by `hsum`.
  exact hsum.trans (map_sum (φ g) (fun h => f h • φ h v) Finset.univ).symm

/-- If the only invariant subspaces of `V` are `⊥` and `⊤`, and `v ≠ 0`, then the
evaluation map `Fintype.linearCombination K (fun h ↦ φ h v)` from `G → K` to `V`
is surjective. -/
theorem surjective_linearCombination_of_isIrreducible [Fintype G] (σ : G → K →+* K)
    (φ : G → V →+ V)
    (hsmul : ∀ (g : G) (c : K) (w : V), φ g (c • w) = σ g c • φ g w)
    (hmul : ∀ (g h : G) (w : V), φ (g * h) w = φ g (φ h w))
    (hone : ∀ w : V, φ 1 w = w)
    (hirr : ∀ W : Submodule K V,
      (∀ (g : G) (w : V), w ∈ W → φ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    {v : V} (hv : v ≠ 0) :
    Function.Surjective (⇑(Fintype.linearCombination K (fun h ↦ φ h v))) := by
  classical
  rw [← LinearMap.range_eq_top]
  refine (hirr _ ?_).resolve_left ?_
  · rintro g w ⟨x, rfl⟩
    exact ⟨regularAct σ g x, regularAct_linearCombination σ φ hsmul hmul v g x⟩
  · intro hbot
    apply hv
    have hone' : Fintype.linearCombination K (fun h ↦ φ h v)
        (Pi.single (1 : G) (1 : K) : G → K) = v := by
      simp [hone]
    have hmem : v ∈ LinearMap.range (Fintype.linearCombination K (fun h ↦ φ h v)) :=
      ⟨Pi.single (1 : G) (1 : K), hone'⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem

end TauCeti.GaloisDescent
