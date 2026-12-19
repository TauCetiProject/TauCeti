/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Averaging a section of a surjection of semilinear representations

Let a finite group `G` act on a field `K` by ring automorphisms. Let `M` and `N` be `K`-vector
spaces with semilinear `G`-actions. An equivariant surjective `K`-linear map `p : M → N` has an
equivariant `K`-linear section when `|G|` is invertible in `K`. The section is built by averaging
any linear section `s` of `p` over `G`: each `g` conjugates `s` by the actions of `g` on `M` and
`N`, and the conjugates are summed and multiplied by `|G|⁻¹`.

## Main definitions

* `TauCeti.SemilinearAction`: a semilinear action of `G` on a `K`-vector space `M`.
* `TauCeti.SemilinearAction.semilinearConjugate`: the conjugate `φM g ∘ s ∘ φN g⁻¹` of a linear
  map `s`.
* `TauCeti.SemilinearAction.semilinearAverage`: the average `|G|⁻¹ • ∑ g, semilinearConjugate g s`.

## Main results

* `TauCeti.SemilinearAction.semilinearConjugate_apply`: the value of a conjugate at a point.
* `TauCeti.SemilinearAction.semilinearConjugate_semilinearConjugate`: conjugation by `g` after
  conjugation by `h` is conjugation by `g * h`.
* `TauCeti.SemilinearAction.act_semilinearConjugate`: the action of `g` on the value of a
  conjugate by `h`.
* `TauCeti.SemilinearAction.act_card_inv_smul`: the action of `g` fixes the scalar `|G|⁻¹`.
* `TauCeti.SemilinearAction.semilinearAverage_apply`: the value of the average at a point.
* `TauCeti.SemilinearAction.semilinearAverage_equivariant`: the average commutes with the actions
  of `G`.
* `TauCeti.SemilinearAction.semilinearConjugate_section`: a conjugate of a section of `p` is a
  section of `p`.
* `TauCeti.SemilinearAction.semilinearAverage_section`: the average of a section of `p` is a
  section of `p`.
* `TauCeti.SemilinearAction.exists_equivariant_section`: an equivariant surjection has an
  equivariant section.

## References

* J.-P. Serre, *Linear Representations of Finite Groups* (1977), Chapter 1, Maschke's theorem.
-/

@[expose] public section

namespace TauCeti

/-- A semilinear action of the group `G` on a `K`-vector space `M`. Each element `g` of `G` acts
additively, and it moves a scalar `c` to `g • c`, the action of `G` on `K`. -/
structure SemilinearAction (G K M : Type*) [Group G] [Field K] [MulSemiringAction G K]
    [AddCommGroup M] [Module K M] where
  /-- The additive map by which an element of `G` acts on `M`. -/
  act : G → M →+ M
  /-- The action of a product is the composite of the actions. -/
  act_mul : ∀ (g h : G) (x : M), act (g * h) x = act g (act h x)
  /-- The identity of `G` acts as the identity map. -/
  act_one : ∀ x : M, act 1 x = x
  /-- The action sends `c • x` to `(g • c) • act g x`. -/
  act_smul : ∀ (g : G) (c : K) (x : M), act g (c • x) = (g • c) • act g x

namespace SemilinearAction

variable {G K M N : Type*} [Group G] [Field K] [MulSemiringAction G K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- The conjugate `φM g ∘ s ∘ φN g⁻¹` of a linear map `s : N → M` by `g` in `G`. -/
def semilinearConjugate (A : SemilinearAction G K M) (B : SemilinearAction G K N) (g : G)
    (s : N →ₗ[K] M) : N →ₗ[K] M where
  toFun x := A.act g (s (B.act g⁻¹ x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by
    have hc : g • g⁻¹ • c = c := by rw [smul_smul, mul_inv_cancel, one_smul]
    change A.act g (s (B.act g⁻¹ (c • x))) = c • A.act g (s (B.act g⁻¹ x))
    rw [B.act_smul, map_smul, A.act_smul, hc]

/-- The value of the conjugate `semilinearConjugate A B g s` at `x` is
`A.act g (s (B.act g⁻¹ x))`. -/
@[simp]
theorem semilinearConjugate_apply (A : SemilinearAction G K M) (B : SemilinearAction G K N)
    (g : G) (s : N →ₗ[K] M) (x : N) :
    semilinearConjugate A B g s x = A.act g (s (B.act g⁻¹ x)) :=
  rfl

/-- Conjugation by `g` after conjugation by `h` is conjugation by `g * h`. -/
theorem semilinearConjugate_semilinearConjugate (A : SemilinearAction G K M)
    (B : SemilinearAction G K N) (g h : G) (s : N →ₗ[K] M) :
    semilinearConjugate A B g (semilinearConjugate A B h s) =
      semilinearConjugate A B (g * h) s := by
  ext x
  simp only [semilinearConjugate_apply]
  rw [← A.act_mul, ← B.act_mul, mul_inv_rev]

/-- The action of `g` on the value of the conjugate by `h` is the conjugate by `g * h`. -/
theorem act_semilinearConjugate (A : SemilinearAction G K M) (B : SemilinearAction G K N)
    (g h : G) (s : N →ₗ[K] M) (y : N) :
    A.act g (semilinearConjugate A B h s y) = semilinearConjugate A B (g * h) s (B.act g y) := by
  have hk : (g * h)⁻¹ * g = h⁻¹ := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  simp only [semilinearConjugate_apply]
  rw [← B.act_mul, hk, A.act_mul]

/-- The action of `g` fixes the scalar `|G|⁻¹`, because `g` fixes `|G|` in `K`. -/
theorem act_card_inv_smul [Fintype G] (A : SemilinearAction G K M)
    (g : G) (z : M) :
    A.act g ((Fintype.card G : K)⁻¹ • z) = (Fintype.card G : K)⁻¹ • A.act g z := by
  have hn : g • (Fintype.card G : K) = (Fintype.card G : K) :=
    map_natCast (MulSemiringAction.toRingHom G K g) (Fintype.card G)
  have hfix : g • (Fintype.card G : K)⁻¹ = (Fintype.card G : K)⁻¹ := by
    simp [hn]
  rw [A.act_smul, hfix]

/-- The average of the conjugates of `s` over `G`, normalized by `|G|⁻¹`. -/
noncomputable def semilinearAverage [Fintype G] (A : SemilinearAction G K M)
    (B : SemilinearAction G K N) (s : N →ₗ[K] M) : N →ₗ[K] M :=
  (Fintype.card G : K)⁻¹ • ∑ g : G, semilinearConjugate A B g s

/-- The value of the average at `x` is `|G|⁻¹` times the sum of the conjugates at `x`. -/
@[simp]
theorem semilinearAverage_apply [Fintype G] (A : SemilinearAction G K M)
    (B : SemilinearAction G K N) (s : N →ₗ[K] M) (x : N) :
    semilinearAverage A B s x =
      (Fintype.card G : K)⁻¹ • ∑ g : G, semilinearConjugate A B g s x := by
  simp only [semilinearAverage, LinearMap.smul_apply, LinearMap.sum_apply]

/-- The average of the conjugates of `s` commutes with the actions of `G`. -/
theorem semilinearAverage_equivariant [Fintype G] (A : SemilinearAction G K M)
    (B : SemilinearAction G K N) (s : N →ₗ[K] M) (g : G) (x : N) :
    semilinearAverage A B s (B.act g x) = A.act g (semilinearAverage A B s x) := by
  simp only [semilinearAverage_apply]
  rw [A.act_card_inv_smul, map_sum]
  congr 1
  simp only [act_semilinearConjugate]
  exact (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl).symm

/-- A conjugate of a section `s` of `p` is a section of `p` at every point. Here `p` commutes
with the actions. -/
theorem semilinearConjugate_section (A : SemilinearAction G K M) (B : SemilinearAction G K N)
    (p : M →ₗ[K] N) (s : N →ₗ[K] M) (hp : ∀ y, p (s y) = y)
    (hequiv : ∀ (g : G) (x : M), p (A.act g x) = B.act g (p x)) (h : G) (x : N) :
    p (semilinearConjugate A B h s x) = x := by
  rw [semilinearConjugate_apply, hequiv, hp, ← B.act_mul, mul_inv_cancel, B.act_one]

/-- The average of a linear section `s` of `p` is a section of `p`, when `|G|` is invertible
in `K` and `p` commutes with the actions. -/
theorem semilinearAverage_section [Fintype G] (A : SemilinearAction G K M)
    (B : SemilinearAction G K N) (hc : (Fintype.card G : K) ≠ 0) (p : M →ₗ[K] N)
    (s : N →ₗ[K] M) (hp : ∀ y, p (s y) = y)
    (hequiv : ∀ (g : G) (x : M), p (A.act g x) = B.act g (p x)) (x : N) :
    p (semilinearAverage A B s x) = x := by
  have hpc : ∀ h : G, p (semilinearConjugate A B h s x) = x := fun h =>
    semilinearConjugate_section A B p s hp hequiv h x
  simp only [semilinearAverage_apply, map_smul, map_sum, hpc]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

/-- An equivariant surjective `K`-linear map has an equivariant `K`-linear section, when `|G|`
is invertible in `K`. -/
theorem exists_equivariant_section [Fintype G] (A : SemilinearAction G K M)
    (B : SemilinearAction G K N) (hc : (Fintype.card G : K) ≠ 0) (p : M →ₗ[K] N)
    (hsurj : Function.Surjective p) (hequiv : ∀ (g : G) (x : M), p (A.act g x) = B.act g (p x)) :
    ∃ i : N →ₗ[K] M, (∀ (g : G) (x : N), i (B.act g x) = A.act g (i x)) ∧
      ∀ x : N, p (i x) = x := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hsurj
  have hps : ∀ y : N, p (s y) = y := fun y => LinearMap.congr_fun hs y
  exact ⟨semilinearAverage A B s, fun g x => semilinearAverage_equivariant A B s g x,
    fun x => semilinearAverage_section A B hc p s hps hequiv x⟩

end SemilinearAction

end TauCeti
