/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Semisimple.PositiveInvolution.Matrix
public import TauCeti.RingTheory.Semisimple.Wedderburn.Real
import TauCeti.Algebra.Star.Basic
import TauCeti.RingTheory.CentralIdempotent
import TauCeti.RingTheory.Semisimple.Star.Basic

/-!
# Positive involutions on finite-dimensional real algebras, block by block

Let `E` be a finite-dimensional real algebra with an `ℝ`-linear involution `x ↦ star x` and a
real linear functional `t` with `0 < t (x * star x)` for every nonzero `x`. This is the shape of
`ℝ ⊗_ℚ End⁰(A)` for a polarized abelian variety `A`, with the Rosati involution and the trace of
the rational representation.

Such an involution is proper, so `E` is semisimple (`TauCeti.isSemisimpleRing_of_isProperStar`),
and by the Artin–Wedderburn theorem over `ℝ`
(`IsSemisimpleRing.exists_algEquiv_prod_pi_matrix_real_complex_quaternion`) it is a product of
real, complex and quaternionic matrix algebras. The involution preserves every block of such a
decomposition, because a proper involution fixes every central idempotent
(`TauCeti.star_eq_self_of_mem_centralIdempotents`). On each block it induces a positive involution,
which is the adjoint involution of a positive definite Hermitian form
(`AlgEquiv.exists_posDef_map_star_eq_real`, `AlgEquiv.exists_posDef_map_star_eq_complex`,
`AlgEquiv.exists_isHermitian_map_star_eq_quaternion`). The result is
`TauCeti.exists_algEquiv_prod_pi_matrix_map_star_eq`: there is an isomorphism

`e : E ≃ₐ[ℝ] ∏ᵢ M_{rᵢ}(ℝ) × ∏ⱼ M_{cⱼ}(ℂ) × ∏ₖ M_{hₖ}(ℍ)`

such that on each block `e (star x) = g * (e x)ᴴ * g⁻¹` for a positive definite Hermitian `g`
depending on the block. Conjugating each block by a positive square root of its `g` then carries
the involution to the conjugate transpose.

## Implementation notes

A block of `E` is described by an algebra map `p : E →ₐ[ℝ] A` onto it and a multiplicative linear
section `s : A →ₗ[ℝ] E` with `s (p x) = s 1 * x`, where `s 1` is central. The induced involution
on `A` is `a ↦ p (star (s a))`. It is put on `A` as a local `StarRing` instance, so that the matrix
results apply to `A`; the block algebras are therefore kept as a variable type in that step.

## References

* D. Mumford, *Abelian varieties*, §21, Theorem 2 and its proof.
* J. Voight, *Quaternion algebras*, v0.9.15, §8.4 (positive involutions).
-/

public section

open Matrix
open scoped Quaternion ComplexOrder

universe u

namespace TauCeti

namespace PositiveInvolutionBlock

variable {E A : Type*} [Ring E] [Algebra ℝ E] [Ring A] [Algebra ℝ A]
  (p : E →ₐ[ℝ] A) (s : A →ₗ[ℝ] E)

/-- The data of a block: `p` projects onto it, `s` is a multiplicative section of `p`, and
`s (p x) = s 1 * x` with `s 1` central. -/
private structure IsBlock : Prop where
  s_mul : ∀ a b, s (a * b) = s a * s b
  p_s : ∀ a, p (s a) = a
  s_p : ∀ x, s (p x) = s 1 * x
  comm : ∀ x, s 1 * x = x * s 1

variable {p s}

/-- A factor of a product of algebras is a block. -/
private theorem isBlock_pi {ι : Type*} [DecidableEq ι] (B : ι → Type*) [∀ i, Ring (B i)]
    [∀ i, Algebra ℝ (B i)] (i : ι) : IsBlock (Pi.evalAlgHom ℝ B i) (LinearMap.single ℝ B i) where
  s_mul a b := Pi.single_mul i a b
  p_s a := Pi.single_eq_same i a
  s_p x := by simp [← Pi.single_mul_left]
  comm x := by simp [← Pi.single_mul_left, ← Pi.single_mul_right]

/-- A block of the first factor of a product is a block of the product. -/
private theorem IsBlock.fst (h : IsBlock p s) (B : Type*) [Ring B] [Algebra ℝ B] :
    IsBlock (p.comp (AlgHom.fst ℝ E B)) (LinearMap.inl ℝ E B ∘ₗ s) where
  s_mul a b := Prod.ext (h.s_mul a b) (mul_zero 0).symm
  p_s := h.p_s
  s_p x := Prod.ext (h.s_p x.1) (zero_mul x.2).symm
  comm x := Prod.ext (h.comm x.1) ((zero_mul x.2).trans (mul_zero x.2).symm)

/-- A block of the second factor of a product is a block of the product. -/
private theorem IsBlock.snd (h : IsBlock p s) (B : Type*) [Ring B] [Algebra ℝ B] :
    IsBlock (p.comp (AlgHom.snd ℝ B E)) (LinearMap.inr ℝ B E ∘ₗ s) where
  s_mul a b := Prod.ext (mul_zero 0).symm (h.s_mul a b)
  p_s := h.p_s
  s_p x := Prod.ext (zero_mul x.1).symm (h.s_p x.2)
  comm x := Prod.ext ((zero_mul x.1).trans (mul_zero x.1).symm) (h.comm x.2)

/-- Blocks are transported along algebra isomorphisms. -/
private theorem IsBlock.equiv (h : IsBlock p s) {B : Type*} [Ring B] [Algebra ℝ B]
    (e : B ≃ₐ[ℝ] E) : IsBlock (p.comp e.toAlgHom) (e.symm.toLinearMap ∘ₗ s) where
  s_mul a b := by simp [h.s_mul]
  p_s a := by simp [h.p_s]
  s_p x := by
    apply e.injective
    simp [h.s_p]
  comm x := by
    apply e.injective
    simp [h.comm]

variable [StarRing E]

/-- The idempotent `s 1` of a block is fixed by a proper involution. -/
private theorem IsBlock.star_s_one [IsProperStar E] (h : IsBlock p s) : star (s 1) = s 1 := by
  refine star_eq_self_of_mem_centralIdempotents
    (mem_centralIdempotents.mpr ⟨?_, Subring.mem_center_iff.mpr fun x ↦ ?_⟩)
  · rw [IsIdempotentElem, ← h.s_mul, one_mul]
  · exact (h.comm x).symm

/-- The section carries the induced involution to the involution of `E`. -/
private theorem IsBlock.s_p_star_s [IsProperStar E] (h : IsBlock p s) (a : A) :
    s (p (star (s a))) = star (s a) := by
  rw [h.s_p, ← h.star_s_one, ← star_mul, ← h.s_mul, mul_one]

/-- The projection of `star x` depends only on the projection of `x`. -/
private theorem IsBlock.p_star_s_p [IsProperStar E] (h : IsBlock p s) (x : E) :
    p (star (s (p x))) = p (star x) := by
  rw [h.s_p, star_mul, h.star_s_one, map_mul, h.p_s, mul_one]

/-- The involution induced on a block. -/
private noncomputable abbrev starRing [IsProperStar E] (h : IsBlock p s) : StarRing A where
  star a := p (star (s a))
  star_involutive a := by
    simp only [h.s_p_star_s, star_star, h.p_s]
  star_mul a b := by
    rw [h.s_mul, star_mul, map_mul]
  star_add a b := by
    simp only [map_add, star_add]

/-- The functional `t ∘ s` is positive for the induced involution. -/
private theorem pos [IsProperStar E] (h : IsBlock p s) {t : E →ₗ[ℝ] ℝ}
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) :
    letI := starRing h
    ∀ a : A, a ≠ 0 → 0 < (t ∘ₗ s) (a * star a) := by
  let := starRing h
  intro a ha
  have hsa : s a ≠ 0 := fun h0 ↦ ha (by rw [← h.p_s a, h0, map_zero])
  -- The involution of `A` is `a ↦ p (star (s a))` by definition of `starRing`.
  change 0 < t (s (a * p (star (s a))))
  rw [h.s_mul, h.s_p_star_s]
  exact hpos _ hsa

variable [StarModule ℝ E]

/-- The induced involution is `ℝ`-linear. -/
private theorem starModule [IsProperStar E] (h : IsBlock p s) :
    letI := starRing h
    StarModule ℝ A := by
  let := starRing h
  exact ⟨fun r a ↦ by
    -- The involution of `A` is `a ↦ p (star (s a))` by definition of `starRing`.
    change p (star (s (r • a))) = star r • p (star (s a))
    rw [map_smul, star_smul, map_smul, star_trivial]⟩

variable {t : E →ₗ[ℝ] ℝ} (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x))
include hpos

/-- On a real matrix block the involution is adjoint to a positive definite form. -/
private theorem exists_real (h : IsBlock p s) {m : Type*} [Fintype m] [DecidableEq m]
    (φ : A ≃ₐ[ℝ] Matrix m m ℝ) :
    ∃ g : Matrix m m ℝ, g.PosDef ∧ ∀ x, φ (p (star x)) = g * (φ (p x))ᴴ * g⁻¹ := by
  have := isProperStar_of_forall_pos_mul_star t.toAddMonoidHom hpos
  let := starRing h
  let := starModule h
  obtain ⟨g, hg, hφ⟩ := AlgEquiv.exists_posDef_map_star_eq_real φ (t ∘ₗ s) (pos h hpos)
  -- `hφ (p x)` is about `p (star (s (p x)))`, the involution of `A` applied to `p x`.
  exact ⟨g, hg, fun x ↦ by rw [← h.p_star_s_p x, ← hφ]; rfl⟩

/-- On a complex matrix block the involution is adjoint to a positive definite Hermitian
form. -/
private theorem exists_complex (h : IsBlock p s) {m : Type*} [Fintype m] [DecidableEq m]
    (φ : A ≃ₐ[ℝ] Matrix m m ℂ) :
    ∃ g : Matrix m m ℂ, g.PosDef ∧ ∀ x, φ (p (star x)) = g * (φ (p x))ᴴ * g⁻¹ := by
  have := isProperStar_of_forall_pos_mul_star t.toAddMonoidHom hpos
  let := starRing h
  let := starModule h
  obtain ⟨g, hg, hφ⟩ := AlgEquiv.exists_posDef_map_star_eq_complex φ (t ∘ₗ s) (pos h hpos)
  -- `hφ (p x)` is about `p (star (s (p x)))`, the involution of `A` applied to `p x`.
  exact ⟨g, hg, fun x ↦ by rw [← h.p_star_s_p x, ← hφ]; rfl⟩

/-- On a quaternionic matrix block the involution is adjoint to a positive definite Hermitian
form. -/
private theorem exists_quaternion (h : IsBlock p s) {m : Type*} [Fintype m] [DecidableEq m]
    (φ : A ≃ₐ[ℝ] Matrix m m ℍ[ℝ]) :
    ∃ g : (Matrix m m ℍ[ℝ])ˣ, (g : Matrix m m ℍ[ℝ]).IsHermitian ∧
      (∀ v : m → ℍ[ℝ], v ≠ 0 → 0 < (star v ⬝ᵥ (↑g *ᵥ v)).re) ∧
      ∀ x, φ (p (star x)) = g * (φ (p x))ᴴ * (↑g⁻¹ : Matrix m m ℍ[ℝ]) := by
  have := isProperStar_of_forall_pos_mul_star t.toAddMonoidHom hpos
  let := starRing h
  let := starModule h
  obtain ⟨g, hg, hgpos, hφ⟩ :=
    AlgEquiv.exists_isHermitian_map_star_eq_quaternion φ (t ∘ₗ s) (pos h hpos)
  -- `hφ (p x)` is about `p (star (s (p x)))`, the involution of `A` applied to `p x`.
  exact ⟨g, hg, hgpos, fun x ↦ by rw [← h.p_star_s_p x, ← hφ]; rfl⟩

end PositiveInvolutionBlock

open PositiveInvolutionBlock in
/-- **Positive involutions on finite-dimensional real algebras, block by block.** Let `E` be a
finite-dimensional real algebra with an `ℝ`-linear involution and a linear functional `t` with
`0 < t (x * star x)` for every nonzero `x`. Then `E` is isomorphic to a product of a family of real,
a family of complex and a family of quaternionic matrix algebras, all of positive size, by an
isomorphism `e` that carries the involution, on each block, to `y ↦ g * yᴴ * g⁻¹` for a positive
definite Hermitian matrix `g`: the adjoint involution of the Hermitian form
`(v, w) ↦ star v ⬝ᵥ (g⁻¹ *ᵥ w)`. Over `ℍ[ℝ]`, positive definiteness of the Hermitian `g` means
`0 < (star v ⬝ᵥ (g *ᵥ v)).re` for every nonzero `v`. -/
theorem exists_algEquiv_prod_pi_matrix_map_star_eq {E : Type u} [Ring E] [Algebra ℝ E]
    [Module.Finite ℝ E] [StarRing E] [StarModule ℝ E] (t : E →ₗ[ℝ] ℝ)
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) :
    ∃ (nR nC nH : ℕ) (dR : Fin nR → ℕ) (dC : Fin nC → ℕ) (dH : Fin nH → ℕ),
      (∀ i, 0 < dR i) ∧ (∀ i, 0 < dC i) ∧ (∀ i, 0 < dH i) ∧
      ∃ e : E ≃ₐ[ℝ]
          ((∀ i : Fin nR, Matrix (Fin (dR i)) (Fin (dR i)) ℝ) ×
            (∀ i : Fin nC, Matrix (Fin (dC i)) (Fin (dC i)) ℂ) ×
            (∀ i : Fin nH, Matrix (Fin (dH i)) (Fin (dH i)) ℍ[ℝ])),
        (∀ i, ∃ g : Matrix (Fin (dR i)) (Fin (dR i)) ℝ, g.PosDef ∧
          ∀ x, (e (star x)).1 i = g * ((e x).1 i)ᴴ * g⁻¹) ∧
        (∀ i, ∃ g : Matrix (Fin (dC i)) (Fin (dC i)) ℂ, g.PosDef ∧
          ∀ x, (e (star x)).2.1 i = g * ((e x).2.1 i)ᴴ * g⁻¹) ∧
        (∀ i, ∃ g : (Matrix (Fin (dH i)) (Fin (dH i)) ℍ[ℝ])ˣ,
          (g : Matrix (Fin (dH i)) (Fin (dH i)) ℍ[ℝ]).IsHermitian ∧
          (∀ v : Fin (dH i) → ℍ[ℝ], v ≠ 0 → 0 < (star v ⬝ᵥ (↑g *ᵥ v)).re) ∧
          ∀ x, (e (star x)).2.2 i = (g : Matrix (Fin (dH i)) (Fin (dH i)) ℍ[ℝ]) *
            ((e x).2.2 i)ᴴ * (↑g⁻¹ : Matrix (Fin (dH i)) (Fin (dH i)) ℍ[ℝ])) := by
  have := isProperStar_of_forall_pos_mul_star t.toAddMonoidHom hpos
  have : IsArtinianRing E := IsArtinianRing.of_finite ℝ E
  have := isSemisimpleRing_of_isProperStar E
  obtain ⟨nR, nC, nH, dR, dC, dH, hR, hC, hH, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_prod_pi_matrix_real_complex_quaternion E
  refine ⟨nR, nC, nH, dR, dC, dH, hR, hC, hH, e, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  -- Each block is a factor of a factor of the product; its projection `p x` is the corresponding
  -- component of `e x`, and the identification `φ` with a matrix algebra is the identity.
  · exact exists_real hpos
      (((isBlock_pi (fun k ↦ Matrix (Fin (dR k)) (Fin (dR k)) ℝ) i).fst _).equiv e)
      AlgEquiv.refl
  · exact exists_complex hpos
      ((((isBlock_pi (fun k ↦ Matrix (Fin (dC k)) (Fin (dC k)) ℂ) i).fst _).snd _).equiv e)
      AlgEquiv.refl
  · exact exists_quaternion hpos
      ((((isBlock_pi (fun k ↦ Matrix (Fin (dH k)) (Fin (dH k)) ℍ[ℝ]) i).snd _).snd _).equiv
        e) AlgEquiv.refl

end TauCeti
