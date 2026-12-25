/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.WittVector.Frobenius

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.WittVector.Complete
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.RingTheory.AdicCompletion.RingHom
import TauCeti.RingTheory.WittVector.Units
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Linearity of the powers of the Witt vector Frobenius

Let `O₀` be a local ring with maximal ideal `(p)` whose residue field has `q = p ^ f` elements, for
instance `ℤ_p` or `W(𝔽_q)`, and let `W(k)` be an `O₀`-algebra, for a perfect ring `k` of
characteristic `p`. The `f`-th power of the Frobenius `φ` of `W(k)` lifts `a ↦ a ^ q`, and it is
`O₀`-linear. The Frobenius `φ` itself is not linear over `W(𝔽_q)` for `f > 1`. So for an
`O₀`-algebra `O` the tensor product `O ⊗ W(k)` over `O₀` has the automorphism `id ⊗ φ ^ f`.

## Main definitions

* `TauCeti.WittVector.frobeniusPowAlgEquiv`: the `q`-power Frobenius of `W(k)`, over `O₀`.
* `TauCeti.WittVector.tensorFrobenius`: the automorphism `id ⊗ φ ^ f` of `O ⊗[O₀] W(k)`.

## Main results

* `TauCeti.WittVector.iterate_frobenius_algebraMap`: `φ ^ f` fixes the image of `O₀` in `W(k)`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), §1.2.1.
-/

public section

open IsLocalRing TensorProduct

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {O₀ : Type*} [CommRing O₀] [IsLocalRing O₀]
  {k : Type*} [CommRing k] [CharP k p] [Algebra O₀ (WittVector p k)]

local notation "𝕎" => WittVector p

variable (p O₀ k) in
include p k in
/-- If a local ring with finite residue field maps to `W(k)`, then its residue field has `p ^ f`
elements for some `f`. -/
theorem exists_natCard_residueField_eq_pow [Finite (ResidueField O₀)] :
    ∃ f : ℕ, Nat.card (ResidueField O₀) = p ^ f := by
  have : CharP (ResidueField O₀) p :=
    (charP_residueField_iff Fact.out).2 <| (mem_maximalIdeal _).2 fun h ↦ by
      have := CharP.nontrivial_of_char_ne_one (R := k) (Fact.out : p.Prime).ne_one
      simpa using h.map (constantCoeff.comp (algebraMap O₀ (𝕎 k)))
  have := Fintype.ofFinite (ResidueField O₀)
  obtain ⟨n, -, hn⟩ := FiniteField.card (ResidueField O₀) p
  exact ⟨n, by rw [Nat.card_eq_fintype_card, hn]⟩

section FrobeniusPow

variable [PerfectRing k p] {f : ℕ} (hp : maximalIdeal O₀ = Ideal.span {(p : O₀)})
  (hf : Nat.card (ResidueField O₀) = p ^ f)

include hp hf in
/-- If the residue field of `O₀` has `p ^ f` elements and its maximal ideal is `(p)`, then the
`f`-th power of the Witt vector Frobenius fixes the image of `O₀` in `W(k)`. -/
theorem iterate_frobenius_algebraMap (x : O₀) :
    frobenius^[f] (algebraMap O₀ (𝕎 k) x) = algebraMap O₀ (𝕎 k) x := by
  have := finite_of_natCard_eq_pow (Fact.out : p.Prime).ne_zero hf
  have : CharP (ResidueField O₀) p :=
    (charP_residueField_iff Fact.out).2 (hp ▸ Ideal.mem_span_singleton_self _)
  have hker (y : O₀) (hy : residue O₀ y = 0) : constantCoeff (algebraMap O₀ (𝕎 k) y) = 0 := by
    rw [residue_eq_zero_iff, hp, Ideal.mem_span_singleton] at hy
    rw [constantCoeff_apply, ← mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
    simpa using map_dvd (algebraMap O₀ (𝕎 k)) hy
  have h : ((WittVector.frobenius ^ f : 𝕎 k →+* 𝕎 k)).comp (algebraMap O₀ (𝕎 k)) =
      algebraMap O₀ (𝕎 k) := by
    -- Both maps agree modulo `p`, since `b ^ p ^ f = b` in the residue field of `O₀`. Two ring
    -- homomorphisms out of `O₀` which agree modulo `p` are equal, as `O₀ ⧸ p` is perfect.
    refine IsHausdorff.ringHom_ext_of_forall_exists_pow_add_mul (J := Ideal.span {(p : 𝕎 k)})
      (q := p) (ϖ := (p : O₀)) (Ideal.mem_span_singleton_self _) (fun b ↦ ?_)
      (by simp) (by simp) (RingHom.ext fun b ↦ ?_)
    · obtain ⟨a, ha⟩ := surjective_frobenius (ResidueField O₀) p (residue O₀ b)
      obtain ⟨c, rfl⟩ := residue_surjective a
      have hd : residue O₀ (b - c ^ p) = 0 := by
        rw [map_sub, map_pow, ← ha, frobenius_def, sub_self]
      rw [residue_eq_zero_iff, hp, Ideal.mem_span_singleton] at hd
      obtain ⟨d, hd⟩ := hd
      exact ⟨c, d, by rw [← hd, add_sub_cancel]⟩
    · have hb := hker (b ^ p ^ f - b) (by rw [map_sub, map_pow, ← hf, pow_natCard, sub_self])
      simp only [map_sub, map_pow] at hb
      simp only [RingHom.comp_apply, Ideal.Quotient.eq, mem_span_p_iff_coeff_zero_eq_zero]
      simpa [sub_coeff_zero, iterate_frobenius_coeff] using hb
  simpa using RingHom.congr_fun h x

variable (k) in
/-- **The `q`-power Frobenius of `W(k)`.** Let `O₀` be a local ring with maximal ideal `(p)` whose
residue field has `q = p ^ f` elements. The `f`-th power of the Witt vector Frobenius is an
automorphism of `W(k)` over `O₀`, for any `O₀`-algebra structure on `W(k)`. -/
noncomputable def frobeniusPowAlgEquiv : 𝕎 k ≃ₐ[O₀] 𝕎 k :=
  .ofCommutes (frobeniusEquiv p k ^ f : 𝕎 k ≃+* 𝕎 k) fun x ↦ by
    rw [RingAut.coe_pow]
    exact iterate_frobenius_algebraMap hp hf x

@[simp]
theorem frobeniusPowAlgEquiv_apply (x : 𝕎 k) :
    frobeniusPowAlgEquiv k hp hf x = WittVector.frobenius^[f] x := by
  simp [frobeniusPowAlgEquiv]

@[simp]
theorem frobeniusPowAlgEquiv_symm_apply (x : 𝕎 k) :
    (frobeniusPowAlgEquiv k hp hf).symm x = (frobeniusEquiv p k).symm^[f] x := by
  rw [AlgEquiv.symm_apply_eq, frobeniusPowAlgEquiv_apply]
  exact (Function.LeftInverse.iterate (frobeniusEquiv p k).apply_symm_apply f x).symm

/-- The `q`-power Frobenius raises each Witt coordinate to the `q`-th power. -/
theorem coeff_frobeniusPowAlgEquiv (x : 𝕎 k) (n : ℕ) :
    (frobeniusPowAlgEquiv k hp hf x).coeff n = x.coeff n ^ Nat.card (ResidueField O₀) := by
  rw [frobeniusPowAlgEquiv_apply, iterate_frobenius_coeff, hf]

end FrobeniusPow

section Tensor

variable [PerfectRing k p] {f : ℕ} (O : Type*) [CommRing O] [Algebra O₀ O]
  (hp : maximalIdeal O₀ = Ideal.span {(p : O₀)}) (hf : Nat.card (ResidueField O₀) = p ^ f)

variable (k) in
/-- **The Frobenius `id ⊗ φ ^ f` of `O ⊗[O₀] W(k)`**, where `φ` is the Frobenius of `W(k)`, the
maximal ideal of `O₀` is `(p)`, and its residue field has `p ^ f` elements. -/
noncomputable def tensorFrobenius : O ⊗[O₀] 𝕎 k ≃ₐ[O] O ⊗[O₀] 𝕎 k :=
  Algebra.TensorProduct.congr .refl (frobeniusPowAlgEquiv k hp hf)

@[simp]
theorem tensorFrobenius_tmul (a : O) (x : 𝕎 k) :
    tensorFrobenius k O hp hf (a ⊗ₜ x) = a ⊗ₜ WittVector.frobenius^[f] x := by
  simp [tensorFrobenius]

@[simp]
theorem tensorFrobenius_symm_tmul (a : O) (x : 𝕎 k) :
    (tensorFrobenius k O hp hf).symm (a ⊗ₜ x) = a ⊗ₜ (frobeniusEquiv p k).symm^[f] x := by
  simp [tensorFrobenius]

/-- `tensorFrobenius`, as a map of algebras, is the tensor product of the identity with
`frobeniusPowAlgEquiv`. -/
theorem tensorFrobenius_eq_map :
    (tensorFrobenius k O hp hf).toAlgHom =
      Algebra.TensorProduct.map (.id O O) (frobeniusPowAlgEquiv k hp hf).toAlgHom :=
  Algebra.TensorProduct.ext' fun a x ↦ by simp

end Tensor

end TauCeti.WittVector
