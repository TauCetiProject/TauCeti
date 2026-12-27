/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Teichmuller
public import TauCeti.RingTheory.WittVector.Frobenius.Linear
public import TauCeti.RingTheory.WittVector.Ramified.StrictLift.BaseChange

import Mathlib.RingTheory.WittVector.Complete
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.WittVector.Units
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Ramified Witt vectors from `p`-typical Witt vectors

Let `O₀` be a local ring with finite residue field of characteristic `p` and maximal ideal `(p)`,
for instance `ℤ_p` or `W(𝔽_q)`. For a perfect ring `k` of characteristic `p`, the ring `W(k)` of
`p`-typical Witt vectors with its constant coefficient is a strict lift of `k` over `O₀`
(`TauCeti.WittVector.isStrictLift_constantCoeff`).

Let `O` be a finite projective local `O₀`-algebra with the same residue field and maximal ideal
`(π)`. By uniqueness of strict lifts, the ramified Witt vectors `W_π(k)` are the base change
`O ⊗ W(k)` over `O₀` (`TauCeti.WittVector.tensorRamifiedEquiv`). The isomorphism carries `1 ⊗ [a]`
to the Teichmüller representative `[a]`. If the residue field of `O₀` has `p ^ f` elements, it
carries `id ⊗ φ ^ f` (`TauCeti.WittVector.tensorFrobenius`) to the Frobenius of `W_π(k)`. The main
example is the ring of integers `O` of a finite extension of `ℚ_p` with residue field `𝔽_q`, over
`O₀ = W(𝔽_q)`.

## Main definitions

* `TauCeti.WittVector.tensorReduction`: the reduction `O ⊗[O₀] W(k) → k`.
* `TauCeti.WittVector.tensorRamifiedEquiv`: the isomorphism `O ⊗[O₀] W(k) ≃ₐ[O] W_π(k)`.

## Main results

* `TauCeti.WittVector.isStrictLift_constantCoeff`: `W(k)` is a strict lift of `k`.
* `TauCeti.WittVector.isStrictLift_tensorReduction`: `O ⊗[O₀] W(k)` is a strict lift of `k`.
* `TauCeti.WittVector.tensorRamifiedEquiv_one_tmul_teichmuller` and
  `TauCeti.WittVector.tensorRamifiedEquiv_tensorFrobenius`: the comparison respects
  Teichmüller representatives and Frobenius.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), §1.2.1, Lemma 1.2.3 and the comparison following it.
-/

public section

open IsLocalRing TensorProduct

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {O₀ : Type*} [CommRing O₀] [IsLocalRing O₀]
  {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] [Algebra O₀ (WittVector p k)]

local notation "𝕎" => WittVector p

/-- **The `p`-typical Witt vectors are a strict lift.** Let `O₀` be a local ring with finite residue
field, and let `W(k)` be an `O₀`-algebra, for a perfect ring `k` of characteristic `p`. Then the
constant coefficient exhibits `W(k)` as a strict lift of `k` along `p`. -/
theorem isStrictLift_constantCoeff [Finite (ResidueField O₀)] [Algebra O₀ k] {ρ : 𝕎 k →ₐ[O₀] k}
    (hρ : ∀ x, ρ x = x.coeff 0) : IsStrictLift (p : O₀) ρ where
  isAdicComplete := by
    rw [map_natCast]
    infer_instance
  mem_nonZeroDivisors := by
    have := isReduced_of_perfectRing k p
    rw [map_natCast]
    exact p_mem_nonZeroDivisors_of_isReduced
  surjective a := ⟨teichmuller p a, by simp [hρ]⟩
  ker_eq := by
    ext x
    rw [map_natCast, mem_span_p_iff_coeff_zero_eq_zero, RingHom.mem_ker, RingHom.coe_coe, hρ]
  perfectRing := by
    obtain ⟨f, hf⟩ := exists_natCard_residueField_eq_pow p O₀ k
    rw [hf]
    infer_instance

section Tensor

variable {O : Type*} [CommRing O] [IsLocalRing O] [Algebra O₀ O] [Algebra O k]
  (hk : ∀ x : O₀, (algebraMap O₀ (WittVector p k) x).coeff 0 = algebraMap O k (algebraMap O₀ O x))

/-- **The reduction of `O ⊗ W(k)`.** Let `k` be an `O`-algebra, such that the two maps
`O₀ → W(k) → k` and `O₀ → O → k` agree. This is the `O`-algebra map `O ⊗[O₀] W(k) → k` which sends
`a ⊗ x` to `a x₀`. -/
noncomputable def tensorReduction : O ⊗[O₀] 𝕎 k →ₐ[O] k :=
  letI := ((algebraMap O k).comp (algebraMap O₀ O)).toAlgebra
  haveI : IsScalarTower O₀ O k := .of_algebraMap_eq fun _ ↦ rfl
  Algebra.TensorProduct.lift (Algebra.ofId O k)
    ({ (constantCoeff : 𝕎 k →+* k) with commutes' := hk } : 𝕎 k →ₐ[O₀] k) fun _ _ ↦ .all _ _

omit [IsLocalRing O₀] [CharP k p] [PerfectRing k p] [IsLocalRing O] in
@[simp]
theorem tensorReduction_tmul (a : O) (x : 𝕎 k) :
    tensorReduction hk (a ⊗ₜ x) = algebraMap O k a * x.coeff 0 :=
  (rfl)

include hk in
omit [IsLocalRing O₀] [CharP k p] [PerfectRing k p] [IsLocalRing O] in
/-- Over `O₀`, with `k` an `O₀`-algebra through `O`, the constant coefficient is linear and
`tensorReduction` is induced by it. -/
private theorem exists_tensorReduction_eq_lift :
    ∃ (_ : Algebra O₀ k) (_ : IsScalarTower O₀ O k) (ρ : 𝕎 k →ₐ[O₀] k),
      (∀ x, ρ x = x.coeff 0) ∧
        tensorReduction hk = Algebra.TensorProduct.lift (Algebra.ofId O k) ρ fun _ _ ↦ .all _ _ :=
  letI := ((algebraMap O k).comp (algebraMap O₀ O)).toAlgebra
  haveI : IsScalarTower O₀ O k := .of_algebraMap_eq fun _ ↦ rfl
  ⟨_, this, { (constantCoeff : 𝕎 k →+* k) with commutes' := hk }, fun _ ↦ rfl, rfl⟩

variable {π : O} [Module.Finite O₀ O]
  (hp : maximalIdeal O₀ = Ideal.span {(p : O₀)})
  (hres : Function.Surjective (algebraMap O₀ (ResidueField O)))
include hp hres

/-- If the residue field of `O₀` has `q = p ^ f` elements, then `id ⊗ φ ^ f` lifts `a ↦ a ^ q` to
`O ⊗[O₀] W(k)`, where `φ` is the Frobenius of `W(k)`. -/
theorem tensorReduction_tensorFrobenius {f : ℕ} (hf : Nat.card (ResidueField O₀) = p ^ f)
    (t : O ⊗[O₀] 𝕎 k) :
    tensorReduction hk (tensorFrobenius k O hp hf t) =
      tensorReduction hk t ^ Nat.card (ResidueField O) := by
  have := finite_of_natCard_eq_pow (Fact.out : p.Prime).ne_zero hf
  obtain ⟨_, _, ρ, hρ, h⟩ := exists_tensorReduction_eq_lift hk
  rw [h, ← AlgEquiv.coe_toAlgHom, tensorFrobenius_eq_map]
  exact (isStrictLift_constantCoeff hρ).baseChange_map_apply_eq_pow hp hres
    (fun x ↦ by rw [hρ, hρ, AlgEquiv.coe_toAlgHom, coeff_frobeniusPowAlgEquiv]) t

variable [Finite (ResidueField O)] [Module.Projective O₀ O]

/-- **The base change of `W(k)` is a strict lift.** Let `O₀` be a local ring with maximal ideal
`(p)`, and let `O` be a finite projective local `O₀`-algebra with maximal ideal `(π)`, onto whose
finite residue field `O₀` surjects. Then `O ⊗[O₀] W(k)` is a strict lift of `k` along `π`. -/
theorem isStrictLift_tensorReduction (hπ : maximalIdeal O = Ideal.span {π}) :
    IsStrictLift π (tensorReduction hk) := by
  obtain ⟨_, _, ρ, hρ, h⟩ := exists_tensorReduction_eq_lift hk
  have : Finite (ResidueField O₀) :=
    .of_equiv _ (residueFieldAlgEquivOfSurjective (ψ := Algebra.ofId O₀ _) hres).symm.toEquiv
  rw [h]
  exact (isStrictLift_constantCoeff hρ).baseChange hp hπ hres

variable [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]

omit [IsLocalRing O₀] [CharP k p] [PerfectRing k p] [Module.Finite O₀ O]
  [Module.Projective O₀ O] hp hres in
/-- If `O ⊗[O₀] W(k)` is a strict lift of `k`, then its isomorphism with `W_π(k)` relates `1 ⊗ [a]`
and the Teichmüller representative of `a`. -/
@[simp]
theorem wittEquiv_tensorReduction_teichmuller (h : IsStrictLift π (tensorReduction hk)) (a : k) :
    h.wittEquiv (RamifiedWittVector.teichmuller a) = 1 ⊗ₜ teichmuller p a :=
  h.wittEquiv_teichmuller
    ((Algebra.TensorProduct.includeRight : 𝕎 k →ₐ[O₀] O ⊗[O₀] 𝕎 k).toMonoidHom.comp
      (teichmuller p)) (fun a ↦ by simp) a

/-- **Ramified Witt vectors are a base change of the `p`-typical ones.** Let `O₀` be a local ring
with maximal ideal `(p)`, for instance `W(𝔽_q)`, and let `O` be a finite projective local
`O₀`-algebra with maximal ideal `(π)`, onto whose finite residue field `O₀` surjects. For every
perfect ring `k` of characteristic `p` with compatible algebra structures, this is the only
`O`-algebra isomorphism `O ⊗[O₀] W(k) ≃ W_π(k)` which respects the reductions to `k`
(`coeff_zero_tensorRamifiedEquiv`, `eq_tensorRamifiedEquiv`). -/
noncomputable def tensorRamifiedEquiv : O ⊗[O₀] 𝕎 k ≃ₐ[O] RamifiedWittVector π k :=
  (isStrictLift_tensorReduction hk hp hres Fact.out).wittEquiv.symm

/-- The inverse of `tensorRamifiedEquiv` is the isomorphism of `W_π(k)` with a strict lift. -/
theorem tensorRamifiedEquiv_symm :
    (tensorRamifiedEquiv (π := π) hk hp hres).symm =
      (isStrictLift_tensorReduction hk hp hres Fact.out).wittEquiv :=
  (rfl)

/-- The comparison `O ⊗[O₀] W(k) ≃ W_π(k)` carries the reduction to the zeroth Witt coordinate. -/
@[simp]
theorem coeff_zero_tensorRamifiedEquiv (t : O ⊗[O₀] 𝕎 k) :
    (tensorRamifiedEquiv (π := π) hk hp hres t).coeff 0 = tensorReduction hk t :=
  IsStrictLift.coeff_zero_wittEquiv_symm ..

/-- The inverse of the comparison carries the zeroth Witt coordinate to the reduction. -/
@[simp]
theorem tensorReduction_tensorRamifiedEquiv_symm (x : RamifiedWittVector π k) :
    tensorReduction hk ((tensorRamifiedEquiv hk hp hres).symm x) = x.coeff 0 := by
  rw [← coeff_zero_tensorRamifiedEquiv (π := π) hk hp hres, AlgEquiv.apply_symm_apply]

/-- `tensorRamifiedEquiv` is the only `O`-algebra map `O ⊗[O₀] W(k) → W_π(k)` which carries the
reduction to the zeroth Witt coordinate. -/
theorem eq_tensorRamifiedEquiv {g : O ⊗[O₀] 𝕎 k →ₐ[O] RamifiedWittVector π k}
    (hg : ∀ t, (g t).coeff 0 = tensorReduction hk t) :
    g = (tensorRamifiedEquiv hk hp hres).toAlgHom := by
  have h := isStrictLift_tensorReduction hk hp hres (Fact.out : maximalIdeal O = Ideal.span {π})
  have h' : (h.wittEquiv : RamifiedWittVector π k →ₐ[O] O ⊗[O₀] 𝕎 k).comp g = AlgHom.id O _ :=
    (h.eq_algEquiv h fun t ↦ by simp [hg]).trans (h.eq_algEquiv h fun _ ↦ rfl).symm
  exact DFunLike.ext _ _ fun t ↦ (AlgEquiv.eq_symm_apply _).2 (DFunLike.congr_fun h' t)

/-- The comparison carries `1 ⊗ [a]` to the Teichmüller representative of `a`. -/
@[simp]
theorem tensorRamifiedEquiv_one_tmul_teichmuller (a : k) :
    tensorRamifiedEquiv (π := π) hk hp hres (1 ⊗ₜ teichmuller p a) =
      RamifiedWittVector.teichmuller a := by
  rw [← AlgEquiv.eq_symm_apply, tensorRamifiedEquiv_symm, wittEquiv_tensorReduction_teichmuller]

/-- The inverse of the comparison carries the Teichmüller representative of `a` to `1 ⊗ [a]`. -/
@[simp]
theorem tensorRamifiedEquiv_symm_teichmuller (a : k) :
    (tensorRamifiedEquiv (π := π) hk hp hres).symm (RamifiedWittVector.teichmuller a) =
      1 ⊗ₜ teichmuller p a := by
  rw [AlgEquiv.symm_apply_eq, tensorRamifiedEquiv_one_tmul_teichmuller]

/-- **Frobenius in the comparison.** If the residue field of `O₀` has `q = p ^ f` elements, then the
comparison carries `id ⊗ φ ^ f` to the Frobenius of `W_π(k)`, where `φ` is the Frobenius of
`W(k)`. -/
@[simp]
theorem tensorRamifiedEquiv_tensorFrobenius {f : ℕ}
    (hf : Nat.card (ResidueField O₀) = p ^ f) (t : O ⊗[O₀] 𝕎 k) :
    tensorRamifiedEquiv (π := π) hk hp hres (tensorFrobenius k O hp hf t) =
      RamifiedWittVector.frobenius (tensorRamifiedEquiv hk hp hres t) := by
  have h := isStrictLift_tensorReduction hk hp hres (Fact.out : maximalIdeal O = Ideal.span {π})
  rw [tensorRamifiedEquiv, AlgEquiv.symm_apply_eq]
  refine .trans ?_ (h.wittEquiv_frobenius
    (σ := (tensorFrobenius k O hp hf : O ⊗[O₀] 𝕎 k →ₐ[O] O ⊗[O₀] 𝕎 k))
    (tensorReduction_tensorFrobenius hk hp hres hf) _).symm
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.coe_toAlgHom]

end Tensor

end TauCeti.WittVector
