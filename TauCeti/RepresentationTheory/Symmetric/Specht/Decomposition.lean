/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsAlgebraHom
public import TauCeti.RepresentationTheory.OfModule
public import TauCeti.RepresentationTheory.QuasiIdempotent
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
public import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Character
public import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.LinearMap.ScalarTower
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RepresentationTheory.RestrictScalars
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# The Young-symmetrizer decomposition of a representation of the symmetric group

Let `k` be a commutative `ℚ`-algebra and `M` a representation of the symmetric group `S_d`
on any `k`-module. For each partition `μ` of `d`, let `c_μ ∈ k[S_d]` be the Young
symmetrizer of the row-superstandard tableau of `μ` (`Nat.Partition.youngSymmetrizer`). This file
proves that `M` decomposes along these elements as

`⨁_μ k[S_d] c_μ ⊗ c_μ M ≅ M`,   `a ⊗ w ↦ a · w`,

an isomorphism of representations of `S_d` acting on the left factors
(`Representation.youngSymmetrizerEquiv`). Over a field, the left ideal `k[S_d] c_μ` has dimension
`f^μ = dim S^μ` (`Nat.Partition.finrank_span_youngSymmetrizer`). Over any `k` as above, the
right factor `c_μ M` is the multiplicity space: the intertwining maps `k[S_d] c_μ → M` are
identified with `c_μ M` by evaluation at `c_μ` (`Representation.spanSingletonHomEquivRange`).
Applied to the tensor power `(kⁿ)^{⊗d}`, where
`c_μ (kⁿ)^{⊗d}` is the Weyl module of `μ`, this is the Schur-Weyl decomposition of
`TauCeti/RepresentationTheory/ClassicalGroups/WeylModule/Decomposition.lean`.

## The argument

We first prove bijectivity over `ℚ` using character theory, then restrict scalars on `M`.
No freeness or finiteness assumption on `M` is needed.

* **The dimension count for finite-dimensional `M`.** The relation `c_μ² = (d! / f^μ) c_μ` makes
  `c_μ` a scaled projection onto `c_μ M`, so `(d! / f^μ) dim (c_μ M) = tr (c_μ | M)`. Pairing
  `c_μ` with the class function `χ_M` is pairing the Specht character `χ^μ` with it, up to the
  factor `f^μ`, so `d! dim (c_μ M) = ∑_σ χ^μ(σ) χ_M(σ)`
  (`Representation.factorial_mul_finrank_range_asAlgebraHom_youngSymmetrizer`). Summing against
  the degrees and using column orthogonality `∑_μ f^μ χ^μ(σ) = d! [σ = 1]` gives
  `dim M = ∑_μ f^μ dim (c_μ M)`
  (`Representation.finrank_eq_sum_finrank_spechtModule_mul_finrank_range`).
* **The regular representation.** Write `D(M)` for the source of evaluation and `A = ℚ[S_d]`.
  The image `N` of `D(A) → A` is `S_d`-stable and contains every `c_μ A`, because
  `c_μ b = c_μ · ((f^μ / d!) c_μ b)`. Thus every `c_μ` kills `A / N`, so `dim (A / N) = 0`.
  Since `dim D(A) = dim A`, evaluation on `A` is bijective.
* **An inverse over `ℚ`.** Let `z ∈ D(A)` be the preimage of `1`. For `m ∈ M`, the map
  `E_m : D(A) → D(M)` sending `a ⊗ b` to `a ⊗ b m` takes `z` to a preimage of `m`. Conversely,
  for `a ∈ A c_μ`, both `E_{a c_μ} z` and `a ⊗ c_μ` evaluate to `a c_μ` in `A`, so they agree.
  Thus `E_{a c_μ m} z = E_m (E_{a c_μ} z) = a ⊗ c_μ m`, which proves the other inverse law.
* **Passing to `k`.** On the same `M` viewed over `ℚ`, each `c_μ` has the same action. Extending
  coefficients in the left ideals gives a `ℚ`-linear map `D_ℚ(M) → D_k(M)` commuting with
  evaluation. It is onto: expand the left factor in translates `g c_μ` and move each coefficient
  to the right tensor factor. Its composite with evaluation over `k` is bijective, so evaluation
  over `k` is bijective too.

## Representations with a Specht character

Here `k` is a field of characteristic zero. When a finite-dimensional `M` has a single Specht
character `χ^μ`, row orthogonality (`TauCeti.sum_perm_spechtChar_mul_spechtChar`) makes `c_μ M`
a line and kills `c_ν M` for every other partition `ν`. In any dimension, for any nonzero
`w ∈ c_μ M`, the intertwining map
`k[S_d] c_μ → M`, `r c_μ ↦ r w`, is injective: `c_μ` acts on `w` as the unit `d! / f^μ`, so
`r w` is a unit multiple of `(r c_μ) · w`, the image of `r c_μ ⊗ w` under evaluation on `M`.
It is bijective as soon as `M` has dimension `f^μ`, as it does when its character is `χ^μ`.
Over `ℂ` this identifies the ideal
`ℂ[S_d] c_μ` with the complex Specht module `TauCeti.spechtModuleℂ μ`, the form in which the
Schur-Weyl decomposition is stated in
`TauCeti/RepresentationTheory/ClassicalGroups/WeylModule/Decomposition.lean`.

## Main definitions

* `Representation.youngSymmetrizerEval`: the evaluation map `⨁_μ k[S_d] c_μ ⊗ c_μ M → M`.
* `Representation.youngSymmetrizerEquiv`: the evaluation map as an equivalence of representations
  of `S_d`.
* `Representation.spanYoungSymmetrizerEquivOfFinrankEq`: a representation `M` of dimension `f^μ`
  on which `c_μ` is nonzero is `k[S_d] c_μ`, via a given nonzero vector of `c_μ M`.
* `Nat.Partition.spechtModuleℂYoungSymmetrizerVector`: a chosen nonzero vector of `c_μ S^μ_ℂ`.
* `Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ`: the complex Specht module is
  `ℂ[S_d] c_μ`, via that vector.

## Main results

* `Representation.factorial_mul_finrank_range_asAlgebraHom_youngSymmetrizer`: in finite dimension,
  `d! dim (c_μ M) = ∑_σ χ^μ(σ) χ_M(σ)`, so `dim (c_μ M)` is the multiplicity of `χ^μ` in `χ_M`.
* `Representation.finrank_eq_sum_finrank_spechtModule_mul_finrank_range`:
  `dim M = ∑_μ f^μ dim (c_μ M)` in finite dimension.
* `Representation.youngSymmetrizerEval_surjective` and
  `Representation.youngSymmetrizerEval_bijective`: the Young-symmetrizer images generate `M`, and
  the evaluation map is an isomorphism.
* `Representation.finrank_range_asAlgebraHom_youngSymmetrizer_of_character_eq`: if `M` is
  finite-dimensional with character `χ^μ`, then `dim (c_ν M)` is `1` for `ν = μ` and `0` otherwise.
* `Representation.exists_ne_zero_range_asAlgebraHom_youngSymmetrizer_of_character_eq` and
  `Representation.finrank_eq_finrank_spechtModule_of_character_eq`: such an `M` has a nonzero vector
  in `c_μ M` and dimension `f^μ`.
* `Representation.spanSingletonHomEquivRange_youngSymmetrizer_symm_apply_injective` and
  `Representation.spanSingletonHomEquivRange_youngSymmetrizer_symm_apply_bijective_of_finrank_eq`:
  the intertwining map `k[S_d] c_μ → M` attached to a nonzero vector of `c_μ M` is injective, and
  bijective when `M` has dimension `f^μ`.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 4 (Young
  symmetrizers) and Lecture 6, §6.1 (the decomposition of a tensor power under `S_d × GL(V)`).
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Chapter I, Section 7.
-/

public section

open Module
open scoped DirectSum TensorProduct

namespace Representation

open TauCeti

section Dimension

variable {k : Type*} [Field k] [CharZero k] {d : ℕ} {M : Type*}
variable [AddCommGroup M] [Module k M] (ρ : Representation k (Equiv.Perm (Fin d)) M)

/-- **The dimension of the image of a Young symmetrizer.** For a partition `μ` of `d` and a
finite-dimensional representation `M` of `S_d`, `d! · dim (c_μ M) = ∑_σ χ^μ(σ) χ_M(σ)`: the
dimension of `c_μ M` is the multiplicity of the Specht character `χ^μ` in the character of `M`. -/
theorem factorial_mul_finrank_range_asAlgebraHom_youngSymmetrizer [FiniteDimensional k M]
    (μ : d.Partition) :
    (d.factorial : k) * finrank k (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) =
      ∑ σ, (spechtChar μ σ : k) * ρ.character σ := by
  have hd : ((YoungDiagram.ofPartition μ).card.factorial : k) = d.factorial := by
    rw [YoungDiagram.card_ofPartition]
  rw [Nat.Partition.youngSymmetrizer_def, asAlgebraHom_domCongr, ← hd,
    factorial_mul_finrank_range_asAlgebraHom_youngSymmetrizerOver]
  -- reindex the sum from the labels of the diagram to `Fin d`
  refine Fintype.sum_equiv (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom.toEquiv _ _
    fun τ => ?_
  have hτ : (finCongr (YoungDiagram.card_ofPartition μ).symm).permCongr
      ((finCongr (YoungDiagram.card_ofPartition μ)).permCongr τ) = τ := by
    ext i
    simp
  rw [← map_intCast (algebraMap ℚ k), spechtChar_cast, character_spechtModule_apply,
    ← Algebra.smul_def]
  simp [character, hτ]

/-- **The dimension count.** A finite-dimensional representation `M` of `S_d` has dimension
`∑_μ f^μ dim (c_μ M)`, the sum over the partitions `μ` of `d` of the dimension of the Specht module
`S^μ` times the dimension of the image of its Young symmetrizer. -/
theorem finrank_eq_sum_finrank_spechtModule_mul_finrank_range [FiniteDimensional k M] :
    finrank k M = ∑ μ : d.Partition, finrank ℚ (spechtModule (R := ℚ) μ) *
      finrank k (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) := by
  have hd : (d.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  apply Nat.cast_injective (R := k)
  refine mul_left_cancel₀ hd ?_
  push_cast
  simp_rw [Finset.mul_sum, mul_left_comm (d.factorial : k),
    factorial_mul_finrank_range_asAlgebraHom_youngSymmetrizer, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  -- column orthogonality leaves only the identity permutation
  have h (σ : Equiv.Perm (Fin d)) := congrArg (Int.cast : ℤ → k)
    (sum_finrank_spechtModule_mul_spechtChar (R := ℚ) σ)
  push_cast at h
  simp_rw [h, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, char_one]

/-- The source of the evaluation map has the dimension of `M`, by the dimension count. -/
private theorem finrank_directSum_span_youngSymmetrizer_tensorProduct_range
    [FiniteDimensional k M] :
    finrank k (⨁ μ : d.Partition,
      (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d)))) ⊗[k]
        LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) = finrank k M := by
  rw [Module.finrank_directSum, ρ.finrank_eq_sum_finrank_spechtModule_mul_finrank_range]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Module.finrank_tensorProduct, Nat.Partition.finrank_span_youngSymmetrizer]

end Dimension

section Evaluation

variable {k : Type*} [CommSemiring k] [Algebra ℚ k] {d : ℕ} {M : Type*}
variable [AddCommMonoid M] [Module k M] (ρ : Representation k (Equiv.Perm (Fin d)) M)

/-- **The Young-symmetrizer evaluation map** `⨁_μ k[S_d] c_μ ⊗ c_μ M → M`, sending `a ⊗ w` in the
summand of `μ` to `a · w`. It is an isomorphism
(`Representation.youngSymmetrizerEval_bijective`). -/
noncomputable def youngSymmetrizerEval :
    (⨁ μ : d.Partition,
      (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d)))) ⊗[k]
        LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) →ₗ[k] M :=
  DirectSum.toModule k d.Partition M fun μ => TensorProduct.lift
    (ρ.asAlgebraHom.toLinearMap.compl₁₂
      ((Ideal.span {μ.youngSymmetrizer k}).subtype.restrictScalars k)
      (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))).subtype)

/-- The evaluation map sends `a ⊗ w` in the summand of `μ` to `a · w`. -/
@[simp]
theorem youngSymmetrizerEval_lof_tmul (μ : d.Partition)
    (a : (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d)))))
    (w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) :
    ρ.youngSymmetrizerEval (DirectSum.lof k d.Partition _ μ (a ⊗ₜ w)) =
      ρ.asAlgebraHom (a : MonoidAlgebra k (Equiv.Perm (Fin d))) w := by
  simp [youngSymmetrizerEval]

/-- The image of the Young symmetrizer `c_μ` lies in the image of the evaluation map. -/
private theorem asAlgebraHom_youngSymmetrizer_mem_range_youngSymmetrizerEval (μ : d.Partition)
    (m : M) :
    ρ.asAlgebraHom (μ.youngSymmetrizer k) m ∈ LinearMap.range ρ.youngSymmetrizerEval := by
  refine (Submodule.smul_mem_iff_of_isUnit _
    (μ.isUnit_algebraMap_factorial_div_finrank_spechtModule k)).mp ?_
  refine ⟨DirectSum.lof k d.Partition _ μ
    (spanSingletonGenerator (μ.youngSymmetrizer k) ⊗ₜ ⟨_, LinearMap.mem_range_self _ m⟩), ?_⟩
  rw [youngSymmetrizerEval_lof_tmul, coe_spanSingletonGenerator, ← mul_apply_eq_comp,
    ← map_mul, μ.youngSymmetrizer_mul_self k, map_smul, LinearMap.smul_apply]

/-- **The evaluation map is `S_d`-equivariant**, for the action of `S_d` on the left factors
`k[S_d] c_μ` by left multiplication. -/
theorem youngSymmetrizerEval_comp (σ : Equiv.Perm (Fin d)) :
    ρ.youngSymmetrizerEval ∘ₗ (Representation.directSum fun μ : d.Partition =>
      (ofModule' (k := k) (G := Equiv.Perm (Fin d))
        (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d))))).tprod
      (trivial k (Equiv.Perm (Fin d)) (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k)))))
        σ = ρ σ ∘ₗ ρ.youngSymmetrizerEval := by
  refine DirectSum.linearMap_ext k fun μ => TensorProduct.ext' fun a w => ?_
  simp [TauCeti.Representation.ofModule'_apply, smul_eq_mul, map_mul]

/-- Evaluation on the rational regular representation is bijective by the dimension count. -/
private theorem youngSymmetrizerEval_leftRegular_bijective :
    Function.Bijective (leftRegular ℚ (Equiv.Perm (Fin d))).youngSymmetrizerEval := by
  let σ := leftRegular ℚ (Equiv.Perm (Fin d))
  set N := LinearMap.range σ.youngSymmetrizerEval
  have hN : ∀ g, N ≤ N.comap (σ g) := fun g =>
    LinearMap.range_le_comap_range_of_comp_eq (σ.youngSymmetrizerEval_comp g).symm
  -- every Young symmetrizer kills the quotient by the image, which therefore has dimension zero
  have hzero : finrank ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin d)) ⧸ N) = 0 := by
    rw [(σ.quotient N hN).finrank_eq_sum_finrank_spechtModule_mul_finrank_range]
    refine Finset.sum_eq_zero fun μ _ => ?_
    suffices h : (σ.quotient N hN).asAlgebraHom (μ.youngSymmetrizer ℚ) = 0 by
      rw [h, LinearMap.range_zero, finrank_bot, mul_zero]
    refine LinearMap.ext fun q => ?_
    obtain ⟨m, rfl⟩ := N.mkQ_surjective q
    rw [Submodule.mkQ_apply, asAlgebraHom_quotient_mk, LinearMap.zero_apply,
      Submodule.Quotient.mk_eq_zero]
    exact σ.asAlgebraHom_youngSymmetrizer_mem_range_youngSymmetrizerEval μ m
  have hfin := N.finrank_quotient_add_finrank
  rw [hzero, zero_add] at hfin
  have hsurj : Function.Surjective σ.youngSymmetrizerEval :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hfin)
  exact OrzechProperty.bijective_of_surjective_of_finrank_le σ.youngSymmetrizerEval hsurj
    σ.finrank_directSum_span_youngSymmetrizer_tensorProduct_range.le

section Transfer

variable {R V : Type*} [CommSemiring R] [Algebra ℚ R] [AddCommMonoid V] [Module R V]
  (σ : Representation R (Equiv.Perm (Fin d)) V)

/-- The action of `c_μ A` on `V` takes values in `c_μ V`, for `A = R[S_d]`. -/
private noncomputable def youngSymmetrizerRangeAction (μ : d.Partition) :
    LinearMap.range ((leftRegular R (Equiv.Perm (Fin d))).asAlgebraHom (μ.youngSymmetrizer R)) →ₗ[R]
      V →ₗ[R] LinearMap.range (σ.asAlgebraHom (μ.youngSymmetrizer R)) :=
  (σ.asAlgebraHom.toLinearMap.domRestrict _).codRestrict₂
    (LinearMap.range (σ.asAlgebraHom (μ.youngSymmetrizer R))).subtype
    (Submodule.subtype_injective _) fun b v => by
      rw [Submodule.range_subtype, LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply]
      obtain ⟨r, hr⟩ := b.property
      refine ⟨σ.asAlgebraHom r v, ?_⟩
      rw [← hr, asAlgebraHom_ofMulAction_smul_eq_mul, map_mul, mul_apply_eq_comp]

private theorem coe_youngSymmetrizerRangeAction (μ : d.Partition)
    (b : LinearMap.range ((leftRegular R (Equiv.Perm (Fin d))).asAlgebraHom (μ.youngSymmetrizer R)))
    (v : V) :
    (σ.youngSymmetrizerRangeAction μ b v : V) = σ.asAlgebraHom b v := by
  rw [← Submodule.subtype_apply, youngSymmetrizerRangeAction, LinearMap.codRestrict₂_apply,
    LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply]

/-- From the regular representation to `V`, send `a ⊗ b` to the map `v ↦ a ⊗ b v`. -/
private noncomputable def youngSymmetrizerTransfer :
    (⨁ μ : d.Partition,
      (Ideal.span {μ.youngSymmetrizer R} : Ideal (MonoidAlgebra R (Equiv.Perm (Fin d)))) ⊗[R]
        LinearMap.range ((leftRegular R (Equiv.Perm (Fin d))).asAlgebraHom
          (μ.youngSymmetrizer R))) →ₗ[R]
      V →ₗ[R] ⨁ μ : d.Partition,
        (Ideal.span {μ.youngSymmetrizer R} : Ideal (MonoidAlgebra R (Equiv.Perm (Fin d)))) ⊗[R]
          LinearMap.range (σ.asAlgebraHom (μ.youngSymmetrizer R)) :=
  DirectSum.toModule R d.Partition _ fun μ =>
    (TensorProduct.lTensorHomToHomLTensor (.id R) V _ _ ∘ₗ
      (σ.youngSymmetrizerRangeAction μ).lTensor _).compr₂
        (DirectSum.lof R d.Partition (fun ν =>
          (Ideal.span {ν.youngSymmetrizer R} : Ideal (MonoidAlgebra R (Equiv.Perm (Fin d)))) ⊗[R]
            LinearMap.range (σ.asAlgebraHom (ν.youngSymmetrizer R))) μ)

private theorem youngSymmetrizerTransfer_lof_tmul (μ : d.Partition)
    (a : (Ideal.span {μ.youngSymmetrizer R} : Ideal (MonoidAlgebra R (Equiv.Perm (Fin d)))))
    (b : LinearMap.range ((leftRegular R (Equiv.Perm (Fin d))).asAlgebraHom (μ.youngSymmetrizer R)))
    (v : V) :
    σ.youngSymmetrizerTransfer (DirectSum.lof R d.Partition _ μ (a ⊗ₜ b)) v =
      DirectSum.lof R d.Partition _ μ (a ⊗ₜ σ.youngSymmetrizerRangeAction μ b v) := by
  simp [youngSymmetrizerTransfer]

/-- Transferring along `x v` factors through right multiplication by `x` in the regular module. -/
private theorem youngSymmetrizerTransfer_asAlgebraHom (z)
    (x : MonoidAlgebra R (Equiv.Perm (Fin d))) (v : V) :
    σ.youngSymmetrizerTransfer z (σ.asAlgebraHom x v) =
      σ.youngSymmetrizerTransfer ((leftRegular R (Equiv.Perm (Fin d))).youngSymmetrizerTransfer
        z x) v := by
  suffices h : σ.youngSymmetrizerTransfer.flip (σ.asAlgebraHom x v) =
      σ.youngSymmetrizerTransfer.flip v ∘ₗ
        (leftRegular R (Equiv.Perm (Fin d))).youngSymmetrizerTransfer.flip x from
    LinearMap.congr_fun h z
  refine DirectSum.linearMap_ext R fun μ => TensorProduct.ext' fun a b => ?_
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, youngSymmetrizerTransfer_lof_tmul]
  congr 2
  exact Subtype.ext (by simp [coe_youngSymmetrizerRangeAction, leftRegular])

end Transfer

/-- Evaluation commutes with transfer along the map `b ↦ b m` from the regular representation. -/
private theorem youngSymmetrizerEval_transfer (z) (m : M) :
    ρ.youngSymmetrizerEval (ρ.youngSymmetrizerTransfer z m) =
      ρ.asAlgebraHom ((leftRegular k (Equiv.Perm (Fin d))).youngSymmetrizerEval z) m := by
  suffices h : ρ.youngSymmetrizerEval ∘ₗ ρ.youngSymmetrizerTransfer.flip m =
      ρ.asAlgebraHom.toLinearMap.flip m ∘ₗ
        (leftRegular k (Equiv.Perm (Fin d))).youngSymmetrizerEval from
    LinearMap.congr_fun h z
  refine DirectSum.linearMap_ext k fun μ => TensorProduct.ext' fun a b => ?_
  simp [youngSymmetrizerTransfer_lof_tmul, coe_youngSymmetrizerRangeAction, leftRegular]

/-- Transfer the regular inverse to any rational representation, even in infinite dimension. -/
private theorem youngSymmetrizerEval_rat_bijective {V : Type*} [AddCommMonoid V] [Module ℚ V]
    (ρ : Representation ℚ (Equiv.Perm (Fin d)) V) :
    Function.Bijective ρ.youngSymmetrizerEval := by
  let σ := leftRegular ℚ (Equiv.Perm (Fin d))
  have hσ : Function.Bijective σ.youngSymmetrizerEval := youngSymmetrizerEval_leftRegular_bijective
  obtain ⟨z, hz⟩ := hσ.2 1
  -- Transfer the preimage of `1` to obtain a two-sided inverse.
  refine ⟨?_, fun m => ⟨ρ.youngSymmetrizerTransfer z m, ?_⟩⟩
  · suffices h : ρ.youngSymmetrizerTransfer z ∘ₗ ρ.youngSymmetrizerEval = LinearMap.id from
      Function.LeftInverse.injective (g := ρ.youngSymmetrizerTransfer z) (LinearMap.congr_fun h)
    refine DirectSum.linearMap_ext ℚ fun μ => TensorProduct.ext' fun a w => ?_
    obtain ⟨_, m, rfl⟩ := w
    let c : LinearMap.range (σ.asAlgebraHom (μ.youngSymmetrizer ℚ)) :=
      ⟨μ.youngSymmetrizer ℚ, 1, by simp [σ, leftRegular]⟩
    -- In the regular representation, the preimage of `a c_μ` is `a ⊗ c_μ`.
    have hac : σ.youngSymmetrizerTransfer z
        ((a : MonoidAlgebra ℚ (Equiv.Perm (Fin d))) * μ.youngSymmetrizer ℚ) =
        DirectSum.lof ℚ d.Partition _ μ (a ⊗ₜ c) := by
      apply hσ.1
      rw [youngSymmetrizerEval_transfer, hz, map_one, one_apply_eq_self,
        youngSymmetrizerEval_lof_tmul]
      exact (asAlgebraHom_ofMulAction_smul_eq_mul _ _).symm
    simp only [LinearMap.comp_apply, LinearMap.id_apply, youngSymmetrizerEval_lof_tmul]
    rw [← mul_apply_eq_comp, ← map_mul, youngSymmetrizerTransfer_asAlgebraHom, hac,
      youngSymmetrizerTransfer_lof_tmul]
    congr 2
    exact Subtype.ext (by simp [coe_youngSymmetrizerRangeAction, c])
  · rw [youngSymmetrizerEval_transfer, hz, map_one, one_apply_eq_self]

open scoped MonoidAlgebra

/-- Extending rational coefficients acts on `M` just as restricting the representation does. -/
private theorem asAlgebraHom_restrictScalars_rat [Module ℚ M] [IsScalarTower ℚ k M]
    (a : ℚ[Equiv.Perm (Fin d)]) :
    (ρ.restrictScalars ℚ).asAlgebraHom a =
      (ρ.asAlgebraHom (MonoidAlgebra.mapAlgHom _ (Algebra.ofId ℚ k) a)).restrictScalars ℚ := by
  refine LinearMap.ext fun m => ?_
  simp only [LinearMap.restrictScalars_apply, asAlgebraHom_eq_sum, LinearMap.sum_apply,
    LinearMap.smul_apply, MonoidAlgebra.coeff_mapAlgHom, Algebra.ofId_apply, algebraMap_smul,
    restrictScalars_apply]

/-- To generate a summand additively, it suffices to use translates of `c_μ` on the left:
the tensor relation moves every coefficient to the right. -/
private theorem eq_top_of_youngSymmetrizer_tmul_mem (μ : d.Partition)
    {P : Submodule ℚ ((Ideal.span {μ.youngSymmetrizer k} : Ideal k[Equiv.Perm (Fin d)]) ⊗[k] M)}
    (h : ∀ (g : Equiv.Perm (Fin d)) (m : M),
      (MonoidAlgebra.of k _ g • spanSingletonGenerator (μ.youngSymmetrizer k)) ⊗ₜ[k] m ∈ P) :
    P = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun t => ?_
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => exact add_mem hs ht
  | tmul a m =>
    obtain ⟨x, rfl⟩ := exists_smul_spanSingletonGenerator a
    induction x using MonoidAlgebra.induction_on generalizing m with
    | of g => exact h g m
    | add x y hx hy =>
      rw [add_smul, TensorProduct.add_tmul]
      exact add_mem (hx m) (hy m)
    | smul r x hx =>
      rw [smul_assoc, TensorProduct.smul_tmul]
      exact hx _

/-- **The Young-symmetrizer evaluation map is bijective**: every representation `M` of `S_d`
over a commutative `ℚ`-algebra `k` is `⨁_μ k[S_d] c_μ ⊗[k] c_μ M`. -/
theorem youngSymmetrizerEval_bijective : Function.Bijective ρ.youngSymmetrizerEval := by
  let : Module ℚ M := Module.compHom M (algebraMap ℚ k)
  have : IsScalarTower ℚ k M := IsScalarTower.of_compHom ℚ k M
  let φ := MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin d)) (Algebra.ofId ℚ k)
  have hc (μ : d.Partition) : φ (μ.youngSymmetrizer ℚ) = μ.youngSymmetrizer k := by
    ext g
    simp [φ, Nat.Partition.youngSymmetrizer_def]
  -- Extend the left ideal's coefficients and identify the two images inside the same `M`.
  let i (μ : d.Partition) := φ.toLinearMap.restrictOfTower
    (N := Ideal.span {μ.youngSymmetrizer ℚ}) (N' := Ideal.span {μ.youngSymmetrizer k})
    fun _ ha => by
      rw [← hc]
      exact Ideal.mem_comap.mp (Ideal.span_singleton_le_comap_span_singleton φ _ ha)
  have hi (μ : d.Partition) (a) : (i μ a : k[Equiv.Perm (Fin d)]) = φ a := by simp [i]
  have hr (μ : d.Partition) : LinearMap.range ((ρ.restrictScalars ℚ).asAlgebraHom
      (μ.youngSymmetrizer ℚ)) =
      (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))).restrictScalars ℚ := by
    rw [← hc, asAlgebraHom_restrictScalars_rat, LinearMap.range_restrictScalars]
  let e (μ : d.Partition) : LinearMap.range ((ρ.restrictScalars ℚ).asAlgebraHom
      (μ.youngSymmetrizer ℚ)) ≃ₗ[ℚ] LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k)) :=
    LinearEquiv.ofEq _ _ (hr μ)
  have he (μ : d.Partition) (w) : (e μ w : M) = w := LinearEquiv.coe_ofEq_apply (hr μ) w
  let f (μ : d.Partition) := TensorProduct.mapOfCompatibleSMul k ℚ ℚ _ _ ∘ₗ
    TensorProduct.map (i μ) (e μ).toLinearMap
  have hf (μ : d.Partition) (a) (w) : f μ (a ⊗ₜ w) = i μ a ⊗ₜ[k] e μ w := by simp [f]
  have hsurj : Function.Surjective (DirectSum.lmap f) := by
    refine (DirectSum.lmap_surjective _).mpr fun μ => LinearMap.range_eq_top.mp ?_
    refine eq_top_of_youngSymmetrizer_tmul_mem μ fun g w => ?_
    obtain ⟨w, rfl⟩ := (e μ).surjective w
    refine ⟨(MonoidAlgebra.of ℚ _ g • spanSingletonGenerator (μ.youngSymmetrizer ℚ)) ⊗ₜ w, ?_⟩
    rw [hf]
    congr 1
    apply Subtype.ext
    simp only [hi, Submodule.coe_smul, smul_eq_mul, coe_spanSingletonGenerator, map_mul, hc]
    simp [φ, MonoidAlgebra.of_apply]
  have hcomp : ρ.youngSymmetrizerEval.restrictScalars ℚ ∘ₗ DirectSum.lmap f =
      (ρ.restrictScalars ℚ).youngSymmetrizerEval := by
    refine DirectSum.linearMap_ext ℚ fun μ => TensorProduct.ext' fun a w => ?_
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, DirectSum.lmap_lof, hf]
    rw [DirectSum.lof_eq_of ℚ, ← DirectSum.lof_eq_of k, youngSymmetrizerEval_lof_tmul,
      youngSymmetrizerEval_lof_tmul, hi, he]
    exact (LinearMap.congr_fun (ρ.asAlgebraHom_restrictScalars_rat a) w).symm
  have hb := (ρ.restrictScalars ℚ).youngSymmetrizerEval_rat_bijective
  rw [← hcomp, LinearMap.coe_comp, LinearMap.coe_restrictScalars] at hb
  exact ⟨hb.1.of_comp_right hsurj, hb.2.of_comp⟩

/-- **The images of the Young symmetrizers generate.** Every vector of a representation `M` of
`S_d` is a sum of vectors `a · w` with `a ∈ k[S_d] c_μ` and `w ∈ c_μ M`. -/
theorem youngSymmetrizerEval_surjective : Function.Surjective ρ.youngSymmetrizerEval :=
  ρ.youngSymmetrizerEval_bijective.2

/-- **The Young-symmetrizer decomposition of a representation of `S_d`**: the evaluation map as an
equivalence `⨁_μ k[S_d] c_μ ⊗ c_μ M ≅ M` of representations of `S_d`, which acts on the source by
left multiplication on the factors `k[S_d] c_μ` and trivially on the multiplicity spaces
`c_μ M`. -/
noncomputable def youngSymmetrizerEquiv :
    (Representation.directSum fun μ : d.Partition =>
      (ofModule' (k := k) (G := Equiv.Perm (Fin d))
        (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d))))).tprod
      (trivial k (Equiv.Perm (Fin d))
        (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))))).Equiv ρ :=
  .mk (LinearEquiv.ofBijective ρ.youngSymmetrizerEval ρ.youngSymmetrizerEval_bijective)
    ρ.youngSymmetrizerEval_comp

/-- The decomposition is the evaluation map. -/
@[simp]
theorem youngSymmetrizerEquiv_apply
    (x : ⨁ μ : d.Partition,
      (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d)))) ⊗[k]
        LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) :
    ρ.youngSymmetrizerEquiv x = ρ.youngSymmetrizerEval x :=
  (rfl)

end Evaluation

variable {k : Type*} [Field k] [CharZero k] {d : ℕ} {M : Type*}

section Intertwiner

variable [AddCommMonoid M] [Module k M] (ρ : Representation k (Equiv.Perm (Fin d)) M)

/-- **The intertwining map `k[S_d] c_μ → M` attached to a nonzero vector of `c_μ M` is
injective.** It sends `r c_μ` to `r w` (`Representation.spanSingletonHomEquivRange`). Since
`c_μ` acts on `w` as the unit `κ`, this is a unit multiple of the image of `r c_μ ⊗ w` under
the injective evaluation map `Representation.youngSymmetrizerEval`. -/
theorem spanSingletonHomEquivRange_youngSymmetrizer_symm_apply_injective {μ : d.Partition} {κ : k}
    (hκ : IsUnit κ) (ha : μ.youngSymmetrizer k * μ.youngSymmetrizer k = κ • μ.youngSymmetrizer k)
    {w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))} (hw : w ≠ 0) :
    Function.Injective ((spanSingletonHomEquivRange ρ hκ ha).symm w) := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨r, rfl⟩ := exists_smul_spanSingletonGenerator x
  -- `(r c_μ) · w = κ • (r · w)`, and `r · w = 0` is the image of `r c_μ`
  have hfx : ρ.asAlgebraHom r w = 0 := by
    rw [← spanSingletonHomEquivRange_symm_apply_smul_generator]
    exact hx
  have hcw : ρ.asAlgebraHom (μ.youngSymmetrizer k) w = κ • (w : M) := by
    obtain ⟨m, hm⟩ := w.property
    rw [← hm, ← mul_apply_eq_comp, ← map_mul, ha, map_smul, LinearMap.smul_apply]
  -- so the evaluation of `r c_μ ⊗ w` vanishes, and evaluation is injective
  have heval : ρ.youngSymmetrizerEval (DirectSum.lof k d.Partition _ μ
      ((r • spanSingletonGenerator (μ.youngSymmetrizer k)) ⊗ₜ w)) = 0 := by
    rw [youngSymmetrizerEval_lof_tmul, Submodule.coe_smul, smul_eq_mul,
      coe_spanSingletonGenerator, map_mul, mul_apply_eq_comp, hcw, map_smul, hfx, smul_zero]
  rw [← map_zero ρ.youngSymmetrizerEval, DirectSum.lof_eq_of, ← map_zero (DirectSum.of _ μ)]
    at heval
  by_contra hr
  exact tmul_ne_zero hr hw (DirectSum.of_injective μ (ρ.youngSymmetrizerEval_bijective.1 heval))

end Intertwiner

/-! ### Representations with the character of a Specht module -/

variable [AddCommGroup M] [Module k M] (ρ : Representation k (Equiv.Perm (Fin d)) M)

/-- **The images of the Young symmetrizers on a representation with a Specht character.** If `M`
has the character `χ^μ` of the Specht module `S^μ`, then `c_ν M` is a line for `ν = μ` and is zero
for every other partition `ν`. -/
theorem finrank_range_asAlgebraHom_youngSymmetrizer_of_character_eq [FiniteDimensional k M]
    {μ : d.Partition} (h : ∀ σ, ρ.character σ = spechtChar μ σ) (ν : d.Partition) :
    finrank k (LinearMap.range (ρ.asAlgebraHom (ν.youngSymmetrizer k))) =
      if ν = μ then 1 else 0 := by
  apply Nat.cast_injective (R := k)
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr d.factorial_ne_zero : (d.factorial : k) ≠ 0) ?_
  have horth := congrArg (Int.cast : ℤ → k) (sum_perm_spechtChar_mul_spechtChar ν μ)
  push_cast at horth
  simp_rw [ρ.factorial_mul_finrank_range_asAlgebraHom_youngSymmetrizer ν, h, horth]
  split_ifs <;> simp

/-- **A representation with a Specht character has a nonzero Young-symmetrizer vector.** If `M` has
the character `χ^μ`, then the line `c_μ M` has a nonzero vector. -/
theorem exists_ne_zero_range_asAlgebraHom_youngSymmetrizer_of_character_eq [FiniteDimensional k M]
    {μ : d.Partition} (h : ∀ σ, ρ.character σ = spechtChar μ σ) :
    ∃ w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k)), w ≠ 0 := by
  have hμ := ρ.finrank_range_asAlgebraHom_youngSymmetrizer_of_character_eq h μ
  simp only [ite_true] at hμ
  exact Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hμ]; exact Nat.one_pos)

/-- A representation with the character `χ^μ` has the dimension `f^μ` of the Specht module. -/
theorem finrank_eq_finrank_spechtModule_of_character_eq [FiniteDimensional k M] {μ : d.Partition}
    (h : ∀ σ, ρ.character σ = spechtChar μ σ) :
    finrank k M = finrank ℚ (spechtModule (R := ℚ) μ) := by
  have h1 := h 1
  rw [char_one, spechtChar_one] at h1
  exact_mod_cast h1

/-- **The intertwining map `k[S_d] c_μ → M` attached to a nonzero vector of `c_μ M` is bijective
when `M` has dimension `f^μ`.** If `M` has the dimension `f^μ` of the Specht module, then for
every nonzero vector `w` of `c_μ M` the injective intertwining map `k[S_d] c_μ → M` attached to
`w` (`Representation.spanSingletonHomEquivRange_youngSymmetrizer_symm_apply_injective`) is
bijective, both sides having dimension `f^μ`. -/
theorem spanSingletonHomEquivRange_youngSymmetrizer_symm_apply_bijective_of_finrank_eq
    {μ : d.Partition}
    (hM : finrank k M = finrank ℚ (spechtModule (R := ℚ) μ)) {κ : k} (hκ : IsUnit κ)
    (ha : μ.youngSymmetrizer k * μ.youngSymmetrizer k = κ • μ.youngSymmetrizer k)
    {w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))} (hw : w ≠ 0) :
    Function.Bijective ((spanSingletonHomEquivRange ρ hκ ha).symm w) := by
  have : FiniteDimensional k M := .of_finrank_pos (hM ▸ finrank_spechtModule_pos μ)
  have hinj := ρ.spanSingletonHomEquivRange_youngSymmetrizer_symm_apply_injective hκ ha hw
  have hdim : finrank k (Ideal.span {μ.youngSymmetrizer k} :
      Ideal (MonoidAlgebra k (Equiv.Perm (Fin d)))) = finrank k M := by
    rw [Nat.Partition.finrank_span_youngSymmetrizer, hM]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- **A representation of dimension `f^μ` on which `c_μ` is nonzero is the left ideal
`k[S_d] c_μ`**, as an equivalence of representations of `S_d`, attached to a nonzero vector `w` of
`c_μ M`. It sends `r c_μ` to `r w`
(`Representation.spanYoungSymmetrizerEquivOfFinrankEq_apply_smul_generator`). A representation with
the character `χ^μ` has the dimension `f^μ`
(`Representation.finrank_eq_finrank_spechtModule_of_character_eq`) and a nonzero vector in `c_μ M`
(`Representation.exists_ne_zero_range_asAlgebraHom_youngSymmetrizer_of_character_eq`). -/
noncomputable def spanYoungSymmetrizerEquivOfFinrankEq
    {μ : d.Partition} (hM : finrank k M = finrank ℚ (spechtModule (R := ℚ) μ))
    (w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) (hw : w ≠ 0) :
    (ofModule' (k := k) (G := Equiv.Perm (Fin d))
      (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d))))).Equiv ρ :=
  ((spanSingletonHomEquivRange ρ (μ.isUnit_algebraMap_factorial_div_finrank_spechtModule k)
    (μ.youngSymmetrizer_mul_self k)).symm w).ofBijective
    (ρ.spanSingletonHomEquivRange_youngSymmetrizer_symm_apply_bijective_of_finrank_eq hM _ _ hw)

/-- The equivalence `Representation.spanYoungSymmetrizerEquivOfFinrankEq` sends `r c_μ` to
`r w`. -/
@[simp]
theorem spanYoungSymmetrizerEquivOfFinrankEq_apply_smul_generator
    {μ : d.Partition} (hM : finrank k M = finrank ℚ (spechtModule (R := ℚ) μ))
    (w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) (hw : w ≠ 0)
    (r : MonoidAlgebra k (Equiv.Perm (Fin d))) :
    ρ.spanYoungSymmetrizerEquivOfFinrankEq hM w hw
        (r • spanSingletonGenerator (μ.youngSymmetrizer k)) = ρ.asAlgebraHom r w :=
  spanSingletonHomEquivRange_symm_apply_smul_generator ρ _ _ w r

/-- The equivalence `Representation.spanYoungSymmetrizerEquivOfFinrankEq` sends `c_μ` to `w`. -/
@[simp]
theorem spanYoungSymmetrizerEquivOfFinrankEq_apply_generator
    {μ : d.Partition} (hM : finrank k M = finrank ℚ (spechtModule (R := ℚ) μ))
    (w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) (hw : w ≠ 0) :
    ρ.spanYoungSymmetrizerEquivOfFinrankEq hM w hw (spanSingletonGenerator (μ.youngSymmetrizer k)) =
      w :=
  spanSingletonHomEquivRange_symm_apply_generator ρ _ _ w

/-- The inverse of `Representation.spanYoungSymmetrizerEquivOfFinrankEq` sends `r w` to `r c_μ`. -/
theorem spanYoungSymmetrizerEquivOfFinrankEq_symm_apply_asAlgebraHom
    {μ : d.Partition} (hM : finrank k M = finrank ℚ (spechtModule (R := ℚ) μ))
    (w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) (hw : w ≠ 0)
    (r : MonoidAlgebra k (Equiv.Perm (Fin d))) :
    (ρ.spanYoungSymmetrizerEquivOfFinrankEq hM w hw).symm (ρ.asAlgebraHom r w) =
      r • spanSingletonGenerator (μ.youngSymmetrizer k) := by
  rw [← spanYoungSymmetrizerEquivOfFinrankEq_apply_smul_generator ρ hM w hw r,
    Equiv.symm_apply_apply]

/-- The inverse of `Representation.spanYoungSymmetrizerEquivOfFinrankEq` sends `w` to `c_μ`. -/
@[simp]
theorem spanYoungSymmetrizerEquivOfFinrankEq_symm_apply_self
    {μ : d.Partition} (hM : finrank k M = finrank ℚ (spechtModule (R := ℚ) μ))
    (w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) (hw : w ≠ 0) :
    (ρ.spanYoungSymmetrizerEquivOfFinrankEq hM w hw).symm w =
      spanSingletonGenerator (μ.youngSymmetrizer k) := by
  rw [← spanYoungSymmetrizerEquivOfFinrankEq_apply_generator ρ hM w hw, Equiv.symm_apply_apply]

end Representation

namespace Nat.Partition

open TauCeti

variable {d : ℕ}

/-- A nonzero vector of the line `c_μ S^μ_ℂ`, chosen once and for all. It is the image of `c_μ`
under `Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ`; any two choices differ by a nonzero
scalar. -/
noncomputable def spechtModuleℂYoungSymmetrizerVector (μ : d.Partition) :
    LinearMap.range (Representation.asAlgebraHom (spechtModuleℂ μ).ρ (μ.youngSymmetrizer ℂ)) :=
  (Representation.exists_ne_zero_range_asAlgebraHom_youngSymmetrizer_of_character_eq
    (spechtModuleℂ μ).ρ (character_spechtModuleℂ_intCast μ)).choose

/-- The chosen vector `Nat.Partition.spechtModuleℂYoungSymmetrizerVector` of `c_μ S^μ_ℂ` is
nonzero. -/
@[simp]
theorem spechtModuleℂYoungSymmetrizerVector_ne_zero (μ : d.Partition) :
    μ.spechtModuleℂYoungSymmetrizerVector ≠ 0 :=
  (Representation.exists_ne_zero_range_asAlgebraHom_youngSymmetrizer_of_character_eq
    (spechtModuleℂ μ).ρ (character_spechtModuleℂ_intCast μ)).choose_spec

/-- **The complex Specht module is the left ideal `ℂ[S_d] c_μ`**, as an equivalence of
representations of `S_d`. It sends `r c_μ` to `r w`, for the chosen nonzero vector
`w = Nat.Partition.spechtModuleℂYoungSymmetrizerVector μ` of the line `c_μ S^μ_ℂ`
(`Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ_apply_smul_generator`); any other choice
rescales the equivalence. -/
noncomputable def spanYoungSymmetrizerEquivSpechtModuleℂ (μ : d.Partition) :
    (Representation.ofModule' (k := ℂ) (G := Equiv.Perm (Fin d))
      (Ideal.span {μ.youngSymmetrizer ℂ} : Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin d))))).Equiv
      (spechtModuleℂ μ).ρ :=
  Representation.spanYoungSymmetrizerEquivOfFinrankEq (spechtModuleℂ μ).ρ
    (finrank_spechtModuleℂ μ) _ μ.spechtModuleℂYoungSymmetrizerVector_ne_zero

/-- The equivalence `Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ` sends `r c_μ` to `r w`,
for the chosen vector `w` of `c_μ S^μ_ℂ`. -/
@[simp]
theorem spanYoungSymmetrizerEquivSpechtModuleℂ_apply_smul_generator (μ : d.Partition)
    (r : MonoidAlgebra ℂ (Equiv.Perm (Fin d))) :
    μ.spanYoungSymmetrizerEquivSpechtModuleℂ (r • spanSingletonGenerator (μ.youngSymmetrizer ℂ)) =
      Representation.asAlgebraHom (spechtModuleℂ μ).ρ r μ.spechtModuleℂYoungSymmetrizerVector :=
  Representation.spanYoungSymmetrizerEquivOfFinrankEq_apply_smul_generator _ _ _ _ r

/-- The equivalence `Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ` sends `c_μ` to the
chosen vector `Nat.Partition.spechtModuleℂYoungSymmetrizerVector μ` of `c_μ S^μ_ℂ`. -/
@[simp]
theorem spanYoungSymmetrizerEquivSpechtModuleℂ_apply_generator (μ : d.Partition) :
    μ.spanYoungSymmetrizerEquivSpechtModuleℂ (spanSingletonGenerator (μ.youngSymmetrizer ℂ)) =
      μ.spechtModuleℂYoungSymmetrizerVector :=
  Representation.spanYoungSymmetrizerEquivOfFinrankEq_apply_generator _ _ _ _

/-- The inverse of `Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ` sends `r w` to `r c_μ`,
for the chosen vector `w` of `c_μ S^μ_ℂ`. -/
theorem spanYoungSymmetrizerEquivSpechtModuleℂ_symm_apply_asAlgebraHom (μ : d.Partition)
    (r : MonoidAlgebra ℂ (Equiv.Perm (Fin d))) :
    μ.spanYoungSymmetrizerEquivSpechtModuleℂ.symm
        (Representation.asAlgebraHom (spechtModuleℂ μ).ρ r μ.spechtModuleℂYoungSymmetrizerVector) =
      r • spanSingletonGenerator (μ.youngSymmetrizer ℂ) :=
  Representation.spanYoungSymmetrizerEquivOfFinrankEq_symm_apply_asAlgebraHom _ _ _ _ r

/-- The inverse of `Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ` sends the chosen vector
`Nat.Partition.spechtModuleℂYoungSymmetrizerVector μ` of `c_μ S^μ_ℂ` to `c_μ`. -/
@[simp]
theorem spanYoungSymmetrizerEquivSpechtModuleℂ_symm_apply_spechtModuleℂYoungSymmetrizerVector
    (μ : d.Partition) :
    μ.spanYoungSymmetrizerEquivSpechtModuleℂ.symm μ.spechtModuleℂYoungSymmetrizerVector =
      spanSingletonGenerator (μ.youngSymmetrizer ℂ) :=
  Representation.spanYoungSymmetrizerEquivOfFinrankEq_symm_apply_self _ _ _ _

end Nat.Partition
