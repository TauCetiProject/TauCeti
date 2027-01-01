/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.WeightIdempotent
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Hecke
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.Data.Sym.Basic

/-!
# The multilinear corner of the Schur algebra is the group algebra

Let `S = S_R(ι, n)` be the Schur algebra over a commutative ring `R`, and let `w : Fin n ↪ ι` be a
word with distinct letters, so that `ι` has at least `n` letters. The **multilinear idempotent**
`e` of `w` is the weight idempotent of the content of `w`; for `ι = Fin d` and the word
`0, 1, …, n - 1` this is the weight `(1ⁿ, 0^{d - n})`. This file proves that the corner `eSe` is
the group algebra of the symmetric group:

`R[𝔖ₙ] ≃ₐ[R] eSe`,

over every commutative ring. The permutation `π` goes to the dual monomial `ξ_π` of the pair of
words `(w ∘ π, w)`, and the coefficient of `π` in the element attached to `f ∈ eSe` is the value
of `f` on the word monomial `x_{w ∘ π, w}`.

The proof works with values on word monomials. An element of the corner vanishes on `x_{I,J}`
unless `I` and `J` are both rearrangements of `w`, and its value on `x_{w ∘ π, w ∘ σ}` only depends
on `π σ⁻¹`, because simultaneous place permutations preserve word monomials. Convolution is matrix
multiplication over words, so it becomes the product of the group algebra.

## The action on tensor space

For a module `M` with a basis indexed by `ι`, the Schur algebra acts on `T = M^{⊗n}` through
`TauCeti.SchurAlgebra.equivTensorCentralizer`. The idempotent `e` projects onto the span `eT` of
the basis tensors `v_{w ∘ σ}`, and `ξ_π` permutes the letters of these words:
`ξ_π v_{w ∘ σ} = v_{w ∘ (π σ)}`. So `σ ↦ v_{w ∘ σ}` identifies the regular bimodule of `R[𝔖ₙ]` with
`eT`: left multiplication is the action of `eSe`, and right multiplication is the place action.

## Main definitions

* `TauCeti.SchurAlgebra.multilinearIdempotent`: the idempotent `e`.
* `TauCeti.SchurAlgebra.letterPerm`: the element `ξ_π` of the Schur algebra.
* `TauCeti.SchurAlgebra.multilinearCornerEquiv`: **the isomorphism `R[𝔖ₙ] ≃ₐ[R] eSe`**.
* `TauCeti.SchurAlgebra.multilinearTensorEquiv`: the isomorphism of `R[𝔖ₙ]` with `eT`.

## Main results

* `TauCeti.SchurAlgebra.val_multilinearCornerEquiv_single` and
  `TauCeti.SchurAlgebra.coeff_multilinearCornerEquiv_symm`: the isomorphism and its inverse in
  coordinates.
* `TauCeti.SchurAlgebra.equivTensorCentralizer_letterPerm_apply`: `ξ_π` permutes letters.
* `TauCeti.SchurAlgebra.coeff_multilinearTensorEquiv_symm`: the inverse on `eT` reads the
  coordinates at the words `w ∘ σ`.
* `TauCeti.SchurAlgebra.coe_multilinearTensorEquiv_mul` and
  `TauCeti.SchurAlgebra.reindexRepresentation_multilinearTensorEquiv`: the two actions on `eT`.
* `TauCeti.SchurAlgebra.existsUnique_corner_forall_apply_eq`: every endomorphism of `eT` commuting
  with the place permutations is the action of a unique element of `eSe`.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, Lecture Notes in Math. 830, §6.1.
-/

public section

open scoped TensorProduct
open MonoidAlgebra (single)

namespace TauCeti.SchurAlgebra

open MatrixMonoid

variable (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (w : Fin n ↪ ι)

/-! ### Rearrangements of a word with distinct letters -/

section Words

omit [Fintype ι] [DecidableEq ι]

private theorem wordPairCount_eq_wordPairCount_comp_iff {π : Equiv.Perm (Fin n)}
    {I J : Fin n → ι} :
    wordPairCount I J = wordPairCount (w ∘ π) w ↔
      ∃ σ : Equiv.Perm (Fin n), w ∘ (π * σ : Equiv.Perm (Fin n)) = I ∧ w ∘ σ = J := by
  rw [eq_comm, wordPairCount_eq_wordPairCount_iff]
  simp only [Equiv.Perm.coe_mul, Function.comp_assoc]

end Words

/-! ### The multilinear idempotent -/

/-- The **multilinear idempotent** of a word `w` with distinct letters: the weight idempotent of
the content of `w`. For the word `0, 1, …, n - 1` in `d ≥ n` letters this is the weight idempotent
of `(1ⁿ, 0^{d - n})`. -/
noncomputable def multilinearIdempotent : SchurAlgebra R ι n :=
  weightIdempotent R ι n (∑ t, Finsupp.single (w t) 1)

theorem multilinearIdempotent_def :
    multilinearIdempotent R w = weightIdempotent R ι n (∑ t, Finsupp.single (w t) 1) :=
  (rfl)

/-- The multilinear idempotent is idempotent. -/
theorem isIdempotentElem_multilinearIdempotent : IsIdempotentElem (multilinearIdempotent R w) := by
  rw [multilinearIdempotent_def]
  exact (orthogonalIdempotents_weightIdempotent R ι n).idem _

variable {R w} in
/-- An element of the corner of the multilinear idempotent vanishes on the word monomial `x_{I,J}`
unless `I` and `J` are both rearrangements of `w`. -/
theorem corner_val_apply_homogeneousWordMonomial_eq_zero
    (f : (isIdempotentElem_multilinearIdempotent R w).Corner) {I J : Fin n → ι}
    (h : ¬((∃ σ : Equiv.Perm (Fin n), w ∘ σ = I) ∧
      ∃ σ : Equiv.Perm (Fin n), w ∘ σ = J)) :
    f.val (homogeneousWordMonomial R ι I J) = 0 := by
  have he := isIdempotentElem_multilinearIdempotent R w
  simp only [← Sym.sum_single_eq_sum_single_iff_exists_perm] at h
  rcases not_and_or.1 h with h | h
  · have key := weightIdempotent_mul_apply_homogeneousWordMonomial
      (∑ t, Finsupp.single (w t) 1) f.val I J
    rwa [← multilinearIdempotent_def, he.mul_corner_val, ite_eq_right (Ne.symm h)] at key
  · have key := mul_weightIdempotent_apply_homogeneousWordMonomial
      (∑ t, Finsupp.single (w t) 1) f.val I J
    rwa [← multilinearIdempotent_def, he.corner_val_mul, ite_eq_right (Ne.symm h)] at key

variable {R w} in
/-- The value of a Schur-algebra element on `x_{w ∘ π, w ∘ σ}` only depends on `π σ⁻¹`. -/
private theorem apply_homogeneousWordMonomial_comp_comp (f : SchurAlgebra R ι n)
    (π σ : Equiv.Perm (Fin n)) :
    f (homogeneousWordMonomial R ι (w ∘ π) (w ∘ σ)) =
      f (homogeneousWordMonomial R ι (w ∘ (π * σ⁻¹ : Equiv.Perm (Fin n))) w) := by
  rw [← homogeneousWordMonomial_comp_perm R ι _ w σ, Function.comp_assoc, ← Equiv.Perm.coe_mul,
    inv_mul_cancel_right]

/-! ### Permutations of the letters -/

/-- The element `ξ_π` of the Schur algebra attached to a permutation `π`: the dual monomial of the
pair of words `(w ∘ π, w)`. It acts on tensor space by permuting the letters of the rearrangements
of `w` (`TauCeti.SchurAlgebra.equivTensorCentralizer_letterPerm_apply`), and annihilates the other
words. -/
noncomputable def letterPerm (π : Equiv.Perm (Fin n)) : SchurAlgebra R ι n :=
  basis R ι n ⟨wordPairCount (w ∘ π) w, degree_wordPairCount _ _⟩

theorem letterPerm_def (π : Equiv.Perm (Fin n)) :
    letterPerm R w π = basis R ι n ⟨wordPairCount (w ∘ π) w, degree_wordPairCount _ _⟩ :=
  (rfl)

open scoped Classical in
/-- The element `ξ_π` takes the value `1` on the word monomials `x_{w ∘ (π σ), w ∘ σ}`, and `0` on
every other word monomial. -/
theorem letterPerm_apply_homogeneousWordMonomial (π : Equiv.Perm (Fin n)) (I J : Fin n → ι) :
    letterPerm R w π (homogeneousWordMonomial R ι I J) =
      if ∃ σ : Equiv.Perm (Fin n), w ∘ (π * σ : Equiv.Perm (Fin n)) = I ∧ w ∘ σ = J
        then 1 else 0 := by
  rw [letterPerm, basis_apply_homogeneousWordMonomial]
  exact if_congr (wordPairCount_eq_wordPairCount_comp_iff w) rfl rfl

/-- The multilinear idempotent is a left unit for the elements `ξ_π`. -/
@[simp]
theorem multilinearIdempotent_mul_letterPerm (π : Equiv.Perm (Fin n)) :
    multilinearIdempotent R w * letterPerm R w π = letterPerm R w π := by
  classical
  refine ext_homogeneousWordMonomial fun I J ↦ ?_
  rw [multilinearIdempotent_def, weightIdempotent_mul_apply_homogeneousWordMonomial,
    ite_eq_left_iff, letterPerm_apply_homogeneousWordMonomial]
  exact fun h ↦ (ite_eq_right fun ⟨σ, hI, _⟩ ↦
    h (Sym.sum_single_eq_sum_single_iff_exists_perm.2 ⟨_, hI⟩).symm).symm

/-- The multilinear idempotent is a right unit for the elements `ξ_π`. -/
@[simp]
theorem letterPerm_mul_multilinearIdempotent (π : Equiv.Perm (Fin n)) :
    letterPerm R w π * multilinearIdempotent R w = letterPerm R w π := by
  classical
  refine ext_homogeneousWordMonomial fun I J ↦ ?_
  rw [multilinearIdempotent_def, mul_weightIdempotent_apply_homogeneousWordMonomial,
    ite_eq_left_iff, letterPerm_apply_homogeneousWordMonomial]
  exact fun h ↦ (ite_eq_right fun ⟨σ, _, hJ⟩ ↦
    h (Sym.sum_single_eq_sum_single_iff_exists_perm.2 ⟨_, hJ⟩).symm).symm

/-- The compression of `ξ_π` to the corner is `ξ_π` itself. -/
private theorem val_compress_letterPerm (π : Equiv.Perm (Fin n)) :
    ((isIdempotentElem_multilinearIdempotent R w).compress (letterPerm R w π)).val =
      letterPerm R w π := by
  rw [IsIdempotentElem.val_compress, multilinearIdempotent_mul_letterPerm,
    letterPerm_mul_multilinearIdempotent]

/-! ### The corner is the group algebra -/

/-- The values of a corner element on the word monomials `x_{w ∘ π, w}`, as an element of the group
algebra. -/
private noncomputable def cornerCoeff :
    (isIdempotentElem_multilinearIdempotent R w).Corner →ₗ[R]
      MonoidAlgebra R (Equiv.Perm (Fin n)) where
  toFun f := .ofCoeff <| Finsupp.equivFunOnFinite.symm fun π ↦
    f.val (homogeneousWordMonomial R ι (w ∘ π) w)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem coeff_cornerCoeff (f : (isIdempotentElem_multilinearIdempotent R w).Corner)
    (π : Equiv.Perm (Fin n)) :
    (cornerCoeff R w f).coeff π = f.val (homogeneousWordMonomial R ι (w ∘ π) w) :=
  rfl

private theorem cornerCoeff_letterPerm (π : Equiv.Perm (Fin n)) :
    cornerCoeff R w ((isIdempotentElem_multilinearIdempotent R w).compress (letterPerm R w π)) =
      single π 1 := by
  classical
  ext σ
  rw [coeff_cornerCoeff, val_compress_letterPerm, letterPerm_apply_homogeneousWordMonomial,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine if_congr ⟨?_, fun h ↦ ⟨1, by simp [h]⟩⟩ rfl rfl
  rintro ⟨τ, h, hτ⟩
  obtain rfl : τ = 1 :=
    DFunLike.coe_injective (w.injective.comp_left (hτ.trans (Function.comp_id _).symm))
  simpa [eq_comm] using DFunLike.coe_injective (w.injective.comp_left h)

private theorem cornerCoeff_mul (f g : (isIdempotentElem_multilinearIdempotent R w).Corner) :
    cornerCoeff R w (f * g) = cornerCoeff R w f * cornerCoeff R w g := by
  ext π
  rw [coeff_cornerCoeff, IsIdempotentElem.Corner.val_mul, mul_apply_homogeneousWordMonomial,
    MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype _ _ fun _ ↦ mul_zero _]
  -- only the rearrangements `w ∘ σ` contribute to the sum over all words
  refine (Finset.sum_of_injOn (fun σ : Equiv.Perm (Fin n) ↦ w ∘ σ)
    (fun σ _ τ _ h ↦ DFunLike.coe_injective (w.injective.comp_left h)) (by simp)
    (fun K _ hK ↦ ?_) fun σ _ ↦ ?_).symm
  · rw [corner_val_apply_homogeneousWordMonomial_eq_zero g fun h ↦ hK (by simpa using h.1),
      mul_zero]
  · rw [coeff_cornerCoeff, coeff_cornerCoeff, apply_homogeneousWordMonomial_comp_comp f.val π σ]

private theorem cornerCoeff_bijective : Function.Bijective (cornerCoeff R w) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun f hf ↦
    Subtype.ext (ext_homogeneousWordMonomial fun I J ↦ ?_), LinearMap.range_eq_top.1 ?_⟩
  · simp only [IsIdempotentElem.Corner.val_zero]
    by_cases h : (∃ σ : Equiv.Perm (Fin n), w ∘ σ = I) ∧ ∃ σ : Equiv.Perm (Fin n), w ∘ σ = J
    · obtain ⟨⟨π, rfl⟩, σ, rfl⟩ := h
      rw [apply_homogeneousWordMonomial_comp_comp, ← coeff_cornerCoeff, hf]
      simp
    · exact corner_val_apply_homogeneousWordMonomial_eq_zero f h
  · refine eq_top_iff.2 fun a _ ↦ ?_
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
    | single π r =>
      refine ⟨r • (isIdempotentElem_multilinearIdempotent R w).compress (letterPerm R w π), ?_⟩
      rw [map_smul, cornerCoeff_letterPerm, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- **The corner of the Schur algebra at the multilinear idempotent is the group algebra of the
symmetric group**, over every commutative ring. A permutation `π` goes to the element `ξ_π`
permuting the letters (`TauCeti.SchurAlgebra.val_multilinearCornerEquiv_single`). -/
noncomputable def multilinearCornerEquiv :
    MonoidAlgebra R (Equiv.Perm (Fin n)) ≃ₐ[R]
      (isIdempotentElem_multilinearIdempotent R w).Corner :=
  (AlgEquiv.ofLinearEquiv (LinearEquiv.ofBijective _ (cornerCoeff_bijective R w))
    (cornerCoeff_mul R w)).symm

private theorem multilinearCornerEquiv_symm_apply
    (f : (isIdempotentElem_multilinearIdempotent R w).Corner) :
    (multilinearCornerEquiv R w).symm f = cornerCoeff R w f :=
  rfl

/-- The coefficients of the group-algebra element attached to a corner element `f` are the values
of `f` on the word monomials `x_{w ∘ π, w}`. -/
@[simp]
theorem coeff_multilinearCornerEquiv_symm
    (f : (isIdempotentElem_multilinearIdempotent R w).Corner) (π : Equiv.Perm (Fin n)) :
    ((multilinearCornerEquiv R w).symm f).coeff π =
      f.val (homogeneousWordMonomial R ι (w ∘ π) w) := by
  rw [multilinearCornerEquiv_symm_apply, coeff_cornerCoeff]

/-- The corner element attached to `a` takes the coefficients of `a` as its values on the word
monomials `x_{w ∘ π, w}`. -/
@[simp]
theorem multilinearCornerEquiv_apply_homogeneousWordMonomial
    (a : MonoidAlgebra R (Equiv.Perm (Fin n))) (π : Equiv.Perm (Fin n)) :
    (multilinearCornerEquiv R w a).val (homogeneousWordMonomial R ι (w ∘ π) w) = a.coeff π := by
  rw [← coeff_multilinearCornerEquiv_symm, AlgEquiv.symm_apply_apply]

/-- The isomorphism from the group algebra to the corner sends `π` to `ξ_π`. -/
@[simp]
theorem val_multilinearCornerEquiv_single (π : Equiv.Perm (Fin n)) (r : R) :
    (multilinearCornerEquiv R w (single π r)).val = r • letterPerm R w π := by
  have h : multilinearCornerEquiv R w (single π r) =
      r • (isIdempotentElem_multilinearIdempotent R w).compress (letterPerm R w π) := by
    rw [← AlgEquiv.eq_symm_apply, map_smul, multilinearCornerEquiv_symm_apply,
      cornerCoeff_letterPerm, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h, IsIdempotentElem.Corner.val_smul, val_compress_letterPerm]

/-- The element attached to the identity permutation is the multilinear idempotent. -/
@[simp]
theorem letterPerm_one : letterPerm R w 1 = multilinearIdempotent R w := by
  have h := val_multilinearCornerEquiv_single R w 1 1
  rwa [← MonoidAlgebra.one_def, map_one, one_smul, IsIdempotentElem.Corner.val_one, eq_comm] at h

/-- The elements `ξ_π` multiply like permutations. -/
@[simp]
theorem letterPerm_mul_letterPerm (π σ : Equiv.Perm (Fin n)) :
    letterPerm R w π * letterPerm R w σ = letterPerm R w (π * σ) := by
  have h (τ : Equiv.Perm (Fin n)) :
      letterPerm R w τ = (multilinearCornerEquiv R w (single τ 1)).val := by simp
  rw [h, h, h, ← IsIdempotentElem.Corner.val_mul, ← map_mul, MonoidAlgebra.single_mul_single,
    one_mul]

/-! ### The action on tensor space -/

section Tensor

variable {R} {M : Type*} [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M)

/-- The element `ξ_π` permutes the letters of the rearrangements of `w`: it sends the basis tensor
`v_{w ∘ σ}` to `v_{w ∘ (π σ)}`. -/
theorem equivTensorCentralizer_letterPerm_apply (π σ : Equiv.Perm (Fin n)) :
    (equivTensorCentralizer R n b (letterPerm R w π)).val
        ((Basis.piTensorProduct fun _ : Fin n ↦ b) (w ∘ σ)) =
      (Basis.piTensorProduct fun _ : Fin n ↦ b) (w ∘ (π * σ : Equiv.Perm (Fin n))) := by
  classical
  refine (Basis.piTensorProduct fun _ : Fin n ↦ b).ext_elem fun I ↦ ?_
  rw [repr_equivTensorCentralizer_apply, letterPerm_apply_homogeneousWordMonomial,
    Module.Basis.repr_self, Finsupp.single_apply]
  refine if_congr ⟨?_, fun h ↦ ⟨σ, h.symm, rfl⟩⟩ rfl rfl
  rintro ⟨τ, h, hτ⟩
  rwa [DFunLike.coe_injective (w.injective.comp_left hτ), eq_comm] at h

/-- The element `ξ_π` annihilates the basis tensors of the words which are not rearrangements of
`w`. -/
theorem equivTensorCentralizer_letterPerm_apply_eq_zero (π : Equiv.Perm (Fin n)) {I : Fin n → ι}
    (hI : ¬∃ σ : Equiv.Perm (Fin n), w ∘ σ = I) :
    (equivTensorCentralizer R n b (letterPerm R w π)).val
      ((Basis.piTensorProduct fun _ : Fin n ↦ b) I) = 0 := by
  classical
  refine (Basis.piTensorProduct fun _ : Fin n ↦ b).ext_elem fun J ↦ ?_
  rw [repr_equivTensorCentralizer_apply, letterPerm_apply_homogeneousWordMonomial, map_zero,
    zero_apply, ite_eq_right_iff]
  exact fun ⟨σ, _, h⟩ ↦ absurd ⟨σ, h⟩ hI

/-- The action of the corner on the basis tensor `v_w`, as a linear map from the group algebra. -/
private noncomputable def orbitMap :
    MonoidAlgebra R (Equiv.Perm (Fin n)) →ₗ[R] ⨂[R] _ : Fin n, M where
  toFun a := (equivTensorCentralizer R n b (multilinearCornerEquiv R w a).val).val
    ((Basis.piTensorProduct fun _ : Fin n ↦ b) w)
  map_add' x y := by
    rw [map_add, IsIdempotentElem.Corner.val_add, map_add, Subalgebra.coe_add, LinearMap.add_apply]
  map_smul' r x := by
    rw [map_smul, IsIdempotentElem.Corner.val_smul, map_smul, Subalgebra.coe_smul,
      LinearMap.smul_apply, RingHom.id_apply]

private theorem orbitMap_apply (a : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    orbitMap w b a = (equivTensorCentralizer R n b (multilinearCornerEquiv R w a).val).val
      ((Basis.piTensorProduct fun _ : Fin n ↦ b) w) :=
  rfl

private theorem orbitMap_single (σ : Equiv.Perm (Fin n)) (r : R) :
    orbitMap w b (single σ r) = r • (Basis.piTensorProduct fun _ : Fin n ↦ b) (w ∘ σ) := by
  have h := equivTensorCentralizer_letterPerm_apply w b σ 1
  rw [Equiv.Perm.coe_one, Function.comp_id, mul_one] at h
  rw [orbitMap_apply, val_multilinearCornerEquiv_single, map_smul, Subalgebra.coe_smul,
    LinearMap.smul_apply, h]

private theorem repr_orbitMap (a : MonoidAlgebra R (Equiv.Perm (Fin n)))
    (σ : Equiv.Perm (Fin n)) :
    (Basis.piTensorProduct fun _ : Fin n ↦ b).repr (orbitMap w b a) (w ∘ σ) = a.coeff σ := by
  rw [orbitMap_apply, repr_equivTensorCentralizer_apply,
    multilinearCornerEquiv_apply_homogeneousWordMonomial]

private theorem orbitMap_injective : Function.Injective (orbitMap w b) := by
  intro a a' h
  ext σ
  rw [← repr_orbitMap w b a, h, repr_orbitMap]

private theorem range_orbitMap : LinearMap.range (orbitMap w b) =
    LinearMap.range (equivTensorCentralizer R n b (multilinearIdempotent R w)).val := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    refine ⟨orbitMap w b a, ?_⟩
    rw [orbitMap_apply, ← mul_apply_eq_comp, ← Subalgebra.coe_mul, ← map_mul,
      (isIdempotentElem_multilinearIdempotent R w).mul_corner_val]
  · rw [LinearMap.range_eq_map, ← (Basis.piTensorProduct fun _ : Fin n ↦ b).span_eq,
      Submodule.map_span_le]
    rintro _ ⟨I, rfl⟩
    rw [← letterPerm_one]
    by_cases hI : ∃ σ : Equiv.Perm (Fin n), w ∘ σ = I
    · obtain ⟨σ, rfl⟩ := hI
      exact ⟨single σ 1, by
        rw [equivTensorCentralizer_letterPerm_apply, orbitMap_single, one_smul, one_mul]⟩
    · rw [equivTensorCentralizer_letterPerm_apply_eq_zero w b 1 hI]
      exact zero_mem _

/-- **The multilinear part of tensor space is the regular module.** The image `eT` of the
multilinear idempotent on `T = M^{⊗n}` is the group algebra, with `σ` corresponding to the basis
tensor `v_{w ∘ σ}`. -/
noncomputable def multilinearTensorEquiv :
    MonoidAlgebra R (Equiv.Perm (Fin n)) ≃ₗ[R]
      LinearMap.range (equivTensorCentralizer R n b (multilinearIdempotent R w)).val :=
  (LinearEquiv.ofInjective _ (orbitMap_injective w b)).trans
    (LinearEquiv.ofEq _ _ (range_orbitMap w b))

private theorem coe_multilinearTensorEquiv (a : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    (multilinearTensorEquiv w b a : ⨂[R] _ : Fin n, M) = orbitMap w b a :=
  rfl

/-- The permutation `σ` corresponds to the basis tensor `v_{w ∘ σ}`. -/
@[simp]
theorem coe_multilinearTensorEquiv_single (σ : Equiv.Perm (Fin n)) (r : R) :
    (multilinearTensorEquiv w b (single σ r) : ⨂[R] _ : Fin n, M) =
      r • (Basis.piTensorProduct fun _ : Fin n ↦ b) (w ∘ σ) := by
  rw [coe_multilinearTensorEquiv, orbitMap_single]

/-- The coefficient of `σ` in the group-algebra element corresponding to `x ∈ eT` is the
coordinate of `x` at the basis tensor `v_{w ∘ σ}`. -/
@[simp]
theorem coeff_multilinearTensorEquiv_symm
    (x : LinearMap.range (equivTensorCentralizer R n b (multilinearIdempotent R w)).val)
    (σ : Equiv.Perm (Fin n)) :
    ((multilinearTensorEquiv w b).symm x).coeff σ =
      (Basis.piTensorProduct fun _ : Fin n ↦ b).repr x (w ∘ σ) := by
  rw [← repr_orbitMap w b, ← coe_multilinearTensorEquiv, LinearEquiv.apply_symm_apply]

/-- **Left multiplication in the group algebra is the action of the corner on `eT`.** -/
theorem coe_multilinearTensorEquiv_mul (a x : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    (multilinearTensorEquiv w b (a * x) : ⨂[R] _ : Fin n, M) =
      (equivTensorCentralizer R n b (multilinearCornerEquiv R w a).val).val
        (multilinearTensorEquiv w b x) := by
  simp only [coe_multilinearTensorEquiv, orbitMap_apply]
  rw [map_mul, IsIdempotentElem.Corner.val_mul, map_mul, Subalgebra.coe_mul, mul_apply_eq_comp]

/-- **Right multiplication in the group algebra is the place action on `eT`**: the permutation
`τ` of the tensor factors is right multiplication by `τ⁻¹`. -/
theorem reindexRepresentation_multilinearTensorEquiv (τ : Equiv.Perm (Fin n))
    (x : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    PiTensorProduct.reindexRepresentation R M (Fin n) τ (multilinearTensorEquiv w b x) =
      multilinearTensorEquiv w b (x * single τ⁻¹ 1) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, Submodule.coe_add, hx, hy]
  | single σ r =>
    rw [MonoidAlgebra.single_mul_single, coe_multilinearTensorEquiv_single,
      coe_multilinearTensorEquiv_single, map_smul, mul_one]
    congr 1
    simp [Function.comp_def, Equiv.Perm.inv_def]

/-- **The corner is the commutant of the place action on `eT`.** Every endomorphism of `eT`
commuting with the permutations of the tensor factors is the action of a unique element of the
corner. -/
theorem existsUnique_corner_forall_apply_eq
    (φ : Module.End R (LinearMap.range
      (equivTensorCentralizer R n b (multilinearIdempotent R w)).val))
    (hφ : ∀ (τ : Equiv.Perm (Fin n)) (x y : LinearMap.range
      (equivTensorCentralizer R n b (multilinearIdempotent R w)).val),
      (y : ⨂[R] _ : Fin n, M) = PiTensorProduct.reindexRepresentation R M (Fin n) τ x →
      (φ y : ⨂[R] _ : Fin n, M) = PiTensorProduct.reindexRepresentation R M (Fin n) τ (φ x)) :
    ∃! f : (isIdempotentElem_multilinearIdempotent R w).Corner,
      ∀ x, (φ x : ⨂[R] _ : Fin n, M) = (equivTensorCentralizer R n b f.val).val x := by
  -- `φ` is left multiplication by the element corresponding to `φ v_w`
  obtain ⟨a, ha⟩ := (multilinearTensorEquiv w b).surjective (φ (multilinearTensorEquiv w b 1))
  have h (x : MonoidAlgebra R (Equiv.Perm (Fin n))) :
      φ (multilinearTensorEquiv w b x) = multilinearTensorEquiv w b (a * x) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | single σ r =>
      have hσ := hφ σ⁻¹ (multilinearTensorEquiv w b 1) (multilinearTensorEquiv w b (single σ 1))
        (by rw [reindexRepresentation_multilinearTensorEquiv, inv_inv, one_mul])
      rw [← ha, reindexRepresentation_multilinearTensorEquiv, inv_inv] at hσ
      have hr : single σ r = r • (single σ 1 : MonoidAlgebra R (Equiv.Perm (Fin n))) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hr, map_smul, map_smul, Subtype.ext hσ, mul_smul_comm, map_smul]
  refine ⟨multilinearCornerEquiv R w a, fun x ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := (multilinearTensorEquiv w b).surjective x
    rw [h, coe_multilinearTensorEquiv_mul]
  · obtain ⟨c, rfl⟩ := (multilinearCornerEquiv R w).surjective f
    have hc := hf (multilinearTensorEquiv w b 1)
    rw [h, ← coe_multilinearTensorEquiv_mul, mul_one, mul_one] at hc
    rw [(multilinearTensorEquiv w b).injective (Subtype.ext hc)]

end Tensor

end TauCeti.SchurAlgebra
