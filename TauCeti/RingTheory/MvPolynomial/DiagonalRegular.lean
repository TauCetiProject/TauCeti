module

public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.MvPolynomial.RegularSequence

import Mathlib.RingTheory.Regular.Flat

/-!
# Diagonal difference sequences are weakly regular

For a commutative ring `k` and an index type `ι`, the linear involution
`(X (Sum.inl i), X (Sum.inr i)) ↦ (X (Sum.inl i) - X (Sum.inr i), -X (Sum.inr i))`
on `MvPolynomial (ι ⊕ ι) k` carries the variables `X (Sum.inl i)` to the diagonal differences
`X (Sum.inl i) - X (Sum.inr i)`. Consequently:

* `MvPolynomial.diagonalInvolution`: the `k`-algebra involution on `MvPolynomial (ι ⊕ ι) k`
  sending `X (Sum.inl i) ↦ X (Sum.inl i) - X (Sum.inr i)` and `X (Sum.inr i) ↦ -X (Sum.inr i)`.
* `MvPolynomial.isWeaklyRegular_sub_X_inl_inr`: for any duplicate-free list `l : List ι`, the
  diagonal differences `l.map (fun i ↦ X (Sum.inl i) - X (Sum.inr i))` form a weakly regular
  sequence in `MvPolynomial (ι ⊕ ι) k`.
* `MvPolynomial.isWeaklyRegular_sub_of_flat`: for any flat `k`-algebra homomorphism
  `MvPolynomial (ι ⊕ ι) k →ₐ[k] A` given by `x : ι ⊕ ι → A`, the image sequence
  `l.map (fun i ↦ x (Sum.inl i) - x (Sum.inr i))` is weakly regular in `A`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/Cohomology/Hodge/DepthVanishing.lean`
(`New.Variety.hodge_vanishing_along_diagonal`).
-/

public section

namespace MvPolynomial

open RingTheory.Sequence

variable {k ι : Type*} [CommRing k]

/-- The `k`-algebra involution on `MvPolynomial (ι ⊕ ι) k` sending
`X (Sum.inl i) ↦ X (Sum.inl i) - X (Sum.inr i)` and `X (Sum.inr i) ↦ -X (Sum.inr i)`. -/
noncomputable def diagonalInvolution (k ι : Type*) [CommRing k] :
    MvPolynomial (ι ⊕ ι) k ≃ₐ[k] MvPolynomial (ι ⊕ ι) k :=
  let σ : MvPolynomial (ι ⊕ ι) k →ₐ[k] MvPolynomial (ι ⊕ ι) k :=
    aeval (Sum.elim (fun i ↦ X (Sum.inl i) - X (Sum.inr i)) (fun i ↦ -X (Sum.inr i)))
  have hσ_comp : σ.comp σ = AlgHom.id k _ := by
    apply algHom_ext
    rintro (i | i) <;> simp [σ]
  AlgEquiv.ofAlgHom σ σ hσ_comp hσ_comp

@[simp]
theorem diagonalInvolution_X_inl (i : ι) :
    diagonalInvolution k ι (X (Sum.inl i)) = X (Sum.inl i) - X (Sum.inr i) := by
  simp [diagonalInvolution]

@[simp]
theorem diagonalInvolution_X_inr (i : ι) :
    diagonalInvolution k ι (X (Sum.inr i)) = -X (Sum.inr i) := by
  simp [diagonalInvolution]

@[simp]
theorem diagonalInvolution_symm :
    (diagonalInvolution k ι).symm = diagonalInvolution k ι := by
  rfl

/-- For any duplicate-free list `l : List ι`, the diagonal differences
`X (Sum.inl i) - X (Sum.inr i)` (`i ∈ l`) form a weakly regular sequence in
`MvPolynomial (ι ⊕ ι) k`. -/
theorem isWeaklyRegular_sub_X_inl_inr (l : List ι) (hl : l.Nodup) :
    IsWeaklyRegular (MvPolynomial (ι ⊕ ι) k)
      (l.map fun i ↦ X (R := k) (Sum.inl i) - X (R := k) (Sum.inr i)) := by
  have hflat : (diagonalInvolution k ι).toRingHom.Flat :=
    RingHom.Flat.of_bijective (diagonalInvolution k ι).bijective
  have hreg : IsWeaklyRegular (MvPolynomial (ι ⊕ ι) k)
      ((l.map Sum.inl).map (X (R := k))) :=
    isWeaklyRegular_map_X (l.map Sum.inl) (hl.map Sum.inl_injective)
  simpa [List.map_map, Function.comp_def, RingHom.algebraMap_toAlgebra] using
    @IsWeaklyRegular.of_flat _ _ _ _ (diagonalInvolution k ι).toRingHom.toAlgebra hflat _ hreg

/-- If `x : ι ⊕ ι → A` induces a flat homomorphism `aeval x : MvPolynomial (ι ⊕ ι) k →+* A`,
then for any duplicate-free list `l : List ι`, the differences
`x (Sum.inl i) - x (Sum.inr i)` (`i ∈ l`) form a weakly regular sequence in `A`. -/
theorem isWeaklyRegular_sub_of_flat {A : Type*} [CommRing A] [Algebra k A]
    (x : ι ⊕ ι → A) (hflat : (aeval (R := k) x).toRingHom.Flat) (l : List ι) (hl : l.Nodup) :
    IsWeaklyRegular A (l.map fun i ↦ x (Sum.inl i) - x (Sum.inr i)) := by
  let _ : Algebra (MvPolynomial (ι ⊕ ι) k) A := (aeval (R := k) x).toRingHom.toAlgebra
  have : Module.Flat (MvPolynomial (ι ⊕ ι) k) A := hflat
  simpa [List.map_map, Function.comp_def, map_sub, aeval_X, RingHom.algebraMap_toAlgebra] using
    (isWeaklyRegular_sub_X_inl_inr (k := k) l hl).of_flat (S := A)

end MvPolynomial

end
