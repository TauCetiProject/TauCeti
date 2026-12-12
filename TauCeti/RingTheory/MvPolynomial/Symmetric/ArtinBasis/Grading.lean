/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous.Basic

/-!
# Homogeneous Artin coordinates

Artin coordinates preserve weighted homogeneity after subtracting the degree of the basis monomial.
The resulting equivalence identifies each homogeneous piece with its symmetric coordinates,
allowing graded dimensions to be computed from the Artin monomial basis.

## References

* E. Artin, *Galois Theory*, Notre Dame Mathematical Lectures 2 (1942), §II.G.
-/

public section

noncomputable section

open MvPolynomial Module Finset

namespace TauCeti

/-! ### Polynomials as a graded module over symmetric polynomials -/

section Artin

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A combination of Artin monomials whose coefficient of the exponent `a` is homogeneous of the
complementary degree `d - c ∑ aᵢ` is homogeneous of degree `d`. -/
private theorem isWeightedHomogeneous_sum_mul_artinMonomialBasis {c d : ℤ}
    (g : ArtinExponent n → MvPolynomial (Fin n) R)
    (hg : ∀ a, (g a).IsWeightedHomogeneous (fun _ ↦ c) (d - c * ∑ i, (a i : ℕ))) :
    (∑ a, g a * artinMonomialBasis R n a).IsWeightedHomogeneous (fun _ ↦ c) d :=
  IsWeightedHomogeneous.sum _ _ _ fun a _ ↦ by
    simpa using (hg a).mul (isWeightedHomogeneous_artinMonomialBasis c a)

/-- Taking a weighted homogeneous component commutes with the Artin coordinates, up to the degree
of the Artin monomial: the coordinate of exponent `a` of the component of degree `d` is the
component of degree `d - c ∑ aᵢ` of the coordinate. -/
theorem coe_artinMonomialBasis_repr_weightedHomogeneousComponent (c d : ℤ)
    (p : MvPolynomial (Fin n) R) (a : ArtinExponent n) :
    ((artinMonomialBasis R n).repr (weightedHomogeneousComponent (fun _ ↦ c) d p) a :
        MvPolynomial (Fin n) R) =
      weightedHomogeneousComponent (fun _ ↦ c) (d - c * ∑ i, (a i : ℕ))
        ((artinMonomialBasis R n).repr p a) := by
  set b := artinMonomialBasis R n
  -- The component of degree `d` of `r • b a` is the component of degree `d - c |a|` of `r`,
  -- times `b a`; these components are again symmetric.
  let s : ArtinExponent n → symmetricSubalgebra (Fin n) R := fun a ↦
    ⟨weightedHomogeneousComponent (fun _ ↦ c) (d - c * ∑ i, (a i : ℕ)) (b.repr p a),
      (mem_symmetricSubalgebra _).mpr
        (((mem_symmetricSubalgebra _).mp (b.repr p a).property).weightedHomogeneousComponent c _)⟩
  have hp : weightedHomogeneousComponent (fun _ ↦ c) d p = ∑ a, s a • b a := by
    conv_lhs => rw [← b.sum_repr p]
    rw [map_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [Subalgebra.smul_def, smul_eq_mul, s]
    have h :=
      (isWeightedHomogeneous_artinMonomialBasis c a).weightedHomogeneousComponent_add_mul_right
        (p := (b.repr p a : MvPolynomial (Fin n) R)) (d - c * ∑ i, (a i : ℕ))
    rwa [sub_add_cancel] at h
  rw [hp, b.repr_sum_self]

/-- A polynomial is homogeneous of degree `d` exactly when its Artin coordinate of each exponent
`a` is homogeneous of degree `d - c ∑ aᵢ`. -/
theorem isWeightedHomogeneous_iff_forall_artinMonomialBasis_repr {c d : ℤ}
    {p : MvPolynomial (Fin n) R} :
    p.IsWeightedHomogeneous (fun _ ↦ c) d ↔
      ∀ a, ((artinMonomialBasis R n).repr p a : MvPolynomial (Fin n) R).IsWeightedHomogeneous
        (fun _ ↦ c) (d - c * ∑ i, (a i : ℕ)) := by
  refine ⟨fun hp a ↦ ?_, fun h ↦ ?_⟩
  · rw [← hp.weightedHomogeneousComponent_same,
      coe_artinMonomialBasis_repr_weightedHomogeneousComponent]
    exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
  · rw [← (artinMonomialBasis R n).sum_repr p]
    simpa only [Subalgebra.smul_def, smul_eq_mul] using
      isWeightedHomogeneous_sum_mul_artinMonomialBasis _ h

variable (R n) in
/-- **Polynomials as a graded module over symmetric polynomials.** If every variable has degree
`c`, the polynomials of degree `d` are the product, over the Artin exponents `a`, of the symmetric
polynomials of degree `d - c ∑ aᵢ`: a polynomial corresponds to its coordinates in the Artin
monomial basis over the symmetric polynomials. -/
def artinWeightedHomogeneousEquiv (c d : ℤ) :
    weightedHomogeneousSubmodule R (fun _ : Fin n ↦ c) d ≃ₗ[R]
      ((a : ArtinExponent n) →
        symmetricWeightedHomogeneousSubmodule (Fin n) R c (d - c * ∑ i, (a i : ℕ))) := by
  let e := ((artinMonomialBasis R n).equivFun).restrictScalars R
  let W := fun a : ArtinExponent n ↦
    (weightedHomogeneousSubmodule R (fun _ : Fin n ↦ c) (d - c * ∑ i, (a i : ℕ))).submoduleOf
      (symmetricSubalgebra (Fin n) R).toSubmodule
  have he : (weightedHomogeneousSubmodule R (fun _ : Fin n ↦ c) d).map e.toLinearMap =
      Submodule.pi Set.univ W := by
    ext g
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩ a _
      exact isWeightedHomogeneous_iff_forall_artinMonomialBasis_repr.mp hp a
    · intro hg
      refine ⟨e.symm g, ?_, e.apply_symm_apply g⟩
      apply isWeightedHomogeneous_iff_forall_artinMonomialBasis_repr.mpr
      intro a
      have h := congrFun (e.apply_symm_apply g) a
      -- Present the coordinate through the scalar-restricted equivalence
      -- so its inverse law applies.
      change ((e (e.symm g) a : symmetricSubalgebra (Fin n) R) :
        MvPolynomial (Fin n) R).IsWeightedHomogeneous _ _
      rw [h]
      exact hg a (Set.mem_univ a)
  let piSubtype : Submodule.pi Set.univ W ≃ₗ[R] ((a : ArtinExponent n) → W a) :=
    { toFun := fun g a ↦ ⟨g.val a, g.property a (Set.mem_univ a)⟩
      invFun := fun g ↦ ⟨fun a ↦ (g a).val, fun a _ ↦ (g a).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (e.ofSubmodules _ _ he).trans <| piSubtype.trans <|
    LinearEquiv.piCongrRight fun a ↦
      (Submodule.submoduleOfEquivInf _ _).trans
        (LinearEquiv.ofEq _ _ (symmetricWeightedHomogeneousSubmodule_def _ _).symm)

/-- The Artin coordinates of a homogeneous polynomial. -/
@[simp]
theorem coe_artinWeightedHomogeneousEquiv_apply (c d : ℤ)
    (p : weightedHomogeneousSubmodule R (fun _ : Fin n ↦ c) d) (a : ArtinExponent n) :
    (artinWeightedHomogeneousEquiv R n c d p a : MvPolynomial (Fin n) R) =
      (artinMonomialBasis R n).repr p a :=
  (rfl)

/-- A family of homogeneous symmetric coordinates recombines to `∑_a gₐ ∏ Xᵢ^(aᵢ)`. -/
@[simp]
theorem coe_artinWeightedHomogeneousEquiv_symm_apply (c d : ℤ)
    (g : (a : ArtinExponent n) →
      symmetricWeightedHomogeneousSubmodule (Fin n) R c (d - c * ∑ i, (a i : ℕ))) :
    ((artinWeightedHomogeneousEquiv R n c d).symm g : MvPolynomial (Fin n) R) =
      ∑ a, (g a : MvPolynomial (Fin n) R) * artinMonomialBasis R n a := by
  -- The composed restrictions have the same inverse on underlying polynomials.
  change (((artinMonomialBasis R n).equivFun).symm _ : MvPolynomial (Fin n) R) = _
  rw [Basis.equivFun_symm_apply]
  rfl

end Artin

end TauCeti
