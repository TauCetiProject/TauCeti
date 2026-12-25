/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Multiplicity
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.AlgHom
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.AlgHom
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.DirectSum.Basis
import TauCeti.RingTheory.MvPolynomial.Symmetric.GradedAlgebra

/-!
# Multiplicative bases in a finite alphabet

In an alphabet of size `d`, the products `e_μ` over partitions with parts at most `d`
form a basis of the symmetric polynomials over a commutative ring. The same holds for
the complete homogeneous products `h_μ`, and for the power-sum products `p_μ` when `d!`
is invertible, in particular over a `ℚ`-algebra. Restricting to partitions of `n` gives
bases in degree `n`, including degrees larger than the size of the alphabet.

As in `TauCeti.SymmetricFunction.esymmPartBasis` for symmetric functions, we transport
the monomial basis along the generator presentations. Here the presentations are
`MvPolynomial.esymmAlgEquiv`, `TauCeti.hsymmAlgEquiv` and the bijectivity of
`TauCeti.psumAlgHom`. The finite multiplicity vector records the exponents of these
generators.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], I.2.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Proposition 7.8.2.
-/

public section

open MvPolynomial

namespace TauCeti

variable (σ R : Type*) [Fintype σ] [CommRing R] {d : ℕ} (hd : Fintype.card σ = d)

/-! ### Bases of the symmetric subalgebra -/

/-- The elementary products indexed by partitions with parts at most `d` form a basis
in `d` variables. -/
noncomputable def boundedEsymmPartBasis :
    Module.Basis {μ : Σ n, Nat.Partition n // ∀ i ∈ μ.2.parts, i ≤ d} R
      (symmetricSubalgebra σ R) :=
  ((basisMonomials (Fin d) R).map (esymmAlgEquiv σ R hd).toLinearEquiv).reindex
    (boundedSigmaPartitionEquivFinsupp d).symm

/-- The vectors of the elementary basis are the products `e_μ`. -/
@[simp]
theorem coe_boundedEsymmPartBasis (μ : {μ : Σ n, Nat.Partition n // ∀ i ∈ μ.2.parts, i ≤ d}) :
    (boundedEsymmPartBasis σ R hd μ : MvPolynomial σ R) = esymmPart σ R μ.val.2 := by
  simpa [boundedEsymmPartBasis, esymmAlgEquiv_apply, esymmAlgHom_apply, aeval_monomial,
    esymmPart] using prod_boundedSigmaPartitionEquivFinsupp (esymm σ R) μ

section Complete

variable [DecidableEq σ]

/-- The complete homogeneous products indexed by partitions with parts at most `d`
form a basis in `d` variables. -/
noncomputable def boundedHsymmPartBasis :
    Module.Basis {μ : Σ n, Nat.Partition n // ∀ i ∈ μ.2.parts, i ≤ d} R
      (symmetricSubalgebra σ R) :=
  ((basisMonomials (Fin d) R).map (hsymmAlgEquiv σ R hd).toLinearEquiv).reindex
    (boundedSigmaPartitionEquivFinsupp d).symm

/-- The vectors of the complete homogeneous basis are the products `h_μ`. -/
@[simp]
theorem coe_boundedHsymmPartBasis (μ : {μ : Σ n, Nat.Partition n // ∀ i ∈ μ.2.parts, i ≤ d}) :
    (boundedHsymmPartBasis σ R hd μ : MvPolynomial σ R) = hsymmPart σ R μ.val.2 := by
  simpa [boundedHsymmPartBasis, hsymmAlgHom_apply, aeval_monomial,
    hsymmPart] using prod_boundedSigmaPartitionEquivFinsupp (hsymm σ R) μ

end Complete

variable (hu : IsUnit (d.factorial : R))

/-- The power-sum products indexed by partitions with parts at most `d` form a basis
in `d` variables when `d!` is invertible. -/
noncomputable def boundedPsumPartBasis :
    Module.Basis {μ : Σ n, Nat.Partition n // ∀ i ∈ μ.2.parts, i ≤ d} R
      (symmetricSubalgebra σ R) :=
  have h : Function.Bijective (psumAlgHom σ R d) :=
    ⟨psumAlgHom_injective hd.ge hu.isRegular, psumAlgHom_surjective hd.le (hd.symm ▸ hu)⟩
  ((basisMonomials (Fin d) R).map (AlgEquiv.ofBijective _ h).toLinearEquiv).reindex
    (boundedSigmaPartitionEquivFinsupp d).symm

/-- The vectors of the power-sum basis are the products `p_μ`. -/
@[simp]
theorem coe_boundedPsumPartBasis (μ : {μ : Σ n, Nat.Partition n // ∀ i ∈ μ.2.parts, i ≤ d}) :
    (boundedPsumPartBasis σ R hd hu μ : MvPolynomial σ R) = psumPart σ R μ.val.2 := by
  simp only [boundedPsumPartBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    Module.Basis.map_apply, AlgEquiv.coe_toLinearEquiv]
  -- The generated proof of bijectivity is typed as the conjunction defining Bijective.
  erw [AlgEquiv.ofBijective_apply (psumAlgHom σ R d)]
  simpa [psumAlgHom_apply, aeval_monomial, psumPart]
    using prod_boundedSigmaPartitionEquivFinsupp (psum σ R) μ

/-! ### Restriction to one degree -/

section Restriction

variable {σ R : Type*} [CommSemiring R] {d : ℕ}
  (b : Module.Basis {μ : Σ n, Nat.Partition n // ∀ i ∈ μ.2.parts, i ≤ d} R
    (symmetricSubalgebra σ R))
  (hb : ∀ μ, (b μ : MvPolynomial σ R).IsHomogeneous μ.val.1)
  (n : ℕ)

-- Identify the degree fiber of the symmetric grading with bounded partitions of n.
include hb in
private theorem span_boundedPartBasis :
    Submodule.span R (Set.range fun μ : {μ : n.Partition // ∀ i ∈ μ.parts, i ≤ d} =>
      (b ⟨⟨n, μ.val⟩, μ.property⟩ : MvPolynomial σ R)) = symmetricHomogeneousSubmodule σ R n := by
  let A := weightedHomogeneousSubmodule R (fun _ : σ => (1 : ℕ))
  have h := b.eq_span_image_fiber_of_mem (ℳ := (symmetricSubalgebra σ R).grading A)
    (deg := fun μ => μ.val.1) (fun μ => by
      rw [Subalgebra.mem_grading_iff]
      exact hb μ) n
  have he : symmetricHomogeneousSubmodule σ R n =
      (symmetricSubalgebra σ R).toSubmodule ⊓ A n := by
    ext p
    rw [Submodule.mem_inf]
    exact mem_symmetricHomogeneousSubmodule
  rw [he, ← Subalgebra.map_val_grading, h, Submodule.map_span, Set.image_image]
  congr 1
  ext p
  constructor
  · rintro ⟨μ, rfl⟩
    exact ⟨⟨⟨n, μ.val⟩, μ.property⟩, rfl, rfl⟩
  · rintro ⟨⟨⟨m, μ⟩, hμ⟩, rfl, rfl⟩
    exact ⟨⟨μ, hμ⟩, rfl⟩

private noncomputable def boundedPartBasisOfDegree :
    Module.Basis {μ : n.Partition // ∀ i ∈ μ.parts, i ≤ d} R
      (symmetricHomogeneousSubmodule σ R n) := by
  let f : {μ : n.Partition // ∀ i ∈ μ.parts, i ≤ d} →
      {μ : Σ n, Nat.Partition n // ∀ i ∈ μ.2.parts, i ≤ d} :=
    fun μ => ⟨⟨n, μ.val⟩, μ.property⟩
  have hf : Function.Injective f := by
    intro μ ν h
    apply Subtype.ext
    simpa [f] using h
  refine Module.Basis.ofSpanEq ?_ (span_boundedPartBasis b hb n)
  exact (b.linearIndependent.comp f hf).map_injOn (symmetricSubalgebra σ R).val.toLinearMap
    Subtype.val_injective.injOn

end Restriction

variable (σ R : Type*) [Fintype σ] [CommRing R] {d : ℕ} (hd : Fintype.card σ = d) (n : ℕ)

/-- The elementary basis in degree `n`, indexed by partitions of `n` with parts at most `d`. -/
noncomputable def boundedEsymmPartBasisOfDegree :
    Module.Basis {μ : n.Partition // ∀ i ∈ μ.parts, i ≤ d} R
      (symmetricHomogeneousSubmodule σ R n) :=
  boundedPartBasisOfDegree (boundedEsymmPartBasis σ R hd) (fun μ => by
    rw [coe_boundedEsymmPartBasis]
    exact (mem_symmetricHomogeneousSubmodule.mp
      (esymmPart_mem_symmetricHomogeneousSubmodule _)).2) n

/-- The degree-`n` elementary basis vectors are the products `e_μ`. -/
@[simp]
theorem coe_boundedEsymmPartBasisOfDegree (μ : {μ : n.Partition // ∀ i ∈ μ.parts, i ≤ d}) :
    (boundedEsymmPartBasisOfDegree σ R hd n μ : MvPolynomial σ R) = esymmPart σ R μ.val := by
  simp [boundedEsymmPartBasisOfDegree, boundedPartBasisOfDegree]

section Complete

variable [DecidableEq σ]

/-- The complete homogeneous basis in degree `n`, with all parts at most `d`. -/
noncomputable def boundedHsymmPartBasisOfDegree :
    Module.Basis {μ : n.Partition // ∀ i ∈ μ.parts, i ≤ d} R
      (symmetricHomogeneousSubmodule σ R n) :=
  boundedPartBasisOfDegree (boundedHsymmPartBasis σ R hd) (fun μ => by
    rw [coe_boundedHsymmPartBasis]
    exact (mem_symmetricHomogeneousSubmodule.mp
      (hsymmPart_mem_symmetricHomogeneousSubmodule _)).2) n

/-- The degree-`n` complete homogeneous basis vectors are the products `h_μ`. -/
@[simp]
theorem coe_boundedHsymmPartBasisOfDegree (μ : {μ : n.Partition // ∀ i ∈ μ.parts, i ≤ d}) :
    (boundedHsymmPartBasisOfDegree σ R hd n μ : MvPolynomial σ R) = hsymmPart σ R μ.val := by
  simp [boundedHsymmPartBasisOfDegree, boundedPartBasisOfDegree]

end Complete

variable (hu : IsUnit (d.factorial : R))

/-- When `d!` is invertible, the power-sum products of partitions of `n` with parts at most
`d` form a basis in degree `n`, with no bound on `n`. -/
noncomputable def boundedPsumPartBasisOfDegree :
    Module.Basis {μ : n.Partition // ∀ i ∈ μ.parts, i ≤ d} R
      (symmetricHomogeneousSubmodule σ R n) :=
  boundedPartBasisOfDegree (boundedPsumPartBasis σ R hd hu) (fun μ => by
    rw [coe_boundedPsumPartBasis]
    exact isHomogeneous_psumPart R _) n

/-- The degree-`n` power-sum basis vectors are the products `p_μ`. -/
@[simp]
theorem coe_boundedPsumPartBasisOfDegree (μ : {μ : n.Partition // ∀ i ∈ μ.parts, i ≤ d}) :
    (boundedPsumPartBasisOfDegree σ R hd n hu μ : MvPolynomial σ R) = psumPart σ R μ.val := by
  simp [boundedPsumPartBasisOfDegree, boundedPartBasisOfDegree]

end TauCeti
