/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.FiniteMultiplicity
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.AlgHom
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.AlgHom
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary.Monomial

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
generators. For the elementary products the bound is sharp even over a nontrivial
commutative semiring, by `TauCeti.coeff_partWeight_esymmPart` and
`Nat.Partition.zeroOneMatrixCount_conjugate`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], I.2.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Proposition 7.8.2.
-/

public section

open MvPolynomial

/-- An elementary product vanishes if one of its parts exceeds the alphabet size. -/
theorem MvPolynomial.esymmPart_eq_zero_of_card_lt {σ R : Type*} [Fintype σ] [CommSemiring R]
    {n i : ℕ} {μ : n.Partition} (hi : i ∈ μ.parts) (h : Fintype.card σ < i) :
    esymmPart σ R μ = 0 :=
  Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨i, hi, esymm_eq_zero_of_card_lt h⟩)

/-- Over a nontrivial commutative semiring the elementary products that vanish are exactly
those having a part larger than the number of variables. -/
@[simp]
theorem MvPolynomial.esymmPart_eq_zero_iff {σ R : Type*} [Fintype σ] [CommSemiring R]
    [Nontrivial R] {n : ℕ} {μ : n.Partition} :
    esymmPart σ R μ = 0 ↔ ∃ i ∈ μ.parts, Fintype.card σ < i := by
  refine ⟨fun h => ?_, fun ⟨_, hi, hlt⟩ => esymmPart_eq_zero_of_card_lt hi hlt⟩
  by_contra! hμ
  -- The monomial of the conjugate partition occurs exactly once.
  have hcard : μ.conjugate.parts.card ≤ Fintype.card σ := by
    rwa [Nat.Partition.card_conjugate_parts, Multiset.sup_le]
  have hc := TauCeti.coeff_partWeight_esymmPart R μ μ.conjugate hcard
  simp [h] at hc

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

-- Project the span of the whole basis onto the degree-n component.
include hb in
private theorem span_boundedPartBasis :
    Submodule.span R (Set.range fun μ : {μ : n.Partition // ∀ i ∈ μ.parts, i ≤ d} =>
      (b ⟨⟨n, μ.val⟩, μ.property⟩ : MvPolynomial σ R)) = symmetricHomogeneousSubmodule σ R n := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun p hp => ?_
  · rintro _ ⟨μ, rfl⟩
    exact mem_symmetricHomogeneousSubmodule.mpr ⟨(b _).property, hb _⟩
  obtain ⟨hs, hh⟩ := mem_symmetricHomogeneousSubmodule.mp hp
  let proj := (homogeneousComponent n).comp (symmetricSubalgebra σ R).val.toLinearMap
  have h := Submodule.mem_map_of_mem (f := proj) (b.mem_span ⟨p, hs⟩)
  rw [Submodule.map_span] at h
  have he : proj ⟨p, hs⟩ = p := homogeneousComponent_eq_self hh
  rw [he] at h
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨_, ⟨⟨⟨m, μ⟩, hμ⟩, rfl⟩, rfl⟩
  simp only [proj, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.val_apply,
    homogeneousComponent_of_mem (hb ⟨⟨m, μ⟩, hμ⟩)]
  split_ifs with hmn
  · subst m
    exact Submodule.subset_span ⟨⟨μ, hμ⟩, rfl⟩
  · exact zero_mem _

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
  have hm (μ) : (b (f μ) : MvPolynomial σ R) ∈ symmetricHomogeneousSubmodule σ R n :=
    mem_symmetricHomogeneousSubmodule.mpr ⟨(b _).property, hb (f μ)⟩
  refine Module.Basis.mk ?_
    ((Submodule.span_range_subtype_eq_top_iff _ hm).mpr (span_boundedPartBasis b hb n)).ge
  apply LinearIndependent.of_comp (symmetricHomogeneousSubmodule σ R n).subtype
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
