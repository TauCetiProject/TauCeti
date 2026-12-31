/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.WordMonomial
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.OrbitBasis
public import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.Algebra.Algebra.Tower

/-!
# The tensor-place centralizer as a permutation Hecke algebra and as the Schur algebra

The word basis identifies tensor space with the permutation module on words. Under this
identification the centralizer of place permutations is the permutation Hecke algebra: an
invariant matrix on pairs of words acts with its first word as output and its second as input.
The forward and inverse matrix-entry formulas make this identification usable for transporting
integral orbit matrices and changes of coefficients to tensor space.

Open the scope `TauCeti.TensorWord` to use the inverse-precomposition action on words. The
action is scoped because functions also carry pointwise actions in other contexts. The
comparisons accept any finite tensor-factor index `ι` and any module basis indexed by `κ`
with finite word type `ι → κ` (in particular, any finite basis).
`FiniteStabilizerOrbits` is the finiteness typeclass required to define the Hecke algebra.
For the standard word basis, open the scope and supply its witness locally:

```lean
open scoped TauCeti.TensorWord
letI : TauCeti.FiniteStabilizerOrbits (Equiv.Perm (Fin d)) (Fin d → Fin n) :=
  ⟨fun _ _ ↦ Set.toFinite _⟩
```

For a general finite word type `ι → κ`, use the same witness with that word type and
`Equiv.Perm ι`. Specializing the basis to `Pi.basisFun R (Fin n)` recovers the standard
finite-ordinal tensor power.

## The Schur algebra

Let `R` be a commutative ring, `ι` a finite type of letters and `T = (R^ι)^{⊗n}` with the word
basis `v_I`, `I : Fin n → ι`. An element `f` of the Schur algebra `S_R(ι, n)`, a linear functional
on the degree-`n` matrix coordinates, acts on `T` by the matrix of its values on the word
monomials `x_{I,J} = ∏ₜ X_{I t, J t}`:

`Φ_R(f) v_J = ∑_I f(x_{I,J}) v_I`.

The comultiplication `Δ x_{I,J} = ∑_K x_{I,K} ⊗ x_{K,J}` turns convolution into matrix
multiplication, and the counit gives the identity matrix. Since `x_{I,J}` only depends on the
letter-pair counts of `(I, J)`, which are constant on the orbits of simultaneous place
permutations, `Φ_R(f)` commutes with place permutations. Conversely, two pairs of words with the
same letter-pair counts lie in one orbit, so the Schur basis element dual to the monomial with
exponent matrix `m` acts by the indicator matrix of the orbit with letter-pair counts `m`. These
indicators form a basis of the permutation Hecke algebra on words, which is the full centralizer
of the place action. Hence `Φ_R` is an isomorphism of `R`-algebras onto this centralizer, over
every commutative ring and in every dimension and degree.

## Main declarations

* `TauCeti.wordHeckeEquivTensorCentralizer`: the permutation Hecke algebra on basis words is the
  centralizer of the place permutations.
* `TauCeti.MatrixMonoid.wordPairCountEquiv`: the orbits of pairs of words under simultaneous
  place permutation correspond to the exponent matrices of degree `n`.
* `TauCeti.SchurAlgebra.equivWordHecke`: the Schur algebra is the permutation Hecke algebra on
  words, with `f` sent to `(I, J) ↦ f(x_{I,J})`.
* `TauCeti.SchurAlgebra.equivWordHecke_basis`: the dual monomial basis goes to the orbit
  indicators.
* `TauCeti.SchurAlgebra.equivTensorCentralizer`: for any basis of `M` indexed by the letters, the
  Schur algebra is the centralizer of the place permutations on `M^{⊗n}`, and
  `TauCeti.SchurAlgebra.repr_equivTensorCentralizer_apply` gives its matrix in the word basis.
* `TauCeti.SchurAlgebra.tensorAction`: the same comparison as an algebra map to the
  endomorphisms of `M^{⊗n}`, whose image is the centralizer (`range_tensorAction`).
* `TauCeti.SchurAlgebra.tensorModule` gives the corresponding left Schur action on tensor space.
  Use `letI := tensorModule n b` and `letI := tensorModule_isScalarTower n b` for the action
  and its compatibility with the base scalars.
* `TauCeti.exists_schurAlgebra_equiv_centralizer`: the same isomorphism for `R^d`, stated with
  `TauCeti.permTensorActionAlgHom` and `TauCeti.tensorPowerBasis`.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §2, Theorem 2.6c.
* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §2.10, for permutation Hecke algebras.
* D. Benson and S. Doty, *Schur–Weyl duality over finite fields*, Arch. Math. 93 (2009), §3,
  equation (2).
-/

public section

open scoped TensorProduct

namespace TauCeti

open scoped TensorWord

variable (R : Type*) {M κ : Type*} (ι : Type*) [Finite ι] [CommRing R]
  [AddCommMonoid M] [Module R M] (b : Module.Basis κ R M) [Finite (ι → κ)]
  [FiniteStabilizerOrbits (Equiv.Perm ι) (ι → κ)]

/-- The permutation Hecke algebra on basis words is the full place-action centralizer.
The comparison sends an invariant matrix to the operator with exactly those word entries.
Specialize to `ι := Fin d` and `b := Pi.basisFun R (Fin n)` for `permTensorActionAlgHom R n d`. -/
noncomputable def wordHeckeEquivTensorCentralizer :
    permutationHeckeModule (Equiv.Perm ι) (ι → κ) R ≃ₐ[R]
      Subalgebra.centralizer R
        (Set.range (PiTensorProduct.reindexRepresentation R M ι).asAlgebraHom) :=
  (PermutationHecke.toIntertwiningMapAlgEquiv _ _ _).trans
    ((Representation.intertwiningMapEquivCentralizer _).trans
      (wordPermutationEquivTensorPower R ι b).centralizerAlgEquiv)

/-- The Hecke comparison preserves output-input matrix entries in the tensor basis. -/
@[simp↓]
theorem repr_wordHeckeEquivTensorCentralizer_apply_piTensorProduct (h :
    permutationHeckeModule (Equiv.Perm ι) (ι → κ) R) (I J : ι → κ) :
    (Basis.piTensorProduct fun _ : ι => b).repr
        ((wordHeckeEquivTensorCentralizer R ι b h).val
          ((Basis.piTensorProduct fun _ : ι => b) J)) I =
      (h : (ι → κ) × (ι → κ) → R) (I, J) := by
  have hj : (wordPermutationEquivTensorPower R ι b).toLinearEquiv.symm
      ((Basis.piTensorProduct fun _ : ι => b) J) = MonoidAlgebra.single J 1 := by
    apply (wordPermutationEquivTensorPower R ι b).toLinearEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    exact ((wordPermutationEquivTensorPower_single R ι b J 1).trans (one_smul R _)).symm
  calc
    _ = ((PermutationHecke.toIntertwiningMapAlgEquiv _ _ _ h)
        (MonoidAlgebra.single J 1)).coeff I := by
      simp only [wordHeckeEquivTensorCentralizer, AlgEquiv.trans_apply,
        Representation.Equiv.val_centralizerAlgEquiv_apply,
        Representation.val_intertwiningMapEquivCentralizer_apply,
        LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hj]
      exact repr_wordPermutationEquivTensorPower R ι b _ I
    _ = _ := by
      rw [← PermutationHecke.toIntertwiningMapAlgEquiv_symm_apply,
        AlgEquiv.symm_apply_apply]

/-- The inverse Hecke comparison reads the output-input entries of a commuting operator. -/
@[simp]
theorem wordHeckeEquivTensorCentralizer_symm_apply (f :
    Subalgebra.centralizer R
      (Set.range (PiTensorProduct.reindexRepresentation R M ι).asAlgebraHom)) (I J : ι → κ) :
    ((wordHeckeEquivTensorCentralizer R ι b).symm f : (ι → κ) × (ι → κ) → R) (I, J) =
      (Basis.piTensorProduct fun _ : ι => b).repr
        (f.val ((Basis.piTensorProduct fun _ : ι => b) J)) I := by
  rw [← repr_wordHeckeEquivTensorCentralizer_apply_piTensorProduct R ι b,
    AlgEquiv.apply_symm_apply]

end TauCeti

namespace TauCeti

open scoped TensorWord

namespace MatrixMonoid

variable {ι : Type*} {n : ℕ}

/-- Two pairs of words have the same letter-pair counts exactly when they lie in one orbit of the
simultaneous place-permutation action. -/
theorem wordPairCount_eq_wordPairCount_iff_mem_orbit {I J I' J' : Fin n → ι} :
    wordPairCount I J = wordPairCount I' J' ↔
      (I', J') ∈ MulAction.orbit (Equiv.Perm (Fin n)) (I, J) := by
  rw [wordPairCount_eq_wordPairCount_iff]
  constructor
  · rintro ⟨σ, rfl, rfl⟩
    exact ⟨σ⁻¹, Prod.ext (funext fun t ↦ by simp) (funext fun t ↦ by simp)⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hσ
    exact ⟨σ⁻¹, funext fun t ↦ by simp, funext fun t ↦ by simp⟩

/-- Simultaneous place permutations preserve letter-pair counts. -/
@[simp]
theorem wordPairCount_smul (σ : Equiv.Perm (Fin n)) (I J : Fin n → ι) :
    wordPairCount (σ • I) (σ • J) = wordPairCount I J :=
  (wordPairCount_eq_wordPairCount_iff_mem_orbit.mpr ⟨σ, rfl⟩).symm

/-- The orbits of pairs of words under simultaneous place permutation correspond to the exponent
matrices of total degree `n`, through the letter-pair counts. -/
noncomputable def wordPairCountEquiv :
    MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) ((Fin n → ι) × (Fin n → ι)) ≃
      {s : (ι × ι) →₀ ℕ // s.degree = n} :=
  Equiv.ofBijective
    (Quotient.lift (fun p ↦ ⟨wordPairCount p.1 p.2, degree_wordPairCount p.1 p.2⟩)
      fun _ _ h ↦ Subtype.ext (wordPairCount_eq_wordPairCount_iff_mem_orbit.mpr h).symm)
    ⟨fun p q ↦ Quotient.inductionOn₂ p q fun _ _ h ↦
        Quotient.sound (wordPairCount_eq_wordPairCount_iff_mem_orbit.mp
          (congrArg Subtype.val h).symm),
      fun s ↦ (exists_wordPairCount_eq s.property).elim fun I ⟨J, h⟩ ↦
        ⟨⟦(I, J)⟧, Subtype.ext h⟩⟩

/-- The exponent matrix attached to the orbit of `(I, J)` is the letter-pair count of `(I, J)`. -/
@[simp]
theorem coe_wordPairCountEquiv_mk (p : (Fin n → ι) × (Fin n → ι)) :
    (wordPairCountEquiv ⟦p⟧ : (ι × ι) →₀ ℕ) = wordPairCount p.1 p.2 :=
  (rfl)

/-- The orbit attached to the letter-pair count of `(I, J)` is the orbit of `(I, J)`. -/
@[simp]
theorem wordPairCountEquiv_symm_mk (I J : Fin n → ι) :
    wordPairCountEquiv.symm ⟨wordPairCount I J, degree_wordPairCount I J⟩ =
      (⟦(I, J)⟧ : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) _) :=
  wordPairCountEquiv.symm_apply_eq.mpr (Subtype.ext (coe_wordPairCountEquiv_mk (I, J)).symm)

end MatrixMonoid

namespace SchurAlgebra

open MatrixMonoid PermutationHecke

variable (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ)

/-- The values of a Schur-algebra element on the word monomials, as an invariant function on
pairs of words. -/
private noncomputable def toWordHecke :
    SchurAlgebra R ι n →ₗ[R] permutationHeckeModule (Equiv.Perm (Fin n)) (Fin n → ι) R where
  toFun f := ⟨fun p ↦ f (homogeneousWordMonomial R ι p.1 p.2), mem_iff.mpr
    ⟨fun σ p ↦ by
      rw [Prod.smul_fst, Prod.smul_snd,
        homogeneousWordMonomial_eq_of_wordPairCount_eq R ι (wordPairCount_smul σ p.1 p.2)],
      Set.toFinite _⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private theorem toWordHecke_apply (f : SchurAlgebra R ι n) (I J : Fin n → ι) :
    (toWordHecke R ι n f : (Fin n → ι) × (Fin n → ι) → R) (I, J) =
      f (homogeneousWordMonomial R ι I J) :=
  (rfl)

private theorem toWordHecke_one : toWordHecke R ι n 1 = 1 := by
  refine Subtype.ext (funext fun ⟨I, J⟩ ↦ ?_)
  rw [toWordHecke_apply, one_apply_homogeneousWordMonomial, PermutationHecke.one_apply,
    Finsupp.single_apply, eq_comm]

private theorem toWordHecke_mul (f g : SchurAlgebra R ι n) :
    toWordHecke R ι n (f * g) = toWordHecke R ι n f * toWordHecke R ι n g := by
  refine Subtype.ext (funext fun ⟨I, J⟩ ↦ ?_)
  rw [PermutationHecke.mul_apply, finsum_eq_sum_of_fintype]
  simp only [toWordHecke_apply]
  exact mul_apply_homogeneousWordMonomial f g I J

private theorem toWordHecke_basis (s : {s : (ι × ι) →₀ ℕ // s.degree = n}) :
    toWordHecke R ι n (basis R ι n s) = orbitBasis _ _ R (wordPairCountEquiv.symm s) := by
  classical
  refine Subtype.ext (funext fun ⟨I, J⟩ ↦ ?_)
  simp only [toWordHecke_apply, basis_apply_homogeneousWordMonomial, orbitBasis_apply,
    Equiv.eq_symm_apply, Subtype.ext_iff, coe_wordPairCountEquiv_mk]

private theorem toWordHecke_eq_basis_equiv :
    toWordHecke R ι n =
      ((basis R ι n).equiv (orbitBasis _ _ R) wordPairCountEquiv.symm).toLinearMap :=
  (basis R ι n).ext fun s ↦ by
    rw [toWordHecke_basis, LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]

/-- **The Schur algebra is the permutation Hecke algebra on words.** An element `f` of
`S_R(ι, n)` goes to the invariant matrix `(I, J) ↦ f(x_{I,J})` of its values on word monomials;
convolution becomes the matrix product over words. -/
noncomputable def equivWordHecke :
    SchurAlgebra R ι n ≃ₐ[R] permutationHeckeModule (Equiv.Perm (Fin n)) (Fin n → ι) R :=
  AlgEquiv.ofBijective (AlgHom.ofLinearMap (toWordHecke R ι n) (toWordHecke_one R ι n)
    (toWordHecke_mul R ι n)) <| by
      rw [← AlgHom.coe_toLinearMap, AlgHom.toLinearMap_ofLinearMap, toWordHecke_eq_basis_equiv]
      exact LinearEquiv.bijective _

variable {R ι n}

/-- The Hecke matrix of a Schur-algebra element records its values on word monomials. -/
@[simp]
theorem equivWordHecke_apply (f : SchurAlgebra R ι n) (I J : Fin n → ι) :
    (equivWordHecke R ι n f : (Fin n → ι) × (Fin n → ι) → R) (I, J) =
      f (homogeneousWordMonomial R ι I J) :=
  (rfl)

/-- The Schur-algebra element with a given Hecke matrix takes the matrix entries as its values on
word monomials. -/
@[simp]
theorem equivWordHecke_symm_apply (h : permutationHeckeModule (Equiv.Perm (Fin n)) (Fin n → ι) R)
    (I J : Fin n → ι) :
    (equivWordHecke R ι n).symm h (homogeneousWordMonomial R ι I J) =
      (h : (Fin n → ι) × (Fin n → ι) → R) (I, J) := by
  rw [← equivWordHecke_apply, AlgEquiv.apply_symm_apply]

/-- **Dual monomials are orbit indicators.** The Schur basis element dual to the monomial with
exponent matrix `s` goes to the indicator of the orbit of pairs of words with letter-pair
count `s`. -/
theorem equivWordHecke_basis (s : {s : (ι × ι) →₀ ℕ // s.degree = n}) :
    equivWordHecke R ι n (basis R ι n s) = orbitBasis _ _ R (wordPairCountEquiv.symm s) :=
  toWordHecke_basis R ι n s

/-- The Schur basis element dual to the letter-pair count of `(I, J)` goes to the indicator of the
orbit of `(I, J)`. -/
theorem equivWordHecke_basis_wordPairCount (I J : Fin n → ι) :
    equivWordHecke R ι n (basis R ι n ⟨wordPairCount I J, degree_wordPairCount I J⟩) =
      orbitBasis _ _ R ⟦(I, J)⟧ := by
  rw [equivWordHecke_basis, wordPairCountEquiv_symm_mk]

section TensorCentralizer

variable {M : Type*} [AddCommMonoid M] [Module R M]

variable (R n) in
/-- **The Schur algebra is the centralizer of the place permutations.** For a basis `b` of `M`
indexed by the letters `ι`, the element `f` of `S_R(ι, n)` acts on `M^{⊗n}` by
`v_J ↦ ∑_I f(x_{I,J}) v_I` in the word basis of `b`; this is an isomorphism onto the operators
commuting with every permutation of the tensor factors, over every commutative ring. -/
noncomputable def equivTensorCentralizer (b : Module.Basis ι R M) :
    SchurAlgebra R ι n ≃ₐ[R]
      Subalgebra.centralizer R
        (Set.range (PiTensorProduct.reindexRepresentation R M (Fin n)).asAlgebraHom) :=
  (equivWordHecke R ι n).trans (wordHeckeEquivTensorCentralizer R (Fin n) b)

/-- The matrix of `Φ_R(f)` in the word basis: its entry at output `I` and input `J` is the value
of `f` on the word monomial `x_{I,J}`. -/
@[simp↓]
theorem repr_equivTensorCentralizer_apply (b : Module.Basis ι R M) (f : SchurAlgebra R ι n)
    (I J : Fin n → ι) :
    (Basis.piTensorProduct fun _ : Fin n ↦ b).repr
        ((equivTensorCentralizer R n b f).val ((Basis.piTensorProduct fun _ : Fin n ↦ b) J)) I =
      f (homogeneousWordMonomial R ι I J) := by
  rw [equivTensorCentralizer, AlgEquiv.trans_apply,
    repr_wordHeckeEquivTensorCentralizer_apply_piTensorProduct, equivWordHecke_apply]

/-- The Schur-algebra element acting by a commuting operator takes its word-basis matrix entries
as values on word monomials. -/
@[simp]
theorem equivTensorCentralizer_symm_apply (b : Module.Basis ι R M) (φ : Subalgebra.centralizer R
    (Set.range (PiTensorProduct.reindexRepresentation R M (Fin n)).asAlgebraHom))
    (I J : Fin n → ι) :
    (equivTensorCentralizer R n b).symm φ (homogeneousWordMonomial R ι I J) =
      (Basis.piTensorProduct fun _ : Fin n ↦ b).repr
        (φ.val ((Basis.piTensorProduct fun _ : Fin n ↦ b) J)) I := by
  rw [← repr_equivTensorCentralizer_apply b, AlgEquiv.apply_symm_apply]

variable (R n) in
/-- **The action of the Schur algebra on tensor space.** For a basis `b` of `M` indexed by the
letters `ι`, the element `f` of `S_R(ι, n)` acts on `M^{⊗n}` by `v_J ↦ ∑_I f(x_{I,J}) v_I` in the
word basis of `b`. This is `equivTensorCentralizer` followed by the inclusion of the centralizer
into all endomorphisms. -/
noncomputable def tensorAction (b : Module.Basis ι R M) :
    SchurAlgebra R ι n →ₐ[R] Module.End R (⨂[R] _ : Fin n, M) :=
  (Subalgebra.val _).comp (equivTensorCentralizer R n b).toAlgHom

/-- The Schur action is the operator given by the comparison with the place centralizer. -/
theorem tensorAction_apply (b : Module.Basis ι R M) (f : SchurAlgebra R ι n) :
    tensorAction R n b f = (equivTensorCentralizer R n b f).val :=
  (rfl)

/-- The matrix of the Schur action in the word basis: its entry at output `I` and input `J` is
the value of `f` on the word monomial `x_{I,J}`. -/
@[simp↓]
theorem repr_tensorAction_apply (b : Module.Basis ι R M) (f : SchurAlgebra R ι n)
    (I J : Fin n → ι) :
    (Basis.piTensorProduct fun _ : Fin n ↦ b).repr
        (tensorAction R n b f ((Basis.piTensorProduct fun _ : Fin n ↦ b) J)) I =
      f (homogeneousWordMonomial R ι I J) := by
  rw [tensorAction_apply, repr_equivTensorCentralizer_apply]

/-- The Schur algebra acts faithfully on tensor space, in every dimension and degree. -/
theorem tensorAction_injective (b : Module.Basis ι R M) :
    Function.Injective (tensorAction R n b) :=
  Subtype.val_injective.comp (equivTensorCentralizer R n b).injective

/-- The image of the Schur action is the centralizer of the place permutations. -/
theorem range_tensorAction (b : Module.Basis ι R M) :
    (tensorAction R n b).range = Subalgebra.centralizer R
      (Set.range (PiTensorProduct.reindexRepresentation R M (Fin n)).asAlgebraHom) := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨(equivTensorCentralizer R n b).symm ⟨x, hx⟩, ?_⟩⟩
  · rintro ⟨f, rfl⟩
    exact (equivTensorCentralizer R n b f).property
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tensorAction_apply,
      AlgEquiv.apply_symm_apply]

open PiTensorProduct (reindexRepresentation) in
/-- The Schur operator of any algebra element commutes with each place permutation. -/
theorem equivTensorCentralizer_reindexRepresentation_apply (b : Module.Basis ι R M)
    (a : SchurAlgebra R ι n) (σ : Equiv.Perm (Fin n)) (v : ⨂[R] _ : Fin n, M) :
    (equivTensorCentralizer R n b a).val (reindexRepresentation R M (Fin n) σ v) =
      reindexRepresentation R M (Fin n) σ ((equivTensorCentralizer R n b a).val v) := by
  have hc := (reindexRepresentation R M (Fin n)).mem_centralizer_range_asAlgebraHom_iff.mp
    (equivTensorCentralizer R n b a).property σ
  exact LinearMap.congr_fun hc.eq v

variable (n) in
/-- The left Schur action on tensor space attached to a basis. It is local to this
choice of basis. -/
noncomputable abbrev tensorModule (b : Module.Basis ι R M) :
    Module (SchurAlgebra R ι n) (⨂[R] _ : Fin n, M) :=
  Module.compHom _ (tensorAction R n b).toRingHom

/-- The Schur scalar action is evaluation of the corresponding centralizer operator. -/
@[simp]
theorem tensorModule_smul (b : Module.Basis ι R M) (a : SchurAlgebra R ι n)
    (v : ⨂[R] _ : Fin n, M) :
    letI := tensorModule n b
    a • v = (equivTensorCentralizer R n b a).val v :=
  LinearMap.congr_fun (tensorAction_apply b a) v

variable (n) in
/-- The Schur action on tensor space is compatible with the original action of `R`. -/
theorem tensorModule_isScalarTower (b : Module.Basis ι R M) :
    letI := tensorModule n b
    IsScalarTower R (SchurAlgebra R ι n) (⨂[R] _ : Fin n, M) :=
  (tensorAction R n b).isScalarTower_compHom

end TensorCentralizer

end SchurAlgebra

open MatrixMonoid in
/-- **Green's comparison of the Schur algebra with the place centralizer** for `T = (R^d)^{⊗n}`.
There is an `R`-algebra isomorphism from `S_R(d, n)` onto the commutant of the place
permutations under which the functional dual to the monomial with exponent matrix `m` acts by the
indicator matrix of the pairs of words whose letter-pair counts are `m`. -/
theorem exists_schurAlgebra_equiv_centralizer (R : Type*) [CommRing R] (d n : ℕ) :
    ∃ e : SchurAlgebra R (Fin d) n ≃ₐ[R]
        Subalgebra.centralizer R
          ((permTensorActionAlgHom R d n).range : Set (Module.End R (⨂[R] _ : Fin n, Fin d → R))),
      ∀ (m : {s : (Fin d × Fin d) →₀ ℕ // s.degree = n}) (I J : Fin n → Fin d),
        (tensorPowerBasis R d n).repr
            ((e (SchurAlgebra.basis R (Fin d) n m)).val (tensorPowerBasis R d n J)) I =
          if m.val = ∑ t, Finsupp.single (I t, J t) 1 then 1 else 0 := by
  refine ⟨(SchurAlgebra.equivTensorCentralizer R n (Pi.basisFun R (Fin d))).trans
    (Subalgebra.equivOfEq _ _ (by
      rw [AlgHom.coe_range, permTensorActionAlgHom_def, permTensorAction_def])), fun m I J ↦ ?_⟩
  rw [tensorPowerBasis_def, AlgEquiv.trans_apply, Subalgebra.equivOfEq_apply,
    SchurAlgebra.repr_equivTensorCentralizer_apply,
    SchurAlgebra.basis_apply_homogeneousWordMonomial,
    wordPairCount_def]
  simp only [@eq_comm _ m.val]

end TauCeti
