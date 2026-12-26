/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Discriminant
public import TauCeti.LinearAlgebra.BilinearMap.Gram.Determinant
public import TauCeti.RingTheory.Semisimple.Trace.Form
public import TauCeti.RingTheory.Trace.Regular.AlgHom
import TauCeti.Algebra.Group.AddSubgroup.ToIntSubmodule

/-!
# The regular discriminant of a possibly noncommutative algebra

Let `S` be an algebra over a commutative ring `R`, not necessarily commutative. The *regular
discriminant* of a finite family `b` in `S` is the Gram determinant `det (tr (L_{b i * b j}))` of
the regular trace form `Algebra.regularTraceForm R S`, where `tr (L_x)` is the trace over `R` of
left multiplication by `x` on all of `S`. It is not the reduced trace of a central simple algebra:
for `S = ℚ` the regular trace of `1` is `1`, and for `S = M_n(ℚ)` it is `n²`. For commutative `S`
the regular discriminant is Mathlib's `Algebra.discr`.

The regular discriminant of a `ℤ`-basis of an order `O` in a finite-dimensional division algebra
over `ℚ` is the invariant in Masser and Wüstholz's class-index bound: every full `O`-stable lattice
in `Dᵉ` contains a copy of `Oᵉ` whose index is bounded in terms of `|disc O|`. This file
establishes what that bound uses about it. The discriminant does not depend on the choice of
`ℤ`-basis; passing to a subring of finite index `I` multiplies it by `I ^ 2`; its image in `ℚ` is
the regular discriminant over `ℚ` of the same family, the trace being taken on the whole rational
algebra; and it is nonzero when that rational algebra is semisimple, for instance a division
algebra. Semisimplicity cannot be dropped: in `ℤ[ε] = ℤ[X] / (X²)` with basis `1, ε` the regular
trace form has Gram matrix `diag(2, 0)`, so the discriminant vanishes. Its sign is not fixed:
`ℤ[i]` with basis `1, i` has regular discriminant `-4`.

## Main definitions

* `Algebra.regularDiscr R b`: the determinant of the matrix `tr (L_{b i * b j})` of regular traces,
  for a finite family `b` in `S`.

## Main results

* `Algebra.regularDiscr_eq_discr`: for commutative `S` it is `Algebra.discr R b`.
* `Algebra.discr_eq_gramDet`: the discriminant is the Gram determinant of the trace form.
* `Algebra.regularDiscr_of_matrix_vecMul`: replacing `b` by the combinations `b ᵥ* P` multiplies
  the regular discriminant by `det P ^ 2`.
* `Algebra.regularDiscr_smul`: scaling `b` by `t ∈ R` multiplies the regular discriminant by
  `t ^ (2 * Fintype.card ι)`.
* `Algebra.regularDiscr_eq_regularDiscr`: two `ℤ`-bases have the same regular discriminant.
* `Algebra.regularDiscr_algHom_comp`: an injective algebra map between finite free algebras of the
  same rank preserves the regular discriminant of every finite family.
* `Algebra.regularDiscr_eq_det_toMatrix_comp_sq_mul`: along an injective algebra map `f`, the
  regular discriminant of a basis `b'` is `det (b.toMatrix (f ∘ b')) ^ 2` times that of `b`.
* `Subring.regularDiscr_eq_relIndex_sq_mul`: if `O' ≤ O` are subrings with `ℤ`-bases of the same
  size, the regular discriminant of `O'` is `[O : O'] ^ 2` times that of `O`.
* `Algebra.regularDiscr_baseChange`: the regular discriminant of the family `1 ⊗ b i` in `A ⊗[R] S`
  is the image of that of `b`, for `S` finite free over `R`.
* `Algebra.algebraMap_regularDiscr`: if `S` is a finite free `R`-algebra embedded in an algebra `E`
  over the fraction field `K` of `R` so as to span it, the regular discriminant of a family in `S`
  maps to its regular discriminant in `E` over `K`.
* `Algebra.regularDiscr_ne_zero`: in that situation, if `K` has characteristic zero and `E` is
  semisimple, the regular discriminant of every `R`-basis of `S` is nonzero.

## References

* D. W. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, Publ. Math.
  IHÉS 81 (1995), §2, where the regular-trace discriminant of an order enters the class-index
  lemma.

The basis-change results are those of Gram determinants of bilinear forms
(`LinearMap.BilinForm.gramDet`). They follow Mathlib's `Algebra.discr_of_matrix_vecMul` and
`Algebra.discr_eq_discr` for commutative algebras.
-/

public section

open LinearMap Matrix Module Submodule

namespace Algebra

section Basic

variable (R : Type*) {S : Type*} [CommRing R] [Ring S] [Algebra R S] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The **regular discriminant** of a finite family `b` in an `R`-algebra `S`, which need not be
commutative: the determinant of the matrix `tr (L_{b i * b j})` of the regular trace form, where
`tr (L_x)` is the trace over `R` of left multiplication by `x` on `S`. For commutative `S` this is
`Algebra.discr R b` (`Algebra.regularDiscr_eq_discr`). -/
noncomputable def regularDiscr (b : ι → S) : R :=
  (regularTraceForm R S).gramDet b

/-- The regular discriminant is the Gram determinant of the regular trace form. -/
theorem regularDiscr_eq_gramDet (b : ι → S) : regularDiscr R b = (regularTraceForm R S).gramDet b :=
  (rfl)

theorem regularDiscr_def (b : ι → S) :
    regularDiscr R b = (Matrix.of fun i j => regularTraceForm R S (b i) (b j)).det :=
  BilinForm.gramDet_def _ b

/-- The regular discriminant of a basis is the determinant of the matrix of the regular trace form
in that basis. -/
theorem regularDiscr_eq_det_toMatrix_regularTraceForm (b : Basis ι R S) :
    regularDiscr R b = (BilinForm.toMatrix b (regularTraceForm R S)).det :=
  BilinForm.gramDet_eq_det_toMatrix _ b

/-- For a commutative algebra the regular discriminant is Mathlib's discriminant. -/
theorem regularDiscr_eq_discr {S : Type*} [CommRing S] [Algebra R S] (b : ι → S) :
    regularDiscr R b = discr R b := by
  rw [regularDiscr_def, discr_def, regularTraceForm_eq_traceForm, traceMatrix]

/-- The discriminant of a family in a commutative algebra is its Gram determinant for the trace
form. -/
theorem discr_eq_gramDet {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (b : ι → S) :
    discr R b = (traceForm R S).gramDet b := by
  rw [discr_def, BilinForm.gramDet_def, traceMatrix]

variable {R}

/-- Reindexing a family does not change its regular discriminant. -/
@[simp]
theorem regularDiscr_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (b : ι → S)
    (e : ι ≃ ι') : regularDiscr R (b ∘ e.symm) = regularDiscr R b :=
  BilinForm.gramDet_comp_equiv _ b e.symm

/-- Replacing a family `b` by the combinations `b ᵥ* P`, with `P` a matrix over `R`, multiplies the
regular discriminant by `det P ^ 2`. -/
theorem regularDiscr_of_matrix_vecMul (b : ι → S) (P : Matrix ι ι R) :
    regularDiscr R (b ᵥ* P.map (algebraMap R S)) = P.det ^ 2 * regularDiscr R b := by
  have hcol : b ᵥ* P.map (algebraMap R S) = fun j => ∑ i, P i j • b i := by
    ext j
    simp [vecMul, dotProduct, Algebra.smul_def, Algebra.commutes]
  rw [hcol, regularDiscr_eq_gramDet, BilinForm.gramDet_sum_smul, algebraMap_self_apply,
    regularDiscr_eq_gramDet]

/-- Scaling a family `b` by `t ∈ R` multiplies its regular discriminant by
`t ^ (2 * Fintype.card ι)`. -/
theorem regularDiscr_smul (t : R) (b : ι → S) :
    regularDiscr R (t • b) = t ^ (2 * Fintype.card ι) * regularDiscr R b := by
  rw [regularDiscr_eq_gramDet, BilinForm.gramDet_smul, algebraMap_self_apply,
    regularDiscr_eq_gramDet]

/-- The regular discriminant of a family `v` is `det (b.toMatrix v) ^ 2` times that of a basis `b`.
-/
theorem regularDiscr_eq_det_toMatrix_sq_mul (b : Basis ι R S) (v : ι → S) :
    regularDiscr R v = (b.toMatrix v).det ^ 2 * regularDiscr R b := by
  rw [← regularDiscr_of_matrix_vecMul, Basis.toMatrix_map_vecMul]

/-- **Two `ℤ`-bases have the same regular discriminant.** -/
theorem regularDiscr_eq_regularDiscr (b b' : Basis ι ℤ S) :
    regularDiscr ℤ b = regularDiscr ℤ b' := by
  simpa only [regularDiscr_eq_gramDet, LinearMap.id_coe, Function.id_comp] using
    BilinForm.gramDet_comp_eq_gramDet_comp (regularTraceForm ℤ S) LinearMap.id b b'

section AlgHom

variable {S' : Type*} [Ring S'] [Algebra R S']

/-- An injective algebra map `f : S' → S` between finite free algebras of the same rank preserves
the regular discriminant of every finite family in `S'`. -/
theorem regularDiscr_algHom_comp [Module.Free R S] [Module.Finite R S] [Module.Free R S']
    [Module.Finite R S'] (f : S' →ₐ[R] S) (hf : Function.Injective f)
    (hrank : finrank R S' = finrank R S) (v : ι → S') :
    regularDiscr R (f ∘ v) = regularDiscr R v := by
  rw [regularDiscr_def, regularDiscr_def]
  simp [regularTraceForm_algHom_apply f hf hrank]

/-- The regular discriminant of a basis `b'` of `S'` is `det (b.toMatrix (f ∘ b')) ^ 2` times that
of a basis `b` of `S`, for an injective algebra map `f : S' → S`. -/
theorem regularDiscr_eq_det_toMatrix_comp_sq_mul (f : S' →ₐ[R] S) (hf : Function.Injective f)
    (b' : Basis ι R S') (b : Basis ι R S) :
    regularDiscr R b' = (b.toMatrix (f ∘ b')).det ^ 2 * regularDiscr R b := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  have := Free.of_basis b
  have := Free.of_basis b'
  have := Module.Finite.of_basis b
  have := Module.Finite.of_basis b'
  rw [← regularDiscr_eq_det_toMatrix_sq_mul, regularDiscr_algHom_comp f hf
    (by rw [finrank_eq_card_basis b', finrank_eq_card_basis b])]

end AlgHom

end Basic

section BaseChange

variable {R : Type*} (A : Type*) {S : Type*} [CommRing R] [CommRing A] [Algebra R A] [Ring S]
  [Algebra R S] [Module.Free R S] [Module.Finite R S] {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped _root_.TensorProduct in
/-- **The regular discriminant commutes with base change.** For `S` finite free over `R` and a
commutative `R`-algebra `A`, the regular discriminant over `A` of the family `1 ⊗ b i` in
`A ⊗[R] S` is the image of the regular discriminant of `b`. -/
theorem regularDiscr_baseChange (b : ι → S) :
    regularDiscr A (fun i ↦ (1 : A) ⊗ₜ[R] b i) = algebraMap R A (regularDiscr R b) := by
  rw [regularDiscr_def, regularDiscr_def, RingHom.map_det]
  congr 1
  ext i j
  simp [-regularTraceForm_apply, Algebra.algebraMap_eq_smul_one]

end BaseChange

section FractionRing

variable {R K S E : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Ring S] [Algebra R S] [Ring E] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the situation of `Algebra.algebraMap_regularTraceForm`, the regular discriminant over `R` of
a family in `S` maps to the regular discriminant over `K` of its image in `E`. -/
theorem algebraMap_regularDiscr [Module.Free R S] [Module.Finite R S] (f : S →ₐ[R] E)
    (hf : Function.Injective f) (hspan : span K (Set.range f) = ⊤) (b : ι → S) :
    algebraMap R K (regularDiscr R b) = regularDiscr K (f ∘ b) := by
  rw [regularDiscr_def, regularDiscr_def, RingHom.map_det]
  congr 1
  ext i j
  simp [-regularTraceForm_apply, algebraMap_regularTraceForm f hf hspan]

/-- **The regular discriminant of an order in a semisimple algebra is nonzero.** Let `S` be an
`R`-algebra with a finite basis `b`, embedded by an injective algebra map `f` in an algebra `E` over
the fraction field `K` of `R` so that its image spans `E`. If `K` has characteristic zero and `E`
is semisimple, then the regular discriminant of `b` is nonzero. This applies to an order in a
finite-dimensional division algebra over `ℚ`. -/
theorem regularDiscr_ne_zero [CharZero K] [IsSemisimpleRing E] (f : S →ₐ[R] E)
    (hf : Function.Injective f) (hspan : span K (Set.range f) = ⊤) (b : Basis ι R S) :
    regularDiscr R b ≠ 0 := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have hf' : Function.Injective f.toLinearMap := by simpa using hf
  have hspan' : span K (Set.range f.toLinearMap) = ⊤ := by simpa using hspan
  let bK := b.ofFractionRingOfSpan f.toLinearMap hf' hspan'
  have := Module.Finite.of_basis bK
  have hK : regularDiscr K (f ∘ b) ≠ 0 := by
    have hb : f ∘ b = bK := funext fun i => by simp [bK]
    rw [hb, regularDiscr_eq_det_toMatrix_regularTraceForm,
      ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero]
    exact TauCeti.nondegenerate_regularTraceForm
  rw [← algebraMap_regularDiscr f hf hspan] at hK
  exact fun h => hK (by rw [h, map_zero])

end FractionRing

end Algebra

namespace Subring

variable {D : Type*} [Ring D] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The regular discriminant of a subring of finite index.** If `O' ≤ O` are subrings of a ring
with `ℤ`-bases of the same size, the regular discriminant of `O'` is `[O : O'] ^ 2` times that of
`O`. -/
theorem regularDiscr_eq_relIndex_sq_mul {O' O : Subring D} (h : O' ≤ O) (b' : Basis ι ℤ O')
    (b : Basis ι ℤ O) :
    Algebra.regularDiscr ℤ b' =
      (O'.toAddSubgroup.relIndex O.toAddSubgroup : ℤ) ^ 2 * Algebra.regularDiscr ℤ b := by
  let f : O' →ₐ[ℤ] O := (Subring.inclusion h).toIntAlgHom
  -- View `O'` and `O` as `ℤ`-submodules of `D`, and transport the bases to them. A subring `P` and
  -- `P.toAddSubgroup` have the same type of elements and the same order relation by definition.
  let e (P : Subring D) : P.toAddSubgroup.toIntSubmodule ≃ₗ[ℤ] P :=
    P.toAddSubgroup.toIntSubmoduleEquiv
  have he (P : Subring D) (x : P.toAddSubgroup.toIntSubmodule) : (e P x : D) = x :=
    P.toAddSubgroup.coe_toIntSubmoduleEquiv_apply x
  have he_symm (P : Subring D) (x : P) : ((e P).symm x : D) = x :=
    P.toAddSubgroup.coe_toIntSubmoduleEquiv_symm_apply x
  have hle : O'.toAddSubgroup.toIntSubmodule ≤ O.toAddSubgroup.toIntSubmodule := h
  have hb : e O ∘ b.map (e O).symm = b := by
    ext i
    simp
  have hb' : e O ∘ Submodule.inclusion hle ∘ b'.map (e O').symm = f ∘ b' := by
    ext i
    simp [he, he_symm, f]
  have := Module.Free.of_basis b
  have := Module.Free.of_basis b'
  have := Module.Finite.of_basis b
  have := Module.Finite.of_basis b'
  rw [← Algebra.regularDiscr_algHom_comp f (Subring.inclusion_injective h)
      (by rw [Module.finrank_eq_card_basis b', Module.finrank_eq_card_basis b]),
    Algebra.regularDiscr_eq_gramDet, Algebra.regularDiscr_eq_gramDet, ← hb', ← hb]
  simpa only [LinearEquiv.coe_toLinearMap, AddSubgroup.toIntSubmodule_toAddSubgroup] using
    BilinForm.gramDet_comp_eq_relIndex_sq_mul (Algebra.regularTraceForm ℤ O)
      (e O).toLinearMap hle (b'.map (e O').symm) (b.map (e O).symm)

end Subring
