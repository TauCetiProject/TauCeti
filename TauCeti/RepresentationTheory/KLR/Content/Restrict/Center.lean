/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Center
public import TauCeti.RepresentationTheory.KLR.Content.Basis
public import TauCeti.RingTheory.Idempotents.Corner.Central

/-!
# The centre of `R(ν)` for arbitrary colour sets

For an arbitrary, possibly infinite, colour type `I` and a content `ν` of height `n`, the
fixed-content quiver Hecke algebra `R(ν) = TauCeti.KLR.ContentQuiverHeckeAlgebra P ν` is the
fixed-content corner of the parameters restricted to the finite set `supp ν`. This file
identifies its centre with the invariant fixed-content polynomial families
`Z(ν) = TauCeti.KLR.contentPolynomialInvariants ν k`, families of polynomials indexed by the
colour sequences of content `ν` in `I` and invariant under simultaneous permutation of
variables and sequence labels. It also proves that `R(ν)` is free over `Z(ν)`, of rank `(n!)²`
over a nonzero ring. Everything holds over every commutative coefficient ring and for all
parameters.

A family `f` acts on `R(ν)` as `∑ᵢ fᵢ(y) e(i)`, where a sequence `i` of content `ν` is read as a
sequence with values in `supp ν`. An element of `R(ν)` central in the corner of the central
idempotent `e(ν)` is central in the quiver Hecke algebra on `n` strands with colours `supp ν`,
so it is an invariant family over all support-valued sequences; reading that family on the
sequences of content `ν` gives an element of `Z(ν)`. Freeness comes from the basis theorem
`TauCeti.KLR.ContentQuiverHeckeAlgebra.basisOfReducedWords`, which expands every element of
`R(ν)` uniquely as `∑_w ψ_(ω w) f_w(y)`, and from the freeness of the fixed-content polynomial
families over `Z(ν)`, of rank `n!`.

## Main definitions

* `TauCeti.KLR.ContentQuiverHeckeAlgebra.polynomialFamilyMap`: evaluation of fixed-content
  polynomial families at the dots of `R(ν)`.
* `TauCeti.KLR.ContentQuiverHeckeAlgebra.crossingPolynomialFamilyEquiv`: the expansion of `R(ν)`
  along crossings with fixed-content polynomial coefficients, linear over `Z(ν)`.

## Main results

* `TauCeti.KLR.ContentQuiverHeckeAlgebra.instIsCentralContentPolynomialInvariants`: the centre
  of `R(ν)` is `Z(ν)`, as an `Algebra.IsCentral` instance.
* `TauCeti.KLR.ContentQuiverHeckeAlgebra.center_eq_map_contentPolynomialInvariants`: the central
  elements of `R(ν)` are the evaluations of the invariant families.
* `TauCeti.KLR.ContentQuiverHeckeAlgebra.finrank_contentPolynomialInvariants`: over a nonzero
  ring, `R(ν)` has rank `(n!)²` over its centre.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory 13 (2009), 309–347, §2.3 (the centre of `R(ν)` and the freeness of `R(ν)`
  over it).
* R. Rouquier, *2-Kac–Moody algebras*, §3.2, for quiver Hecke algebras on arbitrary colour sets.
-/

public section

noncomputable section

namespace TauCeti.KLR.ContentQuiverHeckeAlgebra

open QuiverHeckeAlgebra Module

section Sequences

variable {I k : Type*} [CommRing k] {ν : I →₀ ℕ}

/-- A sequence of content `ν`, read as a sequence with values in `supp ν`. -/
private abbrev toSupport (i : Seq ν) : Fin ν.degree → ν.support :=
  fun r => ⟨i r, i.apply_mem_support r⟩

private theorem toSupport_injective : Function.Injective (toSupport (ν := ν)) :=
  fun _ _ h => Seq.ext fun r => congrArg Subtype.val (congrFun h r)

private theorem toSupport_smul (w : Equiv.Perm (Fin ν.degree)) (i : Seq ν) :
    toSupport (w • i) = toSupport i ∘ ⇑w⁻¹ := (rfl)

variable (ν) in
/-- Extension by zero of a fixed-content family to all support-valued sequences. -/
private def supportFamily (f : Seq ν → MvPolynomial (Fin ν.degree) k) :
    (Fin ν.degree → ν.support) → MvPolynomial (Fin ν.degree) k :=
  Function.extend toSupport f 0

private theorem supportFamily_toSupport (f : Seq ν → MvPolynomial (Fin ν.degree) k)
    (i : Seq ν) : supportFamily ν f (toSupport i) = f i :=
  toSupport_injective.extend_apply _ _ _

variable [DecidableEq I]

private theorem content_toSupport (i : Seq ν) :
    content (toSupport i) = ν.subtypeDomain (· ∈ ν.support) := by
  have h := (Seq.supportSeqEquiv ν i).property
  rwa [Seq.val_supportSeqEquiv_apply] at h

/-- The support-valued sequences of the restricted content are those of content `ν`. -/
private theorem exists_toSupport_eq_iff (j : Fin ν.degree → ν.support) :
    (∃ i, toSupport i = j) ↔ content j = ν.subtypeDomain (· ∈ ν.support) := by
  refine ⟨fun ⟨i, hi⟩ => hi ▸ content_toSupport i, fun hj => ?_⟩
  exact ⟨(Seq.supportSeqEquiv ν).symm ⟨j, hj⟩, (Seq.val_supportSeqEquiv_apply ν _).symm.trans
    (congrArg Subtype.val ((Seq.supportSeqEquiv ν).apply_symm_apply ⟨j, hj⟩))⟩

omit [DecidableEq I] in
/-- Extending an invariant family by zero gives an invariant family on all support-valued
sequences. -/
private theorem supportFamily_mem_invariantPolynomialFamilies
    {f : Seq ν → MvPolynomial (Fin ν.degree) k} (hf : f ∈ contentPolynomialInvariants ν k) :
    supportFamily ν f ∈ invariantPolynomialFamilies ν.support (Fin ν.degree) k := by
  classical
  rw [mem_invariantPolynomialFamilies]
  intro w j
  by_cases hj : ∃ i, toSupport i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [← toSupport_smul, supportFamily_toSupport, supportFamily_toSupport,
      mem_contentPolynomialInvariants.mp hf w i]
  · have hj' : ¬∃ i, toSupport i = j ∘ ⇑w⁻¹ := by
      rw [exists_toSupport_eq_iff, content_comp_perm, ← exists_toSupport_eq_iff]
      exact hj
    rw [supportFamily, Function.extend_apply' _ _ _ hj,
      Function.extend_apply' _ _ _ hj', Pi.zero_apply, Pi.zero_apply, map_zero]

end Sequences

variable {I k : Type*} [DecidableEq I] [CommRing k] {A : SymmetrizableDatum I}
  (P : Parameters A k) (ν : I →₀ ℕ)

/-- The underlying function of `polynomialFamilyMap`: compress the evaluation of the extension
by zero. -/
private def polynomialFamilyMapFun (f : Seq ν → MvPolynomial (Fin ν.degree) k) :
    ContentQuiverHeckeAlgebra P ν :=
  (isIdempotentElem_contentIdempotent _).compressAlgHom k (isMulCentral_contentIdempotent _)
    (QuiverHeckeAlgebra.polynomialFamilyMap _ ν.degree (supportFamily ν f))

variable {P ν} in
/-- Elements of `R(ν)` are determined by their projections to the sequences of content `ν`. -/
theorem eq_of_forall_mul_e_eq {a b : ContentQuiverHeckeAlgebra P ν}
    (h : ∀ i : Seq ν, a.val * e (fun r => ⟨i r, i.apply_mem_support r⟩) =
      b.val * e (fun r => ⟨i r, i.apply_mem_support r⟩)) : a = b := by
  apply Subtype.ext
  apply QuiverHeckeAlgebra.eq_of_forall_mul_e_eq
  intro j
  by_cases hj : content j = ν.subtypeDomain (· ∈ ν.support)
  · obtain ⟨i, rfl⟩ := (exists_toSupport_eq_iff j).2 hj
    exact h i
  · rw [contentCorner_mul_e_eq_zero _ a j hj, contentCorner_mul_e_eq_zero _ b j hj]

variable {P ν} in
private theorem polynomialFamilyMapFun_mul_e (f : Seq ν → MvPolynomial (Fin ν.degree) k)
    (i : Seq ν) :
    (polynomialFamilyMapFun P ν f).val * e (toSupport i) =
      orderedProdEval y (f i) * e (toSupport i) := by
  rw [polynomialFamilyMapFun, val_compress_contentIdempotent_mul_e,
    ite_eq_left (content_toSupport i), QuiverHeckeAlgebra.polynomialFamilyMap_mul_e,
    supportFamily_toSupport]

/-- **Evaluation of fixed-content polynomial families in `R(ν)`** for an arbitrary colour type:
a family `f` of polynomials indexed by the sequences of content `ν` goes to `∑ᵢ fᵢ(y) e(i)`. -/
def polynomialFamilyMap :
    (Seq ν → MvPolynomial (Fin ν.degree) k) →ₐ[k] ContentQuiverHeckeAlgebra P ν where
  toFun := polynomialFamilyMapFun P ν
  map_one' := eq_of_forall_mul_e_eq fun i => by
    rw [polynomialFamilyMapFun_mul_e, IsIdempotentElem.Corner.val_one, contentIdempotent_mul_e,
      ite_eq_left (content_toSupport i), Pi.one_apply, orderedProdEval_one, one_mul]
  map_mul' f g := by
    rw [polynomialFamilyMapFun, polynomialFamilyMapFun, polynomialFamilyMapFun, ← map_mul,
      ← map_mul]
    congr 2
    simpa only [supportFamily, mul_zero] using Function.extend_mul toSupport f g 0 0
  map_zero' := by
    rw [polynomialFamilyMapFun, supportFamily, Function.extend_zero, map_zero, map_zero]
  map_add' f g := by
    rw [polynomialFamilyMapFun, polynomialFamilyMapFun, polynomialFamilyMapFun, ← map_add,
      ← map_add]
    congr 2
    simpa only [supportFamily, add_zero] using Function.extend_add toSupport f g 0 0
  commutes' c := eq_of_forall_mul_e_eq fun i => by
    rw [polynomialFamilyMapFun_mul_e, IsIdempotentElem.Corner.val_algebraMap, smul_mul_assoc,
      contentIdempotent_mul_e, ite_eq_left (content_toSupport i), Pi.algebraMap_apply,
      MvPolynomial.algebraMap_eq, orderedProdEval_C, Algebra.smul_def]

/-- The projection of the evaluation of a family to a sequence of content `ν` is the
corresponding polynomial evaluated at the dots. -/
@[simp]
theorem polynomialFamilyMap_mul_e (f : Seq ν → MvPolynomial (Fin ν.degree) k) (i : Seq ν) :
    (polynomialFamilyMap P ν f).val * e (fun r => ⟨i r, i.apply_mem_support r⟩) =
      orderedProdEval y (f i) * e (fun r => ⟨i r, i.apply_mem_support r⟩) :=
  polynomialFamilyMapFun_mul_e f i

/-- A family supported on one sequence evaluates to the corresponding polynomial times its
sequence idempotent, compressed to `R(ν)`. -/
theorem polynomialFamilyMap_single (i : Seq ν) (p : MvPolynomial (Fin ν.degree) k) :
    polynomialFamilyMap P ν (Pi.single i p) =
      (isIdempotentElem_contentIdempotent _).compressAlgHom k (isMulCentral_contentIdempotent _)
        (orderedProdEval y p * e (fun r => ⟨i r, i.apply_mem_support r⟩)) := by
  classical
  refine eq_of_forall_mul_e_eq fun j => ?_
  rw [polynomialFamilyMap_mul_e, val_compress_contentIdempotent_mul_e,
    ite_eq_left (content_toSupport j), mul_assoc, e_mul_e]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : toSupport i ≠ toSupport j := toSupport_injective.ne hij
    simp [Pi.single_eq_of_ne' hij, hne]

/-- Invariant fixed-content families evaluate to central elements of `R(ν)`. -/
theorem polynomialFamilyMap_mem_center (f : contentPolynomialInvariants ν k) :
    polynomialFamilyMap P ν f.val ∈ Subalgebra.center k (ContentQuiverHeckeAlgebra P ν) :=
  Subalgebra.map_center_le_center
    ((isIdempotentElem_contentIdempotent _).compressAlgHom_surjective k
      (isMulCentral_contentIdempotent _))
    ⟨_, QuiverHeckeAlgebra.polynomialFamilyMap_mem_center
      (supportFamily_mem_invariantPolynomialFamilies f.property), rfl⟩

/-- The central scalar structure of `R(ν)` over the invariant fixed-content polynomial
families. -/
instance algebraContentPolynomialInvariants :
    Algebra (contentPolynomialInvariants ν k) (ContentQuiverHeckeAlgebra P ν) :=
  ((polynomialFamilyMap P ν).comp (contentPolynomialInvariants ν k).val).toRingHom.toAlgebra'
    fun f a => (Subalgebra.mem_center_iff.mp (polynomialFamilyMap_mem_center P ν f) a).symm

/-- Invariant scalars act on `R(ν)` by evaluating their polynomial families. -/
@[simp]
theorem algebraMap_contentPolynomialInvariants_apply (f : contentPolynomialInvariants ν k) :
    algebraMap (contentPolynomialInvariants ν k) (ContentQuiverHeckeAlgebra P ν) f =
      polynomialFamilyMap P ν f.val := (rfl)

/-- The invariant-family scalar structure extends the coefficient-ring structure. -/
instance : IsScalarTower k (contentPolynomialInvariants ν k) (ContentQuiverHeckeAlgebra P ν) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [algebraMap_contentPolynomialInvariants_apply, Subalgebra.coe_algebraMap, AlgHom.commutes]

/-- Every central element of `R(ν)` is the evaluation of an invariant fixed-content polynomial
family. -/
theorem exists_polynomialFamilyMap_eq_of_mem_center {a : ContentQuiverHeckeAlgebra P ν}
    (ha : a ∈ Subalgebra.center k (ContentQuiverHeckeAlgebra P ν)) :
    ∃ f ∈ contentPolynomialInvariants ν k, polynomialFamilyMap P ν f = a := by
  -- A central element of the corner of a central idempotent is central in the ambient algebra.
  obtain ⟨g, hg, hga⟩ := QuiverHeckeAlgebra.exists_polynomialFamilyMap_eq_of_mem_center _ _
    (((isIdempotentElem_contentIdempotent _).val_mem_center_iff
      (isMulCentral_contentIdempotent _)).2 ha)
  refine ⟨fun i => g (toSupport i), mem_contentPolynomialInvariants.mpr fun w i => ?_,
    eq_of_forall_mul_e_eq fun i => ?_⟩
  · rw [toSupport_smul]
    exact mem_invariantPolynomialFamilies.mp hg w _
  · rw [polynomialFamilyMap_mul_e, ← hga, QuiverHeckeAlgebra.polynomialFamilyMap_mul_e]

/-- **The centre of `R(ν)` for an arbitrary colour type is the invariant fixed-content
polynomial families**: `R(ν)` is a central algebra over them, over every commutative ring and
for all parameters. -/
instance instIsCentralContentPolynomialInvariants :
    Algebra.IsCentral (contentPolynomialInvariants ν k) (ContentQuiverHeckeAlgebra P ν) where
  out a ha := by
    obtain ⟨f, hf, rfl⟩ := exists_polynomialFamilyMap_eq_of_mem_center P ν
      (Subalgebra.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp ha))
    exact ⟨⟨f, hf⟩, algebraMap_contentPolynomialInvariants_apply P ν _⟩

/-- The central elements of `R(ν)` are exactly the evaluations of the invariant fixed-content
polynomial families. -/
theorem center_eq_map_contentPolynomialInvariants :
    Subalgebra.center k (ContentQuiverHeckeAlgebra P ν) =
      (contentPolynomialInvariants ν k).map (polynomialFamilyMap P ν) := by
  ext a
  refine ⟨fun ha => ?_, ?_⟩
  · obtain ⟨f, hf, rfl⟩ := exists_polynomialFamilyMap_eq_of_mem_center P ν ha
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact polynomialFamilyMap_mem_center P ν ⟨f, hf⟩

variable {P ν}

/-- The map sending a family `f` of fixed-content polynomial families indexed by permutations
to `∑_w ψ_(ω w) f_w(y)` in `R(ν)`, linear over the invariant fixed-content families. -/
private def crossingPolynomialFamilyMap
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1))) :
    (Equiv.Perm (Fin ν.degree) → Seq ν → MvPolynomial (Fin ν.degree) k) →ₗ[
      contentPolynomialInvariants ν k] ContentQuiverHeckeAlgebra P ν :=
  let φ : (Seq ν → MvPolynomial (Fin ν.degree) k) →ₐ[contentPolynomialInvariants ν k]
      ContentQuiverHeckeAlgebra P ν :=
    { (polynomialFamilyMap P ν).toRingHom with
      commutes' := fun f => by
        simp [algebraMap_contentPolynomialInvariants_apply, Subalgebra.algebraMap_apply] }
  LinearMap.lsum (contentPolynomialInvariants ν k) _ (contentPolynomialInvariants ν k) fun w =>
    LinearMap.mulLeft _ ((isIdempotentElem_contentIdempotent _).compressAlgHom k
      (isMulCentral_contentIdempotent _) ((ω w).map psi).prod) ∘ₗ φ.toLinearMap

private theorem crossingPolynomialFamilyMap_apply
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (f : Equiv.Perm (Fin ν.degree) → Seq ν → MvPolynomial (Fin ν.degree) k) :
    crossingPolynomialFamilyMap (P := P) ω f =
      ∑ w, (isIdempotentElem_contentIdempotent _).compressAlgHom k
        (isMulCentral_contentIdempotent _) ((ω w).map psi).prod *
          polynomialFamilyMap P ν (f w) := by
  simp [crossingPolynomialFamilyMap, LinearMap.sum_apply]

private theorem crossingPolynomialFamilyMap_bijective
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w) :
    Function.Bijective (crossingPolynomialFamilyMap (P := P) ω) := by
  classical
  -- The map sends the product of the monomial bases to the basis of the basis theorem.
  let b := Pi.basis fun _ : Equiv.Perm (Fin ν.degree) =>
    Pi.basis fun _ : Seq ν => MvPolynomial.basisMonomials (Fin ν.degree) k
  let σ : (Σ _ : Equiv.Perm (Fin ν.degree), Σ _ : Seq ν, Fin ν.degree →₀ ℕ) ≃
      Equiv.Perm (Fin ν.degree) × (Fin ν.degree →₀ ℕ) × Seq ν :=
    (Equiv.sigmaEquivProd _ _).trans <| Equiv.prodCongr (.refl _) <|
      (Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)
  have h : (crossingPolynomialFamilyMap (P := P) ω).restrictScalars k =
      (b.equiv (basisOfReducedWords P ν ω hω hprod) σ).toLinearMap := by
    refine b.ext fun x => ?_
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, LinearMap.restrictScalars_apply]
    simp only [b, Pi.basis_apply]
    rw [crossingPolynomialFamilyMap, LinearMap.lsum_piSingle]
    refine Subtype.ext ?_
    simp [σ, polynomialFamilyMap_single, content_toSupport, mul_assoc,
      ((isMulCentral_contentIdempotent (P := P.restrict
        (Function.Embedding.subtype (· ∈ ν.support))) (n := ν.degree)
        (ν.subtypeDomain (· ∈ ν.support))).comm _).left_comm]
  rw [← LinearMap.coe_restrictScalars k, h]
  exact (b.equiv (basisOfReducedWords P ν ω hω hprod) σ).bijective

variable (P) in
/-- **Expansion of `R(ν)` along crossings with fixed-content polynomial coefficients**, for an
arbitrary colour type. For any reduced word `ω w` of each permutation `w`, every element of
`R(ν)` is uniquely `∑_w ψ_(ω w) f_w(y)` for fixed-content polynomial families `f_w`. The
equivalence is linear over the invariant fixed-content families, which act centrally on `R(ν)`
and by multiplication on the families. -/
def crossingPolynomialFamilyEquiv
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w) :
    (Equiv.Perm (Fin ν.degree) → Seq ν → MvPolynomial (Fin ν.degree) k) ≃ₗ[
      contentPolynomialInvariants ν k] ContentQuiverHeckeAlgebra P ν :=
  .ofBijective (crossingPolynomialFamilyMap ω) (crossingPolynomialFamilyMap_bijective ω hω hprod)

/-- The expansion sends a family of fixed-content polynomial families `f` to the compression of
`∑_w ψ_(ω w) f_w(y)`. -/
@[simp]
theorem crossingPolynomialFamilyEquiv_apply
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w)
    (f : Equiv.Perm (Fin ν.degree) → Seq ν → MvPolynomial (Fin ν.degree) k) :
    crossingPolynomialFamilyEquiv P ω hω hprod f =
      ∑ w, (isIdempotentElem_contentIdempotent _).compressAlgHom k
        (isMulCentral_contentIdempotent _) ((ω w).map psi).prod *
          polynomialFamilyMap P ν (f w) :=
  crossingPolynomialFamilyMap_apply ω f

variable (P ν)

/-- `R(ν)` is a free module over its centre, the invariant fixed-content polynomial
families. -/
instance : Module.Free (contentPolynomialInvariants ν k) (ContentQuiverHeckeAlgebra P ν) :=
  .of_equiv (crossingPolynomialFamilyEquiv P (permCoxeterSystem ν.degree).reducedWord
    (permCoxeterSystem ν.degree).isReduced_reducedWord
    (permCoxeterSystem ν.degree).wordProd_reducedWord)

/-- **The rank of `R(ν)` over its centre** is `(n!)²`, `n` the height of `ν`, for an arbitrary
colour type and over every nonzero commutative ring. -/
@[simp]
theorem finrank_contentPolynomialInvariants [Nontrivial k] :
    finrank (contentPolynomialInvariants ν k) (ContentQuiverHeckeAlgebra P ν) =
      ν.degree.factorial ^ 2 := by
  rw [← (crossingPolynomialFamilyEquiv P (permCoxeterSystem ν.degree).reducedWord
      (permCoxeterSystem ν.degree).isReduced_reducedWord
      (permCoxeterSystem ν.degree).wordProd_reducedWord).finrank_eq,
    finrank_pi_fintype, KLR.finrank_contentPolynomialInvariants]
  simp [Fintype.card_perm, sq]

end TauCeti.KLR.ContentQuiverHeckeAlgebra
