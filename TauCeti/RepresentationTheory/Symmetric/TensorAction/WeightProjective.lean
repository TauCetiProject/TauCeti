/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Hecke
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.WeightIdempotent
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Basic
public import TauCeti.Data.Sym.Content
import TauCeti.RepresentationTheory.OfMulAction.Stabilizer
import TauCeti.RingTheory.Idempotents.Projective
public import TauCeti.RingTheory.Idempotents.Hom

/-!
# Schur weight projectives as Young subgroup invariants

A weight idempotent projects tensor space onto the words with prescribed letter counts.
Those words form a single orbit under place permutations. Thus a map in the corresponding
left ideal of the Schur algebra is determined by one column, and the possible columns
are exactly the tensors fixed by the stabilizer of its word.

We use Green's comparison with the tensor centralizer
(`SchurAlgebra.equivTensorCentralizer`) and the diagonal coefficient description of
`SchurAlgebra.weightIdempotent`. The construction works over a commutative ring without
dividing by the order of the Young subgroup.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §2, Theorem 2.6c.
-/

public section

open scoped TensorProduct

namespace TauCeti

open scoped TensorWord
open MatrixMonoid _root_.MulAction

namespace TensorWord

variable {n : ℕ}

/-- For the row word of a partition this is its usual Young subgroup. -/
theorem stabilizer_youngBlock (μ : n.Partition) :
    stabilizer (Equiv.Perm (Fin n)) (youngBlock μ) = youngSubgroup μ := by
  rw [stabilizer_eq_fiberSubgroup, youngSubgroup_eq_fiberSubgroup]

end TensorWord

open TensorWord

open Sym (content existsUnique_monotone_content)
open PiTensorProduct (reindexRepresentation_piTensorProduct_apply)

namespace SchurAlgebra

open Module

variable {ι : Type*} {n : ℕ} {R M : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  [AddCommMonoid M] [Module R M] (b : Basis ι R M)

local notation "T" => (⨂[R] _ : Fin n, M)
local notation "S" => SchurAlgebra R ι n
local notation "B" => Basis.piTensorProduct (fun _ : Fin n ↦ b)
local notation "ρ" => PiTensorProduct.reindexRepresentation R M (Fin n)
local notation "Φ" => equivTensorCentralizer R n b

/-- On tensor space the weight idempotent keeps just the words with the prescribed
multiplicities. This includes the zero operator for weights of the wrong degree. -/
theorem equivTensorCentralizer_weightIdempotent_apply (α : ι →₀ ℕ) (J : Fin n → ι) :
    (Φ (weightIdempotent R ι n α)).val (B J) = if content J = α then B J else 0 := by
  apply (B).repr.injective
  ext I
  rw [repr_equivTensorCentralizer_apply, homogeneousWordMonomial_eq_basis,
    weightIdempotent_apply_basis]
  simp only [wordPairCount_eq_mapDomain_diag_iff]
  by_cases h : content J = α
  · simp only [h, and_true, ite_eq_left, Basis.repr_self_apply, @eq_comm _ I]
  · simp [h]

/-- The weight projection on pure tensors of basis vectors, in simp normal form. -/
@[simp]
theorem equivTensorCentralizer_weightIdempotent_tprod (α : ι →₀ ℕ) (J : Fin n → ι) :
    (Φ (weightIdempotent R ι n α)).val (⨂ₜ[R] i, b (J i)) =
      if content J = α then (⨂ₜ[R] i, b (J i)) else 0 := by
  simpa only [Basis.piTensorProduct_apply] using
    equivTensorCentralizer_weightIdempotent_apply b α J

private theorem commute_place (a : S) (σ : Equiv.Perm (Fin n)) (v : T) :
    (Φ a).val (ρ σ v) = ρ σ ((Φ a).val v) := by
  have hc := ((ρ).mem_centralizer_range_asAlgebraHom_iff.mp (Φ a).property σ).eq
  exact DFunLike.congr_fun hc v

/-- The left Schur action on tensor space attached to a basis. It is local to this
choice of basis. -/
noncomputable abbrev tensorModule (n : ℕ) (b : Basis ι R M) :
    Module (SchurAlgebra R ι n) (⨂[R] _ : Fin n, M) :=
  Module.compHom _ (equivTensorCentralizer R n b).toRingHom

/-- The Schur scalar action is evaluation of the corresponding centralizer operator. -/
theorem tensorModule_smul (a : S) (v : T) :
    letI := tensorModule n b
    a • v = (Φ a).val v := by
  rfl

/-- Tensors fixed by all place permutations preserving the word, as a left Schur
submodule. For the sorted word these permutations form the block Young subgroup. -/
def youngInvariants (I : Fin n → ι) :
    letI := tensorModule n b
    Submodule S T := by
  letI := tensorModule n b
  exact {
    carrier := {v | ∀ σ ∈ stabilizer (Equiv.Perm (Fin n)) I, ρ σ v = v}
    zero_mem' := fun _ _ ↦ map_zero _
    add_mem' := fun hx hy σ hσ ↦ by rw [map_add, hx σ hσ, hy σ hσ]
    smul_mem' := fun a v hv σ hσ ↦ by
      rw [tensorModule_smul b a v, ← commute_place, hv σ hσ] }

/-- Membership is pointwise invariance under the permutations of equal letters. -/
@[simp]
theorem mem_youngInvariants_iff (I : Fin n → ι) (v : T) :
    letI := tensorModule n b
    v ∈ youngInvariants b I ↔ ∀ σ ∈ fiberSubgroup I, ρ σ v = v := by
  rw [← stabilizer_eq_fiberSubgroup]
  rfl

local notation "e[" I "]" => weightIdempotent R ι n (content I)
local notation "Q[" I "]" => (Ideal.span {e[I]} : Ideal S)

private theorem eval_mem (I : Fin n → ι) (a : S) :
    letI := tensorModule n b
    (Φ a).val (B I) ∈ youngInvariants b I := by
  rw [mem_youngInvariants_iff, ← stabilizer_eq_fiberSubgroup]
  intro σ hσ
  rw [← commute_place, reindexRepresentation_piTensorProduct_apply, mem_stabilizer_iff.mp hσ]

/-- Evaluation at a word, restricted to the left ideal cut out by its weight. -/
private noncomputable def weightEvaluation (I : Fin n → ι) :
    letI := tensorModule n b
    Q[I] →ₗ[S] youngInvariants b I := by
  letI := tensorModule n b
  exact {
    toFun := fun a ↦ ⟨(Φ a.val).val (B I), eval_mem b I a.val⟩
    map_add' := fun a c ↦ Subtype.ext (by
      simp only [Submodule.coe_add, map_add, Subalgebra.coe_add, LinearMap.add_apply])
    map_smul' := fun a c ↦ Subtype.ext (by
      simp only [Submodule.coe_smul_of_tower, smul_eq_mul, map_mul, Subalgebra.coe_mul,
        mul_apply_eq_comp]
      exact (tensorModule_smul b a _).symm) }

/-- The underlying tensor is the column indexed by the chosen word. -/
private theorem coe_weightEvaluation_apply (I : Fin n → ι) (a : Q[I]) :
    letI := tensorModule n b
    (weightEvaluation b I a : T) = (Φ a.val).val (B I) := by rfl

private theorem weightEvaluation_injective (I : Fin n → ι) :
    letI := tensorModule n b
    Function.Injective (weightEvaluation b I) := by
  let := tensorModule n b
  intro a c h
  have he := (orthogonalIdempotents_weightIdempotent R ι n).idem (content I)
  have heval : (Φ a.val).val (B I) = (Φ c.val).val (B I) := by
    simpa only [coe_weightEvaluation_apply] using congrArg Subtype.val h
  apply Subtype.ext
  apply (Φ).injective
  apply Subtype.ext
  apply (B).ext
  intro J
  by_cases hj : content I = content J
  · obtain ⟨σ, rfl⟩ := content_eq_iff_mem_orbit.mp hj
    rw [← reindexRepresentation_piTensorProduct_apply, commute_place, commute_place, heval]
  · have zero (x : Q[I]) : (Φ x.val).val (B J) = 0 := by
      conv_lhs => rw [← (mem_span_singleton_iff_mul_eq_self he).mp x.property]
      rw [map_mul, Subalgebra.coe_mul, mul_apply_eq_comp,
        equivTensorCentralizer_weightIdempotent_apply, ite_eq_right (Ne.symm hj), map_zero]
    exact (zero a).trans (zero c).symm

private theorem weightEvaluation_surjective (I : Fin n → ι) :
    letI := tensorModule n b
    Function.Surjective (weightEvaluation b I) := by
  let := tensorModule n b
  intro w
  have hw := (mem_youngInvariants_iff b I w.val).mp w.property
  rw [← stabilizer_eq_fiberSubgroup] at hw
  obtain ⟨f, hf, hc, _⟩ := (ρ).exists_intertwiner_of_stabilizer ρ B
    (reindexRepresentation_piTensorProduct_apply b) I w.val hw
  have hmem : f ∈ Subalgebra.centralizer R (Set.range (ρ).asAlgebraHom) :=
    (ρ).mem_centralizer_range_asAlgebraHom_iff.mpr hc
  let a := (Φ).symm ⟨f, hmem⟩
  refine ⟨a • spanSingletonGenerator e[I], Subtype.ext ?_⟩
  rw [coe_weightEvaluation_apply, Submodule.coe_smul_of_tower, smul_eq_mul,
    coe_spanSingletonGenerator, map_mul, Subalgebra.coe_mul, mul_apply_eq_comp,
    equivTensorCentralizer_weightIdempotent_apply, ite_eq_left rfl]
  simp only [a, AlgEquiv.apply_symm_apply, hf]

/-- Evaluation identifies the weight projective with the tensors invariant under its
Young subgroup. Any word of the given content can be used, in particular the sorted word. -/
noncomputable def weightProjectiveEquivYoungInvariants (I : Fin n → ι) :
    letI := tensorModule n b
    Q[I] ≃ₗ[S] youngInvariants b I := by
  letI := tensorModule n b
  exact LinearEquiv.ofBijective (weightEvaluation b I)
    ⟨weightEvaluation_injective b I, weightEvaluation_surjective b I⟩

/-- On underlying tensors the isomorphism evaluates the centralizer operator. -/
@[simp]
theorem coe_weightProjectiveEquivYoungInvariants_apply (I : Fin n → ι) (a : Q[I]) :
    letI := tensorModule n b
    (weightProjectiveEquivYoungInvariants b I a : T) = (Φ a.val).val (B I) := by rfl

/-- The generating idempotent corresponds to the word tensor itself. -/
theorem weightProjectiveEquivYoungInvariants_generator (I : Fin n → ι) :
    letI := tensorModule n b
    (weightProjectiveEquivYoungInvariants b I (spanSingletonGenerator e[I]) : T) = B I := by
  simp

/-- Every weak composition gives the projective for the Young subgroup of its sorted word. -/
theorem exists_monotone_weightProjective_equiv [LinearOrder ι] {α : ι →₀ ℕ}
    (hα : α.degree = n) :
    letI := tensorModule n b
    ∃ I : Fin n → ι, Monotone I ∧ content I = α ∧
      Nonempty ((Ideal.span {weightIdempotent R ι n α} : Ideal S) ≃ₗ[S] youngInvariants b I) := by
  obtain ⟨I, ⟨hm, hc⟩, _⟩ := existsUnique_monotone_content hα
  subst α
  exact ⟨I, hm, rfl, ⟨weightProjectiveEquivYoungInvariants b I⟩⟩

/-- The Young subgroup invariants form a projective left Schur module. -/
theorem projective_youngInvariants (I : Fin n → ι) :
    letI := tensorModule n b
    Module.Projective S (youngInvariants b I) := by
  let := tensorModule n b
  have :=
    ((orthogonalIdempotents_weightIdempotent R ι n).idem (content I)).projective_span_singleton
  exact Module.Projective.of_equiv' (weightProjectiveEquivYoungInvariants b I)

open scoped Pointwise

variable {N : Type*} [AddCommMonoid N] [Module R N] [Module (SchurAlgebra R ι n) N]
  [IsScalarTower R (SchurAlgebra R ι n) N]

/-- Maps from the invariant tensors represent the corresponding weight functor. -/
noncomputable def youngInvariantsHomEquiv (I : Fin n → ι) :
    letI := tensorModule n b
    (youngInvariants b I →ₗ[S] N) ≃ₗ[R] ↥(e[I] • (⊤ : Submodule R N)) := by
  letI := tensorModule n b
  exact ((weightProjectiveEquivYoungInvariants b I).symm.congrLeft (M := N) R).trans
    (((orthogonalIdempotents_weightIdempotent R ι n).idem (content I)).spanSingletonHomEquivSMulTop)

/-- The representing vector is the pure tensor indexed by the chosen word. -/
@[simp]
theorem coe_youngInvariantsHomEquiv_apply (I : Fin n → ι) :
    letI := tensorModule n b
    ∀ f : youngInvariants b I →ₗ[S] N,
      (youngInvariantsHomEquiv b I f : N) =
        f (weightProjectiveEquivYoungInvariants b I (spanSingletonGenerator e[I])) := by
  intro f
  rw [youngInvariantsHomEquiv, LinearEquiv.trans_apply,
    IsIdempotentElem.coe_spanSingletonHomEquivSMulTop_apply]
  simp [LinearEquiv.congrLeft, LinearEquiv.arrowCongrAddEquiv]

/-- A weight vector determines the map on every column of the weight projective. -/
@[simp]
theorem youngInvariantsHomEquiv_symm_apply (I : Fin n → ι)
    (m : ↥(e[I] • (⊤ : Submodule R N))) (a : Q[I]) :
    letI := tensorModule n b
    (youngInvariantsHomEquiv b I).symm m (weightProjectiveEquivYoungInvariants b I a) =
      (a : S) • (m : N) := by
  let := tensorModule n b
  have he := (orthogonalIdempotents_weightIdempotent R ι n).idem (content I)
  conv_lhs => rw [← smul_spanSingletonGenerator he a]
  rw [map_smul, map_smul, ← coe_youngInvariantsHomEquiv_apply, LinearEquiv.apply_symm_apply]

end SchurAlgebra

end TauCeti
