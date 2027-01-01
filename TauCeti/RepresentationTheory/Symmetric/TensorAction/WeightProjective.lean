/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Hecke
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.WeightIdempotent
public import TauCeti.RingTheory.Idempotents.Hom
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.Data.Finsupp.Multiset
import TauCeti.RepresentationTheory.OfMulAction.Stabilizer
import TauCeti.RingTheory.Idempotents.Projective

/-!
# Schur weight projectives as Young subgroup invariants

In tensor degree `n`, a weight idempotent projects onto the span of the basis words
with the prescribed letter counts. If the counts sum to `n`, these words form a single
orbit under place permutations. Thus a map in the corresponding left ideal of the Schur
algebra is determined by one column, and the possible columns are exactly the tensors
fixed by the stabilizer of its word. For any other total the projection is zero.

The Schur action commutes with place permutations, so the tensors fixed by any
subgroup form a Schur submodule `SchurAlgebra.permInvariants`. Taking the subgroup
permuting equal letters gives `SchurAlgebra.youngInvariants`.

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

open _root_.MulAction TensorWord
open PiTensorProduct (reindexRepresentation_piTensorProduct_apply)

namespace SchurAlgebra

open Module

variable {ι : Type*} {n : ℕ} {R M : Type*} [CommRing R] [Fintype ι]
  [AddCommMonoid M] [Module R M] (b : Basis ι R M)

local notation "S" => SchurAlgebra R ι n
local notation "wt[" I "]" => (∑ t, Finsupp.single (I t) 1 : ι →₀ ℕ)

section

variable [DecidableEq ι]

local notation "T" => (⨂[R] _ : Fin n, M)
local notation "B" => Basis.piTensorProduct (fun _ : Fin n ↦ b)
local notation "ρ" => PiTensorProduct.reindexRepresentation R M (Fin n)
local notation "Φ" => equivTensorCentralizer R n b

/-- On tensor space the weight idempotent keeps just the words with the prescribed
multiplicities. This includes the zero operator for weights of the wrong degree. -/
theorem equivTensorCentralizer_weightIdempotent_apply (α : ι →₀ ℕ) (J : Fin n → ι) :
    (Φ (weightIdempotent R ι n α)).val (B J) = if wt[J] = α then B J else 0 := by
  apply (B).repr.injective
  ext I
  rw [repr_equivTensorCentralizer_apply, weightIdempotent_apply_homogeneousWordMonomial]
  by_cases h : wt[J] = α
  · rw [ite_eq_left h, Basis.repr_self_apply]
    grind
  · rw [ite_eq_right h, map_zero, zero_apply]
    grind

/-- The weight projection on pure tensors of basis vectors, in simp normal form. -/
@[simp]
theorem equivTensorCentralizer_weightIdempotent_tprod (α : ι →₀ ℕ) (J : Fin n → ι) :
    (Φ (weightIdempotent R ι n α)).val (⨂ₜ[R] i, b (J i)) =
      if wt[J] = α then (⨂ₜ[R] i, b (J i)) else 0 := by
  simpa only [Basis.piTensorProduct_apply] using
    equivTensorCentralizer_weightIdempotent_apply b α J

/-- The left Schur submodule of tensors fixed by a subgroup of place permutations. -/
def permInvariants (H : Subgroup (Equiv.Perm (Fin n))) :
    letI := tensorModule n b
    Submodule S T := by
  letI := tensorModule n b
  exact {
    carrier := {v | ∀ σ ∈ H, ρ σ v = v}
    zero_mem' := fun _ _ ↦ map_zero _
    add_mem' := fun hx hy σ hσ ↦ by rw [map_add, hx σ hσ, hy σ hσ]
    smul_mem' := fun a v hv σ hσ ↦ by
      rw [tensorModule_smul b a v, ← equivTensorCentralizer_reindexRepresentation_apply, hv σ hσ] }

/-- A tensor is invariant precisely when every permutation in the subgroup fixes it. -/
@[simp]
theorem mem_permInvariants_iff (H : Subgroup (Equiv.Perm (Fin n))) (v : T) :
    letI := tensorModule n b
    v ∈ permInvariants b H ↔ ∀ σ ∈ H, ρ σ v = v :=
  (Iff.rfl)

/-- Tensors fixed by all place permutations preserving the word, as a left Schur
submodule. For the sorted word these permutations form the block Young subgroup. -/
def youngInvariants (I : Fin n → ι) :
    letI := tensorModule n b
    Submodule S T :=
  permInvariants b (fiberSubgroup I)

/-- The Young invariants are the invariants of the subgroup permuting equal letters. -/
theorem youngInvariants_def (I : Fin n → ι) :
    letI := tensorModule n b
    youngInvariants b I = permInvariants b (fiberSubgroup I) :=
  (rfl)

/-- Membership is pointwise invariance under the permutations of equal letters. -/
@[simp]
theorem mem_youngInvariants_iff (I : Fin n → ι) (v : T) :
    letI := tensorModule n b
    v ∈ youngInvariants b I ↔ ∀ σ ∈ fiberSubgroup I, ρ σ v = v := by
  rw [youngInvariants_def, mem_permInvariants_iff]

/-- A word's basis tensor is fixed by its Young subgroup. -/
theorem basis_mem_youngInvariants (I : Fin n → ι) :
    letI := tensorModule n b
    B I ∈ youngInvariants b I := by
  rw [mem_youngInvariants_iff, ← stabilizer_eq_fiberSubgroup]
  intro σ hσ
  rw [reindexRepresentation_piTensorProduct_apply, mem_stabilizer_iff.mp hσ]

/-- The pure tensor indexed by a word belongs to its Young invariants. -/
@[simp high] -- Recognize the pure tensor before `mem_youngInvariants_iff` expands membership.
theorem tprod_mem_youngInvariants (I : Fin n → ι) :
    letI := tensorModule n b
    (⨂ₜ[R] i, b (I i)) ∈ youngInvariants b I := by
  simpa only [Basis.piTensorProduct_apply] using basis_mem_youngInvariants b I

local notation "e[" I "]" => weightIdempotent R ι n wt[I]
local notation "Q[" I "]" => (Ideal.span {e[I]} : Ideal S)

/-- Evaluation at a word, restricted to the left ideal cut out by its weight. -/
private noncomputable def weightEvaluation (I : Fin n → ι) :
    letI := tensorModule n b
    Q[I] →ₗ[S] youngInvariants b I := by
  letI := tensorModule n b
  refine (LinearMap.toSpanSingleton S T (B I)).restrict ?_
  intro a _
  rw [LinearMap.toSpanSingleton_apply]
  exact (youngInvariants b I).smul_mem a (basis_mem_youngInvariants b I)

/-- The underlying tensor is the column indexed by the chosen word. -/
private theorem coe_weightEvaluation_apply (I : Fin n → ι) (a : Q[I]) :
    letI := tensorModule n b
    (weightEvaluation b I a : T) = (Φ a.val).val (B I) := by
  simp only [weightEvaluation, LinearMap.coe_restrict_apply, LinearMap.toSpanSingleton_apply,
    tensorModule_smul]

private theorem coe_weightEvaluation_spanSingletonGenerator (I : Fin n → ι) :
    letI := tensorModule n b
    (weightEvaluation b I (spanSingletonGenerator e[I]) : T) = B I := by
  simp [coe_weightEvaluation_apply]

private theorem weightEvaluation_injective (I : Fin n → ι) :
    letI := tensorModule n b
    Function.Injective (weightEvaluation b I) := by
  let := tensorModule n b
  intro a c h
  have he := (orthogonalIdempotents_weightIdempotent R ι n).idem wt[I]
  have heval : (Φ a.val).val (B I) = (Φ c.val).val (B I) := by
    simpa only [coe_weightEvaluation_apply] using congrArg Subtype.val h
  apply Subtype.ext
  apply (Φ).injective
  apply Subtype.ext
  apply (B).ext
  intro J
  by_cases hj : wt[I] = wt[J]
  · obtain ⟨σ, rfl⟩ := sum_single_eq_iff_mem_orbit.mp hj
    rw [← reindexRepresentation_piTensorProduct_apply]
    simp only [equivTensorCentralizer_reindexRepresentation_apply, heval]
  · have zero (x : Q[I]) : (Φ x.val).val (B J) = 0 := by
      rw [← (mem_span_singleton_iff_mul_eq_self he).mp x.property]
      simp only [map_mul, Subalgebra.coe_mul, mul_apply_eq_comp,
        equivTensorCentralizer_weightIdempotent_apply, ite_eq_right (Ne.symm hj), map_zero]
    exact (zero a).trans (zero c).symm

private theorem weightEvaluation_bijective (I : Fin n → ι) :
    letI := tensorModule n b
    Function.Bijective (weightEvaluation b I) := by
  let := tensorModule n b
  refine ⟨weightEvaluation_injective b I, ?_⟩
  intro w
  have hw := (mem_youngInvariants_iff b I w.val).mp w.property
  rw [← stabilizer_eq_fiberSubgroup] at hw
  obtain ⟨f, hf, hc, _⟩ := (ρ).exists_intertwiner_of_stabilizer ρ B
    (reindexRepresentation_piTensorProduct_apply b) I w.val hw
  have hmem : f ∈ Subalgebra.centralizer R (Set.range (ρ).asAlgebraHom) :=
    (ρ).mem_centralizer_range_asAlgebraHom_iff.mpr hc
  let a := (Φ).symm ⟨f, hmem⟩
  refine ⟨a • spanSingletonGenerator e[I], Subtype.ext ?_⟩
  rw [map_smul, Submodule.coe_smul_of_tower, coe_weightEvaluation_spanSingletonGenerator,
    tensorModule_smul]
  simp only [a, AlgEquiv.apply_symm_apply, hf]

/-- Evaluation identifies the weight projective with the tensors invariant under its
Young subgroup. Any word of the given content can be used, in particular the sorted word. -/
noncomputable def weightProjectiveEquivYoungInvariants (I : Fin n → ι) :
    letI := tensorModule n b
    Q[I] ≃ₗ[S] youngInvariants b I := by
  letI := tensorModule n b
  exact LinearEquiv.ofBijective (weightEvaluation b I) (weightEvaluation_bijective b I)

/-- On underlying tensors the isomorphism evaluates the centralizer operator. -/
@[simp]
theorem coe_weightProjectiveEquivYoungInvariants_apply (I : Fin n → ι) (a : Q[I]) :
    letI := tensorModule n b
    (weightProjectiveEquivYoungInvariants b I a : T) = (Φ a.val).val (B I) := by
  simp only [weightProjectiveEquivYoungInvariants, LinearEquiv.ofBijective_apply,
    coe_weightEvaluation_apply]

/-- The weight idempotent itself maps to the basis tensor of the chosen word. -/
@[simp]
theorem weightProjectiveEquivYoungInvariants_spanSingletonGenerator (I : Fin n → ι) :
    letI := tensorModule n b
    weightProjectiveEquivYoungInvariants b I (spanSingletonGenerator e[I]) =
      ⟨B I, basis_mem_youngInvariants b I⟩ := by
  rw [weightProjectiveEquivYoungInvariants, LinearEquiv.ofBijective_apply]
  exact Subtype.ext (coe_weightEvaluation_spanSingletonGenerator b I)

/-- The Young subgroup invariants form a projective left Schur module. -/
theorem projective_youngInvariants (I : Fin n → ι) :
    letI := tensorModule n b
    Module.Projective S (youngInvariants b I) := by
  let := tensorModule n b
  have :=
    ((orthogonalIdempotents_weightIdempotent R ι n).idem wt[I]).projective_span_singleton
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
    (((orthogonalIdempotents_weightIdempotent R ι n).idem wt[I]).spanSingletonHomEquivSMulTop)

/-- The representing vector is the pure tensor indexed by the chosen word. -/
@[simp]
theorem coe_youngInvariantsHomEquiv_apply (I : Fin n → ι) :
    letI := tensorModule n b
    ∀ f : youngInvariants b I →ₗ[S] N,
      (youngInvariantsHomEquiv b I f : N) = f ⟨B I, basis_mem_youngInvariants b I⟩ := by
  intro f
  rw [youngInvariantsHomEquiv, LinearEquiv.trans_apply,
    IsIdempotentElem.coe_spanSingletonHomEquivSMulTop_apply,
    LinearEquiv.congrLeft_apply_apply, LinearEquiv.symm_symm,
    weightProjectiveEquivYoungInvariants_spanSingletonGenerator]

/-- A weight vector determines the map on every column of the weight projective. -/
@[simp]
theorem youngInvariantsHomEquiv_symm_apply (I : Fin n → ι)
    (m : ↥(e[I] • (⊤ : Submodule R N))) (a : Q[I]) :
    letI := tensorModule n b
    (youngInvariantsHomEquiv b I).symm m (weightProjectiveEquivYoungInvariants b I a) =
      (a : S) • (m : N) := by
  rw [youngInvariantsHomEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.congrLeft_symm_apply_apply, LinearEquiv.symm_apply_apply,
    IsIdempotentElem.spanSingletonHomEquivSMulTop_symm_apply]

end

/-- Every weak composition gives the projective for the Young subgroup of its sorted word. -/
theorem exists_monotone_weightProjective_equiv [LinearOrder ι] {α : ι →₀ ℕ}
    (hα : α.degree = n) :
    letI := tensorModule n b
    ∃ I : Fin n → ι, Monotone I ∧ wt[I] = α ∧
      Nonempty ((Ideal.span {weightIdempotent R ι n α} : Ideal S) ≃ₗ[S] youngInvariants b I) := by
  obtain ⟨J, hJ⟩ := (Finsupp.exists_sum_single_eq_iff (ι := Fin n) α).mpr (by simpa using hα)
  obtain ⟨I, hm, he⟩ := Sym.exists_monotone_ofFn_eq (Sym.ofFn J)
  have hc := (Sym.sum_single_eq_sum_single_iff.mpr he).trans hJ
  clear hJ
  subst α
  exact ⟨I, hm, rfl, ⟨weightProjectiveEquivYoungInvariants b I⟩⟩

end SchurAlgebra

end TauCeti
