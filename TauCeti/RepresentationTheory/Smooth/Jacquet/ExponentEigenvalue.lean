/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Jacquet.BlockExponent
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
public import TauCeti.Topology.Algebra.Group.IwahoriFactorization
import TauCeti.LinearAlgebra.Eigenspace.Intertwining
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
import TauCeti.RepresentationTheory.Smooth.Jacquet.Contraction
import TauCeti.RepresentationTheory.Smooth.Jacquet.GeneralLinear
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.LeviProjection
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Nonarchimedean

/-!
# Exponents of representations of `GL_n` and eigenvalues of `U`-operators

Let `ρ` be a smooth representation of `GL m F` on a vector space `V`, let `P = M N` be the parabolic
subgroup of the block upper triangular matrices for a ranking `b` of the indices, and let `χ` be a
character of the block-scalar torus of `M`. It is an exponent of `ρ` along `b` if the torus acts
through `χ` on a nonzero vector of the Jacquet module `V_N` (`Representation.IsBlockExponent`). This
file compares the exponents with the eigenvalues of the operators `U_t = e_K ∘ ρ(t)` on the
invariants `V^K` of a compact subgroup `K` with an Iwahori factorization with respect to `P`.

The projection `V^K → V_N` intertwines `U_t` with the action of `t` on `V_N`, for a positive
block-scalar matrix `t`. So the values of an exponent are eigenvalues of these operators, if `K` is
small. If `t` is strictly positive, the kernel of the projection is the generalised null space of
`U_t`, and so the nonzero eigenvalues of `U_t` occur in `V_N`, in which they are values of exponents
if `ρ` is admissible and the field of coefficients is algebraically closed.

## Main results

* `Representation.IsBlockExponent.exists_isOpen_forall_hasEigenvalue_invariantsUOperator`: values of
  exponents are eigenvalues.
* `Representation.exists_isBlockExponent_of_hasEigenvalue_invariantsUOperator`: nonzero eigenvalues
  are values of exponents.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.1–§4.3.
-/

public section

open Matrix OrderDual TauCeti TauCeti.BlockTriangularGroup ValuativeRel

universe w

namespace Representation

variable {k F V m α : Type*} [Field k] [Field F] [Fintype m] [DecidableEq m] [LinearOrder α]
  [AddCommGroup V] [Module k V] {ρ : Representation k (GL m F) V} {b : m → α}

/-- The block-scalar torus as a homomorphism to the Levi subgroup. -/
private def leviScalar (F : Type*) [Field F] (b : m → α) : (α → Fˣ) →* leviSubgroup b F :=
  ((blockTriangularGroup F b).subtype.comp (blockScalar b)).codRestrict _
    blockScalar_mem_leviSubgroup

private theorem coe_leviScalar (a : α → Fˣ) : (leviScalar F b a : GL m F) = blockScalar b a := rfl

private theorem leviScalar_comm (a : α → Fˣ) (x : leviSubgroup b F) :
    leviScalar F b a * x = x * leviScalar F b a :=
  Subtype.ext (commute_blockScalar a x.property).eq

/-- The Jacquet module of `ρ` along `b` as a representation `J` of the Levi subgroup, with its
projection, and the description of the exponents as characters of the block-scalar torus on `J`. -/
private theorem exists_jacquet_model {V : Type w} [AddCommGroup V] [Module k V]
    (ρ : Representation k (GL m F) V) (b : m → α) :
    ∃ (W : Type w) (_ : AddCommGroup W) (_ : Module k W)
      (J : Representation k (leviSubgroup b F) W)
      (pr : IntertwiningMap (ρ.comp (leviSubgroup b F).subtype) J), Function.Surjective pr ∧
      LinearMap.ker pr.toLinearMap =
        Coinvariants.ker (ρ.comp (unitriangularSubgroup b F).subtype) ∧
      ∀ χ : (α → Fˣ) →* kˣ, IsBlockExponent ρ b χ ↔
        ∃ w ≠ 0, ∀ a, J (leviScalar F b a) w = (χ a : k) • w := by
  refine ⟨_, _, _, _, ρ.jacquetMk (diagBlocks F b).ker
    (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup), ρ.jacquetMk_surjective _ _, ?_, ?_⟩
  · rw [ker_jacquetMk, ker_diagBlocks, Subgroup.subgroupOf_map_subtype,
      inf_of_le_left (unitriangularSubgroup_le_blockTriangularGroup b)]
  · intro χ
    rw [isBlockExponent_def, isJacquetExponent_def, Submodule.ne_bot_iff]
    simp only [mem_charEigenspace_iff, and_comm]
    rfl

section Eigenvalue

variable [TopologicalSpace F] [IsTopologicalRing F] [IsSmooth ρ]

/-- **Exponents are eigenvalues of `U`-operators.** Let `χ` be an exponent of a smooth
representation `ρ` of `GL m F` along `b`. There is an open subgroup `U` such that, for every compact
subgroup `K ≤ U` with an Iwahori factorization and finite-dimensional `V^K`, and every positive
block-scalar matrix `t` with parameter `a`, the value `χ a` is an eigenvalue of the operator
`e_K ∘ ρ(t)` on `V^K`. -/
theorem IsBlockExponent.exists_isOpen_forall_hasEigenvalue_invariantsUOperator
    {χ : (α → Fˣ) →* kˣ} (hχ : IsBlockExponent ρ b χ) :
    ∃ U : Subgroup (GL m F), IsOpen (U : Set (GL m F)) ∧ ∀ K ≤ U, ∀ [CompactSpace K]
      [FiniteDimensional k (invariants (ρ.comp K.subtype))] (hK : HasUnitProOrder k K),
      K.HasIwahoriFactorization (unitriangularSubgroup b F)
        (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype →
      ∀ a : α → Fˣ, (⟨blockScalar b a, blockScalar_mem_leviSubgroup a⟩ : leviSubgroup b F) ∈
        K.positiveSubmonoid (unitriangularSubgroup b F)
          (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype →
      (ρ.invariantsUOperator K hK (blockScalar b a)).HasEigenvalue (χ a) := by
  obtain ⟨W, _, _, J, pr, hsurj, hker, h⟩ := exists_jacquet_model ρ b
  obtain ⟨w, hw, hχw⟩ := (h χ).1 hχ
  obtain ⟨v, rfl⟩ := hsurj w
  refine ⟨ρ.stabilizer v, IsSmooth.isOpen_stabilizer v, fun K hKv _ _ hK hf a ha ↦ ?_⟩
  refine Module.End.hasEigenvalue_of_comp_eq_of_hasEigenvector (B := J (leviScalar F b a))
    (X := pr.toLinearMap ∘ₗ Submodule.subtype _) (v := ⟨v, fun g ↦ hKv g.property⟩)
    (LinearMap.ext fun x ↦ Eq.symm ?_) ⟨Module.End.mem_eigenspace_iff.2 (hχw a), hw⟩
  exact (congrArg pr (ρ.coe_invariantsUOperator_apply K hK _ x)).trans <|
    pr.map_uOperator_apply_of_mem_positiveSubmonoid hker.ge hK hf (a := leviScalar F b a) ha
      (fun x hx ↦ by rwa [mul_assoc, ← leviScalar_comm, inv_mul_cancel_left]) x.property

end Eigenvalue

section Exponent

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAdmissible ρ]
  [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- A compact open subgroup whose pro-order is invertible in `k` gives a basis of such subgroups. -/
private theorem hasCofinalUnitProOrder_of_isOpen {K : Subgroup (GL m F)} [CompactSpace K]
    (hKo : IsOpen (K : Set (GL m F))) (hK : HasUnitProOrder k K) :
    HasCofinalUnitProOrder k (GL m F) :=
  hasCofinalUnitProOrder_iff_forall_openSubgroup_exists_le.2 fun U ↦
    have hKc : IsCompact (K : Set (GL m F)) := isCompact_iff_compactSpace.2 ‹_›
    ⟨⟨K, hKo⟩ ⊓ U, hKc.inter_right U.isClosed, hK.mono_openSubgroup hKc inf_le_left, inf_le_right⟩

/-- **Nonzero eigenvalues of `U`-operators are values of exponents.** Let `ρ` be an admissible
representation of `GL m F` over an algebraically closed field, let `K` be a compact open subgroup
with an Iwahori factorization whose pro-order is invertible in the field, and let the block-scalar
matrix `t` with parameter `a` be strictly positive. Then every nonzero eigenvalue of the operator
`e_K ∘ ρ(t)` on `V^K` is the value at `a` of an exponent of `ρ` along `b`. -/
theorem exists_isBlockExponent_of_hasEigenvalue_invariantsUOperator
    {K : Subgroup (GL m F)} [CompactSpace K] (hKo : IsOpen (K : Set (GL m F)))
    (hK : HasUnitProOrder k K)
    (hf : K.HasIwahoriFactorization (unitriangularSubgroup b F)
      (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype) {a : α → Fˣ}
    (ha : K.IsStrictlyPositive (unitriangularSubgroup b F) (unitriangularSubgroup (toDual ∘ b) F)
      (leviSubgroup b F).subtype ⟨blockScalar b a, blockScalar_mem_leviSubgroup a⟩)
    {c : k} (hc : c ≠ 0)
    (hU : (ρ.invariantsUOperator K hK (blockScalar b a)).HasEigenvalue c) :
    ∃ χ : (α → Fˣ) →* kˣ, IsBlockExponent ρ b χ ∧ (χ a : k) = c := by
  obtain ⟨W, _, _, J, pr, hsurj, hker, h⟩ := exists_jacquet_model ρ b
  have := IsAdmissible.of_surjective_of_coinvariantsKer_unitriangularSubgroup_le
    (hasCofinalUnitProOrder_of_isOpen hKo hK) pr hsurj hker.ge
  have hconj : ∀ x ∈ K.comap (leviSubgroup b F).subtype, (leviScalar F b a)⁻¹ * x *
      leviScalar F b a ∈ K.comap (leviSubgroup b F).subtype := fun x hx ↦ by
    rwa [mul_assoc, ← leviScalar_comm, inv_mul_cancel_left]
  obtain ⟨u, hu⟩ := hU.exists_hasEigenvector
  have hpos := Subgroup.mem_positiveSubmonoid_iff.1 ha.mem_positiveSubmonoid
  have hw : pr u ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := (pr.apply_eq_zero_iff_exists_invariantsUOperator_pow_apply_eq_zero
      (a := leviScalar F b a) (L := (K ⊓ unitriangularSubgroup (toDual ∘ b) F : Subgroup (GL m F)))
      hker hK hf.exists_eq_mul (fun _ h ↦ (Subgroup.mem_inf.1 h).1) hconj hpos.1 hpos.2
      ha.exists_pow_mul_mul_inv_mem u).1 h0
    rw [← coe_leviScalar] at hu
    have h1 := hu.pow_apply n
    exact smul_ne_zero (pow_ne_zero n hc) hu.2 (h1.symm.trans hn)
  let S := invariants (J.comp (K.comap (leviSubgroup b F).subtype).subtype)
  have hfin : FiniteDimensional k S :=
    IsAdmissible.finite_invariants (ρ := J) ⟨K.comap (leviSubgroup b F).subtype,
      hKo.preimage continuous_subtypeVal⟩ <|
      isClosed_leviSubgroup.isClosedEmbedding_subtypeVal.isCompact_preimage
        (isCompact_iff_compactSpace.2 ‹_›)
  have hwS : pr u ∈ S := pr.coe_invariantsComap_apply K u ▸ (pr.invariantsComap K u).property
  have hJw : J (leviScalar F b a) (pr u) = c • pr u := by
    have h1 := pr.map_uOperator_apply_of_mem_positiveSubmonoid hker.ge hK hf
      ha.mem_positiveSubmonoid hconj u.property
    have h2 := (ρ.coe_invariantsUOperator_apply K hK _ u).symm.trans
      (congrArg Subtype.val hu.apply_eq_smul)
    exact h1.symm.trans ((congrArg pr h2).trans (map_smul pr c (u : V)))
  obtain ⟨χ, y, -, hy, hχ, hχa⟩ := MonoidHom.exists_jointEigenvector_mem_of_apply_eq_smul
    (J.comp (leviScalar F b)) (fun s t ↦ by
      rw [commute_iff_eq, ← map_mul, ← map_mul, mul_comm]) S (fun t x hx ↦
        apply_mem_invariants_of_mem_normalizer (Subgroup.center_le_normalizer _
          (Subgroup.mem_center_iff.2 fun x ↦ (leviScalar_comm t x).symm)) hx)
    (fun _ : Unit ↦ a) (fun _ ↦ c) hwS hw (fun _ ↦ hJw)
  exact ⟨χ.toHomUnits, (h _).2 ⟨y, hy, hχ⟩, hχa ()⟩

end Exponent

end Representation
