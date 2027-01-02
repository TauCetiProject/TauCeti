/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Jacquet.BlockExponent
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
public import TauCeti.Topology.Algebra.Group.IwahoriFactorization
import TauCeti.LinearAlgebra.Eigenspace.Intertwining
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
import TauCeti.RepresentationTheory.Smooth.Jacquet.Contraction

/-!
# Jacquet exponents and eigenvalues of `U`-operators

Let `ρ` be a smooth representation of a topological group `G` on a vector space `V`, let `N` be a
normal subgroup of a subgroup `P` of `G`, and let `φ : M → P` and `ψ : A → M` be homomorphisms. The
main case is a parabolic subgroup `P = M N` of a `p`-adic group and the split centre `A` of `M`. A
character `χ` of `A` is an exponent of `ρ` if `A` acts through `χ` on a nonzero vector of the
Jacquet module `V_N` (`Representation.IsJacquetExponent`). This file compares the exponents with the
eigenvalues of the operators `U_t = e_K ∘ ρ(t)` on the invariants `V^K` of a compact subgroup `K`
with an Iwahori factorization with respect to `N`, `M` and a subgroup `N'` of `G`.

The pro-order of `K` is assumed to be invertible in the field of coefficients, so that `e_K` is
defined, and `V^K` to be finite-dimensional.

The projection `V^K → V_N` intertwines `U_t` with the action of `t` on `V_N`, for a positive element
`t` of `M` with `t⁻¹ (K ∩ M) t ⊆ K ∩ M`. So the values of an exponent are eigenvalues of these
operators, if `K` is small. If `t` is strictly positive, the kernel of the projection is the
generalised null space of `U_t`, and so the nonzero eigenvalues of `U_t` occur in `V_N`. The
projection then maps `V^K` onto the invariants of `K ∩ M`, which are therefore finite-dimensional.
So these eigenvalues are values of exponents if `A` normalizes `K ∩ M` and the field of coefficients
is algebraically closed.

For `G = GL m F` over a topological commutative ring `F`, these results are also stated for the
exponents along a ranking `b` of the indices (`Representation.IsBlockExponent`). Here `P` is the
subgroup of the block upper triangular matrices and `A` the block-scalar torus.

## Main results

* `Representation.IsJacquetExponent.exists_isOpen_forall_hasEigenvalue_invariantsUOperator`,
  `Representation.IsBlockExponent.exists_isOpen_forall_hasEigenvalue_invariantsUOperator`: values of
  exponents are eigenvalues.
* `Representation.exists_isJacquetExponent_of_hasEigenvalue_invariantsUOperator`,
  `Representation.exists_isBlockExponent_of_hasEigenvalue_invariantsUOperator`: nonzero eigenvalues
  are values of exponents.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.1–§4.3.
-/

public section

open Matrix OrderDual TauCeti TauCeti.BlockTriangularGroup

namespace Representation

section Jacquet

variable {k G M A V : Type*} [Field k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [Group M] [AddCommGroup V] [Module k V] {ρ : Representation k G V} [IsSmooth ρ]
  {P : Subgroup G} {N : Subgroup P} [N.Normal] {φ : M →* P}

/-- **Jacquet exponents are eigenvalues of `U`-operators.** Let `χ` be a Jacquet exponent of a
smooth representation `ρ` of `G`, for `N ⊴ P ≤ G` and a homomorphism `φ ∘ ψ : A → M → P`. There is
an open subgroup `U` such that the following holds for every compact subgroup `K ≤ U` with an
Iwahori factorization, pro-order invertible in the field of coefficients and finite-dimensional
`V^K`. If `t = ψ a` is positive and `t⁻¹` conjugates `φ⁻¹(K)` into itself, then `χ a` is an
eigenvalue of the operator `e_K ∘ ρ(t)` on `V^K`. -/
theorem IsJacquetExponent.exists_isOpen_forall_hasEigenvalue_invariantsUOperator [Monoid A]
    {ψ : A →* M} {χ : A →* kˣ}
    (hχ : IsJacquetExponent (ρ.comp P.subtype) N (φ.comp ψ) χ) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ K ≤ U, ∀ [CompactSpace K]
      [FiniteDimensional k (invariants (ρ.comp K.subtype))] (hK : HasUnitProOrder k K)
      (N' : Subgroup G),
      K.HasIwahoriFactorization (N.map P.subtype) N' (P.subtype.comp φ) →
      ∀ a : A, ψ a ∈ K.positiveSubmonoid (N.map P.subtype) N' (P.subtype.comp φ) →
      (∀ m ∈ K.comap (P.subtype.comp φ), (ψ a)⁻¹ * m * ψ a ∈ K.comap (P.subtype.comp φ)) →
      (ρ.invariantsUOperator K hK (φ (ψ a))).HasEigenvalue (χ a) := by
  obtain ⟨w, hχw, hw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <|
    (isJacquetExponent_def _ _ _ _).1 hχ
  obtain ⟨v, rfl⟩ := ρ.jacquetMk_surjective N φ w
  refine ⟨ρ.stabilizer v, IsSmooth.isOpen_stabilizer v, fun K hKv _ _ hK N' hf a ha haK ↦ ?_⟩
  refine Module.End.hasEigenvalue_of_comp_eq_of_hasEigenvector
    (B := (toCoinvariants (ρ.comp P.subtype) N).comp φ (ψ a))
    (X := (ρ.jacquetMk N φ).toLinearMap ∘ₗ Submodule.subtype _)
    (v := ⟨v, fun g ↦ hKv g.property⟩) (LinearMap.ext fun x ↦ Eq.symm ?_)
    ⟨Module.End.mem_eigenspace_iff.2 ((mem_charEigenspace_iff _ _).1 hχw a), hw⟩
  exact (congrArg (ρ.jacquetMk N φ) (ρ.coe_invariantsUOperator_apply K hK _ x)).trans <|
    (ρ.jacquetMk N φ).map_uOperator_apply_of_mem_positiveSubmonoid (ρ.ker_jacquetMk N φ).ge hK hf
      ha haK x.property

/-- **Nonzero eigenvalues of `U`-operators are values of Jacquet exponents.** Let `ρ` be a smooth
representation of `G` over an algebraically closed field `k`, and let `N ⊴ P ≤ G` and `φ : M → P`.
Let `K` be a compact subgroup with an Iwahori factorization whose pro-order is invertible in `k` and
for which `V^K` is finite-dimensional. Let `ψ : A → M` be a homomorphism from a commutative group
whose image normalizes `φ⁻¹(K)`, for instance with central image, and let `t = ψ a` be strictly
positive. Then every nonzero eigenvalue of the operator `e_K ∘ ρ(t)` on `V^K` is the value at `a` of
a Jacquet exponent of `ρ`. -/
theorem exists_isJacquetExponent_of_hasEigenvalue_invariantsUOperator [IsAlgClosed k]
    [CommGroup A] {ψ : A →* M} {N' K : Subgroup G} [CompactSpace K]
    [FiniteDimensional k (invariants (ρ.comp K.subtype))] (hK : HasUnitProOrder k K)
    (hf : K.HasIwahoriFactorization (N.map P.subtype) N' (P.subtype.comp φ))
    (hψ : ψ.range ≤ Subgroup.normalizer (K.comap (P.subtype.comp φ) : Set M)) {a : A}
    (ha : K.IsStrictlyPositive (N.map P.subtype) N' (P.subtype.comp φ) (ψ a)) {c : k} (hc : c ≠ 0)
    (hU : (ρ.invariantsUOperator K hK (φ (ψ a))).HasEigenvalue c) :
    ∃ χ : A →* kˣ, IsJacquetExponent (ρ.comp P.subtype) N (φ.comp ψ) χ ∧ (χ a : k) = c := by
  let pr := ρ.jacquetMk N φ
  have hker := ρ.ker_jacquetMk N φ
  have hconj (m) (hm : m ∈ K.comap (P.subtype.comp φ)) :=
    (Subgroup.mem_normalizer_iff''.1 (hψ ⟨a, rfl⟩) m).1 hm
  obtain ⟨u, hu⟩ := hU.exists_hasEigenvector
  have hpos := Subgroup.mem_positiveSubmonoid_iff.1 ha.mem_positiveSubmonoid
  have hw : pr u ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := (pr.apply_eq_zero_iff_exists_invariantsUOperator_pow_apply_eq_zero
      (L := (K ⊓ N' : Subgroup G)) hker hK hf.exists_eq_mul (fun _ h ↦ (Subgroup.mem_inf.1 h).1)
      hconj hpos.1 hpos.2 ha.exists_pow_mul_mul_inv_mem u).1 h0
    exact smul_ne_zero (pow_ne_zero n hc) hu.2 ((hu.pow_apply n).symm.trans hn)
  let J := (toCoinvariants (ρ.comp P.subtype) N).comp φ
  let S := invariants (J.comp (K.comap (P.subtype.comp φ)).subtype)
  -- The projection maps `V^K` onto `S`, so `S` is finite-dimensional.
  have hfin : FiniteDimensional k S := by
    refine Module.Finite.of_surjective (pr.invariantsComap K) ?_
    refine pr.invariantsComap_surjective_of_eq_smul (L := (K ⊓ N' : Subgroup G))
      (ρ.jacquetMk_surjective N φ) hker.ge hK (Subgroup.exists_mem_eq_mul hf.exists_eq_mul) hconj
      (fun l hl ↦ (hpos.2 l hl).1) ha.exists_inv_pow_mul_mul_mem (one_smul k _).symm isUnit_one ?_
    obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes
      (ρ.invariantsUOperator K hK (φ (ψ a))).iterateRange
    exact ⟨n, (hn (n + 1) n.le_succ).symm⟩
  have hwS : pr u ∈ S := pr.coe_invariantsComap_apply K u ▸ (pr.invariantsComap K u).property
  have hJw : J (ψ a) (pr u) = c • pr u := by
    have h1 := pr.map_uOperator_apply_of_mem_positiveSubmonoid hker.ge hK hf
      ha.mem_positiveSubmonoid hconj u.property
    have h2 := (ρ.coe_invariantsUOperator_apply K hK _ u).symm.trans
      (congrArg Subtype.val hu.apply_eq_smul)
    exact h1.symm.trans ((congrArg pr h2).trans (map_smul pr c (u : V)))
  obtain ⟨χ, y, -, hy, hχ, hχa⟩ := MonoidHom.exists_jointEigenvector_mem_of_apply_eq_smul
    (J.comp ψ) (fun s t ↦ by rw [commute_iff_eq, ← map_mul, ← map_mul, mul_comm]) S
    (fun t x hx ↦ apply_mem_invariants_of_mem_normalizer (hψ ⟨t, rfl⟩) hx)
    (fun _ : Unit ↦ a) (fun _ ↦ c) hwS hw (fun _ ↦ hJw)
  exact ⟨χ.toHomUnits, (isJacquetExponent_def _ _ _ _).2 <| (Submodule.ne_bot_iff _).2
    ⟨y, (mem_charEigenspace_iff _ _).2 hχ, hy⟩, hχa ()⟩

end Jacquet

section Block

variable {k F V m α : Type*} [Field k] [CommRing F] [Fintype m] [DecidableEq m] [LinearOrder α]
  [AddCommGroup V] [Module k V] {ρ : Representation k (GL m F) V} {b : m → α}

/-- The unipotent radical as the image of the kernel of the projection to the diagonal blocks. -/
private theorem map_ker_diagBlocks :
    (diagBlocks F b).ker.map (blockTriangularGroup F b).subtype = unitriangularSubgroup b F := by
  rw [ker_diagBlocks, Subgroup.map_subgroupOf_eq_of_le
    (unitriangularSubgroup_le_blockTriangularGroup b)]

/-- The exponents along `b` are the Jacquet exponents for the block-scalar torus of the Levi
subgroup. -/
private theorem isBlockExponent_iff_isJacquetExponent_comp {χ : (α → Fˣ) →* kˣ} :
    IsBlockExponent ρ b χ ↔
      IsJacquetExponent (ρ.comp (blockTriangularGroup F b).subtype) (diagBlocks F b).ker
        ((Subgroup.inclusion leviSubgroup_le_blockTriangularGroup).comp (leviBlockScalar b)) χ := by
  have h : (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup).comp (leviBlockScalar b) =
      blockScalar (R := F) b := MonoidHom.ext fun a ↦ Subtype.ext (coe_leviBlockScalar a)
  rw [isBlockExponent_def, h]

variable [TopologicalSpace F] [IsTopologicalRing F] [IsSmooth ρ]

/-- **Exponents are eigenvalues of `U`-operators.** Let `χ` be an exponent of a smooth
representation `ρ` of `GL m F` along `b`. There is an open subgroup `U` such that, for every compact
subgroup `K ≤ U` with an Iwahori factorization, pro-order invertible in the field of coefficients
and finite-dimensional `V^K`, and every positive block-scalar matrix `t` with parameter `a`, the
value `χ a` is an eigenvalue of the operator `e_K ∘ ρ(t)` on `V^K`. -/
theorem IsBlockExponent.exists_isOpen_forall_hasEigenvalue_invariantsUOperator
    {χ : (α → Fˣ) →* kˣ} (hχ : IsBlockExponent ρ b χ) :
    ∃ U : Subgroup (GL m F), IsOpen (U : Set (GL m F)) ∧ ∀ K ≤ U, ∀ [CompactSpace K]
      [FiniteDimensional k (invariants (ρ.comp K.subtype))] (hK : HasUnitProOrder k K),
      K.HasIwahoriFactorization (unitriangularSubgroup b F)
        (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype →
      ∀ a : α → Fˣ, leviBlockScalar b a ∈ K.positiveSubmonoid (unitriangularSubgroup b F)
          (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype →
      (ρ.invariantsUOperator K hK (blockScalar b a)).HasEigenvalue (χ a) := by
  obtain ⟨U, hU, h⟩ := IsJacquetExponent.exists_isOpen_forall_hasEigenvalue_invariantsUOperator
    (isBlockExponent_iff_isJacquetExponent_comp.1 hχ)
  simp only [map_ker_diagBlocks, Subgroup.subtype_comp_inclusion, Subgroup.coe_inclusion,
    coe_leviBlockScalar] at h
  exact ⟨U, hU, fun K hKU _ _ hK hf a ha ↦
    h K hKU hK _ hf a ha fun _ ↦ inv_leviBlockScalar_mul_mul_mem a⟩

/-- **Nonzero eigenvalues of `U`-operators are values of exponents.** Let `ρ` be a smooth
representation of `GL m F` over an algebraically closed field `k`, for a topological ring `F`. Let
`K` be a compact subgroup with an Iwahori factorization whose pro-order is invertible in `k` and for
which `V^K` is finite-dimensional, and let the block-scalar matrix `t` with parameter `a` be
strictly positive. Then every nonzero eigenvalue of the operator `e_K ∘ ρ(t)` on `V^K` is the value
at `a` of an exponent of `ρ` along `b`. -/
theorem exists_isBlockExponent_of_hasEigenvalue_invariantsUOperator [IsAlgClosed k]
    {K : Subgroup (GL m F)} [CompactSpace K] [FiniteDimensional k (invariants (ρ.comp K.subtype))]
    (hK : HasUnitProOrder k K)
    (hf : K.HasIwahoriFactorization (unitriangularSubgroup b F)
      (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype) {a : α → Fˣ}
    (ha : K.IsStrictlyPositive (unitriangularSubgroup b F) (unitriangularSubgroup (toDual ∘ b) F)
      (leviSubgroup b F).subtype (leviBlockScalar b a))
    {c : k} (hc : c ≠ 0)
    (hU : (ρ.invariantsUOperator K hK (blockScalar b a)).HasEigenvalue c) :
    ∃ χ : (α → Fˣ) →* kˣ, IsBlockExponent ρ b χ ∧ (χ a : k) = c := by
  simp only [isBlockExponent_iff_isJacquetExponent_comp]
  have hcenter : (leviBlockScalar (R := F) b).range ≤ Subgroup.center (leviSubgroup b F) := by
    rintro _ ⟨t, rfl⟩
    exact leviBlockScalar_mem_center t
  rw [← map_ker_diagBlocks, ← Subgroup.subtype_comp_inclusion
    (leviSubgroup_le_blockTriangularGroup (τ := b))] at hf ha
  exact exists_isJacquetExponent_of_hasEigenvalue_invariantsUOperator hK hf
    (hcenter.trans (Subgroup.center_le_normalizer _)) ha hc
    (by simpa only [Subgroup.coe_inclusion, coe_leviBlockScalar] using hU)

end Block

end Representation
