/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.CentralTorus
public import TauCeti.RepresentationTheory.BaseChange.Along
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Exponent
import TauCeti.GroupTheory.Perm.AdjacentSwap.Sort
import TauCeti.RepresentationTheory.Intertwining.Conj
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal

/-!
# Exponents of representations of `GL_n` along a parabolic subgroup

Let `ρ` be a representation of `GL m F` and `b : m → α` a ranking of the indices, with block upper
triangular subgroup `P = M N`. The block-scalar matrices form the split central torus `(α → Fˣ)` of
the Levi factor `M`. A character `χ : (α → Fˣ) →* kˣ` is an *exponent of `ρ` along `b`* when the
torus acts by `χ` on a nonzero vector of the unnormalised Jacquet module `V_N`.

The ranking is arbitrary, so `P` is any parabolic subgroup containing the diagonal torus.
Relabelling the indices conjugates `P` by a permutation matrix and does not change the exponents, so
monotone rankings, whose parabolic subgroups are the standard ones, already give all exponents.

## Main definitions

* `Representation.IsBlockExponent ρ b χ`: `χ` is an exponent of `ρ` along `b`.

## Main results

* `Representation.isBlockExponent_comp_symm_iff`: exponents are unchanged by relabelling;
  `Representation.forall_isBlockExponent_iff_forall_monotone` reduces a condition on all exponents
  to the monotone rankings.
* `Representation.IsBlockExponent.apply_const`: over a field, every exponent is the central
  character on scalar matrices; `Representation.isBlockExponent_const`: the central character of a
  nonzero representation is an exponent along a constant ranking.
* `Representation.isBlockExponent_const_iff`: over a domain, if the representation is torsion-free,
  it is the only exponent along a constant ranking.
* `Representation.IsBlockExponent.isSmoothCharacter`: the exponents of a smooth representation over
  a field are smooth.
* `Representation.isBlockExponent_baseChange_comp_iff`,
  `Representation.isBlockExponent_baseChangeAlong_comp_iff`: a character `χ` with values in the
  field of coefficients is an exponent of `ρ` exactly when it is one of a scalar extension of `ρ`.
* `Representation.isBlockExponent_baseChange_iff`,
  `Representation.isBlockExponent_baseChangeAlong_iff`: the exponents of a scalar extension of a
  representation over an algebraically closed field;
  `Representation.forall_isBlockExponent_baseChangeAlong_iff` is the form for a condition on all
  exponents.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.3 and §4.4.
-/

public section

open Matrix TauCeti TauCeti.BlockTriangularGroup

namespace Representation

variable {k F V W m α : Type*} [CommRing F] [Fintype m] [DecidableEq m] [LinearOrder α]

section Ring

variable [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : Representation k (GL m F) V) (b : m → α) (χ : (α → Fˣ) →* kˣ)

/-- A character `χ` of the block-scalar torus `α → Fˣ` is an **exponent** of a representation `ρ` of
`GL m F` along the ranking `b : m → α` if the torus acts through `χ` on some nonzero vector of the
unnormalised Jacquet module of `ρ` for the block upper triangular subgroup of `b`. -/
def IsBlockExponent : Prop :=
  IsJacquetExponent (ρ.comp (blockTriangularGroup F b).subtype) (diagBlocks F b).ker
    (blockScalar b) χ

/-- Unfolding of `Representation.IsBlockExponent`. -/
theorem isBlockExponent_def : IsBlockExponent ρ b χ ↔
    IsJacquetExponent (ρ.comp (blockTriangularGroup F b).subtype) (diagBlocks F b).ker
      (blockScalar b) χ :=
  Iff.rfl

variable {ρ b χ}

/-- Equivalent representations have the same exponents. -/
theorem Equiv.isBlockExponent_iff {σ : Representation k (GL m F) W} (e : ρ.Equiv σ) :
    IsBlockExponent ρ b χ ↔ IsBlockExponent σ b χ :=
  (e.res (blockTriangularGroup F b).subtype).isJacquetExponent_iff

/-- **Relabelling the indices does not change the exponents.** The parabolic subgroups of `b` and of
`b ∘ e.symm` are conjugate by the permutation matrix of `e`. -/
@[simp]
theorem isBlockExponent_comp_symm_iff (e : Equiv.Perm m) :
    IsBlockExponent ρ (b ∘ e.symm) χ ↔ IsBlockExponent ρ b χ := by
  let T := ρ.compConjEquiv (blockTriangularGroup F b).subtype (permutationGL e)
  refine isJacquetExponent_iff_of_semiconj (reindex e b) (reindex_mem_ker_diagBlocks_iff e)
    (reindex_blockScalar e) T.toLinearEquiv fun p v ↦ ?_
  have h : (ρ.comp ((MulAut.conj (permutationGL e)).toMonoidHom.comp
      (blockTriangularGroup F b).subtype)) p = ρ (GeneralLinearGroup.reindex F e p) := by
    refine congrArg ρ (Units.ext ?_)
    simp [permutationGL_mul_mul_inv]
  rw [MonoidHom.comp_apply _ _ (reindex e b p), Subgroup.subtype_apply, coe_reindex, ← h]
  exact IntertwiningMap.isIntertwining _ _ T.toIntertwiningMap p v

/-- **Standard parabolic subgroups suffice**: for a partial order on the indices, a condition on the
exponents along all rankings which is unchanged by relabelling can be checked on the monotone
rankings. For a linear order, these are the rankings whose block upper triangular subgroups contain
the upper triangular subgroup. -/
theorem forall_isBlockExponent_iff_forall_monotone [PartialOrder m]
    {P : (m → α) → ((α → Fˣ) →* kˣ) → Prop}
    (hP : ∀ (e : Equiv.Perm m) b χ, P (b ∘ e.symm) χ → P b χ) :
    (∀ b χ, IsBlockExponent ρ b χ → P b χ) ↔
      ∀ b, Monotone b → ∀ χ, IsBlockExponent ρ b χ → P b χ := by
  refine ⟨fun h b _ ↦ h b, fun h b χ hχ ↦ ?_⟩
  obtain ⟨σ, -, hσ⟩ := exists_monotone_of_covBy_swap b (fun _ ↦ True) ⟨1, True.intro⟩ (by simp)
  exact hP σ.symm b χ (h _ hσ χ ((isBlockExponent_comp_symm_iff σ.symm).2 hχ))

/-- The trivial character is an exponent of every nonzero representation with trivial action, along
every ranking. -/
theorem isBlockExponent_one_of_isTrivial [Nontrivial V] [ρ.IsTrivial] : IsBlockExponent ρ b 1 :=
  have : IsTrivial
      ((ρ.comp (blockTriangularGroup F b).subtype).comp (diagBlocks F b).ker.subtype) :=
    ⟨fun n ↦ IsTrivial.out (ρ := ρ) _⟩
  isJacquetExponent_of_apply_eq_smul fun a v ↦ by simp [isTrivial_apply]

/-- For a constant ranking, the unipotent radical is trivial. So it acts trivially. -/
private theorem isTrivial_comp_ker_diagBlocks_const (x : α) :
    IsTrivial ((ρ.comp (blockTriangularGroup F fun _ : m ↦ x).subtype).comp
      (diagBlocks F fun _ : m ↦ x).ker.subtype) := ⟨fun n ↦ by
  have hn : ((n : blockTriangularGroup F fun _ : m ↦ x) : GL m F) = 1 :=
    Units.ext (Matrix.ext fun i j ↦ mem_ker_diagBlocks_iff.1 n.property i j rfl)
  simp [hn, Module.End.one_eq_id]⟩

/-- **The central character is an exponent along a constant ranking**, whose parabolic subgroup is
the whole group: if the scalar matrices act on `V ≠ 0` through `ω`, then `u ↦ ω (u x)` is an
exponent along the constant ranking `x`. -/
theorem isBlockExponent_const [Nontrivial V] {ω : Fˣ →* kˣ}
    (hω : ∀ z v, ρ (GeneralLinearGroup.scalar m z) v = (ω z : k) • v) (x : α) :
    IsBlockExponent ρ (fun _ ↦ x) (ω.comp (Pi.evalMonoidHom _ x)) := by
  have := isTrivial_comp_ker_diagBlocks_const (ρ := ρ) x
  refine isJacquetExponent_of_apply_eq_smul fun u v ↦ ?_
  rw [MonoidHom.comp_apply, Subgroup.subtype_apply, coe_blockScalar, diagGL_const, hω,
    MonoidHom.comp_apply, Pi.evalMonoidHom_apply]

/-- **The central character is the only exponent along a constant ranking**: if the scalar matrices
act on a torsion-free module `V ≠ 0` over a domain through `ω`, then `u ↦ ω (u x)` is the only
exponent along the constant ranking `x`. -/
theorem isBlockExponent_const_iff [IsDomain k] [Module.IsTorsionFree k V] [Nontrivial V]
    {ω : Fˣ →* kˣ} (hω : ∀ z v, ρ (GeneralLinearGroup.scalar m z) v = (ω z : k) • v) (x : α) :
    IsBlockExponent ρ (fun _ ↦ x) χ ↔ χ = ω.comp (Pi.evalMonoidHom _ x) := by
  have := isTrivial_comp_ker_diagBlocks_const (ρ := ρ) x
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  rw [isBlockExponent_def]
  refine isJacquetExponent_iff_eq_of_ker_eq (f := LinearMap.id) (DFunLike.ne_iff.2 ⟨v, hv⟩)
    (by rw [LinearMap.ker_id, coinvariantsKer_eq_bot]) fun u v ↦ ?_
  rw [MonoidHom.comp_apply, Subgroup.subtype_apply, coe_blockScalar, diagGL_const,
    LinearMap.id_apply, LinearMap.id_apply, hω, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]

/-- **Free extension of scalars preserves and reflects exponents**: a character `χ` with values in
the base ring is an exponent of `ρ` exactly when it is one of `L ⊗ ρ`. -/
@[simp]
theorem isBlockExponent_baseChange_comp_iff {L : Type*} [CommRing L] [Algebra k L]
    [Module.Free k L] [Nontrivial L] :
    IsBlockExponent (ρ.baseChange L) b ((Units.map (algebraMap k L : k →* L)).comp χ) ↔
      IsBlockExponent ρ b χ := by
  rw [isBlockExponent_def, ← baseChange_comp]
  exact isJacquetExponent_baseChange_comp_iff

end Ring

section Field

variable [Field k] [AddCommGroup V] [Module k V] {ρ : Representation k (GL m F) V} {b : m → α}

/-- If the scalar matrix `c` acts on `V` by the scalar `z`, then every exponent takes the value `z`
at the constant family `c`. -/
theorem IsBlockExponent.apply_const {χ : (α → Fˣ) →* kˣ} (h : IsBlockExponent ρ b χ)
    {c : Fˣ} {z : k} (hc : ∀ v, ρ (GeneralLinearGroup.scalar m c) v = z • v) :
    (χ fun _ ↦ c : k) = z :=
  IsJacquetExponent.apply_eq h fun v ↦ by
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, coe_blockScalar_const, hc]

/-- An exponent depends only on the values of a family of units at the ranks which occur. -/
theorem IsBlockExponent.apply_congr {χ : (α → Fˣ) →* kˣ} (h : IsBlockExponent ρ b χ)
    {u v : α → Fˣ} (huv : ∀ i, u (b i) = v (b i)) : χ u = χ v :=
  IsJacquetExponent.apply_eq_apply h (blockScalar_eq_blockScalar_iff.2 huv)

/-- **The exponents of a smooth representation are smooth characters.** -/
theorem IsBlockExponent.isSmoothCharacter [TopologicalSpace F] [IsTopologicalRing F] [ρ.IsSmooth]
    {χ : (α → Fˣ) →* kˣ} (h : IsBlockExponent ρ b χ) : IsSmoothCharacter χ := by
  have : IsSmooth (ρ.comp (blockTriangularGroup F b).subtype) := IsSmooth.comp continuous_subtypeVal
  refine IsJacquetExponent.isSmoothCharacter h (continuous_induced_rng.2 ?_)
  simpa only [Function.comp_def, coe_blockScalar] using
    continuous_diagGL.comp (continuous_pi fun i ↦ continuous_apply (b i))

/-- **Extension of scalars along a homomorphism** `φ : k →+* L` from a field preserves and reflects
exponents: a character `χ` is an exponent of `ρ` exactly when `φ ∘ χ` is one after the
extension. -/
@[simp]
theorem isBlockExponent_baseChangeAlong_comp_iff {L : Type*} [CommRing L] [Nontrivial L]
    {φ : k →+* L} {χ : (α → Fˣ) →* kˣ} :
    IsBlockExponent (ρ.baseChangeAlong φ) b ((Units.map (φ : k →* L)).comp χ) ↔
      IsBlockExponent ρ b χ :=
  -- The structure homomorphism of the `k`-algebra `L` is `φ` by definition.
  letI := φ.toAlgebra
  (ρ.baseChangeEquivBaseChangeAlongAlgebraMap (B := L)).isBlockExponent_iff.symm.trans
    isBlockExponent_baseChange_comp_iff

/-- **Exponents after an extension of scalars.** Let `ρ` be a representation over an algebraically
closed field `k` and let `L` be a domain over `k`. The exponents of `L ⊗ ρ` are the exponents of
`ρ`, with their values mapped to `L`. -/
theorem isBlockExponent_baseChange_iff [IsAlgClosed k] {L : Type*} [CommRing L] [IsDomain L]
    [Algebra k L]
    {χ : (α → Fˣ) →* Lˣ} : IsBlockExponent (ρ.baseChange L) b χ ↔
      ∃ χ₀ : (α → Fˣ) →* kˣ, (Units.map (algebraMap k L : k →* L)).comp χ₀ = χ ∧
        IsBlockExponent ρ b χ₀ := by
  rw [isBlockExponent_def, ← baseChange_comp]
  exact isJacquetExponent_baseChange_iff

/-- **Exponents after an extension of scalars along a homomorphism** `φ : k →+* L` from an
algebraically closed field `k` to a domain: they are the characters `φ ∘ χ` for the exponents `χ`
of `ρ`. -/
theorem isBlockExponent_baseChangeAlong_iff [IsAlgClosed k] {L : Type*} [CommRing L] [IsDomain L]
    {φ : k →+* L}
    {χ : (α → Fˣ) →* Lˣ} : IsBlockExponent (ρ.baseChangeAlong φ) b χ ↔
      ∃ χ₀ : (α → Fˣ) →* kˣ, (Units.map (φ : k →* L)).comp χ₀ = χ ∧ IsBlockExponent ρ b χ₀ :=
  -- The structure homomorphism of the `k`-algebra `L` is `φ` by definition.
  letI := φ.toAlgebra
  (ρ.baseChangeEquivBaseChangeAlongAlgebraMap (B := L)).isBlockExponent_iff.symm.trans
    isBlockExponent_baseChange_iff

/-- A condition holds for all exponents after an extension of scalars along a homomorphism
`φ : k →+* L` from an algebraically closed field `k` to a domain exactly when it holds for `φ ∘ χ`
for all exponents `χ` of `ρ`. -/
theorem forall_isBlockExponent_baseChangeAlong_iff [IsAlgClosed k] {L : Type*} [CommRing L]
    [IsDomain L] {φ : k →+* L} {P : ((α → Fˣ) →* Lˣ) → Prop} :
    (∀ χ, IsBlockExponent (ρ.baseChangeAlong φ) b χ → P χ) ↔
      ∀ χ, IsBlockExponent ρ b χ → P ((Units.map (φ : k →* L)).comp χ) := by
  simp [isBlockExponent_baseChangeAlong_iff]

end Field

end Representation
