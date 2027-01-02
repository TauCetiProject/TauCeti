/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.NumberTheory.LocalField.Haar.Parabolic.Modulus
public import TauCeti.RepresentationTheory.HeckeOperator.Jacquet.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.IwahoriFactorization
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.RepresentationTheory.HeckeOperator.Jacquet.GeneralLinear
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical

/-!
# Iwahori–Hecke operators and the parabolic Jacquet modules of `GL_ι(F)`

Let `F` be a nonarchimedean local field, `ι` a finite linear order, and `I` the Iwahori subgroup of
`GL_ι(F)`. Let `P = M N` be the parabolic subgroup of the block upper triangular matrices for a
ranking `b` of the indices, which need not be monotone, with modulus character `δ_P`. For a positive
element `m` of `M` with `m⁻¹ (I ∩ M) m ⊆ I ∩ M`, the projection of a representation to its Jacquet
module carries the double coset operator `[I m I]` on the `I`-invariants to `δ_P(m)⁻¹ m`. For
subgroups other than `I`, see `TauCeti.RepresentationTheory.HeckeOperator.Jacquet.GeneralLinear`.

If the representation is smooth and the order of the residue field is a unit of the coefficient
ring, then the projection maps the `I`-invariants isomorphically onto the vectors fixed by `I ∩ M`.
This is proved in `TauCeti.RepresentationTheory.Smooth.Iwahori.Parabolic`.

## Main results

* `IntertwiningMap.blockModulusChar_smul_map_invariantsDoubleCosetOperator_map_iwahori`, in the
  namespace `Representation`: the operator `[I m I]` corresponds to `δ_P(m)⁻¹ m`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Lemma 1.5.1 and §4.1.
-/

public section

open Matrix OrderDual TauCeti ValuativeRel

variable {A F ι β V W : Type*} [CommRing A] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype ι] [LinearOrder ι] [LinearOrder β] [AddCommGroup V]
  [Module A V] [AddCommGroup W] [Module A W] {ρ : Representation A (GL ι F) V} {b : ι → β}
  {J : Representation A (leviSubgroup b F) W}

/-- The Iwahori subgroup of `GL_ι(F)`. -/
local notation "𝓘[" F ", " ι "]" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) (iwahori ι 𝒪[F])

namespace Representation

/-- **Iwahori–Hecke operators on the Jacquet module.** Let `P = M N` be the parabolic subgroup of a
ranking `b` of the indices, with modulus character `δ_P`, and let `pr : V → W` be an `M`-equivariant
map that kills `V(N)`. If `m` is a positive element of `M` with `m⁻¹ (I ∩ M) m ⊆ I ∩ M`, then `pr`
carries the operator `[I m I]` on `V^I` to `δ_P(m)⁻¹ m`. The order of the residue field has to be a
unit `u` of `A` for `δ_P` to take values in `A`. -/
theorem IntertwiningMap.blockModulusChar_smul_map_invariantsDoubleCosetOperator_map_iwahori
    (pr : IntertwiningMap (ρ.comp (leviSubgroup b F).subtype) J)
    (hN : Coinvariants.ker (ρ.comp (unitriangularSubgroup b F).subtype) ≤
      LinearMap.ker pr.toLinearMap)
    {u : Aˣ} (hu : (u : A) = Nat.card 𝓀[F]) {m : leviSubgroup b F}
    (hm : m ∈ (𝓘[F, ι]).positiveSubmonoid (unitriangularSubgroup b F)
      (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype)
    (hmI : ∀ x ∈ (𝓘[F, ι]).comap (leviSubgroup b F).subtype,
      m⁻¹ * x * m ∈ (𝓘[F, ι]).comap (leviSubgroup b F).subtype)
    (v : invariants (ρ.comp (𝓘[F, ι]).subtype)) :
    blockModulusChar F b u (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup m) •
        pr (ρ.invariantsDoubleCosetOperator 𝓘[F, ι] m v) = J m (pr v) :=
  pr.blockModulusChar_smul_map_invariantsDoubleCosetOperator hN
    (by
      rw [Subgroup.inf_subgroupOf_right]
      exact (HeckeRing.GLn.isOpen_map_iwahori_integer F ι).preimage continuous_subtypeVal)
    ((HeckeRing.GLn.isCompact_map_iwahori_integer F ι).inter_right
      (isClosed_unitriangularSubgroup F b))
    (hasIwahoriFactorization_map_upperTriangularCongruenceSubgroup
      (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge) hu hm hmI v

end Representation
