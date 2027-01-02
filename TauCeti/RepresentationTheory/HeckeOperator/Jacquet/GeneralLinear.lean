/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.Parabolic.Modulus
public import TauCeti.RepresentationTheory.HeckeOperator.Jacquet.Basic
import TauCeti.RepresentationTheory.HeckeOperator.Jacquet.Modulus

/-!
# Double coset operators and the parabolic Jacquet modules of `GL_m(F)`

Let `F` be a nonarchimedean local field, and let `P = M N` be the parabolic subgroup of `GL_m(F)` of
the block upper triangular matrices for a ranking `b` of the indices, with block diagonal Levi
subgroup `M`, unipotent radical `N` and modulus character `δ_P`. Let `K` be a subgroup with an
Iwahori factorization for `P` such that `K ∩ N` is compact and open in `N`, for instance a compact
open subgroup with such a factorization, and let `a` be a positive element of `M` with
`a⁻¹ (K ∩ M) a ⊆ K ∩ M`. The projection of a representation to its Jacquet module carries the double
coset operator `[K a K]` on the `K`-invariants to `δ_P(a)⁻¹ a`. This is the case of `GL_m(F)` of
`Representation.IntertwiningMap.modulusChar_smul_map_invariantsDoubleCosetOperator`.

## Main results

* `Representation.IntertwiningMap.blockModulusChar_smul_map_invariantsDoubleCosetOperator`: the
  operator `[K a K]` corresponds to `δ_P(a)⁻¹ a`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Lemma 1.5.1 and §4.1.
-/

public section

open Matrix OrderDual TauCeti ValuativeRel

variable {A F m β V W : Type*} [CommRing A] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype m] [DecidableEq m] [LinearOrder β] [AddCommGroup V]
  [Module A V] [AddCommGroup W] [Module A W] {ρ : Representation A (GL m F) V} {b : m → β}
  {J : Representation A (leviSubgroup b F) W}

/-- **The projection to the Jacquet module intertwines `[K a K]` with `δ_P(a)⁻¹ a`.** Let `P = M N`
be the parabolic subgroup of a ranking `b` of the indices, with modulus character `δ_P`, and let
`pr : V → W` be an `M`-equivariant map that kills `V(N)`. Let the subgroup `K` of `GL_m(F)` have an
Iwahori factorization for `P`, let `K ∩ N` be compact and open in `N`, and let `a` be a positive
element of `M` with `a⁻¹ (K ∩ M) a ⊆ K ∩ M`. Then `δ_P(a) • pr ([K a K] v) = a (pr v)` for
`v ∈ V^K`. The order of the residue field has to be a unit `u` of `A` for `δ_P` to take values in
`A`. -/
theorem Representation.IntertwiningMap.blockModulusChar_smul_map_invariantsDoubleCosetOperator
    (pr : IntertwiningMap (ρ.comp (leviSubgroup b F).subtype) J)
    (hN : Coinvariants.ker (ρ.comp (unitriangularSubgroup b F).subtype) ≤
      LinearMap.ker pr.toLinearMap)
    {K : Subgroup (GL m F)}
    (hKo : IsOpen ((K ⊓ unitriangularSubgroup b F).subgroupOf (unitriangularSubgroup b F) :
      Set (unitriangularSubgroup b F)))
    (hKc : IsCompact ((K ⊓ unitriangularSubgroup b F : Subgroup (GL m F)) : Set (GL m F)))
    (hf : K.HasIwahoriFactorization (unitriangularSubgroup b F)
      (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype)
    {u : Aˣ} (hu : (u : A) = Nat.card 𝓀[F]) {a : leviSubgroup b F}
    (ha : a ∈ K.positiveSubmonoid (unitriangularSubgroup b F)
      (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype)
    (haK : ∀ x ∈ K.comap (leviSubgroup b F).subtype,
      a⁻¹ * x * a ∈ K.comap (leviSubgroup b F).subtype)
    (v : invariants (ρ.comp K.subtype)) :
    blockModulusChar F b u (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup a) •
        pr (ρ.invariantsDoubleCosetOperator K a v) = J a (pr v) := by
  rw [Units.blockModulusChar_def]
  -- The image of `a` in `P` is by definition the element `⟨a, _⟩` of the general formula.
  exact pr.modulusChar_smul_map_invariantsDoubleCosetOperator hN hKo hKc
    (hf.subset_mul_conjAct_smul ha haK)
    (Subgroup.conjAct_smul_inf_le_of_mem_positiveSubmonoid ha) _ _ _ hu _ v
