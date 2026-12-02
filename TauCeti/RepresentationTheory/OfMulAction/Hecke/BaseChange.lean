/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.HeckeSum
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.Map

/-!
# Coefficient change for Hecke algebras of level `U`

For the Hecke algebra `H(G, U; A)` of level `U` and an `A`-algebra `B`, the right action of `H` on
`U`-invariant vectors (`TauCeti.HeckeAlgebraLevel.rightAction`) commutes with extension of
scalars along the coefficient change `TauCeti.PermutationHecke.map`: if `w` is the `U`-invariant
vector `1 ⊗ v` of the base change `B ⊗[A] V`, then `w * map h = 1 ⊗ (v * h)`. Combined with the
comparison `TauCeti.HeckeAlgebraLevel.heckeSum_heckeTestMap_single_one`, the Hecke sum of the
double-coset Hecke ring applied to `q_w`, evaluated on `δ_1`, is `1 ⊗ (v * [UgU])`: the comparison
of the right action with the Hecke sum is compatible with every commutative coefficient change
`A → B`.

## Main results

* `TauCeti.HeckeAlgebraLevel.coe_rightAction_map_baseChange`: the right action commutes with
  extension of scalars.
* `TauCeti.HeckeAlgebraLevel.heckeSum_heckeTestMap_baseChange_single_one`: the Hecke sum of
  `q_{1 ⊗ v}` at `δ_1` is `1 ⊗ (v * [UgU])`.

## References

* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §2.10, (2.10.1)–(2.10.3), pp. 187–188 (arXiv:1407.2346v1 §2.10).
-/

public section
noncomputable section

open MulAction Representation DoubleCoset TensorProduct

namespace TauCeti

namespace HeckeAlgebraLevel

variable {G : Type*} [Group G] {U : Subgroup G} {A B : Type*} [CommRing A] [CommRing B]
  [Algebra A B] {V : Type*} [AddCommGroup V] [Module A V] (ρ : Representation A G V)
  [FiniteStabilizerOrbits G (G ⧸ U)]

/-- **The right action commutes with extension of scalars.** If `w` is the `U`-invariant vector
`1 ⊗ v` of the base change `B ⊗[A] V` (for instance
`invariantsBaseChangeMap (ρ.comp U.subtype) (1 ⊗ₜ v)`), then the right action of the coefficient
change of `h ∈ H(G, U; A)` sends `w` to `1 ⊗ (v * h)`. -/
theorem coe_rightAction_map_baseChange (h : HeckeAlgebraLevel G U A)
    (v : invariants (ρ.comp U.subtype)) (w : invariants ((ρ.baseChange B).comp U.subtype))
    (hw : (w : B ⊗[A] V) = 1 ⊗ₜ (v : V)) :
    (rightAction (ρ.baseChange B)
        (MulOpposite.op (PermutationHecke.map (algebraMap A B) h)) w : B ⊗[A] V) =
      1 ⊗ₜ (rightAction ρ (MulOpposite.op h) v : V) := by
  rw [coe_rightAction_apply, coe_rightAction_apply, PermutationHecke.column_map,
    Finsupp.sum_mapRange_index (by simp), hw, Finsupp.sum, Finsupp.sum, tmul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [baseChange_apply, LinearMap.baseChange_tmul, tmul_smul, algebraMap_smul]

/-- **The Hecke-sum comparison under coefficient change.** For an `A`-algebra `B`, a double coset
`D = U g U` and a `U`-invariant `v`, the Hecke sum of `q_{1 ⊗ v}` for the base change
`B ⊗[A] V`, evaluated on `δ_1`, is `1 ⊗ (v * [UgU])`. -/
theorem heckeSum_heckeTestMap_baseChange_single_one (D : HeckeCoset (⊤ : Submonoid G) U U)
    [Finite (DecompQuotient U U (D.out : G)⁻¹)] (v : invariants (ρ.comp U.subtype))
    (w : invariants ((ρ.baseChange B).comp U.subtype))
    (hw : (w : B ⊗[A] V) = 1 ⊗ₜ (v : V)) :
    HeckeCoset.heckeSum D ((leftRegular B G).comp (⊤ : Submonoid G).subtype)
        (Submonoid.mem_top _) le_top (heckeTestMap (ρ.baseChange B) w)
        (MonoidAlgebra.single 1 1) =
      1 ⊗ₜ (rightAction ρ (MulOpposite.op ⟨_, PermutationHecke.indicator_orbit_mem
        (((1 : G) : G ⧸ U), ((D.out : G) : G ⧸ U))⟩) v : V) := by
  rw [heckeSum_heckeTestMap_single_one, ← coe_rightAction_map_baseChange ρ _ v w hw,
    PermutationHecke.map_indicator_orbit]

end HeckeAlgebraLevel

end TauCeti
