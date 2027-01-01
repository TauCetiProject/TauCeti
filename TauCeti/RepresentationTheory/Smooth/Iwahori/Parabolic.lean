/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
public import TauCeti.NumberTheory.LocalField.Haar.ParabolicModulus
public import TauCeti.RepresentationTheory.Smooth.Jacquet.StableRange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.TitsSystem
import TauCeti.RepresentationTheory.HeckeOperator.Jacquet.Modulus
import TauCeti.RepresentationTheory.Smooth.Jacquet.TitsSystem
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence

/-!
# Iwahori-fixed vectors and the parabolic Jacquet modules of `GL_n(F)`

Let `F` be a nonarchimedean local field with residue field of order `q`, and let `I` be the Iwahori
subgroup of `GL_n(F)`, of the matrices over `𝒪[F]` that are upper triangular modulo the maximal
ideal. A monotone ranking `b` of the indices describes a standard parabolic subgroup `P = M N`: the
block upper triangular matrices, with the block diagonal Levi subgroup `M` and the block upper
unitriangular matrices `N`. Let `V` be a smooth representation of `GL_n(F)` over a commutative ring
in which the pro-order of `I` is invertible.

The projection `V → V_N` maps `V^I` isomorphically onto the vectors of the Jacquet module fixed by
`I ∩ M`. This is the theorem of Borel and Casselman, for all standard parabolic subgroups and
without admissibility. It follows from
`Representation.IntertwiningMap.invariantsComap_bijective_of_titsSystem`, because `I` is the
subgroup `B` of the affine Tits system, and because the centre of `M` contains a strictly positive
element of determinant `1`. For a positive element `m` of `M` with `m⁻¹ (I ∩ M) m ⊆ I ∩ M`, the
projection carries the operator `[I m I]` to `δ_P(m)⁻¹ m`, where `δ_P` is the modulus character of
`P`.

## Main results

* `TauCeti.HasUnitProOrder.isUnit_invariantsDoubleCosetOperator_map_iwahori`: if the determinant of
  `g` is a unit of `𝒪[F]`, then the operator `[I g I]` is invertible on `V^I`.
* `Representation.IntertwiningMap.invariantsComap_bijective_map_iwahori` and
  `Representation.bijective_invariantsComap_jacquetMk_map_iwahori`: the isomorphism
  `V^I ≃ (V_N)^(I ∩ M)`, for every model of the Jacquet module and for the quotient `V_N`.
* `Representation.IntertwiningMap.blockModulusChar_smul_map_doubleCosetOperator_map_iwahori`:
  the operator `[I m I]` corresponds to `δ_P(m)⁻¹ m`.

For the Borel subgroup and the pro-`p` Iwahori subgroup, see
`TauCeti.RepresentationTheory.Smooth.Iwahori.Jacquet`.

## References

* A. Borel, *Admissible representations of a semi-simple group over a local field with vectors fixed
  under an Iwahori subgroup*, Invent. Math. **35** (1976), 233–259, Lemma 4.7.
* W. Casselman, *The unramified principal series of `p`-adic groups I*, Compositio Math. **40**
  (1980), Proposition 2.4.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5 and §4.1.
-/

public section

open Matrix OrderDual TauCeti ValuativeRel

open scoped Pointwise WithZero

variable {A F β V W : Type*} [CommRing A] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [LinearOrder β] [AddCommGroup V] [Module A V] [AddCommGroup W]
  [Module A W] {n : ℕ} {ρ : Representation A (GL (Fin n) F) V}

/-- The Iwahori subgroup of `GL_n(F)`. -/
local notation "𝓘[" F ", " n "]" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) (iwahori (Fin n) 𝒪[F])

variable (F n) in
/-- The Iwahori subgroup of `GL_n(F)` is the subgroup `B` of a Tits system in the group of the
matrices whose determinant is a unit of `𝒪[F]`. For `n = 0` all these groups are trivial. -/
private theorem exists_titsSystem_map_iwahori :
    ∃ (H : Subgroup (GL (Fin n) F)) (T : TitsSystem H),
      (∀ g : GL (Fin n) F, valuation F g.val.det = 1 → g ∈ H) ∧ 𝓘[F, n] ≤ H ∧
        (𝓘[F, n]).comap H.subtype = T.subgroupB := by
  set v := (valuation F).discreteNormalization
  cases n with
  | zero =>
    exact ⟨⊤, {
      subgroupB := ⊤
      subgroupN := ⊤
      closure_subgroupB_union_subgroupN := Subsingleton.elim _ _
      intersection_normal := inferInstance
      simple := ∅
      closure_simple := (Subgroup.eq_top_iff' _).2 <| QuotientGroup.mk_surjective.forall.2 fun x ↦
        Subsingleton.elim 1 x ▸ one_mem _
      exists_simpleRep_mul_self_mem := fun _ h ↦ h.elim
      mul_doubleCoset_subset := fun _ h ↦ h.elim
      exists_conj_not_mem := fun _ h ↦ h.elim }, by simp, le_top, Subsingleton.elim _ _⟩
  | succ n =>
    have hI : 𝓘[F, n + 1] = (iwahori (Fin (n + 1)) v.valuationSubring).map
        (GeneralLinearGroup.map (algebraMap v.valuationSubring F)) :=
      (valuation F).isEquiv_discreteNormalization.symm.map_iwahori_integer_eq.trans
        v.map_iwahori_integer_eq
    refine ⟨(GeneralLinearGroup.kottwitzHom v).ker,
      v.glAffineTitsSystem (valuation F).discreteNormalization_surjective n, fun g hg ↦ ?_,
      hI ▸ v.map_iwahori_le_ker_kottwitzHom (n + 1), ?_⟩
    · rw [GeneralLinearGroup.mem_ker_kottwitzHom_iff]
      simp [Valuation.ord_def, v, (valuation F).discreteNormalization_eq_one_iff.2 hg]
    · rw [v.glAffineTitsSystem_subgroupB, hI, Subgroup.subgroupOf]

/-- **The Iwahori–Hecke operators of `GL_n(F)` are invertible.** Let the pro-order of the Iwahori
subgroup `I` be invertible in `A`. If the determinant of `g` is a unit of `𝒪[F]`, then the double
coset operator `[I g I]` is invertible on the `I`-invariants of every representation of `GL_n(F)`
over `A`. -/
theorem TauCeti.HasUnitProOrder.isUnit_invariantsDoubleCosetOperator_map_iwahori
    (hA : HasUnitProOrder A 𝓘[F, n]) {g : GL (Fin n) F} (hg : valuation F g.val.det = 1) :
    IsUnit (ρ.invariantsDoubleCosetOperator 𝓘[F, n] g) := by
  obtain ⟨H, T, hH, hI, hB⟩ := exists_titsSystem_map_iwahori F n
  exact hA.isUnit_invariantsDoubleCosetOperator_of_titsSystem
    (HeckeRing.GLn.isOpen_map_iwahori_integer F (Fin n)) T (ψ := H.subtype)
    (by rwa [Subgroup.range_subtype]) hB ⟨g, hH g hg⟩

namespace Representation

variable {b : Fin n → β} {J : Representation A (leviSubgroup b F) W}

/-- **Iwahori-fixed vectors and the parabolic Jacquet modules of `GL_n(F)`** (Borel, Casselman). Let
`P = M N` be the standard parabolic subgroup of a monotone ranking `b`, let the pro-order of the
Iwahori subgroup `I` be invertible in `A`, and let `pr : V → W` be a surjective `M`-equivariant map
with kernel `V(N)` on a smooth representation. Then `pr` maps `V^I` isomorphically onto the vectors
of `W` fixed by `I ∩ M`. -/
theorem IntertwiningMap.invariantsComap_bijective_map_iwahori [IsSmooth ρ] (hb : Monotone b)
    (pr : IntertwiningMap (ρ.comp (leviSubgroup b F).subtype) J) (hsurj : Function.Surjective pr)
    (hker : LinearMap.ker pr.toLinearMap =
      Coinvariants.ker (ρ.comp (unitriangularSubgroup b F).subtype))
    (hA : HasUnitProOrder A 𝓘[F, n]) :
    Function.Bijective (pr.invariantsComap 𝓘[F, n]) := by
  obtain ⟨H, T, hH, hI, hB⟩ := exists_titsSystem_map_iwahori F n
  obtain ⟨a, haM, hdet, ha⟩ := exists_mem_center_leviSubgroup_isStrictlyPositive_map_iwahori F hb
  refine pr.invariantsComap_bijective_of_titsSystem hsurj hker hA
    (HeckeRing.GLn.isOpen_map_iwahori_integer F (Fin n))
    (hasIwahoriFactorization_map_upperTriangularCongruenceSubgroup
      (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge hb) ha
    (fun m ↦ (Subgroup.mem_normalizer_iff''.1 (Subgroup.center_le_normalizer _ haM) m).1) T
    (ψ := H.subtype) (by rwa [Subgroup.range_subtype]) hB ?_
  rw [Subgroup.range_subtype]
  refine hH _ ?_
  rw [← GeneralLinearGroup.val_det_apply, Subgroup.subtype_apply, hdet, Units.val_one, map_one]

/-- **Iwahori-fixed vectors and the parabolic Jacquet modules of `GL_n(F)`**, for the quotient
`V_N`: the projection maps `V^I` isomorphically onto the vectors of `V_N` fixed by `I ∩ M`. -/
theorem bijective_invariantsComap_jacquetMk_map_iwahori [IsSmooth ρ] (hb : Monotone b)
    (hA : HasUnitProOrder A 𝓘[F, n]) :
    Function.Bijective ((ρ.jacquetMk
      ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b))
      (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup)).invariantsComap 𝓘[F, n]) := by
  refine IntertwiningMap.invariantsComap_bijective_map_iwahori hb
    (ρ.jacquetMk _ (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup))
    (ρ.jacquetMk_surjective _ _) ?_ hA
  rw [ker_jacquetMk, Subgroup.subgroupOf_map_subtype,
    inf_of_le_left (unitriangularSubgroup_le_blockTriangularGroup b)]

/-- **Iwahori–Hecke operators on the Jacquet module.** Let `P = M N` be the standard parabolic
subgroup of a monotone ranking `b`, with modulus character `δ_P`, and let `pr : V → W` be an
`M`-equivariant map that kills `V(N)`. If `m` is a positive element of `M` with
`m⁻¹ (I ∩ M) m ⊆ I ∩ M`, then `pr` carries the operator `[I m I]` on `V^I` to `δ_P(m)⁻¹ m`. The
order of the residue field has to be a unit `u` of `A` for `δ_P` to take values in `A`. -/
theorem IntertwiningMap.blockModulusChar_smul_map_doubleCosetOperator_map_iwahori
    (hb : Monotone b) (pr : IntertwiningMap (ρ.comp (leviSubgroup b F).subtype) J)
    (hN : Coinvariants.ker (ρ.comp (unitriangularSubgroup b F).subtype) ≤
      LinearMap.ker pr.toLinearMap)
    {u : Aˣ} (hu : (u : A) = Nat.card 𝓀[F]) {m : leviSubgroup b F}
    (hm : m ∈ (𝓘[F, n]).positiveSubmonoid (unitriangularSubgroup b F)
      (unitriangularSubgroup (toDual ∘ b) F) (leviSubgroup b F).subtype)
    (hmI : ∀ x ∈ (𝓘[F, n]).comap (leviSubgroup b F).subtype,
      m⁻¹ * x * m ∈ (𝓘[F, n]).comap (leviSubgroup b F).subtype)
    (v : invariants (ρ.comp (𝓘[F, n]).subtype)) :
    blockModulusChar F b u (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup m) •
        pr (ρ.invariantsDoubleCosetOperator 𝓘[F, n] m v) = J m (pr v) := by
  have hf := hasIwahoriFactorization_map_upperTriangularCongruenceSubgroup (L := F)
    (IsLocalRing.ringJacobson_eq_maximalIdeal 𝒪[F]).ge hb
  have hNcl : IsClosed (unitriangularSubgroup b F : Set (GL (Fin n) F)) := by
    convert (isClosed_setOfPred_forall_apply_eq (fun i j ↦ b j ≤ b i)
      (1 : Matrix (Fin n) (Fin n) F)).preimage Units.continuous_val
    ext g
    simp [blockUnitriangular_iff_forall_le]
  rw [Units.blockModulusChar_def]
  refine pr.modulusChar_smul_map_invariantsDoubleCosetOperator hN ?_ ?_
    (hf.subset_mul_conjAct_smul hm hmI)
    (Subgroup.conjAct_smul_inf_le_of_mem_positiveSubmonoid hm) _ _ _ hu _ v
  · rw [Subgroup.inf_subgroupOf_right]
    exact (HeckeRing.GLn.isOpen_map_iwahori_integer F (Fin n)).preimage continuous_subtypeVal
  · exact (HeckeRing.GLn.isCompact_map_iwahori_integer F (Fin n)).inter_right hNcl

end Representation
