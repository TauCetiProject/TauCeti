/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Fixed
public import Mathlib.GroupTheory.GroupAction.OfQuotient
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.RepresentationTheory.PeriodRing.Regular
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Descent of discrete semilinear modules to an open normal subgroup

Let a group `G` act on a field `L` and semilinearly on an `L`-vector space `D`. For a normal
subgroup `H`, the fixed vectors `Dᴴ` are a vector space over the fixed field `Lᴴ` on which `G ⧸ H`
acts semilinearly. This file compares `L ⊗ Dᴴ` with `D`. The comparison map is always injective. If
`G` is compact, `D` is finite-dimensional and the stabilizers of the vectors are open, it is
bijective for every sufficiently small subgroup `H`. So such a module comes from a semilinear module
of a finite quotient of `G`.

The group `G` need not act faithfully on `L`, and `L` need not be algebraic over the field fixed by
`G`. So the result applies to the absolute Galois group of a `p`-adic field, which acts on the
maximal unramified extension of `ℚ_p` through a quotient.

## Main definitions

* `TauCeti.fixedVectorsBaseChange`: the comparison map `L ⊗ Dᴴ → D`.
* The instances for the module `Dᴴ` over `Lᴴ` and for the semilinear action of `G ⧸ H`.

## Main results

* `TauCeti.fixedVectorsBaseChange_injective`: the comparison map is injective.
* `TauCeti.exists_openNormalSubgroup_forall_le_bijective`: it is bijective for small subgroups.
* `TauCeti.forall_isOpen_stabilizer_iff`: the stabilizers of the vectors are open exactly when `D`
  descends to an open normal subgroup.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Section 2.2.
* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), Section 4.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {G L D : Type*} [Group G] [Field L] [MulSemiringAction G L] [AddCommGroup D] [Module L D]
  [DistribMulAction G D] [SMulDistribClass G L D] (H : Subgroup G)

/-! ### The fixed vectors as a semilinear module of the quotient -/

/-- The fixed vectors `Dᴴ` are a vector space over the fixed field `Lᴴ`. -/
instance fixedVectorsModule : Module (FixedPoints.subfield H L) (FixedPoints.addSubgroup H D) where
  smul a x := ⟨(a : L) • (x : D), fun h ↦ by
    rw [Subgroup.smul_def, smul_distrib_smul, ← Subgroup.smul_def, ← Subgroup.smul_def, a.property,
      x.property]⟩
  one_smul x := Subtype.ext (one_smul L (x : D))
  mul_smul a b x := Subtype.ext (mul_smul (a : L) (b : L) (x : D))
  smul_zero a := Subtype.ext (smul_zero (a : L))
  smul_add a x y := Subtype.ext (smul_add (a : L) (x : D) (y : D))
  add_smul a b x := Subtype.ext (add_smul (a : L) (b : L) (x : D))
  zero_smul x := Subtype.ext (zero_smul L (x : D))

@[simp]
theorem coe_fixedField_smul (a : FixedPoints.subfield H L) (x : FixedPoints.addSubgroup H D) :
    ((a • x : FixedPoints.addSubgroup H D) : D) = (a : L) • (x : D) :=
  (rfl)

/-- The quotient by a normal subgroup `H` acts on the fixed field `Lᴴ`. -/
instance fixedFieldMulSemiringAction [H.Normal] :
    MulSemiringAction (G ⧸ H) (FixedPoints.subfield H L) where
  __ := (inferInstance : MulAction (G ⧸ H) (MulAction.fixedPoints H L))
  smul_zero q := q.induction_on fun g ↦ Subtype.ext (smul_zero g)
  smul_add q a b := q.induction_on fun g ↦ Subtype.ext (smul_add g (a : L) (b : L))
  smul_one q := q.induction_on fun g ↦ Subtype.ext (smul_one g)
  smul_mul q a b := q.induction_on fun g ↦ Subtype.ext (smul_mul' g (a : L) (b : L))

@[simp]
theorem coe_mk_smul_fixedField [H.Normal] (g : G) (a : FixedPoints.subfield H L) :
    (((g : G ⧸ H) • a : FixedPoints.subfield H L) : L) = g • (a : L) :=
  (rfl)

@[simp]
theorem coe_mk_smul_fixedVectors [H.Normal] (g : G) (x : FixedPoints.addSubgroup H D) :
    (((g : G ⧸ H) • x : FixedPoints.addSubgroup H D) : D) = g • (x : D) :=
  (rfl)

/-- The action of `G ⧸ H` on the fixed vectors is semilinear over the fixed field. -/
instance [H.Normal] :
    SMulDistribClass (G ⧸ H) (FixedPoints.subfield H L) (FixedPoints.addSubgroup H D) where
  smul_distrib_smul q a x := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact Subtype.ext (by simp [smul_distrib_smul])

/-! ### The comparison map -/

variable (L D)

/-- The **comparison map** `L ⊗ Dᴴ → D`, `a ⊗ x ↦ a • x`, over the fixed field `Lᴴ`. -/
noncomputable def fixedVectorsBaseChange :
    L ⊗[FixedPoints.subfield H L] FixedPoints.addSubgroup H D →ₗ[L] D :=
  LinearMap.liftBaseChange L
    { toFun x := (x : D)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

variable {L D}

@[simp]
theorem fixedVectorsBaseChange_tmul (a : L) (x : FixedPoints.addSubgroup H D) :
    fixedVectorsBaseChange L D H (a ⊗ₜ x) = a • (x : D) := by
  simp [fixedVectorsBaseChange]

/-- The comparison map respects the semilinear actions of `G`. -/
theorem smul_fixedVectorsBaseChange_tmul [H.Normal] (g : G) (a : L)
    (x : FixedPoints.addSubgroup H D) :
    g • fixedVectorsBaseChange L D H (a ⊗ₜ x) =
      fixedVectorsBaseChange L D H ((g • a) ⊗ₜ ((g : G ⧸ H) • x)) := by
  simp [smul_distrib_smul]

/-- Fixed vectors that are linearly independent over the fixed field are linearly independent over
`L`. So the comparison map is **injective**. -/
theorem fixedVectorsBaseChange_injective :
    Function.Injective (fixedVectorsBaseChange L D H) := by
  let b := Module.Basis.ofVectorSpace (FixedPoints.subfield H L) (FixedPoints.addSubgroup H D)
  let i : FixedPoints.addSubgroup H D →ₗ[FixedPoints.subfield H L] D :=
    { toFun x := (x : D), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hli : LinearIndependent (FixedPoints.subfield H L) fun j ↦ (b j : D) :=
    b.linearIndependent.map' i (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hL : LinearIndependent L fun j ↦ (b j : D) := by
    refine hli.of_invariant (G := H) (DistribMulAction.toSemilinearMap L D) (fun h j ↦ ?_)
      fun a c hc h ↦ ⟨⟨a / c, fun g ↦ ?_⟩, div_mul_cancel₀ a hc⟩
    · rw [DistribMulAction.toSemilinearMap_apply, (b j).property h]
    · have hg : g • c ≠ 0 := (smul_ne_zero_iff_ne g).2 hc
      rw [smul_div₀', div_eq_div_iff hg hc, h g]
  have h := (b.baseChange L).injective_constr_of_linearIndependent (R₂ := L) hL
  convert h
  exact (b.baseChange L).ext fun j ↦ by
    rw [Module.Basis.constr_basis, Module.Basis.baseChange_apply, fixedVectorsBaseChange_tmul,
      one_smul]

/-- The comparison map is bijective exactly when the fixed vectors span `D`. -/
theorem fixedVectorsBaseChange_bijective_iff :
    Function.Bijective (fixedVectorsBaseChange L D H) ↔
      Submodule.span L (FixedPoints.addSubgroup H D : Set D) = ⊤ := by
  rw [Function.Bijective, and_iff_right (fixedVectorsBaseChange_injective H),
    ← LinearMap.range_eq_top, fixedVectorsBaseChange, LinearMap.range_liftBaseChange]
  congr!
  ext x
  simp

/-! ### Discrete modules -/

variable [TopologicalSpace G]

/-- **Descent to a finite quotient.** If `G` is compact, `D` is finite-dimensional and the
stabilizers of its vectors are open, then `L ⊗ Dᴴ → D` is bijective for all subgroups `H` of some
open normal subgroup. -/
theorem exists_openNormalSubgroup_forall_le_bijective [IsTopologicalGroup G] [CompactSpace G]
    [Module.Finite L D] (hD : ∀ x : D, IsOpen (MulAction.stabilizer G x : Set G)) :
    ∃ N : OpenNormalSubgroup G, ∀ H : Subgroup G, H ≤ N.toSubgroup →
      Function.Bijective (fixedVectorsBaseChange L D H) := by
  let b := Module.finBasis L D
  have hU : IsOpen ((⨅ i, MulAction.stabilizer G (b i) : Subgroup G) : Set G) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i ↦ hD (b i)
  let U : OpenSubgroup G := ⟨_, hU⟩
  have : Finite (G ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ hU
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨N, hN, -⟩ := U.exists_openNormalSubgroup_le
  refine ⟨N, fun H hH ↦ (fixedVectorsBaseChange_bijective_iff H).2 (top_unique ?_)⟩
  rw [← b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span fun h ↦ (Subgroup.mem_iInf.1 (hN (hH h.property)) i :)

/-- **Discrete semilinear modules.** Let `G` be compact and act on `L` with open stabilizers. The
stabilizers of the vectors of a finite-dimensional semilinear module `D` are open exactly when
`L ⊗ Dᴺ → D` is bijective for an open normal subgroup `N`. -/
theorem forall_isOpen_stabilizer_iff [IsTopologicalGroup G] [CompactSpace G] [Module.Finite L D]
    (hL : ∀ a : L, IsOpen (MulAction.stabilizer G a : Set G)) :
    (∀ x : D, IsOpen (MulAction.stabilizer G x : Set G)) ↔
      ∃ N : OpenNormalSubgroup G, Function.Bijective (fixedVectorsBaseChange L D N.toSubgroup) := by
  refine ⟨fun hD ↦ (exists_openNormalSubgroup_forall_le_bijective hD).imp fun N h ↦ h _ le_rfl, ?_⟩
  rintro ⟨N, hN⟩ x
  obtain ⟨t, rfl⟩ := hN.surjective x
  induction t with
  | tmul a x =>
    refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer G a ⊓ N.toSubgroup) (fun g hg ↦ ?_)
      ((hL a).inter N.isOpen')
    have hx : g • (x : D) = x := x.property ⟨g, hg.2⟩
    rw [MulAction.mem_stabilizer_iff, fixedVectorsBaseChange_tmul, smul_distrib_smul, hx,
      MulAction.mem_stabilizer_iff.1 hg.1]
  | add s t hs ht =>
    refine Subgroup.isOpen_mono
      (H₁ := MulAction.stabilizer G (fixedVectorsBaseChange L D N.toSubgroup s) ⊓
        MulAction.stabilizer G (fixedVectorsBaseChange L D N.toSubgroup t))
      (fun g hg ↦ ?_) (hs.inter ht)
    rw [MulAction.mem_stabilizer_iff, map_add, smul_add, MulAction.mem_stabilizer_iff.1 hg.1,
      MulAction.mem_stabilizer_iff.1 hg.2]

end TauCeti
