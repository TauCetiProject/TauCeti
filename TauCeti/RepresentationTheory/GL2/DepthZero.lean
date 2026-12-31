/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.RepresentationTheory.Intertwining.IntertwiningSet
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.Cuspidal.DepthZero
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ValuationPair
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Irreducible
import TauCeti.RepresentationTheory.Smooth.ResidueInflation
import TauCeti.Topology.Algebra.Group.Quotient.SubgroupOf

/-!
# Depth-zero representations of `GL₂` by compact induction

Let `O` be a valuation ring of a field `F`, with residue field `k`, and let `H` be a subgroup of
`GL₂(F)` containing the centre `Z` and `GL₂(O)`. Let `σ` be a representation of `H` whose
restriction to `GL₂(O)` is inflated from a representation `τ` of `GL₂(k)`. Suppose that `τ` is
cuspidal, in the sense that the upper unitriangular subgroup of `GL₂(k)` fixes no nonzero vector.
Then only elements of `H` intertwine `σ` (`Representation.intertwiningSet_subset_of_residue`).

By the Cartan decomposition it is enough to consider a diagonal matrix `g = diag(a, d)`, with
`t = d / a` in the maximal ideal. Write `n(x)` for the upper unitriangular matrix with entry `x`.
Then `n(x) g = g n(t x)` for `x` in `O`, and `n(t x)` acts trivially. So the values of a map
intertwining `σ` at `g` are fixed by all the `n(x)`, and vanish.

For a nonarchimedean local field `F` and `H = Z GL₂(O)`, the irreducibility criterion for compact
induction applies: if `σ` is irreducible, over a field in which the pro-order of `H ⧸ Z` is
invertible, for instance of characteristic zero, then `c-Ind_H^G σ` is irreducible
(`Representation.IsIrreducible.compactInduction_of_residue`).

If `F` has a finite residue field and `σ` is finitely generated over the group algebra of `H`, then
`c-Ind_H^G σ` is cuspidal (`Representation.isCuspidal_compactInduction_of_residue_fin_two`). This is
the case of `GL₂` of the criterion for `GL_{n+1}`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §11.5, Lemma.
-/

public section

universe u

open Matrix Matrix.GeneralLinearGroup TauCeti ValuativeRel

namespace Representation

section Intertwining

variable {A F V : Type*} [Semiring A] [Field F] [AddCommMonoid V] [Module A V]
  {O : ValuationSubring F} {H : Subgroup (GL (Fin 2) F)} {σ : Representation A H V}
  {τ : Representation A (GL (Fin 2) (IsLocalRing.ResidueField O)) V}
  (hZ : Subgroup.center (GL (Fin 2) F) ≤ H)
  (hH : (GeneralLinearGroup.map O.subtype).range ≤ H)
  (hσ : ∀ (g : GL (Fin 2) O) (hg : GeneralLinearGroup.map O.subtype g ∈ H),
    σ ⟨GeneralLinearGroup.map O.subtype g, hg⟩ =
      τ (GeneralLinearGroup.map (IsLocalRing.residue O) g))
  (hτ : ∀ v, (∀ x, τ (upperRightHom x) v = v) → v = 0)

include hH hσ hτ

/-- A diagonal matrix `diag(a, d)` with `d / a` in the maximal ideal does not intertwine `σ`. -/
private theorem diagonal_notMem_intertwiningSet (d : Fin 2 → Fˣ) {t : O}
    (ht : t ∈ IsLocalRing.maximalIdeal O) (htd : (t : F) * d 0 = d 1) :
    GeneralLinearGroup.diagonal d ∉ σ.intertwiningSet := fun hd ↦ by
  obtain ⟨f, hf, h⟩ := mem_intertwiningSet_iff.1 hd
  refine hf (LinearMap.ext fun v ↦ hτ _ fun x ↦ ?_)
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  -- `n(x) diag(a, d) = diag(a, d) n(t x)`, and `n(t x)` acts trivially.
  have h1 : GeneralLinearGroup.diagonal d *
      GeneralLinearGroup.map O.subtype (upperRightHom (t * x)) * (GeneralLinearGroup.diagonal d)⁻¹ =
        GeneralLinearGroup.map O.subtype (upperRightHom x) := by
    rw [map_upperRightHom, map_upperRightHom, upperRightHom_conj_of_upperTriangular (by simp)]
    have hx : (d 0 / d 1 : F) * (t * x) = x := by
      rw [div_mul_eq_mul_div, ← mul_assoc, mul_comm (d 0 : F), htd,
        mul_div_cancel_left₀ _ (d 1).ne_zero]
    exact congrArg _ (by simpa using hx)
  have h2 : GeneralLinearGroup.map (IsLocalRing.residue O) (upperRightHom (t * x)) = 1 := by
    rw [map_upperRightHom, map_mul, (IsLocalRing.residue_eq_zero_iff t).2 ht, zero_mul,
      AddChar.map_zero_eq_one]
  have h3 := h ⟨_, hH ⟨upperRightHom (t * x), rfl⟩⟩ ⟨_, hH ⟨upperRightHom x, rfl⟩⟩
    (mul_inv_eq_iff_eq_mul.1 h1).symm v
  rw [hσ, hσ, h2, map_upperRightHom, map_one, one_apply_eq_self] at h3
  exact h3.symm

include hZ

/-- A diagonal matrix `diag(a, d)` with `d / a` integral that intertwines `σ` lies in `H`. -/
private theorem diagonal_mem_of_mem_intertwiningSet {d : Fin 2 → Fˣ}
    (hd : GeneralLinearGroup.diagonal d ∈ σ.intertwiningSet) (hO : (d 1 / d 0 : F) ∈ O) :
    GeneralLinearGroup.diagonal d ∈ H := by
  by_cases hu : IsUnit (⟨_, hO⟩ : O)
  · -- The matrix is a scalar times an element of `GL₂(O)`.
    obtain ⟨u, hu⟩ := hu
    have : GeneralLinearGroup.diagonal d = GeneralLinearGroup.scalar (Fin 2) (d 0) *
        GeneralLinearGroup.map O.subtype (GeneralLinearGroup.diagonal ![1, u]) := by
      rw [map_diagGL, ← diagGL_const_mul]
      congr 1
      ext i
      fin_cases i <;> simp [hu, mul_div_cancel₀]
    rw [this]
    exact H.mul_mem (hZ (scalar_mem_center _)) (hH ⟨_, rfl⟩)
  · exact absurd hd (diagonal_notMem_intertwiningSet hH hσ hτ d
      ((IsLocalRing.mem_maximalIdeal _).2 hu) (div_mul_cancel₀ _ (d 0).ne_zero))

variable (σ) in
/-- **The intertwining condition in depth zero.** Let `O` be a valuation ring of `F` with residue
field `k`, let `H` be a subgroup of `GL₂(F)` containing the centre and `GL₂(O)`, and let `σ` be a
representation of `H` whose restriction to `GL₂(O)` is inflated from a representation `τ` of
`GL₂(k)`. If the upper unitriangular subgroup of `GL₂(k)` fixes no nonzero vector of `τ`, then only
elements of `H` intertwine `σ`. -/
theorem intertwiningSet_subset_of_residue : σ.intertwiningSet ⊆ H := by
  intro g hg
  obtain ⟨k, k', d, hd⟩ := O.exists_eq_mul_diagonal_mul g.val
  -- Reduce to a diagonal matrix by the Cartan decomposition.
  set D : GL (Fin 2) F := (GeneralLinearGroup.map O.subtype k)⁻¹ * g *
    (GeneralLinearGroup.map O.subtype k')⁻¹ with hD
  have hDd : D.val = Matrix.diagonal d := by
    simp only [hD, Units.val_mul, hd, mul_assoc, Units.mul_inv, mul_one]
    rw [← mul_assoc, Units.inv_mul, one_mul]
  have hk : GeneralLinearGroup.map O.subtype k ∈ H := hH ⟨k, rfl⟩
  have hk' : GeneralLinearGroup.map O.subtype k' ∈ H := hH ⟨k', rfl⟩
  have hDσ : D ∈ σ.intertwiningSet :=
    (mul_coe_mem_intertwiningSet_iff ⟨_, H.inv_mem hk'⟩).2
      ((coe_mul_mem_intertwiningSet_iff ⟨_, H.inv_mem hk⟩).2 hg)
  suffices hDH : D ∈ H by
    have : g = GeneralLinearGroup.map O.subtype k * D * GeneralLinearGroup.map O.subtype k' := by
      simp [hD, mul_assoc]
    rw [this]
    exact H.mul_mem (H.mul_mem hk hDH) hk'
  obtain ⟨e, he⟩ := mem_range_diagGL_iff.2 (hDd ▸ Matrix.isDiag_diagonal d)
  obtain ⟨a, b, rfl⟩ : ∃ a b, e = ![a, b] :=
    ⟨e 0, e 1, funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)⟩
  rw [← he] at hDσ ⊢
  -- One of the quotients of the two entries lies in `O`; exchange them if necessary.
  rcases O.mem_or_inv_mem (b / a : F) with hO | hO
  · exact diagonal_mem_of_mem_intertwiningSet hZ hH hσ hτ hDσ hO
  · let W : H := ⟨GeneralLinearGroup.map O.subtype (permutationGL (Equiv.swap (0 : Fin 2) 1)),
      hH ⟨_, rfl⟩⟩
    have hW : (W : GL (Fin 2) F) * GeneralLinearGroup.diagonal ![a, b] * W =
        GeneralLinearGroup.diagonal ![b, a] := by
      simp only [W, map_permutationGL, permutationGL_swap_mul_diagGL_mul_permutationGL_swap]
    have := diagonal_mem_of_mem_intertwiningSet hZ hH hσ hτ (d := ![b, a])
      (hW ▸ (mul_coe_mem_intertwiningSet_iff W).2 ((coe_mul_mem_intertwiningSet_iff W).2 hDσ))
      (by simpa using hO)
    rw [← hW] at this
    exact (H.mul_mem_cancel_left W.property).1 ((H.mul_mem_cancel_right W.property).1 this)

end Intertwining

section LocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {H : Subgroup (GL (Fin 2) F)}

/-- **Depth-zero irreducible representations of `GL₂(F)`.** Let `F` be a nonarchimedean local field
with ring of integers `𝒪` and residue field `𝓀`, and let `σ` be an irreducible representation
of a subgroup `H` that contains `GL₂(𝒪)` and the centre `Z` of `GL₂(F)`. The pro-order of `H ⧸ Z` is
assumed invertible in the coefficient field, which is automatic in characteristic zero. If the
restriction of `σ` to `GL₂(𝒪)` is inflated from a representation `τ` of `GL₂(𝓀)` which has no
nonzero vector fixed by the upper unitriangular subgroup, then `c-Ind_H^G σ` is irreducible. These
hypotheses imply `H = Z GL₂(𝒪)`. -/
theorem IsIrreducible.compactInduction_of_residue {σ : Representation k H V} [σ.IsIrreducible]
    (hZ : Subgroup.center (GL (Fin 2) F) ≤ H)
    (hO : (GeneralLinearGroup.map (valuation F).valuationSubring.subtype).range ≤ H)
    (hU : HasUnitProOrder k (H ⧸ (Subgroup.center (GL (Fin 2) F)).subgroupOf H))
    {τ : Representation k (GL (Fin 2) (IsLocalRing.ResidueField (valuation F).valuationSubring)) V}
    (hσ : ∀ (g : GL (Fin 2) (valuation F).valuationSubring)
      (hg : GeneralLinearGroup.map (valuation F).valuationSubring.subtype g ∈ H),
      σ ⟨GeneralLinearGroup.map (valuation F).valuationSubring.subtype g, hg⟩ =
        τ (GeneralLinearGroup.map (IsLocalRing.residue (valuation F).valuationSubring) g))
    (hτ : ∀ v, (∀ x, τ (upperRightHom x) v = v) → v = 0) :
    IsIrreducible (V := σ.compactInduction.toSubmodule) σ.compactInduction.toRepresentation := by
  -- The elements of `H` intertwine the restriction of `σ` to `Z GL₂(𝒪)`, so they lie in it.
  have hH : H = Subgroup.center (GL (Fin 2) F) ⊔
      (GeneralLinearGroup.map (valuation F).valuationSubring.subtype).range := by
    refine le_antisymm (fun g hg ↦ ?_) (sup_le hZ hO)
    have := ‹σ.IsIrreducible›.nontrivial
    obtain ⟨f, hf, h⟩ := mem_intertwiningSet_iff.1 (coe_subset_intertwiningSet σ hg)
    exact intertwiningSet_subset_of_residue (σ.comp (Subgroup.inclusion (sup_le hZ hO)))
      le_sup_left le_sup_right (fun g _ ↦ hσ g _) hτ
      (mem_intertwiningSet_iff.2 ⟨f, hf, fun a b hab v ↦ h _ _ hab v⟩)
  have hopen := HeckeRing.GLn.isOpen_integralGL_integer F (Fin 2)
  have hcomp := HeckeRing.GLn.compactSpace_integralGL_integer F (Fin 2)
  rw [(valuation F).integralGL_integer_eq, HeckeRing.GLn.integralGL,
    ValuationSubring.map_algebraMap_eq_map_subtype] at hopen hcomp
  have : CompactSpace (H ⧸ (Subgroup.center (GL (Fin 2) F)).subgroupOf H) := by
    subst hH
    exact Subgroup.compactSpace_quotient_subgroupOf_sup Subgroup.le_normalizer_of_normal
  have := isSmooth_of_residue hσ
  exact .compactInduction_of_intertwiningSet_subset (Subgroup.isOpen_mono hO hopen)
    hU (σ.intertwiningSet_subset_of_residue hZ hO hσ hτ)

end LocalField

section Cuspidal

open TauCeti.GeneralLinear
open scoped MonoidAlgebra TauCeti.PointTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsValuativeTopology F]
  [Finite (IsLocalRing.ResidueField (valuation F).valuationSubring)]
  {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {H : Subgroup (GL (Fin 2) F)}

/-- **Depth-zero cuspidal representations of `GL₂`.** Let `H` be a subgroup of `GL₂(F)` containing
`GL₂` of the valuation ring, and let `σ` be a representation of `H`, finitely generated over the
group algebra of `H`, whose restriction to that group is inflated from a representation `τ` over the
residue field, which is assumed finite. If the upper unitriangular matrices fix no nonzero vector of
`τ`, then `c-Ind σ` is cuspidal. Under the further hypotheses of
`Representation.IsIrreducible.compactInduction_of_residue` it is also irreducible. -/
theorem isCuspidal_compactInduction_of_residue_fin_two {σ : Representation k H V}
    [Module.Finite k[H] σ.asModule]
    (hO : (GeneralLinearGroup.map (valuation F).valuationSubring.subtype).range ≤ H)
    {τ : Representation k (GL (Fin 2) (IsLocalRing.ResidueField (valuation F).valuationSubring)) V}
    (hσ : ∀ (g : GL (Fin 2) (valuation F).valuationSubring)
      (hg : GeneralLinearGroup.map (valuation F).valuationSubring.subtype g ∈ H),
      σ ⟨GeneralLinearGroup.map (valuation F).valuationSubring.subtype g, hg⟩ =
        τ (GeneralLinearGroup.map (IsLocalRing.residue (valuation F).valuationSubring) g))
    (hτ : ∀ v, (∀ x, τ (upperRightHom x) v = v) → v = 0) :
    IsCuspidal (G := .of F (coordinateHopfAlgebra F 2)) (V := σ.compactInduction.toSubmodule)
      (σ.compactInduction.toRepresentation.comp
        (pointsMulEquiv (R := F) (A := F) 2).toMonoidHom) := by
  refine isCuspidal_compactInduction_of_residue_of_invariants_eq_bot (n := 1) hO hσ fun i hi ↦
    (Submodule.eq_bot_iff _).mpr fun v hv ↦ hτ v fun x ↦ ?_
  obtain rfl := Fin.eq_one_of_ne_zero i hi
  have hmono : StrictMono fun a : Fin 2 ↦ decide (1 ≤ a) := by decide
  have hx := UpperUnitriangularGroup.upperRightHom_mem_upperUnitriangularGroup x
  rw [← unitriangularSubgroup_eq_upperUnitriangularGroup hmono] at hx
  have h := (mem_invariants _ v).mp hv ⟨upperRightHom x, hx⟩
  rwa [MonoidHom.comp_apply, Subgroup.subtype_apply] at h

end Cuspidal

end Representation
