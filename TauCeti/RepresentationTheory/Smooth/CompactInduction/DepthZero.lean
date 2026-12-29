/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RepresentationTheory.Intertwining.IntertwiningSet
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import Mathlib.Topology.Algebra.Ring.Compact
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ValuationPair
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Irreducible
import TauCeti.Topology.Algebra.Group.Quotient.SubgroupOf
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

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
induction applies: if `σ` is irreducible, over a field of characteristic zero, then
`c-Ind_H^G σ` is irreducible (`Representation.IsIrreducible.compactInduction_of_residue`).

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §11.5, Lemma.
-/

public section

open Matrix Matrix.GeneralLinearGroup TauCeti ValuativeRel

namespace Representation

section Intertwining

variable {A F V : Type*} [Semiring A] [Field F] [AddCommMonoid V] [Module A V]
  (O : ValuationSubring F) {H : Subgroup (GL (Fin 2) F)} {σ : Representation A H V}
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
  have h1 := h ⟨_, hH ⟨upperRightHom (t * x), rfl⟩⟩ ⟨_, hH ⟨upperRightHom x, rfl⟩⟩ (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← htd, mul_comm, mul_assoc, mul_left_comm]) v
  have h2 : GeneralLinearGroup.map (IsLocalRing.residue O) (upperRightHom (t * x)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [(IsLocalRing.residue_eq_zero_iff t).2 ht]
  have h3 : GeneralLinearGroup.map (IsLocalRing.residue O) (upperRightHom x) =
      upperRightHom (IsLocalRing.residue O x) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hσ, hσ, h2, h3, map_one, one_apply_eq_self] at h1
  exact h1.symm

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
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hu, mul_div_cancel₀]
    rw [this]
    exact H.mul_mem (hZ (by
      rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
      exact ⟨_, rfl⟩)) (hH ⟨_, rfl⟩)
  · exact absurd hd (diagonal_notMem_intertwiningSet O hH hσ hτ d
      ((IsLocalRing.mem_maximalIdeal _).2 hu) (div_mul_cancel₀ _ (d 0).ne_zero))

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
  have hdet : d 0 * d 1 ≠ 0 := by
    have := D.det_ne_zero
    rwa [hDd, Matrix.det_diagonal, Fin.prod_univ_two] at this
  obtain ⟨e, rfl⟩ : ∃ e : Fin 2 → Fˣ, d = fun i ↦ (e i : F) :=
    ⟨![Units.mk0 _ (left_ne_zero_of_mul hdet), Units.mk0 _ (right_ne_zero_of_mul hdet)],
      funext fun i ↦ by fin_cases i <;> rfl⟩
  rw [show D = GeneralLinearGroup.diagonal e from Units.ext hDd] at hDσ ⊢
  -- One of the quotients of the two entries lies in `O`; exchange them if necessary.
  rcases O.mem_or_inv_mem (e 1 / e 0 : F) with hO | hO
  · exact diagonal_mem_of_mem_intertwiningSet O hZ hH hσ hτ hDσ hO
  · let w : GL (Fin 2) O := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [one_fin_two],
      by simp [one_fin_two]⟩
    let W : H := ⟨GeneralLinearGroup.map O.subtype w, hH ⟨w, rfl⟩⟩
    have hW : (W : GL (Fin 2) F) * GeneralLinearGroup.diagonal e * W =
        GeneralLinearGroup.diagonal ![e 1, e 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [W, w, Matrix.mul_apply]
    have := diagonal_mem_of_mem_intertwiningSet O hZ hH hσ hτ (d := ![e 1, e 0])
      (hW ▸ (mul_coe_mem_intertwiningSet_iff W).2 ((coe_mul_mem_intertwiningSet_iff W).2 hDσ))
      (by simpa using hO)
    rw [← hW] at this
    exact (H.mul_mem_cancel_left W.property).1 ((H.mul_mem_cancel_right W.property).1 this)

end Intertwining

section LocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {H : Subgroup (GL (Fin 2) F)}

/-- A representation of a subgroup `H` whose restriction to `H ∩ GL₂(𝒪)` is inflated from `GL₂(𝓀)`
is smooth, as the principal congruence subgroup acts trivially. -/
private theorem isSmooth_of_residue {σ : Representation k H V}
    {τ : Representation k (GL (Fin 2) (IsLocalRing.ResidueField (valuation F).valuationSubring)) V}
    (hσ : ∀ (g : GL (Fin 2) (valuation F).valuationSubring)
      (hg : GeneralLinearGroup.map (valuation F).valuationSubring.subtype g ∈ H),
      σ ⟨GeneralLinearGroup.map (valuation F).valuationSubring.subtype g, hg⟩ =
        τ (GeneralLinearGroup.map (IsLocalRing.residue (valuation F).valuationSubring) g)) :
    IsSmooth σ := by
  let N : Subgroup (GL (Fin 2) F) := (GeneralLinearGroup.map (n := Fin 2)
    (IsLocalRing.residue (valuation F).valuationSubring)).ker.map
      (GeneralLinearGroup.map (valuation F).valuationSubring.subtype)
  have hN : IsOpen (N : Set (GL (Fin 2) F)) := by
    -- `𝒪[F]` is by definition the ring underlying the valuation subring, and
    -- `IsLocalRing.residue` is by definition the quotient map by the maximal ideal.
    have h1 : IsOpen (IsLocalRing.maximalIdeal 𝒪[F] : Set 𝒪[F]) := IsLocalRing.isOpen_maximalIdeal _
    have h2 : Topology.IsOpenEmbedding (algebraMap 𝒪[F] F) :=
      (valuation F).isOpen_integer.isOpenEmbedding_subtypeVal
    exact h2.generalLinearGroup_map.isOpenMap _
      (IsOpen.generalLinearGroup_ker_map_quotientMk (n := Fin 2) h1)
  refine ⟨fun v ↦ Subgroup.isOpen_mono (H₁ := N.subgroupOf H) ?_
    (hN.preimage continuous_subtypeVal)⟩
  rintro ⟨_, hg⟩ ⟨g, hgN, rfl⟩
  have hg1 : σ ⟨_, hg⟩ = 1 := by rw [hσ g hg, MonoidHom.mem_ker.1 hgN, map_one]
  exact mem_stabilizer.2 (LinearMap.congr_fun hg1 v)

/-- **Depth-zero irreducible representations of `GL₂(F)`.** Let `F` be a nonarchimedean local field
with ring of integers `𝒪` and residue field `𝓀`, and let `σ` be an irreducible representation
of `H = Z GL₂(𝒪)`, where `Z` is the centre of `GL₂(F)`. The pro-order of `H ⧸ Z` is assumed
invertible in the coefficient field, which is automatic in characteristic zero. If the restriction
of `σ` to `GL₂(𝒪)` is inflated from a representation `τ` of `GL₂(𝓀)` which has no nonzero vector
fixed by the upper unitriangular subgroup, then `c-Ind_H^G σ` is irreducible. -/
theorem IsIrreducible.compactInduction_of_residue {σ : Representation k H V} [σ.IsIrreducible]
    (hH : H = Subgroup.center (GL (Fin 2) F) ⊔
      (GeneralLinearGroup.map (valuation F).valuationSubring.subtype).range)
    (hU : HasUnitProOrder k (H ⧸ (Subgroup.center (GL (Fin 2) F)).subgroupOf H))
    {τ : Representation k (GL (Fin 2) (IsLocalRing.ResidueField (valuation F).valuationSubring)) V}
    (hσ : ∀ (g : GL (Fin 2) (valuation F).valuationSubring)
      (hg : GeneralLinearGroup.map (valuation F).valuationSubring.subtype g ∈ H),
      σ ⟨GeneralLinearGroup.map (valuation F).valuationSubring.subtype g, hg⟩ =
        τ (GeneralLinearGroup.map (IsLocalRing.residue (valuation F).valuationSubring) g))
    (hτ : ∀ v, (∀ x, τ (upperRightHom x) v = v) → v = 0) :
    IsIrreducible (V := σ.compactInduction.toSubmodule) σ.compactInduction.toRepresentation := by
  have hZ : Subgroup.center (GL (Fin 2) F) ≤ H := hH ▸ le_sup_left
  have hO : (GeneralLinearGroup.map (valuation F).valuationSubring.subtype).range ≤ H :=
    hH ▸ le_sup_right
  have hopen : IsOpen ((GeneralLinearGroup.map (n := Fin 2)
      (valuation F).valuationSubring.subtype).range : Set (GL (Fin 2) F)) :=
    HeckeRing.GLn.isOpen_integralGL_integer F (Fin 2)
  have hcomp : CompactSpace (GeneralLinearGroup.map (n := Fin 2)
      (valuation F).valuationSubring.subtype).range :=
    HeckeRing.GLn.compactSpace_integralGL_integer F (Fin 2)
  have : CompactSpace (H ⧸ (Subgroup.center (GL (Fin 2) F)).subgroupOf H) := by
    subst hH
    exact Subgroup.compactSpace_quotient_subgroupOf_sup _ _
  have := isSmooth_of_residue hσ
  exact .compactInduction_of_intertwiningSet_subset (Subgroup.isOpen_mono hO hopen)
    hU (intertwiningSet_subset_of_residue _ hZ hO hσ hτ)

end LocalField

end Representation
