/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Dominant
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Degree
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Multiplicativity of the `U_t` operators at pro-`p` Iwahori level

Let `K` be a valued field with valuation subring `A` and let `I₁ ⊆ GL_m(K)` be the image of the
pro-`p` Iwahori subgroup `TauCeti.iwahoriOne m A`. A diagonal matrix `GeneralLinearGroup.diagonal t`
(`t : m → Kˣ`) is
*dominant* if its diagonal entries have weakly increasing multiplicative valuations along the index
order: `i ≤ j → A.valuation (t i) ≤ A.valuation (t j)`. These form the submonoid
`A.valuation.dominantDiagSubmonoid m ⊆ GL_m(K)`.

By `ValuationSubring.exists_map_iwahoriOne_split`, `I₁` splits uniformly along all pairs of
dominant diagonal matrices. For a smooth `R`-linear representation `ρ` of `GL_m(K)` on an
`R`-module `V` over any commutative ring `R` in which the pro-order of the compact subgroup `I₁` is
invertible, specializing `Representation.uOperatorHom` yields a monoid homomorphism
`A.valuation.dominantDiagSubmonoid m →* Module.End R (V^{I₁})` sending `t` to `U_t`, and in
particular `U_{diag t} (U_{diag t'} v) = U_{diag (t * t')} v` on `V^{I₁}`.

## Main results

* `Representation.iwahoriUOperatorHom`: the monoid homomorphism from
  `A.valuation.dominantDiagSubmonoid m` to `Module.End R (V^{I₁})` sending each dominant diagonal
  matrix to its pro-`p` Iwahori `U`-operator.
* `Representation.iwahoriUOperatorHom_apply`: identifies `ρ.iwahoriUOperatorHom hI t` with
  `ρ.invariantsUOperator _ hI t`.
* `Representation.coe_iwahoriUOperatorHom_apply`: identifies the coerced value of
  `ρ.iwahoriUOperatorHom hI t` on an invariant vector with `ρ.uOperator _ hI t`.
* `Representation.uOperator_comm_iwahori`: the pro-`p` Iwahori `U`-operators for dominant
  diagonal matrices commute on `I₁`-invariant vectors.
* `Representation.uOperator_diagGL_uOperator_diagGL_apply`:
  `U_{diag t} ∘ U_{diag t'} = U_{diag (t * t')}` on `I₁`-invariants for dominant `t`, `t'`.
* `Representation.doubleCosetOperator_diagGL_apply_eq_prod_relIndex_smul_uOperator`: for dominant
  `t`, the double coset operator `[I₁ t I₁]` is `deg(t) • U_t` on `I₁`-invariants, where
  `deg(t) = ∏_{i < j} [𝒪 : {x | v x ≤ v (t i / t j)}]` is the number of cosets `h I₁` in `I₁ t I₁`.
* `Representation.doubleCosetOperator_diagGL_doubleCosetOperator_diagGL_apply`: for dominant `s`,
  `t`, `[I₁ s I₁] ∘ [I₁ t I₁] = [I₁ (s * t) I₁]` on `I₁`-invariants, as the degrees multiply.
* `Representation.doubleCosetOperator_diagGL_ite_apply`: for a uniformizer `ϖ` and a
  downward-closed predicate `P : m → Prop`,
  `[I₁ t I₁] v = q ^ (card {i // P i} * card {i // ¬P i}) • U_t v` for `t i = if P i then ϖ else 1`.
* `Representation.doubleCosetOperator_diagGL_mulSingle_bot_apply`: specializing `P` to `(· = ⊥)`
  gives `[I₁ diag(ϖ, 1, …, 1) I₁] v = q ^ (card m - 1) • U_t v`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from `src/Lib/LocalGL/Iwahori/ParahoricStructure.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.compactMean_diagGL_compactMean_diagGL`; and, for the double coset operator, from
  `src/Lib/LocalGL/Iwahori/HeckeDegrees.lean`:
  `New.heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul` and `New.heckeCoset_mulSingle_zero_eq`.
* `Representation.doubleCosetOperator_diagGL_doubleCosetOperator_diagGL_apply` is adapted from the
  private lemma `New.heckeFun_iwahoriDoubleCoset_mul` in
  `src/Lib/GaloisRep/BaseChange/IwahoriEigenforms.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace Representation

variable {R K Γ₀ V : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V]
  {m : Type*} [Fintype m] [LinearOrder m]

/-- For a smooth `R`-linear representation `ρ` of `GL_m(K)` such that the pro-`p` Iwahori
subgroup `I₁` is compact with pro-order invertible in `R`, this is the monoid homomorphism from
dominant diagonal matrices (those `GeneralLinearGroup.diagonal t` with weakly increasing
multiplicative valuations
`i ≤ j → A.valuation (t i) ≤ A.valuation (t j)`) to `R`-linear endomorphisms of `V^{I₁}`, sending
`t` to `U_t`. -/
noncomputable def iwahoriUOperatorHom (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))) :
    (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →*
      Module.End R (invariants (ρ.comp
        ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :=
  ρ.uOperatorHom _ hI ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) (by
    intro _ hg₁ _ hg₂ c hc
    obtain ⟨t, ht, rfl⟩ :=
      ((Valued.v (R := K)).valuationSubring.valuation.mem_dominantDiagSubmonoid_iff).mp hg₁
    obtain ⟨t', ht', rfl⟩ :=
      ((Valued.v (R := K)).valuationSubring.valuation.mem_dominantDiagSubmonoid_iff).mp hg₂
    obtain ⟨a, b, hcab, ha, hb⟩ :=
      (Valued.v (R := K)).valuationSubring.exists_map_iwahoriOne_split hc
    exact ⟨a, b, hcab, ha t ht, hb t' ht'⟩)

/-- The endomorphism `ρ.iwahoriUOperatorHom hI t` on `V^{I₁}` equals `ρ.invariantsUOperator _ hI t`.
-/
@[simp]
theorem iwahoriUOperatorHom_apply (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (t : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) :
    ρ.iwahoriUOperatorHom hI t = ρ.invariantsUOperator _ hI t := by
  simp [iwahoriUOperatorHom]

/-- Coercing the value of `ρ.iwahoriUOperatorHom hI t` on an `I₁`-invariant vector back to `V`
gives the ambient operator `ρ.uOperator _ hI t` applied to the same vector. -/
theorem coe_iwahoriUOperatorHom_apply (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (t : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m)
    (v : invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    (ρ.iwahoriUOperatorHom hI t v : V) = ρ.uOperator _ hI t v := by
  simp only [iwahoriUOperatorHom_apply, coe_invariantsUOperator_apply]

/-- For a smooth `R`-linear representation `ρ` of `GL_m(K)` such that the pro-`p` Iwahori
subgroup `I₁` is compact with pro-order invertible in `R`, the pro-`p` Iwahori `U`-operators
for any two dominant diagonal matrices `s, t ∈ T⁺` commute on `I₁`-invariant vectors:
`U_s (U_t v) = U_t (U_s v)`. -/
theorem uOperator_comm_iwahori (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (s t : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m)
    {v : V} (hv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    ρ.uOperator _ hI s (ρ.uOperator _ hI t v) = ρ.uOperator _ hI t (ρ.uOperator _ hI s v) := by
  have hcomm : Commute (ρ.iwahoriUOperatorHom hI s) (ρ.iwahoriUOperatorHom hI t) :=
    Commute.map ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid_mul_comm s t)
      (ρ.iwahoriUOperatorHom hI)
  simpa only [mul_apply_eq_comp, coe_iwahoriUOperatorHom_apply] using
    congrArg (fun f ↦ (f ⟨v, hv⟩ : V)) hcomm.eq

/-- For a smooth `R`-linear representation `ρ` of `GL_m(K)` such that the pro-`p` Iwahori
subgroup `I₁` is compact with pro-order invertible in `R`, and dominant diagonal matrices `t`, `t'`
(those with weakly increasing multiplicative valuations along `m`), the pro-`p` Iwahori
`U`-operators multiply on `I₁`-invariants:
`U_{diag t} (U_{diag t'} v) = U_{diag (t * t')} v`. -/
theorem uOperator_diagGL_uOperator_diagGL_apply (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {t t' : m → Kˣ}
    (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K))
    (ht' : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t' i : K))
    {v : V} (hv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    ρ.uOperator _ hI (GeneralLinearGroup.diagonal t) (ρ.uOperator _ hI
        (GeneralLinearGroup.diagonal t') v) =
      ρ.uOperator _ hI (GeneralLinearGroup.diagonal (t * t')) v := by
  rw [map_mul GeneralLinearGroup.diagonal]
  exact ρ.uOperator_uOperator_apply _ hI (fun c hc ↦ by
    obtain ⟨a, b, hcab, ha, hb⟩ :=
      (Valued.v (R := K)).valuationSubring.exists_map_iwahoriOne_split hc
    exact ⟨a, b, hcab, ha t ht, hb t' ht'⟩) hv

open scoped Pointwise in
/-- **The double coset operator of a dominant diagonal matrix.** For a smooth `R`-linear
representation `ρ` of `GL_m(K)` such that the pro-`p` Iwahori subgroup `I₁` is compact with
pro-order invertible in `R`, and a diagonal `t` with weakly increasing valuations along `m`, the
double coset operator `[I₁ t I₁] v = ∑_{h I₁ ⊆ I₁ t I₁} ρ(h) v` on an `I₁`-invariant vector `v` is
`deg(t) • U_t v`, where the degree `deg(t) = ∏_{i < j} [𝒪 : {x | v x ≤ v (t i / t j)}]` is the
number of cosets `h I₁` in `I₁ t I₁`. -/
theorem doubleCosetOperator_diagGL_apply_eq_prod_relIndex_smul_uOperator
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {t : m → Kˣ}
    (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K))
    {v : V} (hv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    ρ.doubleCosetOperator ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))) (GeneralLinearGroup.diagonal t) v =
      (∏ p : {p : m × m // p.1 < p.2},
        ((Valued.v (R := K)).valuationSubring.valuation.leAddSubgroup
          ((Valued.v (R := K)).valuationSubring.valuation
            ((t p.val.1 : K) / t p.val.2))).relIndex
          (Valued.v (R := K)).valuationSubring.toSubring.toAddSubgroup) •
        ρ.uOperator _ hI (GeneralLinearGroup.diagonal t) v := by
  rw [ρ.doubleCosetOperator_apply_eq_relIndex_smul_uOperator _ hI
      (Subgroup.isOpen_conjAct_smul_subgroupOf _ TauCeti.isOpen_map_iwahoriOne _) hv,
    TauCeti.relIndex_toConjAct_diagGL_smul_map_iwahoriOne _ ht]

/-- **Composition of pro-`p` Iwahori double coset operators.** For a smooth `R`-linear
representation `ρ` of `GL_m(K)` such that the pro-`p` Iwahori subgroup `I₁` is compact with
pro-order invertible in `R`, and dominant diagonal matrices `s`, `t` (weakly increasing valuations
along `m`), `[I₁ s I₁] [I₁ t I₁] = [I₁ s t I₁]` on `I₁`-invariants: both sides are
`deg(s) deg(t) • U_{s t}`, and the degrees multiply
(`ValuationSubring.relIndex_leAddSubgroup_mul`). -/
theorem doubleCosetOperator_diagGL_doubleCosetOperator_diagGL_apply
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {s t : m → Kˣ}
    (hs : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (s i : K))
    (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K))
    {v : V} (hv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    ρ.doubleCosetOperator ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))) (GeneralLinearGroup.diagonal s)
      (ρ.doubleCosetOperator ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))) (GeneralLinearGroup.diagonal t) v) =
      ρ.doubleCosetOperator ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))) (GeneralLinearGroup.diagonal (s * t)) v := by
  have hst : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation ((s * t) i : K) :=
    fun i j hij ↦ by
      simp only [Pi.mul_apply, Units.val_mul, map_mul]
      exact mul_le_mul' (hs hij) (ht hij)
  rw [ρ.doubleCosetOperator_diagGL_apply_eq_prod_relIndex_smul_uOperator hI ht hv, map_nsmul,
    ρ.doubleCosetOperator_diagGL_apply_eq_prod_relIndex_smul_uOperator hI hs
      (ρ.uOperator_apply_mem_invariants _ hI _ _),
    ρ.uOperator_diagGL_uOperator_diagGL_apply hI hs ht hv, smul_smul,
    ρ.doubleCosetOperator_diagGL_apply_eq_prod_relIndex_smul_uOperator hI hst hv,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  -- Each factor is the index of a ball of radius `v (u i / u j) ≤ 1`, which is multiplicative.
  have hle (u : m → Kˣ) (hu : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation
      (u i : K)) :
      (Valued.v (R := K)).valuationSubring.valuation ((u p.val.1 : K) / u p.val.2) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero _).2 (Units.ne_zero _)))]
    exact hu p.property.le
  rw [Pi.mul_apply, Pi.mul_apply, Units.val_mul, Units.val_mul, mul_div_mul_comm,
    ValuationSubring.relIndex_leAddSubgroup_mul _ (hle s hs) (hle t ht)
      (div_ne_zero (Units.ne_zero _) (Units.ne_zero _)), mul_comm]

section Uniformizer

variable (ρ : Representation R (GL m K) V) [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  (hI : TauCeti.HasUnitProOrder R
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))))
  {ϖ : Kˣ} (hϖ_lt : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
  (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
    (Valued.v (R := K)).valuationSubring.valuation x ≤
      (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
  {v : V} (hv : v ∈ invariants (ρ.comp
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype))
include hϖ_lt hϖ_max hv

/-- On `I₁`-invariants, the double-coset operator of `t i = if P i then ϖ else 1` (`P`
downward-closed, `ϖ` a uniformizer of `𝒪`) equals `q ^ (card {i // P i} * card {i // ¬P i}) • U_t`.
-/
theorem doubleCosetOperator_diagGL_ite_apply (P : m → Prop) [DecidablePred P]
    (hP : ∀ ⦃a b : m⦄, a ≤ b → P b → P a) :
    ρ.doubleCosetOperator ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
        (GeneralLinearGroup.diagonal fun i : m ↦ if P i then ϖ else 1) v =
      (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) ^
        (Fintype.card {i : m // P i} * Fintype.card {i : m // ¬P i})) •
        ρ.uOperator _ hI (GeneralLinearGroup.diagonal fun i : m ↦ if P i then ϖ else 1) v := by
  rw [ρ.doubleCosetOperator_apply_eq_relIndex_smul_uOperator _ hI
      (Subgroup.isOpen_conjAct_smul_subgroupOf _ TauCeti.isOpen_map_iwahoriOne _) hv,
    ValuationSubring.relIndex_toConjAct_diagGL_ite_smul_map_iwahoriOne _ hϖ_lt hϖ_max P hP]

/-- On `I₁`-invariants (`[OrderBot m]`), the double-coset operator of
`GeneralLinearGroup.diagonal (Pi.mulSingle ⊥ ϖ)`
(`ϖ` a uniformizer of `𝒪`) equals
`q ^ (Fintype.card m - 1) • U_{GeneralLinearGroup.diagonal (Pi.mulSingle ⊥ ϖ)}`. -/
theorem doubleCosetOperator_diagGL_mulSingle_bot_apply [OrderBot m] :
    ρ.doubleCosetOperator ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
        (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) v =
      (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) ^
        (Fintype.card m - 1)) •
        ρ.uOperator _ hI (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) v := by
  rw [ρ.doubleCosetOperator_apply_eq_relIndex_smul_uOperator _ hI
      (Subgroup.isOpen_conjAct_smul_subgroupOf _ TauCeti.isOpen_map_iwahoriOne _) hv,
    ValuationSubring.relIndex_toConjAct_diagGL_mulSingle_bot_smul_map_iwahoriOne _ hϖ_lt hϖ_max]

end Uniformizer

end Representation
