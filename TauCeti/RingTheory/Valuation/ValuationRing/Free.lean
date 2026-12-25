/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.PseudoCoherent.RegularSequence
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.Algebra.Regular.SMul
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Coherent.Bezout
import TauCeti.RingTheory.Flat.TorsionFree

/-!
# Finite torsion-free modules over valuation rings

Over a valuation ring, finitely generated torsion-free modules are free
(`Module.free_of_finite_of_isTorsionFree_of_valuationRing`), as are finitely generated submodules
of torsion-free modules (`Submodule.free_of_fg_of_valuationRing`). These results are useful
for studying Fitting ideals over valuation rings. Consequently the torsion submodule of a finitely
generated module is a direct summand, hence finitely generated
(`Submodule.finite_torsion_of_valuationRing`).
More generally, the kernel of a linear map from a finitely generated module to a torsion-free
module is a direct summand (`LinearMap.isComplemented_ker_of_valuationRing`).
In a torsion-free module, the intersection of two finitely generated submodules `S` and `T` is
finitely generated (`Submodule.FG.inf_of_valuationRing`), and `S ⧸ (S ⊓ T)` is finitely presented
(`Submodule.finitePresentation_quotient_comap_subtype_of_valuationRing`).

These results are also used over a ring `A` with a quotient `A ⧸ I` that is a valuation ring. A
finite `A`-module killed by `I` on which the elements outside `I` act injectively is free over
`A ⧸ I` (`Module.free_quotient_tensorProduct_of_valuationRing`). If `I = (x)` for a nonzerodivisor
`x`, it follows that a submodule `N` of a finite projective `A`-module `M` is finite projective when
`M ⧸ N` is of this kind (`Submodule.finite_projective_of_valuationRing_quotient`).
-/

public section

variable {R M : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
  [AddCommMonoid M] [Module R M]

/-- A finitely generated torsion-free module over a valuation ring is free
(Stacks, Tags 0539 and 00NZ). -/
instance (priority := 100) Module.free_of_finite_of_isTorsionFree_of_valuationRing
    [Module.Finite R M] [Module.IsTorsionFree R M] : Module.Free R M := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  exact Module.free_of_flat_of_isLocalRing

/-- A finitely generated submodule of a torsion-free module over a valuation ring is free.
In particular, the ambient module can be free of any rank (cf. Stacks, Tag 0ASU). -/
theorem Submodule.free_of_fg_of_valuationRing [Module.IsTorsionFree R M] {S : Submodule R M}
    (hS : S.FG) : Module.Free R S := by
  have : Module.Finite R S := Module.Finite.of_fg hS
  infer_instance

example [Module.Free R M] (S : Submodule R M) (hS : S.FG) : Module.Free R S :=
  Submodule.free_of_fg_of_valuationRing hS

open TensorProduct in
/-- **Modules that are torsion-free over a residual valuation ring.** Let `I` be an ideal of a
commutative ring `A` such that `A ⧸ I` is a valuation ring, and let `N` be a finite `A`-module
killed by `I` on which every element of `A` outside `I` acts injectively. Then `N`, in the form of
`(A ⧸ I) ⊗[A] N`, is free over `A ⧸ I`. -/
theorem Module.free_quotient_tensorProduct_of_valuationRing {A N : Type*} [CommRing A]
    [AddCommGroup N] [Module A N] [Module.Finite A N] {I : Ideal A} [IsDomain (A ⧸ I)]
    [ValuationRing (A ⧸ I)] (hI : I ≤ Module.annihilator A N)
    (h : ∀ s ∉ I, ∀ y : N, s • y = 0 → y = 0) : Module.Free (A ⧸ I) ((A ⧸ I) ⊗[A] N) := by
  have hbij := TensorProduct.mk_one_bijective_of_ker_le_annihilator (M := N)
    (S := A ⧸ I) Ideal.Quotient.mk_surjective (by simpa using hI)
  have : Module.IsTorsionFree (A ⧸ I) ((A ⧸ I) ⊗[A] N) := by
    refine .of_smul_eq_zero fun s z hsz ↦ or_iff_not_imp_left.mpr fun hs ↦ ?_
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨y, rfl⟩ := hbij.2 z
    rw [h s (hs ∘ Ideal.Quotient.eq_zero_iff_mem.mpr) y (hbij.1 ?_), map_zero]
    rw [map_smul, map_zero, ← hsz, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
  infer_instance

open TensorProduct in
/-- **Submodules with torsion-free quotient over a residual valuation ring.** Let `M` be a finite
projective module over a commutative ring `A`, and let `x` be a nonzerodivisor of `A` such that
`A ⧸ (x)` is a valuation ring. A submodule `N` of `M` containing `x M`, and containing `y` as soon
as it contains `s • y` for some `s ∉ (x)`, is finite projective over `A`: the quotient `M ⧸ N` is
finite free over `A ⧸ (x)`. -/
theorem Submodule.finite_projective_of_valuationRing_quotient {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M] {x : A}
    (hx : x ∈ nonZeroDivisors A) [IsDomain (A ⧸ Ideal.span {x})]
    [ValuationRing (A ⧸ Ideal.span {x})] {N : Submodule A M} (hxN : ∀ y, x • y ∈ N)
    (hN : ∀ s ∉ Ideal.span {x}, ∀ y, s • y ∈ N → y ∈ N) :
    Module.Finite A N ∧ Module.Projective A N := by
  have hx0 (q : M ⧸ N) : x • q = 0 := by
    obtain ⟨y, rfl⟩ := N.mkQ_surjective q
    exact (Submodule.Quotient.mk_eq_zero N).mpr (hxN y)
  have := Module.free_quotient_tensorProduct_of_valuationRing (N := M ⧸ N)
    ((Ideal.span_singleton_le_iff_mem _).mpr (Module.mem_annihilator.mpr hx0)) fun s hs q hq ↦ by
      obtain ⟨y, rfl⟩ := N.mkQ_surjective q
      exact (Submodule.Quotient.mk_eq_zero N).mpr
        (hN s hs y ((Submodule.Quotient.mk_eq_zero N).mp hq))
  -- `M ⧸ N` is free over `A ⧸ (x)`, so it is `1`-fpd over `A` and `N` is `0`-fpd.
  have hfpd : TauCeti.Module.IsFPD A ((A ⧸ Ideal.span {x}) ⊗[A] (M ⧸ N)) (0 + 1) :=
    .trans .of_projective (TauCeti.Module.isFPD_quotient_span_singleton
      ((TauCeti.isSMulRegular_iff_mem_nonZeroDivisors x).mpr hx))
  have hbot : Ideal.span {x} • (⊤ : Submodule A (M ⧸ N)) = ⊥ := by
    rw [Submodule.ideal_span_singleton_smul, Submodule.eq_bot_iff]
    rintro _ ⟨q, -, rfl⟩
    exact hx0 q
  rw [← TauCeti.Module.IsFPD.zero_iff, ← N.ker_mkQ]
  exact (TauCeti.Module.IsFPD.succ_iff_ker N.mkQ_surjective).mp <| hfpd.of_equiv <|
    TensorProduct.quotTensorEquivQuotSMul _ _ ≪≫ₗ Submodule.quotEquivOfEqBot _ hbot

/-- Over a valuation ring, the kernel of a linear map from a finitely generated module to a
torsion-free module is a direct summand: the range is finitely generated and torsion-free, hence
free. -/
theorem LinearMap.isComplemented_ker_of_valuationRing {N P : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [AddCommGroup P] [Module R P] [Module.IsTorsionFree R P]
    (f : N →ₗ[R] P) : IsComplemented (LinearMap.ker f) := by
  have : Module.Free R (LinearMap.range f) :=
    Submodule.free_of_fg_of_valuationRing (LinearMap.range_eq_map f ▸ Module.Finite.fg_top.map f)
  simpa using isComplemented_ker_of_surjective f.rangeRestrict f.surjective_rangeRestrict

/-- Over a valuation ring, the torsion submodule of a finitely generated module is finitely
generated: the quotient by it is finitely generated and torsion-free, hence free, so the torsion
submodule is a direct summand. -/
instance Submodule.finite_torsion_of_valuationRing {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] : Module.Finite R (Submodule.torsion R N) := by
  let T := Submodule.torsion R N
  -- A section `s` of `N → N ⧸ T` gives the projection `y ↦ y - s (T.mkQ y)` of `N` onto `T`.
  obtain ⟨s, hs⟩ := Module.projective_lifting_property T.mkQ LinearMap.id T.mkQ_surjective
  let q : N →ₗ[R] T := (LinearMap.id - s ∘ₗ T.mkQ).codRestrict T fun y ↦ by
    rw [← Submodule.Quotient.mk_eq_zero]
    simpa [sub_eq_zero] using (LinearMap.congr_fun hs (T.mkQ y)).symm
  exact .of_surjective q fun t ↦ ⟨t, Subtype.ext <| by
    simp [q, (Submodule.Quotient.mk_eq_zero T).mpr t.property]⟩

/-- Over a valuation ring, the intersection of two finitely generated submodules `S` and `T` of a
torsion-free module is finitely generated. -/
theorem Submodule.FG.inf_of_valuationRing {N : Type*} [AddCommGroup N] [Module R N]
    [Module.IsTorsionFree R N] {S T : Submodule R N} (hS : S.FG) (hT : T.FG) : (S ⊓ T).FG := by
  -- `S ⊔ T` is finitely generated and free, hence finitely presented, hence coherent over the
  -- coherent ring `R`; so the intersection of its finitely generated submodules `S` and `T` is
  -- finitely generated.
  have : Module.Free R ↥(S ⊔ T) := free_of_fg_of_valuationRing (hS.sup hT)
  have : Module.Finite R ↥(S ⊔ T) := .of_fg (hS.sup hT)
  have := Module.finitePresentation_of_projective R ↥(S ⊔ T)
  have : Module.IsCoherent R ↥(S ⊔ T) := TauCeti.IsCoherentRing.isCoherent_of_finitePresentation
  have hS' : (S.comap (S ⊔ T).subtype).FG :=
    fg_comap_subtype_iff.2 <| by rwa [inf_eq_right.2 le_sup_left]
  have hT' : (T.comap (S ⊔ T).subtype).FG :=
    fg_comap_subtype_iff.2 <| by rwa [inf_eq_right.2 le_sup_right]
  have := Module.IsCoherent.of_fg_submodule hS'
  have := Module.IsCoherent.of_fg_submodule hT'
  have h := (isCoherent_iff_fg (K := S.comap (S ⊔ T).subtype ⊓ T.comap (S ⊔ T).subtype)).1
    inferInstance
  rw [← comap_inf] at h
  rwa [fg_comap_subtype_iff, inf_eq_right.2 (le_trans inf_le_left le_sup_left)] at h

/-- Over a valuation ring, for finitely generated submodules `S` and `T` of a torsion-free module,
the quotient `S ⧸ (S ⊓ T)` is finitely presented. -/
theorem Submodule.finitePresentation_quotient_comap_subtype_of_valuationRing {N : Type*}
    [AddCommGroup N] [Module R N] [Module.IsTorsionFree R N] {S T : Submodule R N} (hS : S.FG)
    (hT : T.FG) : Module.FinitePresentation R (S ⧸ T.comap S.subtype) := by
  -- `S` is finitely generated and free, hence coherent over the coherent ring `R`, and so is its
  -- quotient by the finitely generated submodule `S ⊓ T`.
  have : Module.Free R S := free_of_fg_of_valuationRing hS
  have : Module.Finite R S := .of_fg hS
  have := Module.finitePresentation_of_projective R S
  have : Module.IsCoherent R S := TauCeti.IsCoherentRing.isCoherent_of_finitePresentation
  have : Module.Finite R (T.comap S.subtype) :=
    .of_fg <| fg_comap_subtype_iff.2 <| hS.inf_of_valuationRing hT
  infer_instance
