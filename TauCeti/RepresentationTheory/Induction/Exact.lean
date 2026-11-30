/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.RepresentationTheory.Induced
public import TauCeti.RepresentationTheory.Induction.Basic

import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.Coset.Defs

/-!
# Exactness of algebraic induction along injective homomorphisms

Given a commutative ring `k`, an injective homomorphism of groups `φ : G →* H`, and a
`k`-linear representation `ρ : Representation k G A`, the underlying `k`-module `IndV φ ρ` of
the induced representation `k[H] ⊗_{k[G]} A` decomposes as a direct sum of copies of `A` indexed
by the right coset space `Quotient (QuotientGroup.rightRel φ.range)`:
`Representation.indVEquivFinsupp`. This decomposition is natural in intertwining maps, turning
`Rep.indMap φ f` into `Finsupp.mapRange.linearMap f`.

Consequently, `Rep.indFunctor k φ` preserves exactness of short complexes, homology, finite
limits, finite colimits, monomorphisms, and epimorphisms, for every injective `φ : G →* H` and
arbitrary representation universes. Specializing to a subgroup `S : Subgroup G` gives typeclass
instances for `Rep.indFunctor k S.subtype`, and hence (via `Rep.indResAdjunction`) shows that
restriction `Rep.resFunctor S.subtype` preserves injective objects.

## Main definitions

* `Representation.indVEquivFinsupp`: for an injective `φ : G →* H`, a `k`-linear equivalence
  `IndV φ ρ ≃ₗ[k] (Quotient (QuotientGroup.rightRel φ.range) →₀ A)`.

## Main results

* `Rep.indFunctor_map_exact_of_injective`: `Rep.indFunctor k φ` preserves exactness of short
  complexes whenever `φ` is injective.
* `Rep.preservesHomology_indFunctor_of_injective`,
  `Rep.preservesFiniteLimits_indFunctor_of_injective`,
  `Rep.preservesFiniteColimits_indFunctor_of_injective`,
  `Rep.preservesMonomorphisms_indFunctor_of_injective`,
  `Rep.preservesEpimorphisms_indFunctor_of_injective`: exactness of `Rep.indFunctor k φ` for
  injective `φ`.
* Typeclass instances of the above for `Rep.indFunctor k S.subtype` for any `S : Subgroup G`, and
  `Rep.preservesInjectiveObjects_resFunctor_subtype` for restriction to `S`.
-/

public section

open CategoryTheory Limits
open scoped MonoidAlgebra

universe u v₁ v₂ w

namespace Representation

section EquivFinsupp

variable {k : Type u} {G : Type v₁} {H : Type v₂} [CommRing k] [Group G] [Group H]
  {φ : G →* H} {A : Type w} [AddCommGroup A] [Module k A]

private lemma quotient_out_mul_inv_mem_range (h : H) :
    (Quotient.out (Quotient.mk (QuotientGroup.rightRel φ.range) h)) * h⁻¹ ∈ φ.range :=
  QuotientGroup.rightRel_apply.1
    (Quotient.eq.mp (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel φ.range) h)).symm)

private noncomputable def rightCosetFactor (hφ : Function.Injective φ) (h : H) : G :=
  (MonoidHom.ofInjective hφ).symm ⟨_, quotient_out_mul_inv_mem_range h⟩

private lemma map_rightCosetFactor (hφ : Function.Injective φ) (h : H) :
    φ (rightCosetFactor hφ h) =
      Quotient.out (Quotient.mk (QuotientGroup.rightRel φ.range) h) * h⁻¹ :=
  congrArg Subtype.val ((MonoidHom.ofInjective hφ).apply_symm_apply _)

private lemma mk_rightRel_map_mul (g : G) (h : H) :
    Quotient.mk (QuotientGroup.rightRel φ.range) (φ g * h) =
      Quotient.mk (QuotientGroup.rightRel φ.range) h :=
  Quotient.sound (QuotientGroup.rightRel_apply.2 (by simp))

private lemma rightCosetFactor_map_mul (hφ : Function.Injective φ) (g : G) (h : H) :
    rightCosetFactor hφ (φ g * h) = rightCosetFactor hφ h * g⁻¹ := by
  apply hφ
  rw [map_mul, map_inv, map_rightCosetFactor, map_rightCosetFactor, mk_rightRel_map_mul,
    mul_inv_rev, mul_assoc]

private lemma rightCosetFactor_out (hφ : Function.Injective φ)
    (q : Quotient (QuotientGroup.rightRel φ.range)) :
    rightCosetFactor hφ q.out = 1 := by
  apply hφ
  rw [map_one, map_rightCosetFactor, Quotient.out_eq, mul_inv_cancel]

private noncomputable def indToFinsupp (hφ : Function.Injective φ) (ρ : Representation k G A) :
    IndV φ ρ →ₗ[k] (Quotient (QuotientGroup.rightRel φ.range) →₀ A) :=
  Coinvariants.lift _
    (TensorProduct.lift <|
      (Finsupp.lift _ _ _ fun h ↦
        Finsupp.lsingle (Quotient.mk (QuotientGroup.rightRel φ.range) h) ∘ₗ
          ρ (rightCosetFactor hφ h)) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
    fun g ↦ by
      ext h a
      simp only [LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply]
      simp [ofMulAction_single, mk_rightRel_map_mul, rightCosetFactor_map_mul, map_mul]

private lemma indToFinsupp_mk (hφ : Function.Injective φ) (ρ : Representation k G A)
    (h : H) (a : A) :
    indToFinsupp hφ ρ (IndV.mk φ ρ h a) =
      Finsupp.single (Quotient.mk (QuotientGroup.rightRel φ.range) h)
        (ρ (rightCosetFactor hφ h) a) := by
  simp [indToFinsupp]

private lemma indToFinsupp_mk_single (hφ : Function.Injective φ) (ρ : Representation k G A)
    (h : H) (c : k) (a : A) :
    indToFinsupp hφ ρ (Coinvariants.mk _ (MonoidAlgebra.single h c ⊗ₜ[k] a)) =
      Finsupp.single (Quotient.mk (QuotientGroup.rightRel φ.range) h)
        (c • ρ (rightCosetFactor hφ h) a) := by
  simp [indToFinsupp]

/-- **Free decomposition of algebraic induction along an injective homomorphism.** For an
injective group homomorphism `φ : G →* H`, the `k`-module underlying `IndV φ ρ` is linearly
equivalent to finitely supported functions from the right coset space of `φ.range` in `H` to
`A`. -/
noncomputable def indVEquivFinsupp (hφ : Function.Injective φ) (ρ : Representation k G A) :
    IndV φ ρ ≃ₗ[k] (Quotient (QuotientGroup.rightRel φ.range) →₀ A) where
  toFun := indToFinsupp hφ ρ
  invFun := Finsupp.lsum k fun q ↦ IndV.mk φ ρ q.out
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    induction x using Coinvariants.induction_on with | _ x =>
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add r s hr hs => simp only [TensorProduct.add_tmul, map_add, hr, hs]
      | single h c =>
        change (Finsupp.lsum k fun q ↦ IndV.mk φ ρ q.out)
          (indToFinsupp hφ ρ (Coinvariants.mk _ (MonoidAlgebra.single h c ⊗ₜ[k] a))) = _
        rw [indToFinsupp_mk_single, Finsupp.lsum_single]
        have hout : Quotient.out (Quotient.mk (QuotientGroup.rightRel φ.range) h) =
            φ (rightCosetFactor hφ h) * h := by
          rw [map_rightCosetFactor, inv_mul_cancel_right]
        have hmk : Coinvariants.mk (Representation.tprod ((leftRegular k H).comp φ) ρ)
            (MonoidAlgebra.single (R := k) (φ (rightCosetFactor hφ h) * h) 1 ⊗ₜ[k]
              ρ (rightCosetFactor hφ h) a) =
            Coinvariants.mk (Representation.tprod ((leftRegular k H).comp φ) ρ)
              (MonoidAlgebra.single (R := k) h 1 ⊗ₜ[k] a) := by
          simpa [ofMulAction_single] using
            Coinvariants.mk_self_apply (ρ := Representation.tprod ((leftRegular k H).comp φ) ρ)
              (rightCosetFactor hφ h) (MonoidAlgebra.single (R := k) h 1 ⊗ₜ[k] a)
        rw [map_smul, IndV.mk, LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
          hout, hmk, ← map_smul]
        simp [TensorProduct.smul_tmul', MonoidAlgebra.smul_single]
    | add x y hx hy => simp only [map_add, hx, hy]
  right_inv f := by
    induction f using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add f g hf hg => simp only [map_add, hf, hg]
    | single q a =>
      change indToFinsupp hφ ρ
        ((Finsupp.lsum k fun q ↦ IndV.mk φ ρ q.out) (Finsupp.single q a)) = Finsupp.single q a
      rw [Finsupp.lsum_single, indToFinsupp_mk, Quotient.out_eq, rightCosetFactor_out, map_one,
        one_apply_eq_self]

@[simp]
theorem indVEquivFinsupp_symm_single (hφ : Function.Injective φ) (ρ : Representation k G A)
    (q : Quotient (QuotientGroup.rightRel φ.range)) (a : A) :
    (indVEquivFinsupp hφ ρ).symm (Finsupp.single q a) = IndV.mk φ ρ q.out a := by
  simp [indVEquivFinsupp]

/-- `indVEquivFinsupp` intertwines `f.ind φ` with `Finsupp.mapRange.linearMap f`. -/
theorem indVEquivFinsupp_comp_ind (hφ : Function.Injective φ)
    {B : Type*} [AddCommGroup B] [Module k B]
    {ρ : Representation k G A} {σ : Representation k G B} (f : ρ.IntertwiningMap σ) :
    (indVEquivFinsupp hφ σ).toLinearMap ∘ₗ (f.ind φ).toLinearMap =
      Finsupp.mapRange.linearMap f.toLinearMap ∘ₗ (indVEquivFinsupp hφ ρ).toLinearMap := by
  refine IndV.hom_ext φ ρ fun h ↦ LinearMap.ext fun a ↦ ?_
  change indToFinsupp hφ σ (f.ind φ (IndV.mk φ ρ h a)) =
    Finsupp.mapRange f.toLinearMap (map_zero _) (indToFinsupp hφ ρ (IndV.mk φ ρ h a))
  rw [IntertwiningMap.ind_mk, indToFinsupp_mk, indToFinsupp_mk, Finsupp.mapRange_single]
  exact congrArg (Finsupp.single _) (LinearMap.congr_fun (f.isIntertwining' _) a).symm

/-- Pointwise form of `Representation.indVEquivFinsupp_comp_ind`. -/
@[simp]
theorem indVEquivFinsupp_ind_apply (hφ : Function.Injective φ)
    {B : Type*} [AddCommGroup B] [Module k B]
    {ρ : Representation k G A} {σ : Representation k G B} (f : ρ.IntertwiningMap σ)
    (x : IndV φ ρ) :
    indVEquivFinsupp hφ σ (f.ind φ x) =
      Finsupp.mapRange f (map_zero _) (indVEquivFinsupp hφ ρ x) :=
  LinearMap.congr_fun (indVEquivFinsupp_comp_ind hφ f) x

end EquivFinsupp

end Representation

namespace Rep

section Exact

variable {k : Type u} {G : Type v₁} {H : Type v₂} [CommRing k] [Group G] [Group H]
  (φ : G →* H)

private theorem indMap_hom_eq_ind {A B : Rep.{w} k G} (f : A ⟶ B) :
    (indMap φ f).hom = f.hom.ind φ := by
  refine Representation.IntertwiningMap.ext <| Representation.IndV.hom_ext φ A.ρ fun h ↦
    LinearMap.ext fun a ↦ ?_
  change (indMap φ f).hom (Representation.IndV.mk φ A.ρ h a) =
    f.hom.ind φ (Representation.IndV.mk φ A.ρ h a)
  rw [Representation.IntertwiningMap.ind_mk]
  simp [Representation.IndV.mk]

/-- Algebraic induction along an injective group homomorphism preserves exactness of short
complexes. -/
theorem indFunctor_map_exact_of_injective (hφ : Function.Injective φ)
    (S : ShortComplex (Rep.{w} k G)) (hS : S.Exact) :
    (S.map (indFunctor k φ)).Exact := by
  classical
  have hS' : Function.Exact S.f.hom.toLinearMap S.g.hom.toLinearMap :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (S.map (forget₂ (Rep.{w} k G) (ModuleCat.{w} k)))).1
      (hS.map (forget₂ (Rep.{w} k G) (ModuleCat.{w} k)))
  rw [← ShortComplex.exact_map_iff_of_faithful (S.map (indFunctor k φ))
    (forget₂ (Rep k H) (ModuleCat k)), ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  intro y
  have hfm : ConcreteCategory.hom
      ((S.map (indFunctor k φ)).map (forget₂ (Rep k H) (ModuleCat k))).f =
      (S.f.hom.ind φ).toLinearMap :=
    congrArg (fun m : Representation.IntertwiningMap _ _ ↦ m.toLinearMap) (indMap_hom_eq_ind φ S.f)
  have hgm : ConcreteCategory.hom
      ((S.map (indFunctor k φ)).map (forget₂ (Rep k H) (ModuleCat k))).g =
      (S.g.hom.ind φ).toLinearMap :=
    congrArg (fun m : Representation.IntertwiningMap _ _ ↦ m.toLinearMap) (indMap_hom_eq_ind φ S.g)
  rw [hfm, hgm]
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · let y' := Representation.indVEquivFinsupp hφ S.X₂.ρ y
    have hy' : Finsupp.mapRange S.g.hom (map_zero _) y' = 0 := by
      rw [← Representation.indVEquivFinsupp_ind_apply hφ S.g.hom y]
      exact (congrArg (Representation.indVEquivFinsupp hφ S.X₃.ρ) hy).trans (map_zero _)
    have hmem (q : Quotient (QuotientGroup.rightRel φ.range)) :
        ∃ a : S.X₁, S.f.hom a = y' q :=
      (hS' (y' q)).1 (by simpa using Finsupp.ext_iff.1 hy' q)
    let z' : Quotient (QuotientGroup.rightRel φ.range) →₀ S.X₁ :=
      Finsupp.onFinset y'.support
        (fun q ↦ if y' q = 0 then 0 else Classical.choose (hmem q))
        fun q hq ↦ by
          by_contra hq'
          simp [Finsupp.notMem_support_iff.1 hq'] at hq
    refine ⟨(Representation.indVEquivFinsupp hφ S.X₁.ρ).symm z', ?_⟩
    apply (Representation.indVEquivFinsupp hφ S.X₂.ρ).injective
    change Representation.indVEquivFinsupp hφ S.X₂.ρ
      (S.f.hom.ind φ ((Representation.indVEquivFinsupp hφ S.X₁.ρ).symm z')) = y'
    rw [Representation.indVEquivFinsupp_ind_apply, LinearEquiv.apply_symm_apply]
    ext q
    simp only [Finsupp.mapRange_apply, Finsupp.onFinset_apply, z']
    split_ifs with hq
    · simp [hq]
    · exact Classical.choose_spec (hmem q)
  · rw [← hx, ← indMap_hom_eq_ind, ← indMap_hom_eq_ind]
    have h0 := (S.map (indFunctor k φ)).zero
    simpa [hom_comp] using LinearMap.congr_fun
      (congrArg (fun m : ind φ S.X₁ ⟶ ind φ S.X₃ ↦ m.hom.toLinearMap) h0) x

/-- Algebraic induction along an injective group homomorphism preserves homology. -/
theorem preservesHomology_indFunctor_of_injective (hφ : Function.Injective φ) :
    (indFunctor.{w} k φ).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (indFunctor_map_exact_of_injective φ hφ)

/-- Algebraic induction along an injective group homomorphism preserves finite limits. -/
theorem preservesFiniteLimits_indFunctor_of_injective (hφ : Function.Injective φ) :
    PreservesFiniteLimits (indFunctor.{w} k φ) :=
  have : (indFunctor.{w} k φ).PreservesHomology :=
    preservesHomology_indFunctor_of_injective φ hφ
  Functor.preservesFiniteLimits_of_preservesHomology _

/-- Algebraic induction along an injective group homomorphism preserves finite colimits. -/
theorem preservesFiniteColimits_indFunctor_of_injective (hφ : Function.Injective φ) :
    PreservesFiniteColimits (indFunctor.{w} k φ) :=
  have : (indFunctor.{w} k φ).PreservesHomology :=
    preservesHomology_indFunctor_of_injective φ hφ
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- Algebraic induction along an injective group homomorphism preserves monomorphisms. -/
theorem preservesMonomorphisms_indFunctor_of_injective (hφ : Function.Injective φ) :
    (indFunctor.{w} k φ).PreservesMonomorphisms :=
  Functor.preservesMonomorphisms_of_map_exact _ (indFunctor_map_exact_of_injective φ hφ)

/-- Algebraic induction along an injective group homomorphism preserves epimorphisms. -/
theorem preservesEpimorphisms_indFunctor_of_injective (hφ : Function.Injective φ) :
    (indFunctor.{w} k φ).PreservesEpimorphisms :=
  Functor.preservesEpimorphisms_of_map_exact _ (indFunctor_map_exact_of_injective φ hφ)

end Exact

section Subgroup

variable {k : Type u} {G : Type v₁} [CommRing k] [Group G] (S : Subgroup G)

/-- Algebraic induction from a subgroup preserves homology. -/
instance preservesHomology_indFunctor_subtype :
    (indFunctor.{w} k S.subtype).PreservesHomology :=
  preservesHomology_indFunctor_of_injective S.subtype Subtype.coe_injective

/-- Algebraic induction from a subgroup preserves finite limits. -/
instance preservesFiniteLimits_indFunctor_subtype :
    PreservesFiniteLimits (indFunctor.{w} k S.subtype) :=
  preservesFiniteLimits_indFunctor_of_injective S.subtype Subtype.coe_injective

/-- Algebraic induction from a subgroup preserves finite colimits. -/
instance preservesFiniteColimits_indFunctor_subtype :
    PreservesFiniteColimits (indFunctor.{w} k S.subtype) :=
  preservesFiniteColimits_indFunctor_of_injective S.subtype Subtype.coe_injective

/-- Algebraic induction from a subgroup preserves monomorphisms. -/
instance preservesMonomorphisms_indFunctor_subtype :
    (indFunctor.{w} k S.subtype).PreservesMonomorphisms :=
  preservesMonomorphisms_indFunctor_of_injective S.subtype Subtype.coe_injective

/-- Algebraic induction from a subgroup preserves epimorphisms. -/
instance preservesEpimorphisms_indFunctor_subtype :
    (indFunctor.{w} k S.subtype).PreservesEpimorphisms :=
  preservesEpimorphisms_indFunctor_of_injective S.subtype Subtype.coe_injective

/-- Restriction to a subgroup preserves injective objects, as it is right adjoint to the exact
induction functor. -/
instance preservesInjectiveObjects_resFunctor_subtype :
    (resFunctor.{max w v₁ u} S.subtype :
      Rep.{max w v₁ u} k G ⥤ Rep.{max w v₁ u} k S).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (indResAdjunction.{w} k S.subtype)

end Subgroup

end Rep
