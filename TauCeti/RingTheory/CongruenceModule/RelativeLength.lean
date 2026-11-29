/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.Algebra.Algebra.Subalgebra.Pi
public import TauCeti.RingTheory.CongruenceModule.Basic
import Mathlib.RingTheory.KrullDimension.PID
import TauCeti.RingTheory.Length.Endomorphism

/-!
# Length of a relative congruence module

Let `A` be a subalgebra of a finite product `X → O` of a principal ideal domain, and let `Z` be a
finite set of points each of which `A` separates from every other point. For a lattice `M` with
an action of `A`, the relative congruence quotient `M ⧸ A.relCongruenceSubmodule M Z` has length
bounded by the sum over `π ∈ Z` of the colengths of the relative congruence ideals
`A.relCongruenceIdeal Z π`, weighted by the ranks of the corresponding eigenspaces. The proof
filters the quotient by successively imposing vanishing at each point of `Z`.

## Main definitions

* `Subalgebra.relCongruenceIdeal`: the values at a point of the elements of `A` vanishing off `Z`.
* `Subalgebra.relCongruenceSubmodule`: the sum of the torsion submodules of the elements of `A`
  vanishing on `Z` and of those vanishing off `Z`.

## Main results

* `Subalgebra.relCongruenceIdeal_singleton`: for a point separated from every other point, the
  singleton relative congruence ideal is `AlgHom.congruenceIdeal` of evaluation at that point.
* `Subalgebra.mem_relCongruenceSubmodule`, `Subalgebra.relCongruenceSubmodule_compl`: membership
  in, and complement symmetry of, the relative congruence submodule.
* `Subalgebra.smul_mem_torsionBySet_supportIdeal_compl`: an element vanishing off `Z` sends `M`
  into the torsion of the elements vanishing on `Z`.
* `Subalgebra.mem_torsionBySet_supportIdeal_insert_iff`: adding a point `x` to the support
  imposes the kernel condition of an element of `A` supported at `x`.
* `Subalgebra.length_quot_annihilators_le_sum_rank_mul_relCongruence`: the length bound.

## References

This bound specializes `GlobalTheory.EtaFromCut.congMod_le_of_family` from Levent Alpöge's
Riemann hypothesis formalization. The relative congruence ideal and the coordinate step follow
`Formalism.BasicNotions.ccIdeal`, `Formalism.BasicNotions.ccAt`, and
`GlobalTheory.CutFam.perPoint` there.
-/

public section

open scoped BigOperators
open Submodule TauCeti

namespace Subalgebra

variable {O X : Type*} [CommRing O] {A : Subalgebra O (X → O)}

private def evalAt (A : Subalgebra O (X → O)) (x : X) : A →ₐ[O] O :=
  (Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val

@[simp]
private theorem evalAt_apply (x : X) (f : A) : evalAt A x f = (f : X → O) x :=
  rfl

/-- The relative congruence ideal of `A` at `x` along `Z`: the values at `x` of the elements of
`A` vanishing off `Z`. -/
def relCongruenceIdeal (A : Subalgebra O (X → O)) (Z : Set X) (x : X) : Ideal O :=
  (A.supportIdeal Z).map ((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val)

theorem relCongruenceIdeal_def (Z : Set X) (x : X) :
    A.relCongruenceIdeal Z x =
      (A.supportIdeal Z).map ((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val) := by
  rw [relCongruenceIdeal]

private theorem relCongruenceIdeal_eq_map (Z : Set X) (x : X) :
    A.relCongruenceIdeal Z x = (A.supportIdeal Z).map (evalAt A x) :=
  relCongruenceIdeal_def Z x

theorem mem_relCongruenceIdeal {Z : Set X} {x : X} {a : O} :
    a ∈ A.relCongruenceIdeal Z x ↔ ∃ f ∈ A.supportIdeal Z, (f : X → O) x = a := by
  rw [relCongruenceIdeal_eq_map,
    Ideal.mem_map_iff_of_surjective _ (evalAt A x).augmentation_surjective]
  simp only [evalAt_apply]

theorem relCongruenceIdeal_mono {Z Z' : Set X} (h : Z ⊆ Z') (x : X) :
    A.relCongruenceIdeal Z x ≤ A.relCongruenceIdeal Z' x := by
  rw [relCongruenceIdeal_def, relCongruenceIdeal_def]
  exact Ideal.map_mono (supportIdeal_mono h)

theorem relCongruenceIdeal_ne_bot {Z : Set X} {x : X} {f : A} (hf : f ∈ A.supportIdeal Z)
    (hfx : (f : X → O) x ≠ 0) : A.relCongruenceIdeal Z x ≠ ⊥ := by
  intro h
  have hmem : (f : X → O) x ∈ A.relCongruenceIdeal Z x := mem_relCongruenceIdeal.mpr ⟨f, hf, rfl⟩
  rw [h, Ideal.mem_bot] at hmem
  exact hfx hmem

/-- If `A` separates `x` from every other point of `X`, the elements of `A` vanishing off `x` are
exactly the annihilator of the kernel of evaluation at `x`. -/
theorem supportIdeal_singleton_eq_annihilator [IsDomain O] {x : X}
    (h : ∀ y ≠ x, ∃ f ∈ A, f x ≠ f y) :
    A.supportIdeal {x} =
      (RingHom.ker ((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val)).annihilator := by
  ext a
  rw [mem_supportIdeal, Submodule.mem_annihilator]
  constructor
  · intro ha b hb
    have hbx : (b : X → O) x = 0 := by simpa using hb
    rw [smul_eq_mul]
    apply Subtype.ext
    funext y
    rw [Subalgebra.coe_mul, Pi.mul_apply, Subalgebra.coe_zero, Pi.zero_apply]
    by_cases hy : y = x
    · rw [hy, hbx, mul_zero]
    · rw [ha y (Set.mem_singleton_iff.not.mpr hy), zero_mul]
  · intro ha y hy
    obtain ⟨f, hf, hxy⟩ := h y (Set.mem_singleton_iff.not.mp hy)
    let c : A := ⟨f, hf⟩ - algebraMap O A (f x)
    have hc : c ∈ RingHom.ker ((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val) := by
      simp [c]
    have hy' := congrFun (congrArg Subtype.val (ha c hc)) y
    simp only [c, smul_eq_mul, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap,
      Pi.mul_apply, Pi.sub_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Subalgebra.coe_zero, Pi.zero_apply] at hy'
    exact (mul_eq_zero.mp hy').resolve_right (sub_ne_zero.mpr (Ne.symm hxy))

/-- For the singleton cut at a point separated from every other point, the relative congruence
ideal is the congruence ideal of evaluation at that point. -/
theorem relCongruenceIdeal_singleton [IsDomain O] {x : X} (h : ∀ y ≠ x, ∃ f ∈ A, f x ≠ f y) :
    A.relCongruenceIdeal {x} x =
      ((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val).congruenceIdeal := by
  ext a
  rw [mem_relCongruenceIdeal, AlgHom.mem_congruenceIdeal, supportIdeal_singleton_eq_annihilator h]
  simp only [Submodule.mem_annihilator, smul_eq_mul, mul_comm, AlgHom.comp_apply,
    Pi.evalAlgHom_apply, Subalgebra.coe_val]

variable {M : Type*} [AddCommGroup M] [Module A M]

/-- An element of `A` vanishing off `Z` sends `M` into the torsion of the elements vanishing
on `Z`. -/
theorem smul_mem_torsionBySet_supportIdeal_compl {Z : Set X} {g : A}
    (hg : g ∈ A.supportIdeal Z) (m : M) : g • m ∈ torsionBySet A M (A.supportIdeal Zᶜ) := by
  apply (mem_torsionBySet_iff _ _).mpr
  rintro ⟨k, hk⟩
  rw [← mul_smul]
  have hz : k * g = 0 := by
    apply Subtype.ext
    funext y
    rw [Subalgebra.coe_mul, Pi.mul_apply, Subalgebra.coe_zero, Pi.zero_apply]
    by_cases hy : y ∈ Z
    · rw [mem_supportIdeal.mp (SetLike.mem_coe.mp hk) y (Set.notMem_compl_iff.mpr hy), zero_mul]
    · rw [mem_supportIdeal.mp hg y hy, mul_zero]
  rw [hz, zero_smul]

variable [Module O M] [IsScalarTower O A M]

/-- The relative congruence submodule of `M` along `Z`: the sum of the torsion submodules of the
elements of `A` vanishing on `Z` and of those vanishing off `Z`, as an `O`-submodule. -/
def relCongruenceSubmodule (A : Subalgebra O (X → O)) (M : Type*) [AddCommGroup M] [Module A M]
    [Module O M] [IsScalarTower O A M] (Z : Set X) : Submodule O M :=
  (torsionBySet A M (A.supportIdeal Zᶜ) ⊔ torsionBySet A M (A.supportIdeal Z)).restrictScalars O

theorem relCongruenceSubmodule_eq_sup (Z : Set X) :
    A.relCongruenceSubmodule M Z =
      (torsionBySet A M (A.supportIdeal Zᶜ)).restrictScalars O ⊔
        (torsionBySet A M (A.supportIdeal Z)).restrictScalars O := by
  rw [relCongruenceSubmodule, restrictScalars_sup]

theorem mem_relCongruenceSubmodule {Z : Set X} {m : M} :
    m ∈ A.relCongruenceSubmodule M Z ↔ ∃ y ∈ torsionBySet A M (A.supportIdeal Zᶜ),
      ∃ z ∈ torsionBySet A M (A.supportIdeal Z), y + z = m := by
  rw [relCongruenceSubmodule_eq_sup, Submodule.mem_sup]
  simp only [Submodule.restrictScalars_mem]

@[simp]
theorem relCongruenceSubmodule_compl (Z : Set X) :
    A.relCongruenceSubmodule M Zᶜ = A.relCongruenceSubmodule M Z := by
  rw [relCongruenceSubmodule_eq_sup, relCongruenceSubmodule_eq_sup, compl_compl, sup_comm]

private theorem smul_smul_eq_of_support_subset_singleton {x : X} {b : A}
    (hb : ∀ y ≠ x, (b : X → O) y = 0) (g : A) (m : M) : b • g • m = (g : X → O) x • b • m := by
  rw [smul_smul, A.mul_eq_smul_of_support_subset_singleton hb, smul_assoc]

/-- If `b ∈ A` vanishes off `x` and its value at `x` acts injectively, then an element of the
torsion of the elements vanishing off `S` lies in the torsion of the elements vanishing off
`insert x S` exactly when `b` kills it. -/
theorem mem_torsionBySet_supportIdeal_insert_iff
    {S : Set X} {x : X} {b : A} (hb : ∀ y ≠ x, (b : X → O) y = 0)
    (hbx : IsSMulRegular M ((b : X → O) x))
    {m : M} (hm : m ∈ torsionBySet A M (A.supportIdeal S)) :
    m ∈ torsionBySet A M (A.supportIdeal (insert x S)) ↔ b • m = 0 := by
  rw [mem_torsionBySet_iff] at hm ⊢
  have hbS : b ∈ A.supportIdeal (insert x S) :=
    mem_supportIdeal.mpr fun y hy ↦ hb y fun he ↦ hy (Set.mem_insert_iff.mpr (Or.inl he))
  refine ⟨fun h ↦ h ⟨b, SetLike.mem_coe.mpr hbS⟩, fun hbm ↦ ?_⟩
  rintro ⟨g, hg⟩
  let d : A := (b : X → O) x • g - (g : X → O) x • b
  have hd : d ∈ A.supportIdeal S := by
    apply mem_supportIdeal.mpr
    intro y hy
    simp only [d, Subalgebra.coe_sub, Subalgebra.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases hyx : y = x
    · subst y
      rw [mul_comm ((b : X → O) x), sub_self]
    · rw [hb y hyx, mem_supportIdeal.mp (SetLike.mem_coe.mp hg) y (by simp [hyx, hy]),
        mul_zero, mul_zero, sub_self]
  have h := hm ⟨d, SetLike.mem_coe.mpr hd⟩
  simp only [d] at h
  rw [sub_smul, smul_assoc, smul_assoc, hbm, smul_zero, sub_zero] at h
  exact hbx (h.trans (smul_zero _).symm)

private theorem smul_mem_torsionBySet_eval_eq_zero {x : X} {b : A}
    (hb : ∀ y ≠ x, (b : X → O) y = 0) (m : M) :
    b • m ∈ torsionBySet A M {f : A | (f : X → O) x = 0} := by
  rw [mem_torsionBySet_iff]
  intro k
  have hk : (k : X → O) x = 0 := k.property
  rw [← mul_smul, mul_comm, mul_smul, smul_smul_eq_of_support_subset_singleton hb, hk, zero_smul]

private theorem smul_sub_smul_mem_torsionBySet_insert {S : Set X} {x : X} {m : M}
    (hm : m ∈ torsionBySet A M (A.supportIdeal S)) (g : A) :
    (g : X → O) x • m - g • m ∈ torsionBySet A M (A.supportIdeal (insert x S)) := by
  rw [mem_torsionBySet_iff] at hm ⊢
  rintro ⟨k, hk⟩
  have hd : k * (algebraMap O A ((g : X → O) x) - g) ∈ A.supportIdeal S := by
    apply mem_supportIdeal.mpr
    intro y hy
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap, Pi.mul_apply,
      Pi.sub_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hyx : y = x
    · rw [hyx, sub_self, mul_zero]
    · rw [mem_supportIdeal.mp (SetLike.mem_coe.mp hk) y (by simp [hyx, hy]), zero_mul]
  have h := hm ⟨_, SetLike.mem_coe.mpr hd⟩
  rw [mul_smul, sub_smul, algebraMap_smul] at h
  exact h

variable [IsDomain O] [IsPrincipalIdealRing O] [Module.Finite O M]
  [Module.IsTorsionFree O M]

private theorem length_coordinate_step {Z S : Set X} {x : X}
    {b : A} (hb : ∀ y ≠ x, (b : X → O) y = 0) (hbx : (b : X → O) x ≠ 0)
    (P : Submodule O M) (hP : (torsionBySet A M (A.supportIdeal Zᶜ)).restrictScalars O ≤ P) :
    Module.length O ((torsionBySet A M (A.supportIdeal S)).restrictScalars O |>.map P.mkQ) ≤
      Module.length O ((torsionBySet A M (A.supportIdeal (insert x S))).restrictScalars O
        |>.map P.mkQ) +
      (Module.finrank O ((torsionBySet A M {f : A | (f : X → O) x = 0}).restrictScalars O) : ℕ∞) *
        Module.length O (O ⧸ A.relCongruenceIdeal Z x) := by
  rw [relCongruenceIdeal_eq_map]
  set N := (torsionBySet A M (A.supportIdeal S)).restrictScalars O
  set N' := (torsionBySet A M (A.supportIdeal (insert x S))).restrictScalars O with hN'
  set E := (torsionBySet A M {f : A | (f : X → O) x = 0}).restrictScalars O with hE
  set I := (A.supportIdeal Z).map (evalAt A x)
  have hN : N' ≤ N := restrictScalars_mono O <| torsionBySet_le_torsionBySet_of_subset <|
    SetLike.coe_subset_coe.mpr (supportIdeal_mono (Set.subset_insert x S))
  rw [length_map_mkQ_eq_add_length_quotient P hN]
  apply add_le_add_right
  obtain ⟨g, hg, hga⟩ := (Ideal.mem_map_iff_of_surjective _ (evalAt A x).augmentation_surjective).mp
    (IsPrincipal.generator_mem I)
  rw [evalAt_apply] at hga
  -- Multiplication by the single-coordinate function detects the next filtration step.
  have hreg : IsSMulRegular M ((b : X → O) x) := IsSMulRegular.of_ne_zero hbx
  let f : N →ₗ[O] E := ((Algebra.lsmul O O M b).comp N.subtype).codRestrict E <| by
    intro n
    rw [hE, Submodule.restrictScalars_mem]
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, Algebra.lsmul_coe]
    exact smul_mem_torsionBySet_eval_eq_zero hb (n : M)
  have hf_apply (n : N) : (f n : M) = b • (n : M) := by
    simp only [f, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      Algebra.lsmul_coe]
  have hk : LinearMap.ker f ≤ N'.comap N.subtype := by
    intro n hn
    have hn' : (n : M) ∈ torsionBySet A M (A.supportIdeal S) :=
      (Submodule.restrictScalars_mem _ _ _).mp n.property
    rw [Submodule.mem_comap, Submodule.subtype_apply, hN', Submodule.restrictScalars_mem,
      mem_torsionBySet_supportIdeal_insert_iff hb hreg hn', ← hf_apply, LinearMap.mem_ker.mp hn,
      ZeroMemClass.coe_zero]
  set K := (N' ⊔ N ⊓ P).comap N.subtype with hK
  rw [← IsPrincipal.span_singleton_generator I, ← Ring.ord.eq_1]
  refine f.length_quotient_le_finrank_mul_ord_of_ker_le K (hk.trans (comap_mono le_sup_left))
    fun n ↦ ?_
  -- A lift of the ideal generator acts as a scalar modulo the next step and lands in P.
  have hn : (n : M) ∈ torsionBySet A M (A.supportIdeal S) :=
    (Submodule.restrictScalars_mem _ _ _).mp n.property
  have hgn : g • (n : M) ∈ N :=
    (Submodule.restrictScalars_mem _ _ _).mpr ((torsionBySet A M _).smul_mem g hn)
  have hgP : g • (n : M) ∈ P :=
    hP ((Submodule.restrictScalars_mem _ _ _).mpr
      (smul_mem_torsionBySet_supportIdeal_compl hg (n : M)))
  have hdiff : IsPrincipal.generator I • (n : M) - g • (n : M) ∈ N' := by
    rw [hN', Submodule.restrictScalars_mem, ← hga]
    exact smul_sub_smul_mem_torsionBySet_insert hn g
  rw [hK, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_smul_of_tower]
  exact mem_sup.mpr ⟨_, hdiff, g • (n : M), Submodule.mem_inf.mpr ⟨hgn, hgP⟩, sub_add_cancel _ _⟩

/-- For a finite torsion-free module over a PID with an action of a subalgebra of functions
separating each point of `Z` from every other point, the relative congruence quotient has length
at most the sum of the pointwise relative congruence lengths weighted by the ranks of the point
eigenspaces. -/
theorem length_quot_annihilators_le_sum_rank_mul_relCongruence
    {O : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    {X : Type*} [Finite X] (A : Subalgebra O (X → O))
    {M : Type*} [AddCommGroup M] [Module O M] [Module A M] [IsScalarTower O A M]
    [Module.Finite O M] [Module.IsTorsionFree O M]
    (Z : Finset X) (hsep : ∀ x ∈ Z, ∀ y ≠ x, ∃ f ∈ A, f x ≠ f y) :
    Module.length O (M ⧸ A.relCongruenceSubmodule M Z) ≤
      ∑ π ∈ Z,
        (Module.finrank O
            ((Submodule.torsionBySet A M {f : A | (f : X → O) π = 0}).restrictScalars O) : ℕ∞) *
          Module.length O (O ⧸ A.relCongruenceIdeal Z π) := by
  classical
  let T (S : Finset X) := (torsionBySet A M (A.supportIdeal S)).restrictScalars O
  set P := A.relCongruenceSubmodule M Z with hP_def
  let term (x : X) :=
    (Module.finrank O ((torsionBySet A M {f : A | (f : X → O) x = 0}).restrictScalars O) : ℕ∞) *
      Module.length O (O ⧸ A.relCongruenceIdeal Z x)
  have hP : (torsionBySet A M (A.supportIdeal (Z : Set X)ᶜ)).restrictScalars O ≤ P := by
    rw [hP_def, relCongruenceSubmodule_eq_sup]
    exact le_sup_left
  have h (S : Finset X) (hS : S ⊆ Z) :
      Module.length O ((T ∅).map P.mkQ) ≤ Module.length O ((T S).map P.mkQ) + ∑ x ∈ S, term x := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      have hxZ := hS (Finset.mem_insert_self x S)
      obtain ⟨b, hbA, hb, hbx⟩ := A.exists_support_eq_singleton_of_separatesPoints x (hsep x hxZ)
      have hstep := length_coordinate_step (Z := (Z : Set X)) (S := (S : Set X))
        (b := ⟨b, hbA⟩) hb hbx P hP
      rw [← Finset.coe_insert] at hstep
      rw [Finset.sum_insert hx, ← add_assoc]
      exact (ih (Finset.subset_insert x S |>.trans hS)).trans (add_le_add_left hstep _)
  have htop : T ∅ = ⊤ := by
    apply eq_top_iff.mpr
    intro m _
    simp only [T, Finset.coe_empty, supportIdeal_empty, Submodule.restrictScalars_mem]
    simp [mem_torsionBy_iff]
  have hTZ : T Z ≤ P := by
    rw [hP_def, relCongruenceSubmodule_eq_sup]
    exact le_sup_right
  have hz : (T Z).map P.mkQ = ⊥ :=
    bot_unique ((Submodule.map_mono hTZ).trans_eq P.mkQ_map_self)
  specialize h Z (Finset.Subset.refl Z)
  rw [htop, Submodule.map_top, range_mkQ, Module.length_top, hz, Module.length_bot, zero_add] at h
  exact h

end Subalgebra
