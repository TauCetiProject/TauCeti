/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.Algebra.Subalgebra.Pi
public import TauCeti.RingTheory.CongruenceModule.Basic
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.SMulTop

/-!
# Length of a relative congruence module

Let `A` be a subalgebra of `X → O` over a Dedekind domain, and let `Z` be a finite set of
points. For a finite torsion-free module `M` with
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
  imposes the kernel condition of a supported element with regular value at `x`.
* `Subalgebra.relCongruenceModuleSingletonEquiv`: comparison with the congruence module of
  coordinate evaluation.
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

variable {O X : Type*}

section Semiring

variable [CommSemiring O] {A : Subalgebra O (X → O)}

/-- Coordinate evaluation `(Pi.evalAlgHom O _ x).comp A.val` sends `f` to its value at `x`. -/
private theorem evalAlgHom_comp_val_apply (x : X) (f : A) :
    (Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val f = (f : X → O) x := by
  rw [AlgHom.comp_apply, Pi.evalAlgHom_apply, Subalgebra.coe_val]

/-- The relative congruence ideal of `A` at `x` along `Z`: the values at `x` of the elements of
`A` vanishing off `Z`. -/
def relCongruenceIdeal (A : Subalgebra O (X → O)) (Z : Set X) (x : X) : Ideal O :=
  (A.supportIdeal Z).map ((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val)

theorem relCongruenceIdeal_def (Z : Set X) (x : X) :
    A.relCongruenceIdeal Z x =
      (A.supportIdeal Z).map ((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val) := by
  rw [relCongruenceIdeal]

theorem mem_relCongruenceIdeal {Z : Set X} {x : X} {a : O} :
    a ∈ A.relCongruenceIdeal Z x ↔ ∃ f ∈ A.supportIdeal Z, (f : X → O) x = a := by
  rw [relCongruenceIdeal_def]
  refine Ideal.mem_map_iff_of_surjective _ fun a ↦ ⟨algebraMap O A a, ?_⟩
  rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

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

/-- The relative ideal vanishes at a point outside the cut. -/
@[simp]
theorem relCongruenceIdeal_eq_bot_of_notMem {Z : Set X} {x : X} (hx : x ∉ Z) :
    A.relCongruenceIdeal Z x = ⊥ := by
  refine eq_bot_iff.mpr fun a ha ↦ ?_
  obtain ⟨f, hf, rfl⟩ := mem_relCongruenceIdeal.mp ha
  exact Ideal.mem_bot.mpr (mem_supportIdeal.mp hf x hx)

/-- The relative ideal of the full cut is the unit ideal. -/
@[simp]
theorem relCongruenceIdeal_univ (x : X) : A.relCongruenceIdeal Set.univ x = ⊤ := by
  rw [relCongruenceIdeal_def, supportIdeal_univ, Ideal.map_top]

/-- The functions vanishing at `x` form the kernel of evaluation at `x`. -/
theorem supportIdeal_compl_singleton_eq_ker (x : X) :
    A.supportIdeal {x}ᶜ = RingHom.ker ((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val) := by
  ext f
  simp [RingHom.mem_ker]

variable {M : Type*} [AddCommMonoid M] [Module A M]

/-- An element of `A` vanishing off `Z` sends `M` into the torsion of the elements vanishing
on `Z`. -/
theorem smul_mem_torsionBySet_supportIdeal_compl {Z : Set X} {g : A}
    (hg : g ∈ A.supportIdeal Z) (m : M) : g • m ∈ torsionBySet A M (A.supportIdeal Zᶜ) := by
  apply (mem_torsionBySet_iff _ _).mpr
  rintro ⟨k, hk⟩
  rw [← mul_smul]
  have hz : k * g = 0 := by
    apply Subtype.ext
    ext y
    rw [Subalgebra.coe_mul, Pi.mul_apply]
    by_cases hy : y ∈ Z
    · simp [mem_supportIdeal.mp (SetLike.mem_coe.mp hk) y (Set.notMem_compl_iff.mpr hy)]
    · simp [mem_supportIdeal.mp hg y hy]
  rw [hz, zero_smul]

variable [Module O M] [IsScalarTower O A M]

/-- The relative congruence submodule of `M` along `Z`: the sum of the torsion submodules of the
elements of `A` vanishing on `Z` and of those vanishing off `Z`, as an `O`-submodule. -/
def relCongruenceSubmodule (A : Subalgebra O (X → O)) (M : Type*) [AddCommMonoid M] [Module A M]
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

omit [Module O M] [IsScalarTower O A M] in
/-- Every element is torsion by the functions supported on the empty set. -/
theorem torsionBySet_supportIdeal_empty :
    torsionBySet A M (A.supportIdeal ∅) = ⊤ := by
  rw [supportIdeal_empty]
  ext m
  simp

/-- The relative congruence quotient for an empty cut is zero. -/
@[simp]
theorem relCongruenceSubmodule_empty : A.relCongruenceSubmodule M ∅ = ⊤ := by
  rw [relCongruenceSubmodule_eq_sup, torsionBySet_supportIdeal_empty]
  simp

/-- The relative congruence quotient for the full cut is zero. -/
@[simp]
theorem relCongruenceSubmodule_univ : A.relCongruenceSubmodule M Set.univ = ⊤ := by
  rw [← Set.compl_empty, relCongruenceSubmodule_compl, relCongruenceSubmodule_empty]

end Semiring

section Ring

variable [CommRing O] {A : Subalgebra O (X → O)}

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
    rw [smul_eq_mul, A.mul_eq_smul_of_support_subset_singleton
      (fun y hy ↦ ha y (Set.mem_singleton_iff.not.mpr hy)) b, hbx, zero_smul]
  · intro ha y hy
    obtain ⟨f, hf, hxy⟩ := h y (Set.mem_singleton_iff.not.mp hy)
    let c : A := ⟨f, hf⟩ - algebraMap O A (f x)
    have hc : c ∈ RingHom.ker ((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val) := by
      simp [c]
    have hy' := congrArg ((Pi.evalAlgHom O (fun _ : X ↦ O) y).comp A.val) (ha c hc)
    simp only [c, smul_eq_mul, map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, evalAlgHom_comp_val_apply, map_zero] at hy'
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

variable {M : Type*} [AddCommGroup M] [Module A M] [Module O M] [IsScalarTower O A M]

/-- On the successive support-torsion quotient for inserting `x`, the action of `g` is
scalar multiplication by its value at `x`. -/
theorem smul_sub_smul_mem_torsionBySet_supportIdeal_insert {S : Set X} {x : X} {m : M}
    (hm : m ∈ torsionBySet A M (A.supportIdeal S)) (g : A) :
    (g : X → O) x • m - g • m ∈ torsionBySet A M (A.supportIdeal (insert x S)) := by
  rw [mem_torsionBySet_iff] at hm ⊢
  rintro ⟨k, hk⟩
  have hd : k * (algebraMap O A ((g : X → O) x) - g) ∈ A.supportIdeal S := by
    apply mem_supportIdeal.mpr
    intro y hy
    by_cases hyx : y = x
    · subst y
      simp [Pi.mul_apply]
    · have hky : (k : X → O) y = 0 :=
        mem_supportIdeal.mp (SetLike.mem_coe.mp hk) y (by simp [hyx, hy])
      simp [Pi.mul_apply, hky]
  simpa only [mul_smul, sub_smul, algebraMap_smul] using hm ⟨_, SetLike.mem_coe.mpr hd⟩

/-- For an element in the torsion of the functions supported on `S`, membership in the next
support-torsion submodule is detected by any function supported on `insert x S` whose value at
`x` acts injectively. -/
theorem mem_torsionBySet_supportIdeal_insert_iff
    {S : Set X} {x : X} {b : A} (hb : b ∈ A.supportIdeal (insert x S))
    (hbx : IsSMulRegular M ((b : X → O) x))
    {m : M} (hm : m ∈ torsionBySet A M (A.supportIdeal S)) :
    m ∈ torsionBySet A M (A.supportIdeal (insert x S)) ↔ b • m = 0 := by
  refine ⟨fun h ↦ (mem_torsionBySet_iff _ _).mp h ⟨b, hb⟩, fun hbm ↦ ?_⟩
  apply (mem_torsionBySet_iff _ _).mpr
  intro g
  have h := (mem_torsionBySet_iff _ _).mp
    (smul_sub_smul_mem_torsionBySet_supportIdeal_insert (x := x) hm b) g
  rw [hbm, sub_zero, smul_comm (g : A) ((b : X → O) x) m] at h
  exact hbx (h.trans (smul_zero _).symm)

/-- An element supported on `insert x S` sends the torsion of `A.supportIdeal S` into the
torsion of the elements vanishing at `x`. -/
theorem smul_mem_torsionBySet_eval_eq_zero {S : Set X} {x : X} {b : A}
    (hb : b ∈ A.supportIdeal (insert x S)) {m : M} (hm : m ∈ torsionBySet A M (A.supportIdeal S)) :
    b • m ∈ torsionBySet A M {f : A | (f : X → O) x = 0} := by
  apply (mem_torsionBySet_iff _ _).mpr
  intro k
  have hk : ((k : A) : X → O) x = 0 := k.property
  have heq := (mem_torsionBySet_iff _ _).mp
    (smul_sub_smul_mem_torsionBySet_supportIdeal_insert hm (k : A)) ⟨b, hb⟩
  rwa [hk, zero_smul, zero_sub, smul_neg, neg_eq_zero, smul_comm b (k : A) m] at heq

/-- The singleton relative congruence submodule is the kernel of the coordinate congruence map.
This identifies the quotient used by `relCongruenceModuleSingletonEquiv` with the congruence
module of evaluation at the selected point. -/
theorem relCongruenceSubmodule_singleton_eq_ker_congruenceModuleMk
    (A : Subalgebra O (X → O)) (M : Type*)
    [AddCommGroup M] [Module A M] [Module O M] [IsScalarTower O A M] [Module.IsTorsionFree O M]
    [IsDomain O] (x : X) (h : A.relCongruenceIdeal {x} x ≠ ⊥) :
    A.relCongruenceSubmodule M {x} =
      LinearMap.ker (((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val).congruenceModuleMk M) := by
  let φ := (Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val
  have hker : A.supportIdeal {x}ᶜ = RingHom.ker φ := supportIdeal_compl_singleton_eq_ker x
  have hle : (RingHom.ker φ • ⊤ : Submodule A M) ≤ torsionBySet A M (A.supportIdeal {x}) := by
    rw [← hker]
    exact Submodule.smul_le.mpr fun g hg m _ ↦ by
      simpa only [compl_compl] using smul_mem_torsionBySet_supportIdeal_compl hg m
  have heq : A.relCongruenceSubmodule M {x} = LinearMap.ker (φ.congruenceModuleMk M) := by
    ext m
    rw [mem_relCongruenceSubmodule, LinearMap.mem_ker, AlgHom.congruenceModuleMk_eq_zero_iff, hker]
    constructor
    · rintro ⟨n, hn, z, hz, rfl⟩
      obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      obtain ⟨g, hg, hgx⟩ := mem_relCongruenceIdeal.mp ha
      let c := algebraMap O A a - g
      have hc : c ∈ RingHom.ker φ := by simp [RingHom.mem_ker, c, φ, hgx]
      have hgz : g • z = 0 := (mem_torsionBySet_iff _ _).mp hz ⟨g, hg⟩
      have hcz : c • z = a • z := by simp [c, sub_smul, algebraMap_smul, hgz]
      refine ⟨n, hn, a, mem_nonZeroDivisors_of_ne_zero ha0, ?_⟩
      rw [add_sub_cancel_left, ← hcz]
      exact smul_mem_smul hc mem_top
    · rintro ⟨n, hn, a, ha, h⟩
      refine ⟨n, hn, m - n, (mem_torsionBySet_iff _ _).mpr fun k ↦ ?_, add_sub_cancel _ _⟩
      have hk := (mem_torsionBySet_iff _ _).mp (hle h) k
      rw [smul_comm (k : A) a (m - n)] at hk
      exact (IsSMulRegular.of_ne_zero (nonZeroDivisors.ne_zero ha)) (hk.trans (smul_zero _).symm)
  exact heq

/-- If the singleton relative ideal is nonzero, the singleton relative quotient of a torsion-free
module agrees with the congruence module of coordinate evaluation. -/
noncomputable def relCongruenceModuleSingletonEquiv (A : Subalgebra O (X → O)) (M : Type*)
    [AddCommGroup M] [Module A M] [Module O M] [IsScalarTower O A M] [Module.IsTorsionFree O M]
    [IsDomain O] (x : X) (h : A.relCongruenceIdeal {x} x ≠ ⊥) :
    (M ⧸ A.relCongruenceSubmodule M {x}) ≃ₗ[O]
      ((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val).congruenceModule M := by
  let φ := (Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val
  exact (Submodule.quotEquivOfEq _ _
    (relCongruenceSubmodule_singleton_eq_ker_congruenceModuleMk A M x h)).trans
      ((φ.congruenceModuleMk M).quotKerEquivOfSurjective (φ.congruenceModuleMk_surjective M))

@[simp]
theorem relCongruenceModuleSingletonEquiv_mk [Module.IsTorsionFree O M] [IsDomain O] {x : X}
    (h : A.relCongruenceIdeal {x} x ≠ ⊥) (m : M) :
    A.relCongruenceModuleSingletonEquiv M x h (Submodule.Quotient.mk m) =
      ((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val).congruenceModuleMk M m := by
  simp only [relCongruenceModuleSingletonEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

@[simp]
theorem relCongruenceModuleSingletonEquiv_symm_congruenceModuleMk [Module.IsTorsionFree O M]
    [IsDomain O] {x : X} (h : A.relCongruenceIdeal {x} x ≠ ⊥) (m : M) :
    (A.relCongruenceModuleSingletonEquiv M x h).symm
        (((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val).congruenceModuleMk M m) =
      Submodule.Quotient.mk m := by
  rw [LinearEquiv.symm_apply_eq, relCongruenceModuleSingletonEquiv_mk]

variable [IsDedekindDomain O] [Module.Finite O M] [Module.IsTorsionFree O M]

private theorem length_coordinate_step {Z S : Set X} {x : X}
    (P : Submodule O M) (hP : (torsionBySet A M (A.supportIdeal Zᶜ)).restrictScalars O ≤ P) :
    Module.length O ((torsionBySet A M (A.supportIdeal S)).restrictScalars O |>.map P.mkQ) ≤
      Module.length O ((torsionBySet A M (A.supportIdeal (insert x S))).restrictScalars O
        |>.map P.mkQ) +
      (Module.finrank O ((torsionBySet A M {f : A | (f : X → O) x = 0}).restrictScalars O) : ℕ∞) *
        Module.length O (O ⧸ A.relCongruenceIdeal Z x) := by
  classical
  set N := (torsionBySet A M (A.supportIdeal S)).restrictScalars O
  set N' := (torsionBySet A M (A.supportIdeal (insert x S))).restrictScalars O with hN'
  set E := (torsionBySet A M {f : A | (f : X → O) x = 0}).restrictScalars O with hE
  have hN : N' ≤ N := restrictScalars_mono O <| torsionBySet_le_torsionBySet_of_subset <|
    SetLike.coe_subset_coe.mpr (supportIdeal_mono (Set.subset_insert x S))
  by_cases! h : ∃ b ∈ A.supportIdeal (insert x S), (b : X → O) x ≠ 0
  swap
  · rw [hN', supportIdeal_insert_eq_of_forall_eval_eq_zero h]
    exact self_le_add_right _ _
  obtain ⟨b, hb, hbx⟩ := h
  rw [length_map_mkQ_eq_add_length_quotient P hN]
  apply add_le_add_right
  have hreg : IsSMulRegular M ((b : X → O) x) := IsSMulRegular.of_ne_zero hbx
  let f : N →ₗ[O] E := ((Algebra.lsmul O O M b).comp N.subtype).codRestrict E <| by
    intro n
    rw [hE, Submodule.restrictScalars_mem]
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, Algebra.lsmul_coe]
    exact smul_mem_torsionBySet_eval_eq_zero hb n.property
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
  refine f.length_quotient_le_finrank_mul_length_of_ker_le K
    (hk.trans (comap_mono le_sup_left)) (A.relCongruenceIdeal Z x) (Submodule.smul_le.mpr ?_)
  intro a ha n _
  obtain ⟨g, hg, rfl⟩ := mem_relCongruenceIdeal.mp ha
  have hn : (n : M) ∈ torsionBySet A M (A.supportIdeal S) :=
    (Submodule.restrictScalars_mem _ _ _).mp n.property
  have hgn : g • (n : M) ∈ N :=
    (Submodule.restrictScalars_mem _ _ _).mpr ((torsionBySet A M _).smul_mem g hn)
  have hgP : g • (n : M) ∈ P :=
    hP ((Submodule.restrictScalars_mem _ _ _).mpr
      (smul_mem_torsionBySet_supportIdeal_compl hg (n : M)))
  have hdiff : (g : X → O) x • (n : M) - g • (n : M) ∈ N' := by
    rw [hN', Submodule.restrictScalars_mem]
    exact smul_sub_smul_mem_torsionBySet_supportIdeal_insert hn g
  rw [hK, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_smul_of_tower]
  exact mem_sup.mpr ⟨_, hdiff, g • (n : M), Submodule.mem_inf.mpr ⟨hgn, hgP⟩, sub_add_cancel _ _⟩

/-- For a finite torsion-free module over a Dedekind domain with an action of a subalgebra of
functions, the relative congruence quotient has length at most the sum of the pointwise relative
congruence lengths weighted by the ranks of the point eigenspaces. -/
theorem length_quot_annihilators_le_sum_rank_mul_relCongruence
    {O : Type*} [CommRing O] [IsDedekindDomain O]
    {X : Type*} (A : Subalgebra O (X → O))
    {M : Type*} [AddCommGroup M] [Module O M] [Module A M] [IsScalarTower O A M]
    [Module.Finite O M] [Module.IsTorsionFree O M]
    (Z : Finset X) :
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
  have h (S : Finset X) :
      Module.length O ((T ∅).map P.mkQ) ≤ Module.length O ((T S).map P.mkQ) + ∑ x ∈ S, term x := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      have hstep := length_coordinate_step (Z := (Z : Set X)) (S := (S : Set X)) (x := x) P hP
      rw [← Finset.coe_insert] at hstep
      rw [Finset.sum_insert hx, ← add_assoc]
      exact ih.trans (add_le_add_left hstep _)
  have htop : T ∅ = ⊤ := by
    dsimp only [T, Finset.coe_empty]
    simpa using (torsionBySet_supportIdeal_empty (A := A) (M := M))
  have hTZ : T Z ≤ P := by
    rw [hP_def, relCongruenceSubmodule_eq_sup]
    exact le_sup_right
  have hz : (T Z).map P.mkQ = ⊥ :=
    bot_unique ((Submodule.map_mono hTZ).trans_eq P.mkQ_map_self)
  specialize h Z
  rw [htop, Submodule.map_top, range_mkQ, Module.length_top, hz, Module.length_bot, zero_add] at h
  exact h

end Ring

end Subalgebra
