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
import TauCeti.RingTheory.DedekindDomain.Length

/-!
# Length of a relative congruence module

Let `A` be a subalgebra of `X → O` over a Dedekind domain, and let `Z` be a finite set of
points. For a finite torsion-free module `M` with
an action of `A`, the relative congruence quotient `M ⧸ A.relCongruenceSubmodule M Z` has length
bounded by the sum over `π ∈ Z` of the colengths of the relative congruence ideals
`A.relCongruenceIdeal Z π`, weighted by the ranks of the corresponding eigenspaces. It is also
bounded by the sum of the colengths of scalars `a π`, weighted by the same ranks, whenever each
`π ∈ Z` carries an `A`-linear endomorphism of `M` acting by `a π` on the `π`-eigenspace and
killing the eigenspaces of the points off `Z`. With a single endomorphism `α` and a larger set
`Z ⊇ Z'`, the two combine: if `α` acts by `a` on the eigenspaces of the points of `Z'` and kills
those of the points of `Z \ Z'`, the quotient along `Z'` has length at most the sum over `π ∈ Z'`
of the rank of the `π`-eigenspace times the colength of the relative congruence ideal of `π` along
`Z` plus that of `a`; the bound by relative congruence ideals alone is the case `Z' = Z`,
`α = 1`. The bounds filter the quotient by successively imposing vanishing at each point; at each
step the relevant scalars, the values at `π` of the functions vanishing off `Z`, the multiples of
`a π`, or the products of the two, kill the graded piece, which embeds in the `π`-eigenspace.

Write `λ_x` for evaluation at `x` and `M[ker λ_x]` for the `x`-eigenspace
`torsionBySet A M {f : A | (f : X → O) x = 0}`, the part of `M` killed by the functions vanishing
at `x`. For an endomorphism, killing each eigenspace `M[ker λ_x]` with `x ∉ Z` is the same as
killing the part of `M` on all of them together, the torsion of the functions supported on `Z`,
as soon as `A` separates the points of a finite `X`: a nonzero multiple of each element of the
latter lies in the sum of the former (`Subalgebra.exists_ne_zero_smul_mem_iSup_torsionBySet`,
`Subalgebra.torsionBySet_supportedIdeal_le_ker_of_forall`).

## Main definitions

* `Subalgebra.relCongruenceIdeal`: the values at a point of the elements of `A` vanishing off `Z`.
* `Subalgebra.relCongruenceSubmodule`: the sum of the torsion submodules of the elements of `A`
  vanishing on `Z` and of those vanishing off `Z`.

## Main results

* `Subalgebra.relCongruenceIdeal_singleton`: for a point separated from every other point, the
  singleton relative congruence ideal is `AlgHom.congruenceIdeal` of evaluation at that point.
* `Subalgebra.mem_relCongruenceSubmodule`, `Subalgebra.relCongruenceSubmodule_compl`: membership
  in, and complement symmetry of, the relative congruence submodule.
* `Subalgebra.torsionBySet_supportedIdeal_le_relCongruenceSubmodule`,
  `Subalgebra.torsionBySet_supportedIdeal_compl_le_relCongruenceSubmodule`: the two torsion
  submodules whose sum is the relative congruence submodule lie in it.
* `Subalgebra.smul_mem_torsionBySet_supportedIdeal_compl`: an element vanishing off `Z` sends `M`
  into the torsion of the elements vanishing on `Z`.
* `Subalgebra.mem_torsionBySet_supportedIdeal_insert_iff`: adding a point `x` to the support
  imposes the kernel condition of a supported element with regular value at `x`.
* `Subalgebra.relCongruenceModuleSingletonEquiv`: comparison with the congruence module of
  coordinate evaluation.
* `Subalgebra.exists_ne_zero_smul_mem_iSup_torsionBySet`: for `A` separating the points of a
  finite `X`, a nonzero multiple of an element killed by the functions supported on `S` lies in
  the sum of the eigenspaces of the points off `S`.
* `Subalgebra.torsionBySet_supportedIdeal_le_ker_of_forall`: an endomorphism killing the
  eigenspaces of the points off `S` kills the torsion of the functions supported on `S`.
* `Subalgebra.smul_eq_apply_smul_of_mem_torsionBySet`: an element of `A` acts on the
  `x`-eigenspace by its value at `x`.
* `Subalgebra.length_quot_annihilators_le_sum_rank_mul_relCongruence_add` and
  `Subalgebra.length_quot_annihilators_le_sum_rank_mul_relCongruence_add_of_le_ker`: the length
  bound for one endomorphism acting by a scalar on the eigenspaces of `Z'` and by zero on those of
  `Z \ Z'`.
* `Subalgebra.length_quot_annihilators_le_sum_rank_mul_relCongruence`: the length bound by
  relative congruence ideals.
* `Subalgebra.length_quot_annihilators_le_sum_rank_mul_of_endomorphisms` and
  `Subalgebra.length_quot_annihilators_le_sum_rank_mul_of_endomorphisms_of_le_ker`: the length
  bound by the scalars of a family of endomorphisms.

## References

The bound for a family of endomorphisms is `GlobalTheory.EtaFromCut.congMod_le_of_family` from
Levent Alpöge's Riemann hypothesis formalization. The bound for one endomorphism and its pointwise
filtration proof follow the length bound and its filtration proof there; the bound by relative
congruence ideals is its case `Z' = Z`, `α = 1`, and also follows from
`GlobalTheory.EtaFromCut.congMod_le_of_family` and `Formalism.NG.CongMod` there. The relative
congruence ideal and the coordinate step follow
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
  (A.supportedIdeal Z).map ((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val)

theorem relCongruenceIdeal_def (Z : Set X) (x : X) :
    A.relCongruenceIdeal Z x =
      (A.supportedIdeal Z).map ((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val) := by
  rw [relCongruenceIdeal]

/-- The relative congruence ideal is generated by the values at `x` of functions in `A` that
vanish off `Z`. -/
theorem relCongruenceIdeal_eq_span_image (Z : Set X) (x : X) :
    A.relCongruenceIdeal Z x =
      Ideal.span ((fun f : A ↦ (f : X → O) x) '' {f : A | ∀ y ∉ Z, (f : X → O) y = 0}) := by
  rw [relCongruenceIdeal_def, Ideal.map]
  congr 1
  ext f
  simp [evalAlgHom_comp_val_apply, coe_supportedIdeal]

@[simp]
theorem mem_relCongruenceIdeal {Z : Set X} {x : X} {a : O} :
    a ∈ A.relCongruenceIdeal Z x ↔ ∃ f ∈ A.supportedIdeal Z, (f : X → O) x = a := by
  rw [relCongruenceIdeal_def]
  refine Ideal.mem_map_iff_of_surjective _ fun a ↦ ⟨algebraMap O A a, ?_⟩
  rw [RingHom.coe_coe, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

theorem relCongruenceIdeal_mono {Z Z' : Set X} (h : Z ⊆ Z') (x : X) :
    A.relCongruenceIdeal Z x ≤ A.relCongruenceIdeal Z' x := by
  rw [relCongruenceIdeal_def, relCongruenceIdeal_def]
  exact Ideal.map_mono (supportedIdeal_mono h)

theorem relCongruenceIdeal_ne_bot {Z : Set X} {x : X} {f : A} (hf : f ∈ A.supportedIdeal Z)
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
  exact Ideal.mem_bot.mpr (mem_supportedIdeal.mp hf x hx)

/-- The relative ideal of the full cut is the unit ideal. -/
@[simp]
theorem relCongruenceIdeal_univ (x : X) : A.relCongruenceIdeal Set.univ x = ⊤ := by
  rw [relCongruenceIdeal_def, supportedIdeal_univ, Ideal.map_top]

variable {M : Type*} [AddCommMonoid M] [Module A M]

/-- An element of `A` vanishing off `Z` sends `M` into the torsion of the elements vanishing
on `Z`. -/
theorem smul_mem_torsionBySet_supportedIdeal_compl {Z : Set X} {g : A}
    (hg : g ∈ A.supportedIdeal Z) (m : M) : g • m ∈ torsionBySet A M (A.supportedIdeal Zᶜ) := by
  apply (mem_torsionBySet_iff _ _).mpr
  rintro ⟨k, hk⟩
  rw [← mul_smul]
  have hz : k * g = 0 := by
    apply Subtype.ext
    ext y
    rw [Subalgebra.coe_mul, Pi.mul_apply]
    by_cases hy : y ∈ Z
    · simp [mem_supportedIdeal.mp (SetLike.mem_coe.mp hk) y (Set.notMem_compl_iff.mpr hy)]
    · simp [mem_supportedIdeal.mp hg y hy]
  rw [hz, zero_smul]

variable [Module O M] [IsScalarTower O A M]

/-- The relative congruence submodule of `M` along `Z`: the sum of the torsion submodules of the
elements of `A` vanishing on `Z` and of those vanishing off `Z`, as an `O`-submodule. -/
def relCongruenceSubmodule (A : Subalgebra O (X → O)) (M : Type*) [AddCommMonoid M] [Module A M]
    [Module O M] [IsScalarTower O A M] (Z : Set X) : Submodule O M :=
  (torsionBySet A M (A.supportedIdeal Zᶜ) ⊔ torsionBySet A M (A.supportedIdeal Z)).restrictScalars O

theorem relCongruenceSubmodule_eq_sup (Z : Set X) :
    A.relCongruenceSubmodule M Z =
      (torsionBySet A M (A.supportedIdeal Zᶜ)).restrictScalars O ⊔
        (torsionBySet A M (A.supportedIdeal Z)).restrictScalars O := by
  rw [relCongruenceSubmodule, restrictScalars_sup]

/-- The torsion of the functions vanishing off `Z` lies in the relative congruence submodule. -/
theorem torsionBySet_supportedIdeal_le_relCongruenceSubmodule (Z : Set X) :
    (torsionBySet A M (A.supportedIdeal Z)).restrictScalars O ≤ A.relCongruenceSubmodule M Z := by
  rw [relCongruenceSubmodule_eq_sup]
  exact le_sup_right

/-- The torsion of the functions vanishing on `Z` lies in the relative congruence submodule. -/
theorem torsionBySet_supportedIdeal_compl_le_relCongruenceSubmodule (Z : Set X) :
    (torsionBySet A M (A.supportedIdeal Zᶜ)).restrictScalars O ≤ A.relCongruenceSubmodule M Z := by
  rw [relCongruenceSubmodule_eq_sup]
  exact le_sup_left

theorem mem_relCongruenceSubmodule {Z : Set X} {m : M} :
    m ∈ A.relCongruenceSubmodule M Z ↔ ∃ y ∈ torsionBySet A M (A.supportedIdeal Zᶜ),
      ∃ z ∈ torsionBySet A M (A.supportedIdeal Z), y + z = m := by
  rw [relCongruenceSubmodule_eq_sup, Submodule.mem_sup]
  simp only [Submodule.restrictScalars_mem]

@[simp]
theorem relCongruenceSubmodule_compl (Z : Set X) :
    A.relCongruenceSubmodule M Zᶜ = A.relCongruenceSubmodule M Z := by
  rw [relCongruenceSubmodule_eq_sup, relCongruenceSubmodule_eq_sup, compl_compl, sup_comm]

omit [Module O M] [IsScalarTower O A M] in
/-- Every element is torsion by the functions supported on the empty set. -/
theorem torsionBySet_supportedIdeal_empty :
    torsionBySet A M (A.supportedIdeal ∅) = ⊤ := by
  rw [supportedIdeal_empty]
  ext m
  simp

/-- The relative congruence quotient for an empty cut is zero. -/
@[simp]
theorem relCongruenceSubmodule_empty : A.relCongruenceSubmodule M ∅ = ⊤ := by
  rw [relCongruenceSubmodule_eq_sup, torsionBySet_supportedIdeal_empty]
  simp

/-- The relative congruence quotient for the full cut is zero. -/
@[simp]
theorem relCongruenceSubmodule_univ : A.relCongruenceSubmodule M Set.univ = ⊤ := by
  rw [← Set.compl_empty, relCongruenceSubmodule_compl, relCongruenceSubmodule_empty]

end Semiring

section Ring

variable [CommRing O] {A : Subalgebra O (X → O)}

/-- For the singleton cut at a point separated from every other point, the relative congruence
ideal is the congruence ideal of evaluation at that point. -/
theorem relCongruenceIdeal_singleton [IsDomain O] {x : X} (h : ∀ y ≠ x, ∃ f ∈ A, f x ≠ f y) :
    A.relCongruenceIdeal {x} x =
      ((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val).congruenceIdeal := by
  ext a
  rw [mem_relCongruenceIdeal, AlgHom.mem_congruenceIdeal, supportedIdeal_singleton_eq_annihilator h]
  refine exists_congr fun f ↦ and_congr ?_ (by rw [evalAlgHom_comp_val_apply])
  simp_rw [Submodule.mem_annihilator, smul_eq_mul, mul_comm f]

variable {M : Type*} [AddCommGroup M] [Module A M] [Module O M] [IsScalarTower O A M]

/-- On the successive support-torsion quotient for inserting `x`, the action of `g` is
scalar multiplication by its value at `x`. -/
theorem smul_sub_smul_mem_torsionBySet_supportedIdeal_insert {S : Set X} {x : X} {m : M}
    (hm : m ∈ torsionBySet A M (A.supportedIdeal S)) (g : A) :
    (g : X → O) x • m - g • m ∈ torsionBySet A M (A.supportedIdeal (insert x S)) := by
  rw [mem_torsionBySet_iff] at hm ⊢
  rintro ⟨k, hk⟩
  have hd : k * (algebraMap O A ((g : X → O) x) - g) ∈ A.supportedIdeal S := by
    apply mem_supportedIdeal.mpr
    intro y hy
    by_cases hyx : y = x
    · subst y
      simp [Pi.mul_apply]
    · have hky : (k : X → O) y = 0 :=
        mem_supportedIdeal.mp (SetLike.mem_coe.mp hk) y (by simp [hyx, hy])
      simp [Pi.mul_apply, hky]
  simpa only [mul_smul, sub_smul, algebraMap_smul] using hm ⟨_, SetLike.mem_coe.mpr hd⟩

/-- For an element in the torsion of the functions supported on `S`, membership in the next
support-torsion submodule is detected by any function supported on `insert x S` whose value at
`x` acts injectively. -/
theorem mem_torsionBySet_supportedIdeal_insert_iff
    {S : Set X} {x : X} {b : A} (hb : b ∈ A.supportedIdeal (insert x S))
    (hbx : IsSMulRegular M ((b : X → O) x))
    {m : M} (hm : m ∈ torsionBySet A M (A.supportedIdeal S)) :
    m ∈ torsionBySet A M (A.supportedIdeal (insert x S)) ↔ b • m = 0 := by
  refine ⟨fun h ↦ (mem_torsionBySet_iff _ _).mp h ⟨b, hb⟩, fun hbm ↦ ?_⟩
  apply (mem_torsionBySet_iff _ _).mpr
  intro g
  have h := (mem_torsionBySet_iff _ _).mp
    (smul_sub_smul_mem_torsionBySet_supportedIdeal_insert (x := x) hm b) g
  rw [hbm, sub_zero, smul_comm (g : A) ((b : X → O) x) m] at h
  exact hbx (h.trans (smul_zero _).symm)

/-- On the `x`-eigenspace `M[ker λ_x]`, an element of `A` acts by its value at `x`. -/
theorem smul_eq_apply_smul_of_mem_torsionBySet {x : X} {m : M}
    (hm : m ∈ torsionBySet A M {f : A | (f : X → O) x = 0}) (g : A) :
    g • m = (g : X → O) x • m := by
  have h : g - algebraMap O A ((g : X → O) x) ∈ {f : A | (f : X → O) x = 0} := by simp
  have hg := (mem_torsionBySet_iff _ _).mp hm ⟨_, h⟩
  rwa [sub_smul, algebraMap_smul, sub_eq_zero] at hg

/-- An element supported on `insert x S` sends the torsion of `A.supportedIdeal S` into the
torsion of the elements vanishing at `x`. -/
theorem smul_mem_torsionBySet_eval_eq_zero {S : Set X} {x : X} {b : A}
    (hb : b ∈ A.supportedIdeal (insert x S)) {m : M}
    (hm : m ∈ torsionBySet A M (A.supportedIdeal S)) :
    b • m ∈ torsionBySet A M {f : A | (f : X → O) x = 0} := by
  apply (mem_torsionBySet_iff _ _).mpr
  intro k
  have hk : ((k : A) : X → O) x = 0 := k.property
  have heq := (mem_torsionBySet_iff _ _).mp
    (smul_sub_smul_mem_torsionBySet_supportedIdeal_insert hm (k : A)) ⟨b, hb⟩
  rwa [hk, zero_smul, zero_sub, smul_neg, neg_eq_zero, smul_comm b (k : A) m] at heq

/-- If the singleton relative congruence ideal at `x` is nonzero and `M` is torsion-free, the
singleton relative congruence submodule is the kernel of the coordinate congruence map. This
identifies the quotient used by `relCongruenceModuleSingletonEquiv` with the congruence module of
evaluation at the selected point. -/
theorem relCongruenceSubmodule_singleton_eq_ker_congruenceModuleMk
    (A : Subalgebra O (X → O)) (M : Type*)
    [AddCommGroup M] [Module A M] [Module O M] [IsScalarTower O A M] [Module.IsTorsionFree O M]
    [IsDomain O] (x : X) (h : A.relCongruenceIdeal {x} x ≠ ⊥) :
    A.relCongruenceSubmodule M {x} =
      LinearMap.ker (((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val).congruenceModuleMk M) := by
  let φ := (Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val
  have hker : A.supportedIdeal {x}ᶜ = RingHom.ker (φ : A →+* O) :=
    supportedIdeal_compl_singleton_eq_ker x
  have hle : (RingHom.ker (φ : A →+* O) • ⊤ : Submodule A M) ≤
      torsionBySet A M (A.supportedIdeal {x}) := by
    rw [← hker]
    exact Submodule.smul_le.mpr fun g hg m _ ↦ by
      simpa only [compl_compl] using smul_mem_torsionBySet_supportedIdeal_compl hg m
  ext m
  rw [mem_relCongruenceSubmodule, LinearMap.mem_ker, AlgHom.congruenceModuleMk_eq_zero_iff, hker]
  constructor
  · rintro ⟨n, hn, z, hz, rfl⟩
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨g, hg, hgx⟩ := mem_relCongruenceIdeal.mp ha
    let c := algebraMap O A a - g
    have hc : c ∈ RingHom.ker (φ : A →+* O) := by simp [RingHom.mem_ker, c, φ, hgx]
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

/-- If `A` separates the points of the finite type `X`, then a nonzero multiple of every element
of `M` killed by the functions supported on `S` lies in the sum of the eigenspaces
`M[ker λ_y]` of the points `y ∉ S`. -/
theorem exists_ne_zero_smul_mem_iSup_torsionBySet [Finite X] [IsDomain O]
    (hsep : (A : Set (X → O)).SeparatesPoints) {S : Set X} {m : M}
    (hm : m ∈ torsionBySet A M (A.supportedIdeal S)) :
    ∃ c : O, c ≠ 0 ∧ c • m ∈ ⨆ (y) (_ : y ∉ S), torsionBySet A M {f : A | (f : X → O) y = 0} := by
  classical
  have := Fintype.ofFinite X
  choose e he hex using fun y ↦
    exists_mem_supportedIdeal_singleton_apply_ne_zero (A := A) fun z hz ↦ hsep hz.symm
  -- `∑ y, (∏_{z ≠ y} e z z) • e y` is the constant function `∏ z, e z z`
  let w (y : X) : O := ∏ z ∈ Finset.univ.erase y, (e z : X → O) z
  have hsum : algebraMap O A (∏ z, (e z : X → O) z) = ∑ y, w y • e y := by
    refine Subtype.ext (funext fun x ↦ ?_)
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Subalgebra.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x (fun y _ hyx ↦ ?_) (by simp),
      Finset.prod_erase_mul _ _ (Finset.mem_univ x)]
    · simp
    · rw [mem_supportedIdeal.mp (he y) x (Set.mem_singleton_iff.not.mpr hyx.symm), mul_zero]
  refine ⟨∏ z, (e z : X → O) z, Finset.prod_ne_zero_iff.mpr fun z _ ↦ hex z, ?_⟩
  rw [← algebraMap_smul A, hsum, Finset.sum_smul]
  refine Submodule.sum_mem _ fun y _ ↦ ?_
  rw [smul_assoc]
  by_cases hy : y ∈ S
  · rw [(mem_torsionBySet_iff _ _).mp hm
      ⟨e y, supportedIdeal_mono (Set.singleton_subset_iff.mpr hy) (he y)⟩, smul_zero]
    exact zero_mem _
  · refine Submodule.smul_of_tower_mem _ (w y) (Submodule.mem_iSup_of_mem y
      (Submodule.mem_iSup_of_mem hy (smul_mem_torsionBySet_eval_eq_zero (S := ∅)
        (by simpa using he y) (torsionBySet_supportedIdeal_empty (A := A) (M := M) ▸
          Submodule.mem_top))))

/-- If `A` separates the points of the finite type `X` and an `A`-linear endomorphism `α` of the
`O`-torsion-free module `M` kills the eigenspace `M[ker λ_x]` for every `x ∉ S`, then `α` kills
the torsion of the functions supported on `S`. -/
theorem torsionBySet_supportedIdeal_le_ker_of_forall [Finite X] [IsDomain O]
    [Module.IsTorsionFree O M] (hsep : (A : Set (X → O)).SeparatesPoints) {S : Set X}
    {α : Module.End A M}
    (hkill : ∀ x ∉ S, torsionBySet A M {f : A | (f : X → O) x = 0} ≤ LinearMap.ker α) :
    torsionBySet A M (A.supportedIdeal S) ≤ LinearMap.ker α := fun m hm ↦ by
  -- a nonzero multiple of `m` lies in the sum of the eigenspaces off `S`, which `α` kills
  obtain ⟨c, hc, hcm⟩ := exists_ne_zero_smul_mem_iSup_torsionBySet hsep hm
  have h : α (c • m) = 0 := iSup₂_le hkill hcm
  rw [LinearMap.map_smul_of_tower] at h
  exact LinearMap.mem_ker.mpr ((IsSMulRegular.of_ne_zero hc) (h.trans (smul_zero c).symm))

variable [IsDedekindDomain O] [Module.Finite O M] [Module.IsTorsionFree O M]

/-- One step of the filtration by support: inserting `x` into `S` loses, in the image in `M ⧸ P`,
at most the rank of the `x`-eigenspace times the colength of any ideal `I` whose elements carry
the torsion of the functions supported on `S` into that of the functions supported on
`insert x S`, modulo `P`. -/
private theorem length_coordinate_step {S : Set X} {x : X} (P : Submodule O M) (I : Ideal O)
    (hI : ∀ a ∈ I, ∀ n ∈ torsionBySet A M (A.supportedIdeal S),
      a • n ∈ (torsionBySet A M (A.supportedIdeal (insert x S))).restrictScalars O ⊔ P) :
    Module.length O ((torsionBySet A M (A.supportedIdeal S)).restrictScalars O |>.map P.mkQ) ≤
      Module.length O ((torsionBySet A M (A.supportedIdeal (insert x S))).restrictScalars O
        |>.map P.mkQ) +
      (Module.finrank O ((torsionBySet A M {f : A | (f : X → O) x = 0}).restrictScalars O) : ℕ∞) *
        Module.length O (O ⧸ I) := by
  classical
  set N := (torsionBySet A M (A.supportedIdeal S)).restrictScalars O
  set N' := (torsionBySet A M (A.supportedIdeal (insert x S))).restrictScalars O with hN'
  set E := (torsionBySet A M {f : A | (f : X → O) x = 0}).restrictScalars O with hE
  have hN : N' ≤ N := restrictScalars_mono O <| torsionBySet_le_torsionBySet_of_subset <|
    SetLike.coe_subset_coe.mpr (supportedIdeal_mono (Set.subset_insert x S))
  by_cases! h : ∃ b ∈ A.supportedIdeal (insert x S), (b : X → O) x ≠ 0
  swap
  · rw [hN', supportedIdeal_insert_eq_of_forall_eval_eq_zero h]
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
    have hn' : (n : M) ∈ torsionBySet A M (A.supportedIdeal S) :=
      (Submodule.restrictScalars_mem _ _ _).mp n.property
    rw [Submodule.mem_comap, Submodule.subtype_apply, hN', Submodule.restrictScalars_mem,
      mem_torsionBySet_supportedIdeal_insert_iff hb hreg hn', ← hf_apply, LinearMap.mem_ker.mp hn,
      ZeroMemClass.coe_zero]
  set K := (N' ⊔ N ⊓ P).comap N.subtype with hK
  refine f.length_quotient_le_finrank_mul_length_of_ker_le K
    (hk.trans (comap_mono le_sup_left)) I (Submodule.smul_le.mpr ?_)
  intro a ha n _
  obtain ⟨y, hy, p, hp, hyp⟩ := mem_sup.mp
    (hI a ha _ ((Submodule.restrictScalars_mem _ _ _).mp n.property))
  -- the `P`-component `p = a • n - y` lies in `N`, since `y ∈ N' ≤ N`
  have hpN : p ∈ N := by
    rw [eq_sub_of_add_eq' hyp]
    exact N.sub_mem (N.smul_mem a n.property) (hN hy)
  rw [hK, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_smul_of_tower]
  exact mem_sup.mpr ⟨y, hy, p, Submodule.mem_inf.mpr ⟨hpN, hp⟩, hyp⟩

/-- The filtration by support, summed over `Z`: if `P` contains the torsion of the functions
supported on `Z` and, at each `x ∈ Z`, the ideal `I x` satisfies the hypothesis of
`length_coordinate_step`, then `M ⧸ P` has length at most the sum over `Z` of the ranks of the
eigenspaces times the colengths of the `I x`. -/
private theorem length_quot_le_sum_finrank_mul_length {P : Submodule O M} {Z : Finset X}
    (hZ : (torsionBySet A M (A.supportedIdeal Z)).restrictScalars O ≤ P) (I : X → Ideal O)
    (hI : ∀ x ∈ Z, ∀ S : Set X, ∀ a ∈ I x, ∀ n ∈ torsionBySet A M (A.supportedIdeal S),
      a • n ∈ (torsionBySet A M (A.supportedIdeal (insert x S))).restrictScalars O ⊔ P) :
    Module.length O (M ⧸ P) ≤
      ∑ x ∈ Z,
        (Module.finrank O ((torsionBySet A M {f : A | (f : X → O) x = 0}).restrictScalars O) :
          ℕ∞) * Module.length O (O ⧸ I x) := by
  classical
  let T (S : Finset X) := (torsionBySet A M (A.supportedIdeal S)).restrictScalars O
  let term (x : X) :=
    (Module.finrank O ((torsionBySet A M {f : A | (f : X → O) x = 0}).restrictScalars O) : ℕ∞) *
      Module.length O (O ⧸ I x)
  have h (S : Finset X) (hS : S ⊆ Z) :
      Module.length O ((T ∅).map P.mkQ) ≤ Module.length O ((T S).map P.mkQ) + ∑ x ∈ S, term x := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      have hstep := length_coordinate_step (S := (S : Set X)) (x := x) P (I x)
        (hI x (hS (Finset.mem_insert_self x S)) S)
      rw [← Finset.coe_insert] at hstep
      rw [Finset.sum_insert hx, ← add_assoc]
      exact (ih ((Finset.subset_insert x S).trans hS)).trans (add_le_add_left hstep _)
  have htop : T ∅ = ⊤ := by
    dsimp only [T, Finset.coe_empty]
    simpa using (torsionBySet_supportedIdeal_empty (A := A) (M := M))
  have hz : (T Z).map P.mkQ = ⊥ :=
    bot_unique ((Submodule.map_mono hZ).trans_eq P.mkQ_map_self)
  have hleft : Module.length O ((T ∅).map P.mkQ) = Module.length O (M ⧸ P) := by
    rw [htop, Submodule.map_top, range_mkQ, Module.length_top]
  have hright : Module.length O ((T Z).map P.mkQ) = 0 := by
    rw [hz, Module.length_bot]
  simpa only [hleft, hright, zero_add] using h Z subset_rfl

open scoped Pointwise in
/-- **Length bound for one endomorphism.** Let `Z'` and `Z` be finite sets of points and let `α`
be an `A`-linear endomorphism of `M` that acts by the scalar `a` on the `π`-eigenspace of `M` for
every `π ∈ Z'` and kills every element of `M` killed by the functions vanishing on `Z \ Z'` (the
part of `M` on the eigenspaces of the points of `Z \ Z'`). Then the relative congruence quotient
along `Z'` has length at most the sum over `π ∈ Z'` of the rank of the `π`-eigenspace times the
colength of the relative congruence ideal of `π` along `Z` plus the colength of `a`. -/
theorem length_quot_annihilators_le_sum_rank_mul_relCongruence_add_of_le_ker
    (Z' Z : Finset X) (α : Module.End A M) (a : O)
    (hkill : torsionBySet A M (A.supportedIdeal ((Z : Set X) \ Z')ᶜ) ≤ LinearMap.ker α)
    (hact : ∀ π ∈ Z', ∀ m ∈ torsionBySet A M {f : A | (f : X → O) π = 0}, α m = a • m) :
    Module.length O (M ⧸ A.relCongruenceSubmodule M Z') ≤
      ∑ π ∈ Z',
        (Module.finrank O
            ((Submodule.torsionBySet A M {f : A | (f : X → O) π = 0}).restrictScalars O) : ℕ∞) *
          (Module.length O (O ⧸ A.relCongruenceIdeal Z π) +
            Module.length O (O ⧸ Ideal.span {a})) := by
  refine (length_quot_le_sum_finrank_mul_length
    (torsionBySet_supportedIdeal_le_relCongruenceSubmodule _)
    (fun π ↦ a • A.relCongruenceIdeal Z π) fun x hx S b hb n hn ↦ ?_).trans <|
      Finset.sum_le_sum fun π _ ↦ by
        gcongr
        exact length_quotient_smul_ideal_le_add a _
  obtain ⟨c, hc, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hb
  obtain ⟨g, hg, rfl⟩ := mem_relCongruenceIdeal.mp hc
  rw [smul_assoc]
  -- `a • g(x) • n = (a • g(x) • n - g • α n) + g • α n`
  refine mem_sup.mpr ⟨a • (g : X → O) x • n - g • α n, (restrictScalars_mem _ _ _).mpr ?_,
    g • α n, ?_, sub_add_cancel _ _⟩
  · -- an element `h` supported on `insert x S` sends `n` into the `x`-eigenspace, on which `α`
    -- acts by `a` and `g` by `g(x)`
    refine (mem_torsionBySet_iff _ _).mpr fun h ↦ ?_
    have hv := smul_mem_torsionBySet_eval_eq_zero h.property hn
    have h₁ : (h : A) • a • (g : X → O) x • n = a • (g : X → O) x • (h : A) • n := by
      rw [smul_comm (h : A) a, smul_comm (h : A) ((g : X → O) x)]
    have h₂ : (h : A) • g • α n = a • (g : X → O) x • (h : A) • n := by
      rw [smul_comm (h : A) g, ← map_smul, hact x hx _ hv, smul_comm g a,
        smul_eq_apply_smul_of_mem_torsionBySet hv]
    rw [smul_sub, h₁, h₂, sub_self]
  · -- an element `k` vanishing on `Z'` makes `k * g` supported on `Z \ Z'`, and `α` kills the
    -- image of `n` under such an element
    refine torsionBySet_supportedIdeal_compl_le_relCongruenceSubmodule _
      ((restrictScalars_mem _ _ _).mpr ((mem_torsionBySet_iff _ _).mpr fun k ↦ ?_))
    have hkg : (k : A) * g ∈ A.supportedIdeal ((Z : Set X) \ Z') := by
      refine mem_supportedIdeal.mpr fun y hy ↦ ?_
      rw [Subalgebra.coe_mul, Pi.mul_apply]
      by_cases hyZ : y ∈ (Z : Set X)
      · have hyZ' : y ∈ (Z' : Set X) := by_contra fun h ↦ hy ⟨hyZ, h⟩
        rw [mem_supportedIdeal.mp (SetLike.mem_coe.mp k.property) y
          (Set.notMem_compl_iff.mpr hyZ'), zero_mul]
      · rw [mem_supportedIdeal.mp hg y hyZ, mul_zero]
    rw [← map_smul, ← map_smul, ← mul_smul]
    exact hkill (smul_mem_torsionBySet_supportedIdeal_compl hkg n)

/-- **Length bound for one endomorphism**, with pointwise hypotheses. Let `A` separate the points
of the finite type `X`, let `Z'` and `Z` be finite sets of points and let `α` be an `A`-linear
endomorphism of `M` that acts by the scalar `a` on the `π`-eigenspace of `M` for every `π ∈ Z'`
and kills the `x`-eigenspace for every `x ∈ Z \ Z'`. Then the relative congruence quotient along
`Z'` has length at most the sum over `π ∈ Z'` of the rank of the `π`-eigenspace times the colength
of the relative congruence ideal of `π` along `Z` plus the colength of `a`. Nothing is asked of
`α` on the eigenspaces of the points off `Z`. -/
theorem length_quot_annihilators_le_sum_rank_mul_relCongruence_add [Finite X]
    (hsep : (A : Set (X → O)).SeparatesPoints) (Z' Z : Finset X) (α : Module.End A M) (a : O)
    (hkill : ∀ x ∈ Z, x ∉ Z' → torsionBySet A M {f : A | (f : X → O) x = 0} ≤ LinearMap.ker α)
    (hact : ∀ π ∈ Z', ∀ m ∈ torsionBySet A M {f : A | (f : X → O) π = 0}, α m = a • m) :
    Module.length O (M ⧸ A.relCongruenceSubmodule M Z') ≤
      ∑ π ∈ Z',
        (Module.finrank O
            ((Submodule.torsionBySet A M {f : A | (f : X → O) π = 0}).restrictScalars O) : ℕ∞) *
          (Module.length O (O ⧸ A.relCongruenceIdeal Z π) +
            Module.length O (O ⧸ Ideal.span {a})) := by
  exact length_quot_annihilators_le_sum_rank_mul_relCongruence_add_of_le_ker Z' Z α a
    (torsionBySet_supportedIdeal_le_ker_of_forall hsep fun x hx ↦
      hkill x (Set.notMem_compl_iff.mp hx).1 (Set.notMem_compl_iff.mp hx).2) hact

/-- For a finite torsion-free module over a Dedekind domain with an action of a subalgebra of
functions, the relative congruence quotient has length at most the sum of the pointwise relative
congruence lengths weighted by the ranks of the point eigenspaces. This is the case `Z' = Z`,
`α = 1` of `Subalgebra.length_quot_annihilators_le_sum_rank_mul_relCongruence_add_of_le_ker`. -/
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
  have h1 : Module.length O (O ⧸ Ideal.span {(1 : O)}) = 0 := Ring.ord_one O
  -- the identity kills the torsion of the functions supported everywhere, which is zero
  have hkill : torsionBySet A M (A.supportedIdeal ((Z : Set X) \ Z)ᶜ) ≤
      LinearMap.ker (1 : Module.End A M) := fun m hm ↦ by
    rw [Set.sdiff_self, Set.compl_empty, supportedIdeal_univ] at hm
    simpa using (mem_torsionBySet_iff _ _).mp hm ⟨1, Submodule.mem_top⟩
  simpa only [h1, add_zero] using
    length_quot_annihilators_le_sum_rank_mul_relCongruence_add_of_le_ker Z Z 1 1 hkill
      fun _ _ m _ ↦ by simp

/-- **Length bound for a family of endomorphisms.** Let `S` be a finite set of points and, for
each `π ∈ S`, let `α π` be an `A`-linear endomorphism of `M` that kills the torsion of the
functions supported on `S` (the part of `M` on the eigenspaces off `S`) and acts on the
`π`-eigenspace of `M` by the scalar `a π`. Then the relative congruence quotient along `S` has
length at most the sum over `π ∈ S` of the rank of the `π`-eigenspace times the colength of
`a π`. Nothing is asked of `α π` on the eigenspaces of the other points of `S`. -/
theorem length_quot_annihilators_le_sum_rank_mul_of_endomorphisms_of_le_ker
    (S : Finset X) (α : X → Module.End A M) (a : X → O)
    (hkill : ∀ π ∈ S, torsionBySet A M (A.supportedIdeal S) ≤ LinearMap.ker (α π))
    (hact : ∀ π ∈ S, ∀ m ∈ torsionBySet A M {f : A | (f : X → O) π = 0}, α π m = a π • m) :
    Module.length O (M ⧸ A.relCongruenceSubmodule M S) ≤
      ∑ π ∈ S,
        (Module.finrank O
            ((Submodule.torsionBySet A M {f : A | (f : X → O) π = 0}).restrictScalars O) : ℕ∞) *
          Module.length O (O ⧸ Ideal.span {a π}) := by
  refine length_quot_le_sum_finrank_mul_length
    (torsionBySet_supportedIdeal_le_relCongruenceSubmodule _) _
    fun x hx T b hb n hn ↦ ?_
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  rw [mul_smul]
  refine Submodule.smul_mem _ c ?_
  -- `a x • n = (a x • n - α x n) + α x n`
  refine mem_sup.mpr ⟨a x • n - α x n, (Submodule.restrictScalars_mem _ _ _).mpr ?_, α x n, ?_,
    sub_add_cancel _ _⟩
  · -- an element `g` supported on `insert x T` sends `n` into the `x`-eigenspace, on which
    -- `α x` is multiplication by `a x`
    refine (mem_torsionBySet_iff _ _).mpr fun g ↦ ?_
    rw [smul_sub, smul_comm (g : A) (a x) n, ← LinearMap.map_smul, hact x hx _
      (smul_mem_torsionBySet_eval_eq_zero g.property hn), sub_self]
  · -- an element `g` vanishing on `S` sends `n` into the torsion of the functions supported on
    -- `S`, which `α x` kills
    refine torsionBySet_supportedIdeal_compl_le_relCongruenceSubmodule _
      ((Submodule.restrictScalars_mem _ _ _).mpr
        ((mem_torsionBySet_iff _ _).mpr fun g ↦ ?_))
    have hg := smul_mem_torsionBySet_supportedIdeal_compl (M := M) g.property n
    rw [compl_compl] at hg
    rw [← LinearMap.map_smul]
    exact hkill x hx hg

/-- **Length bound for a family of endomorphisms**, with pointwise hypotheses. Let `A` separate
the points of the finite type `X`, let `S` be a finite set of points and, for each `π ∈ S`, let
`α π` be an `A`-linear endomorphism of `M` that kills the `x`-eigenspace of `M` for every
`x ∉ S` and acts on the `π`-eigenspace by the scalar `a π`. Then the relative congruence quotient
along `S` has length at most the sum over `π ∈ S` of the rank of the `π`-eigenspace times the
colength of `a π`. Nothing is asked of `α π` on the eigenspaces of the other points of `S`. -/
theorem length_quot_annihilators_le_sum_rank_mul_of_endomorphisms [Finite X]
    (hsep : (A : Set (X → O)).SeparatesPoints)
    (S : Finset X) (α : X → Module.End A M) (a : X → O)
    (hkill : ∀ π ∈ S, ∀ x ∉ S,
      torsionBySet A M {f : A | (f : X → O) x = 0} ≤ LinearMap.ker (α π))
    (hact : ∀ π ∈ S, ∀ m ∈ torsionBySet A M {f : A | (f : X → O) π = 0}, α π m = a π • m) :
    Module.length O (M ⧸ A.relCongruenceSubmodule M S) ≤
      ∑ π ∈ S,
        (Module.finrank O
            ((Submodule.torsionBySet A M {f : A | (f : X → O) π = 0}).restrictScalars O) : ℕ∞) *
          Module.length O (O ⧸ Ideal.span {a π}) := by
  exact length_quot_annihilators_le_sum_rank_mul_of_endomorphisms_of_le_ker S α a
    (fun π hπ ↦ torsionBySet_supportedIdeal_le_ker_of_forall hsep (hkill π hπ)) hact

end Ring

end Subalgebra
