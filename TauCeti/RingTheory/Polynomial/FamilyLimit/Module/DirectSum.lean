/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Module
public import TauCeti.RingTheory.Polynomial.FamilyLimit.Module

/-!
# Polynomial-family limits of direct sums, and the failure of exactness

Let `g : ι → R[X]` be a family of polynomials over a commutative ring. For a family `A k` of
`R[X]`-modules, the limit `lim_i N/(g i)N` of the direct sum `N = ⨁ k, A k` lies between the direct
sum and the product of the limits of the `A k`. It consists of the *null families*: the families
`x k ∈ lim_i (A k)/(g i)(A k)` such that, for every `i`, all but finitely many `x k` vanish modulo
`g i` (`TauCeti.PolyFamilyLimitModule.directSumEquiv`). The finite set of exceptions may grow with
`i`. When all the `A k` are the same module, the null families are the summable ones
(`TauCeti.PolyFamilyLimitModule.mem_nullFamilies_iff_summable`), and when they are all `R[X]`, they
are families in the limit ring `lim_i R[X]/(g i)` (`TauCeti.PolyFamilyLimit.directSumSelfEquiv`).

In contrast to `M ↦ lim_i M[q]/(g i)M[q]` on `R`-modules `M`, which is exact along a chain of monic
polynomials (`TauCeti.PolyFamilyLimitModule.map_mapLinear_exact`), the functor `N ↦ lim_i N/(g i)N`
on all `R[X]`-modules need not be exact in the middle. It fails to be so whenever there are
infinitely many polynomials `p k` such that every `g i` divides all but finitely many of them, and a
module `N` with nonzero limit on which every `p k` acts injectively. Consider the exact pair
`⨁ N → ⨁ N → ⨁ N/(p k)N` whose first map multiplies the `k`-th summand by `p k`. For a nonzero `x`
in the limit of `N`, the family `(p k • x)` is null and dies in the limit of the cokernel. Its only
preimage in the product is the constant family `x`, which is not null
(`TauCeti.PolyFamilyLimitModule.not_exact_map_lmap_lsmul`).

## Main definitions

* `TauCeti.PolyFamilyLimitModule.nullFamilies g A`: the null families in `∏ k, lim_i A k/(g i)A k`.
* `TauCeti.PolyFamilyLimitModule.directSumEquiv g A`: the limit of `⨁ k, A k` is the module of null
  families, linearly over the limit ring.
* `TauCeti.PolyFamilyLimit.nullFamilies g κ`, `TauCeti.PolyFamilyLimit.directSumSelfEquiv g κ`: the
  same for families in the limit ring and the direct sum of copies of `R[X]`.

## Main results

* `TauCeti.PolyFamilyLimitModule.coe_directSumEquiv_apply`,
  `TauCeti.PolyFamilyLimitModule.map_component_directSumEquiv_symm`,
  `TauCeti.PolyFamilyLimit.coe_directSumSelfEquiv_apply`,
  `TauCeti.PolyFamilyLimit.map_component_directSumSelfEquiv_symm`: both descriptions are given by
  the components, in both directions.
* `TauCeti.PolyFamilyLimitModule.proj_eq_mk_iff_forall_component`: representatives of the
  coordinates of an element of the limit of a direct sum are detected on components.
* `TauCeti.PolyFamilyLimitModule.proj_directSumEquiv_symm`,
  `TauCeti.PolyFamilyLimit.proj_directSumSelfEquiv`,
  `TauCeti.PolyFamilyLimit.proj_directSumSelfEquiv_symm`: their coordinates, in terms of
  representatives.
* `TauCeti.PolyFamilyLimitModule.not_exact_map_lmap_lsmul`: under these conditions on `g`, the limit
  does not preserve exactness.
-/

public section

open Filter Polynomial
open scoped DirectSum

namespace TauCeti

variable {R ι κ : Type*} [CommRing R] {g : ι → R[X]}

namespace PolyFamilyLimitModule

variable {A : κ → Type*} [∀ k, AddCommGroup (A k)] [∀ k, Module R[X] (A k)]

/-! ### Null families -/

variable (g A) in
/-- The *null families* in `∏ k, lim_i A k/(g i)A k`: the families `x` such that, for every `i`, all
but finitely many of the `x k` vanish modulo `g i`. -/
def nullFamilies : Submodule (PolyFamilyLimit g) (∀ k, PolyFamilyLimitModule g (A k)) where
  carrier := {x | ∀ i, ∀ᶠ k in cofinite, proj i (x k) = 0}
  add_mem' hx hy i := by
    filter_upwards [hx i, hy i] with k hxk hyk
    rw [Pi.add_apply, map_add, hxk, hyk, add_zero]
  zero_mem' i := .of_forall fun _ ↦ by rw [Pi.zero_apply, map_zero]
  smul_mem' a x hx i := by
    filter_upwards [hx i] with k hxk
    rw [Pi.smul_apply, proj_smul, hxk, smul_zero]

/-- A family is null exactly when, for every `i`, all but finitely many of its members vanish modulo
`g i`. -/
theorem mem_nullFamilies {x : ∀ k, PolyFamilyLimitModule g (A k)} :
    x ∈ nullFamilies g A ↔ ∀ i, ∀ᶠ k in cofinite, proj i (x k) = 0 :=
  Iff.rfl

/-- A family in the limit of one module is null exactly when it is summable. -/
theorem mem_nullFamilies_iff_summable {N : Type*} [AddCommGroup N] [Module R[X] N]
    {x : κ → PolyFamilyLimitModule g N} : x ∈ nullFamilies g (fun _ : κ ↦ N) ↔ Summable x :=
  mem_nullFamilies.trans summable_iff_forall_eventually_proj_eq_zero.symm

/-! ### The limit of a direct sum -/

/-- An element `v` of the direct sum represents the coordinate at `i` of an element `x` of the limit
exactly when every component of `v` represents the coordinate at `i` of that component of `x`. -/
theorem proj_eq_mk_iff_forall_component {i : ι} {x : PolyFamilyLimitModule g (⨁ k, A k)}
    {v : ⨁ k, A k} : proj i x = Submodule.Quotient.mk v ↔
      ∀ k, proj i (map g (DirectSum.component R[X] κ A k) x) = Submodule.Quotient.mk (v k) := by
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (proj i x)
  rw [← hw, Submodule.Quotient.eq, Ideal.mem_smul_top_directSum_iff]
  refine forall_congr' fun k ↦ ?_
  rw [proj_map_of_proj_eq_mk _ hw.symm, Submodule.Quotient.eq, ← DirectSum.apply_eq_component,
    DirectSum.sub_apply]

/-- The components of an element of the limit of a direct sum form a null family. -/
theorem map_component_mem_nullFamilies (x : PolyFamilyLimitModule g (⨁ k, A k)) :
    (fun k ↦ map g (DirectSum.component R[X] κ A k) x) ∈ nullFamilies g A := fun i ↦ by
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (proj i x)
  filter_upwards [DirectSum.exists_coe_eq_iff.1 ⟨v, rfl⟩] with k hk
  rw [proj_map_of_proj_eq_mk _ hv.symm, ← DirectSum.apply_eq_component, hk,
    Submodule.Quotient.mk_zero]

/-- The null family of the components of an element of the limit of a direct sum. -/
private noncomputable def toNullFamilies :
    PolyFamilyLimitModule g (⨁ k, A k) →ₗ[PolyFamilyLimit g] nullFamilies g A where
  toFun x := ⟨fun k ↦ map g (DirectSum.component R[X] κ A k) x, map_component_mem_nullFamilies x⟩
  map_add' x y := Subtype.ext (funext fun _ ↦ map_add _ x y)
  map_smul' a x := Subtype.ext (funext fun _ ↦ map_smul _ a x)

private theorem toNullFamilies_injective :
    Function.Injective (toNullFamilies (g := g) (A := A)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ext fun i ↦ ?_
  rw [map_zero, ← Submodule.Quotient.mk_zero, proj_eq_mk_iff_forall_component]
  intro k
  have hxk : map g (DirectSum.component R[X] κ A k) x = 0 := congrFun (congrArg Subtype.val hx) k
  rw [hxk, map_zero, DirectSum.zero_apply, Submodule.Quotient.mk_zero]

private theorem toNullFamilies_surjective :
    Function.Surjective (toNullFamilies (g := g) (A := A)) := by
  rintro ⟨y, hy⟩
  -- The coordinates of `y` at `i` are the classes of the components of a vector `v i`.
  have hv (i : ι) : ∃ v : ⨁ k, A k, ∀ k, Submodule.Quotient.mk (v k) = proj i (y k) := by
    obtain ⟨w, hw⟩ := DirectSum.exists_coe_eq_iff.2 (hy i)
    obtain ⟨v, rfl⟩ := (DirectSum.lmap_surjective fun k ↦
      (Ideal.span {g i} • ⊤ : Submodule R[X] (A k)).mkQ).2
        (fun k ↦ Submodule.mkQ_surjective _) w
    exact ⟨v, fun k ↦ congrFun hw k⟩
  choose v hv using hv
  have hcompat : (fun i ↦ Submodule.Quotient.mk (v i)) ∈ polyFamilyModuleCompat g (⨁ k, A k) := by
    refine mem_polyFamilyModuleCompat.2 fun i j h ↦ ?_
    rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.eq,
      Ideal.mem_smul_top_directSum_iff]
    intro k
    rw [DirectSum.sub_apply, ← Submodule.Quotient.eq, hv i k, ← factor_proj h (y k), ← hv j k,
      ← Submodule.mkQ_apply, ← Submodule.mkQ_apply, Submodule.factor_mk]
  obtain ⟨x, hx⟩ : ∃ x : PolyFamilyLimitModule g (⨁ k, A k),
      ∀ i, proj i x = Submodule.Quotient.mk (v i) := ⟨⟨_, hcompat⟩, fun i ↦ proj_mk i _ hcompat⟩
  refine ⟨x, Subtype.ext (funext fun k ↦ ext fun i ↦ ?_)⟩
  exact (proj_eq_mk_iff_forall_component.1 (hx i) k).trans (hv i k)

variable (g A) in
/-- **The limit of a direct sum.** The limit `lim_i N/(g i)N` of `N = ⨁ k, A k` is the module of
null families in `∏ k, lim_i A k/(g i)A k`: an element corresponds to the family of its
components. -/
noncomputable def directSumEquiv :
    PolyFamilyLimitModule g (⨁ k, A k) ≃ₗ[PolyFamilyLimit g] nullFamilies g A :=
  .ofBijective toNullFamilies ⟨toNullFamilies_injective, toNullFamilies_surjective⟩

/-- The members of the null family of `x` are the components of `x`. -/
@[simp]
theorem coe_directSumEquiv_apply (x : PolyFamilyLimitModule g (⨁ k, A k)) (k : κ) :
    (directSumEquiv g A x : ∀ k, PolyFamilyLimitModule g (A k)) k =
      map g (DirectSum.component R[X] κ A k) x :=
  (rfl)

/-- The components of the element with null family `y` are the members of `y`. -/
@[simp]
theorem map_component_directSumEquiv_symm (y : nullFamilies g A) (k : κ) :
    map g (DirectSum.component R[X] κ A k) ((directSumEquiv g A).symm y) =
      (y : ∀ k, PolyFamilyLimitModule g (A k)) k := by
  rw [← coe_directSumEquiv_apply, LinearEquiv.apply_symm_apply]

/-- If, for every `k`, the component `v k` represents the coordinate at `i` of the member `y k` of a
null family, then `v` represents the coordinate at `i` of the element with null family `y`. -/
theorem proj_directSumEquiv_symm {i : ι} {y : nullFamilies g A} {v : ⨁ k, A k}
    (hv : ∀ k, proj i ((y : ∀ k, PolyFamilyLimitModule g (A k)) k) =
      Submodule.Quotient.mk (v k)) :
    proj i ((directSumEquiv g A).symm y) = Submodule.Quotient.mk v :=
  proj_eq_mk_iff_forall_component.2 fun k ↦ by rw [map_component_directSumEquiv_symm, hv]

/-- A componentwise map of direct sums induces the componentwise map of limits. -/
@[simp]
theorem map_component_map_lmap {B : κ → Type*} [∀ k, AddCommGroup (B k)] [∀ k, Module R[X] (B k)]
    (φ : ∀ k, A k →ₗ[R[X]] B k) (x : PolyFamilyLimitModule g (⨁ k, A k)) (k : κ) :
    map g (DirectSum.component R[X] κ B k) (map g (DirectSum.lmap φ) x) =
      map g (φ k) (map g (DirectSum.component R[X] κ A k) x) := by
  have h : (DirectSum.component R[X] κ B k).comp (DirectSum.lmap φ) =
      (φ k).comp (DirectSum.component R[X] κ A k) := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, ← DirectSum.apply_eq_component, DirectSum.lmap_apply]
  rw [← LinearMap.comp_apply, ← map_comp, h, map_comp, LinearMap.comp_apply]

/-! ### Failure of exactness -/

/-- **The limit is not exact on `R[X]`-modules.** Let `p k` be infinitely many polynomials such that
every `g i` divides all but finitely many of them, and suppose that they act injectively on the
nonzero limit of `N`. Then, for any linear maps `π k : N → C k`, for instance the quotient maps
`N → N/(p k)N`, the limits do not form an exact pair for the maps
`⨁ k, N → ⨁ k, N → ⨁ k, C k` given on the `k`-th summand by multiplication by `p k` and by `π k`.
Indeed, for `x ≠ 0` in the limit of `N`, the null family `(p k • x)` is not in the range of the
first map, but it is in the kernel of the second as soon as the composite of the two is zero. -/
theorem not_exact_map_lmap_lsmul {N : Type*} [AddCommGroup N] [Module R[X] N] {C : κ → Type*}
    [∀ k, AddCommGroup (C k)] [∀ k, Module R[X] (C k)] [Infinite κ]
    [Nontrivial (PolyFamilyLimitModule g N)] {p : κ → R[X]}
    (hp : ∀ i, ∀ᶠ k in cofinite, g i ∣ p k)
    (hreg : ∀ k, IsSMulRegular (PolyFamilyLimitModule g N) (p k))
    (π : ∀ k, N →ₗ[R[X]] C k) :
    ¬Function.Exact (map g (DirectSum.lmap fun k ↦ LinearMap.lsmul R[X] N (p k)))
      (map g (DirectSum.lmap π)) := by
  intro hexact
  obtain ⟨x, hx⟩ := exists_ne (0 : PolyFamilyLimitModule g N)
  obtain ⟨y, hy⟩ : ∃ y : PolyFamilyLimitModule g (⨁ _ : κ, N),
      ∀ k, map g (DirectSum.component R[X] κ (fun _ ↦ N) k) y = p k • x :=
    ⟨(directSumEquiv g _).symm
      ⟨fun k ↦ p k • x, fun i ↦ (hp i).mono fun _ hk ↦ proj_smul_eq_zero hk x⟩,
      map_component_directSumEquiv_symm _⟩
  -- The composite is zero on the image of `x` in the `k`-th summand.
  have hπx (k : κ) : map g (π k) (p k • x) = 0 := by
    classical
    have hlof : map g (DirectSum.component R[X] κ (fun _ ↦ N) k)
        (map g (DirectSum.lof R[X] κ (fun _ ↦ N) k) x) = x := by
      rw [← LinearMap.comp_apply, ← map_comp, DirectSum.component_comp_lof_same, map_id,
        LinearMap.id_apply]
    have h := congrArg (map g (DirectSum.component R[X] κ C k))
      ((hexact _).2 ⟨map g (DirectSum.lof R[X] κ (fun _ ↦ N) k) x, rfl⟩)
    rwa [map_component_map_lmap, map_component_map_lmap, hlof, map_lsmul, map_zero] at h
  obtain ⟨z, hz⟩ := (hexact y).1 <| (directSumEquiv g C).injective <|
    Subtype.ext <| funext fun k ↦ by
      rw [coe_directSumEquiv_apply, map_component_map_lmap, hy, hπx, map_zero,
        ZeroMemClass.coe_zero, Pi.zero_apply]
  -- Every component of a preimage `z` is `x`, as `p k` acts injectively, so `z` is not null.
  have hzx (k : κ) : map g (DirectSum.component R[X] κ (fun _ ↦ N) k) z = x :=
    hreg k (by simp only [← hy k, ← hz, map_component_map_lmap, map_lsmul])
  refine hx (ext fun i ↦ ?_)
  obtain ⟨k, hk⟩ := (map_component_mem_nullFamilies z i).exists
  rw [← hzx k, hk, map_zero]

end PolyFamilyLimitModule

/-! ### Direct sums of copies of `R[X]` -/

namespace PolyFamilyLimit

open PolyFamilyLimitModule

/-- The *null families* in the limit ring `lim_i R[X]/(g i)`: the families `x` such that, for every
`i`, all but finitely many of the `x k` vanish modulo `g i`. -/
def nullFamilies (g : ι → R[X]) (κ : Type*) :
    Submodule (PolyFamilyLimit g) (κ → PolyFamilyLimit g) where
  carrier := {x | ∀ i, ∀ᶠ k in cofinite, proj i (x k) = 0}
  add_mem' hx hy i := by
    filter_upwards [hx i, hy i] with k hxk hyk
    rw [Pi.add_apply, map_add, hxk, hyk, add_zero]
  zero_mem' i := .of_forall fun _ ↦ by rw [Pi.zero_apply, map_zero]
  smul_mem' a x hx i := by
    filter_upwards [hx i] with k hxk
    rw [Pi.smul_apply, smul_eq_mul, map_mul, hxk, mul_zero]

/-- A family in the limit ring is null exactly when, for every `i`, all but finitely many of its
members vanish modulo `g i`. -/
theorem mem_nullFamilies {x : κ → PolyFamilyLimit g} :
    x ∈ nullFamilies g κ ↔ ∀ i, ∀ᶠ k in cofinite, proj i (x k) = 0 :=
  Iff.rfl

/-- The limit of a direct sum of copies of `R[X]` is the module of null families in the limit ring
`lim_i R[X]/(g i)`. -/
noncomputable def directSumSelfEquiv (g : ι → R[X]) (κ : Type*) :
    PolyFamilyLimitModule g (⨁ _ : κ, R[X]) ≃ₗ[PolyFamilyLimit g] nullFamilies g κ :=
  (directSumEquiv g fun _ ↦ R[X]).trans <|
    (LinearEquiv.piCongrRight fun _ ↦
      (LinearEquiv.refl R[X] R[X]).polyFamilyLimitModuleEquiv.symm).ofSubmodules _ _ <| by
        rw [Submodule.map_equiv_eq_comap_symm]
        ext x
        rw [Submodule.mem_comap, PolyFamilyLimitModule.mem_nullFamilies, mem_nullFamilies]
        refine forall_congr' fun i ↦ eventually_congr (.of_forall fun k ↦ ?_)
        exact (congrArg (· = 0)
          (LinearEquiv.proj_polyFamilyLimitModuleEquiv _ i (x k))).to_iff.trans
            (LinearEquiv.map_eq_zero_iff _)

/-- The `k`-th member of the null family of `x` is the `k`-th component of `x`, under the
identification of the limit of the module `R[X]` with the limit ring. -/
theorem coe_directSumSelfEquiv_apply (x : PolyFamilyLimitModule g (⨁ _ : κ, R[X])) (k : κ) :
    (directSumSelfEquiv g κ x : κ → PolyFamilyLimit g) k =
      (LinearEquiv.refl R[X] R[X]).polyFamilyLimitModuleEquiv.symm
        (PolyFamilyLimitModule.map g (DirectSum.component R[X] κ (fun _ ↦ R[X]) k) x) :=
  -- This is how the composite of equivalences defining `directSumSelfEquiv` acts.
  (rfl)

/-- The `k`-th component of the element with null family `y` is the member `y k`, under the
identification of the limit ring with the limit of the module `R[X]`. -/
@[simp]
theorem map_component_directSumSelfEquiv_symm (y : nullFamilies g κ) (k : κ) :
    PolyFamilyLimitModule.map g (DirectSum.component R[X] κ (fun _ ↦ R[X]) k)
        ((directSumSelfEquiv g κ).symm y) =
      (LinearEquiv.refl R[X] R[X]).polyFamilyLimitModuleEquiv
        ((y : κ → PolyFamilyLimit g) k) := by
  rw [← LinearEquiv.symm_apply_eq, ← coe_directSumSelfEquiv_apply, LinearEquiv.apply_symm_apply]

/-- If `v` represents the coordinate at `i` of `x`, the `k`-th member of the null family of `x` has
the residue of the component `v k` as its coordinate at `i`. -/
theorem proj_directSumSelfEquiv {i : ι} {x : PolyFamilyLimitModule g (⨁ _ : κ, R[X])}
    {v : ⨁ _ : κ, R[X]} (hv : PolyFamilyLimitModule.proj i x = Submodule.Quotient.mk v) (k : κ) :
    proj i ((directSumSelfEquiv g κ x : κ → PolyFamilyLimit g) k) = AdjoinRoot.mk (g i) (v k) := by
  rw [coe_directSumSelfEquiv_apply, LinearEquiv.proj_polyFamilyLimitModuleEquiv_symm,
    proj_map_of_proj_eq_mk _ hv, LinearEquiv.symm_apply_eq, LinearEquiv.quotientSMulTopEquiv_mk,
    LinearEquiv.refl_apply, DirectSum.apply_eq_component R[X]]

/-- If, for every `k`, the component `v k` represents the coordinate at `i` of the member `y k` of a
null family, then `v` represents the coordinate at `i` of the element with null family `y`. -/
theorem proj_directSumSelfEquiv_symm {i : ι} {y : nullFamilies g κ} {v : ⨁ _ : κ, R[X]}
    (hv : ∀ k, proj i ((y : κ → PolyFamilyLimit g) k) = AdjoinRoot.mk (g i) (v k)) :
    PolyFamilyLimitModule.proj i ((directSumSelfEquiv g κ).symm y) = Submodule.Quotient.mk v :=
  proj_eq_mk_iff_forall_component.2 fun k ↦ by
    rw [map_component_directSumSelfEquiv_symm, LinearEquiv.proj_polyFamilyLimitModuleEquiv, hv,
      LinearEquiv.quotientSMulTopEquiv_mk, LinearEquiv.refl_apply]

/-- An element `a` of the limit ring multiplies every member of a null family by `a`. -/
theorem coe_directSumSelfEquiv_smul (a : PolyFamilyLimit g)
    (x : PolyFamilyLimitModule g (⨁ _ : κ, R[X])) (k : κ) :
    (directSumSelfEquiv g κ (a • x) : κ → PolyFamilyLimit g) k =
      a * (directSumSelfEquiv g κ x : κ → PolyFamilyLimit g) k := by
  rw [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- The null family of the image of `v ∈ ⨁ k, R[X]` consists of the images of its components. -/
@[simp]
theorem coe_directSumSelfEquiv_of (v : ⨁ _ : κ, R[X]) (k : κ) :
    (directSumSelfEquiv g κ (of g _ v) : κ → PolyFamilyLimit g) k = fromPoly g (v k) :=
  ext fun i ↦ by rw [proj_directSumSelfEquiv (proj_of i v), proj_fromPoly]

end PolyFamilyLimit

end TauCeti
