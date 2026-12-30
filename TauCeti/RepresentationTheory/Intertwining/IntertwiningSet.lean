/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Mackey

/-!
# The elements of a group that intertwine a representation of a subgroup

Let `H` be a subgroup of a group `G` and `σ` a representation of `H` on `V`. An element `g` of `G`
*intertwines* `σ` if there is a nonzero linear map `f : V → V` with `f (σ(h) v) = σ(g h g⁻¹) (f v)`
for all `h` in `H ∩ g⁻¹ H g`: a nonzero equivariant map, on that subgroup, from `σ` to its conjugate
by `g`. The set of these elements is `Representation.intertwiningSet σ`. It is a union of double
cosets of `H`, which is empty for `V = 0` and otherwise contains `H` and its centralizer. For a
finite-dimensional representation over a field, `TauCeti.MackeyDisjoint` at `s` says that `s⁻¹` is
not in this set (`FDRep.mackeyDisjoint_iff_inv_notMem_intertwiningSet`).

The values at `g` of an `H`-map from `σ` to the functions on `G` with `F (h x) = σ(h) (F x)` form
such a map `f`. So these values vanish unless `g` intertwines `σ`.

## Main definitions

* `Representation.intertwiningSet σ`: the elements of `G` that intertwine `σ`.

## Main results

* `Representation.mem_intertwiningSet_iff_exists_intertwiningMap`: the definition in terms of
  intertwining maps from the restriction of `σ` to `H ∩ g⁻¹ H g` to
  `Representation.mackeyRep σ H g⁻¹`.
* `Representation.intertwiningSet_nonempty_iff`: the set is nonempty exactly when `V ≠ 0`.
* `Representation.coe_subset_intertwiningSet`, `Representation.centralizer_subset_intertwiningSet`:
  it contains `H` and the centralizer of `H` when `V ≠ 0`.
* `Representation.intertwiningSet_eq_univ_of_isTrivial`: every element intertwines a nonzero trivial
  representation.
* `Representation.IntertwiningMap.apply_val_eq_zero_of_notMem_intertwiningSet`: an `H`-map from `σ`
  to its coinduced representation takes values that vanish at the elements not intertwining `σ`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §11.1.
-/

public section

open TauCeti

namespace Representation

variable {A G V W : Type*} [Semiring A] [Group G] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W] {H : Subgroup G}

/-- The elements `g` of `G` that **intertwine** the representation `σ` of the subgroup `H`: those
for which there is a nonzero linear map `f` with `f (σ(h) v) = σ(g h g⁻¹) (f v)` whenever `h` and
`h' = g h g⁻¹` both lie in `H`. -/
def intertwiningSet (σ : Representation A H V) : Set G :=
  {g | ∃ f : V →ₗ[A] V, f ≠ 0 ∧ ∀ h h' : H, (h' : G) * g = g * h → ∀ v, f (σ h v) = σ h' (f v)}

variable {σ : Representation A H V} {τ : Representation A H W} {g : G}

variable (σ) in
theorem intertwiningSet_def : σ.intertwiningSet =
    {g | ∃ f : V →ₗ[A] V, f ≠ 0 ∧ ∀ h h' : H, (h' : G) * g = g * h → ∀ v, f (σ h v) = σ h' (f v)} :=
  (rfl)

theorem mem_intertwiningSet_iff : g ∈ σ.intertwiningSet ↔
    ∃ f : V →ₗ[A] V, f ≠ 0 ∧ ∀ h h' : H, (h' : G) * g = g * h → ∀ v, f (σ h v) = σ h' (f v) :=
  Iff.rfl

/-- An element `g` intertwines `σ` exactly when there is a nonzero intertwining map, on
`H ∩ g⁻¹ H g`, from `σ` to the representation `y ↦ σ(g y g⁻¹)`. -/
theorem mem_intertwiningSet_iff_exists_intertwiningMap : g ∈ σ.intertwiningSet ↔
    ∃ f : IntertwiningMap (σ.comp ((mackeySubgroup g⁻¹ H H).subgroupOf H).subtype)
      (σ.mackeyRep H g⁻¹), f ≠ 0 := by
  refine ⟨fun ⟨f, hf, h⟩ ↦ ⟨f.intertwiningMap_of_isIntertwiningMap _ _ fun y v ↦ h _ _ ?_ v,
    fun h0 ↦ hf (congrArg IntertwiningMap.toLinearMap h0)⟩,
    fun ⟨f, hf⟩ ↦ ⟨f.toLinearMap, fun h0 ↦ hf (IntertwiningMap.ext h0), fun h h' hh v ↦ ?_⟩⟩
  · simp [coe_mackeyToH_apply]
  · have hy : h ∈ (mackeySubgroup g⁻¹ H H).subgroupOf H :=
      Subgroup.mem_subgroupOf.2 (mem_mackeySubgroup_iff.2 ⟨h.property, by
        rw [inv_inv, ← hh, mul_inv_cancel_right]
        exact h'.property⟩)
    let y : (mackeySubgroup g⁻¹ H H).subgroupOf H := ⟨h, hy⟩
    have hh' : mackeyToH g⁻¹ H H y = h' := Subtype.ext (by
      rw [coe_mackeyToH_apply, inv_inv]
      exact mul_inv_eq_iff_eq_mul.2 hh.symm)
    exact hh' ▸ f.isIntertwining _ _ y v

variable (σ) in
/-- The elements of `H` intertwine every nonzero representation of `H`. -/
theorem coe_subset_intertwiningSet [Nontrivial V] : (H : Set G) ⊆ σ.intertwiningSet := fun g hg ↦ by
  refine ⟨σ ⟨g, hg⟩, LinearMap.ne_zero_of_injective (σ.apply_bijective ⟨g, hg⟩).injective,
    fun h h' hh v ↦ ?_⟩
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
    show h' * ⟨g, hg⟩ = ⟨g, hg⟩ * h from Subtype.ext hh]

variable (σ) in
/-- The elements of `G` commuting with `H` intertwine every nonzero representation of `H`. -/
theorem centralizer_subset_intertwiningSet [Nontrivial V] :
    (Subgroup.centralizer (H : Set G) : Set G) ⊆ σ.intertwiningSet := fun g hg ↦ by
  refine ⟨LinearMap.id, LinearMap.ne_zero_of_injective Function.injective_id, fun h h' hh v ↦ ?_⟩
  rw [← Subgroup.mem_centralizer_iff.1 hg h h.property] at hh
  rw [Subtype.ext (mul_right_cancel hh), LinearMap.id_apply, LinearMap.id_apply]

/-- **Every element intertwines a nonzero trivial representation.** -/
@[simp]
theorem intertwiningSet_eq_univ_of_isTrivial [Nontrivial V] [σ.IsTrivial] :
    σ.intertwiningSet = Set.univ := by
  refine Set.eq_univ_of_forall fun g ↦ ⟨LinearMap.id,
    LinearMap.ne_zero_of_injective Function.injective_id, fun h h' _ v ↦ ?_⟩
  rw [isTrivial_apply σ, isTrivial_apply σ]

variable (σ) in
/-- No element intertwines the zero representation. -/
@[simp]
theorem intertwiningSet_eq_empty [Subsingleton V] : σ.intertwiningSet = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨f, hf, _⟩ ↦ hf (Subsingleton.elim f 0)

/-- Some element intertwines `σ` exactly when `σ` is nonzero. -/
@[simp]
theorem intertwiningSet_nonempty_iff : σ.intertwiningSet.Nonempty ↔ Nontrivial V := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ⟨1, coe_subset_intertwiningSet σ H.one_mem⟩⟩
  by_contra hV
  have := not_nontrivial_iff_subsingleton.1 hV
  simp at h

/-- The set of elements intertwining `σ` is stable under left multiplication by `H`. -/
@[simp]
theorem coe_mul_mem_intertwiningSet_iff (h : H) :
    (h : G) * g ∈ σ.intertwiningSet ↔ g ∈ σ.intertwiningSet := by
  have key (h : H) {g : G} : g ∈ σ.intertwiningSet → (h : G) * g ∈ σ.intertwiningSet := by
    rintro ⟨f, hf, hfσ⟩
    refine ⟨σ h ∘ₗ f, fun h0 ↦ hf (LinearMap.ext fun v ↦ (σ.apply_bijective h).injective ?_),
      fun a b hab v ↦ ?_⟩
    · simpa using LinearMap.congr_fun h0 v
    · have := hfσ a (h⁻¹ * b * h) (by simp [mul_assoc, hab]) v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, this]
      simp only [← mul_apply_eq_comp (σ _)]
      simp [mul_assoc]
  exact ⟨fun hg ↦ by simpa using key h⁻¹ hg, key h⟩

/-- The set of elements intertwining `σ` is stable under right multiplication by `H`. -/
@[simp]
theorem mul_coe_mem_intertwiningSet_iff (h : H) :
    g * (h : G) ∈ σ.intertwiningSet ↔ g ∈ σ.intertwiningSet := by
  have key (h : H) {g : G} : g ∈ σ.intertwiningSet → g * (h : G) ∈ σ.intertwiningSet := by
    rintro ⟨f, hf, hfσ⟩
    refine ⟨f ∘ₗ σ h, fun h0 ↦ hf (LinearMap.ext fun v ↦ ?_), fun a b hab v ↦ ?_⟩
    · obtain ⟨w, rfl⟩ := (σ.apply_bijective h).surjective v
      exact LinearMap.congr_fun h0 w
    · have := hfσ (h * a * h⁻¹) b (by simp [← mul_assoc, ← hab]) (σ h v)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← this]
      simp only [← mul_apply_eq_comp (σ _), ← map_mul]
      simp
  exact ⟨fun hg ↦ by simpa using key h⁻¹ hg, key h⟩

private theorem Equiv.intertwiningSet_subset (e : σ.Equiv τ) :
    σ.intertwiningSet ⊆ τ.intertwiningSet := by
  intro g hg
  obtain ⟨f, hf⟩ := mem_intertwiningSet_iff_exists_intertwiningMap.1 hg
  refine mem_intertwiningSet_iff_exists_intertwiningMap.2
    ⟨(e.toIntertwiningMap.res (mackeyToH g⁻¹ H H)).comp (f.comp (e.symm.toIntertwiningMap.res _)),
      fun h0 ↦ hf (DFunLike.ext _ _ fun v ↦ e.injective ?_)⟩
  simpa using DFunLike.congr_fun h0 (e v)

/-- Equivalent representations are intertwined by the same elements. -/
theorem Equiv.intertwiningSet_eq (e : σ.Equiv τ) : σ.intertwiningSet = τ.intertwiningSet :=
  e.intertwiningSet_subset.antisymm e.symm.intertwiningSet_subset

/-- **The values of an `H`-map into the coinduced representation intertwine.** Let `F` be an `H`-map
from `σ` to the functions on `G` with `f (h x) = σ(h) (f x)`. If `g` does not intertwine `σ`, then
every function in the image of `F` vanishes at `g`. -/
theorem IntertwiningMap.apply_val_eq_zero_of_notMem_intertwiningSet
    (F : IntertwiningMap σ ((σ.coind H.subtype).comp H.subtype)) (hg : g ∉ σ.intertwiningSet)
    (v : V) : (F v).val g = 0 := by
  -- Restrict to the double coset of `g`, and evaluate at `1`.
  let f := ((σ.mackeyRep H g⁻¹).coindEvalOne ((mackeySubgroup g⁻¹ H H).subgroupOf H).subtype).comp
    (((σ.coindMackeyRes H g⁻¹).comp F).res ((mackeySubgroup g⁻¹ H H).subgroupOf H).subtype)
  have hf : f v = (F v).val g := by simp [f, coindMackeyRes_apply]
  rw [← hf]
  by_contra hv
  exact hg (mem_intertwiningSet_iff_exists_intertwiningMap.2
    ⟨f, fun h0 ↦ hv (DFunLike.congr_fun h0 v)⟩)

end Representation
