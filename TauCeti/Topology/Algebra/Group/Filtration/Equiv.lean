/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
public import TauCeti.Topology.Algebra.Group.Filtration.Basic

/-!
# Filtered isomorphisms of topological groups

A continuous group isomorphism is filtered on a set of indices when it carries each specified
step onto the step at the same index. For upper ramification filtrations, the choice of index
set distinguishes preservation of inertia from preservation of the positive-index steps.

The filtered isomorphisms are closed under composition and inversion. Inner automorphisms
preserve every index because the steps are normal. The automorphisms preserving a filtration
on the chosen indices form the subgroup `TauCeti.filteredAut`.

## References

* S. Mochizuki, *A version of the Grothendieck conjecture for p-adic local fields*,
  Internat. J. Math. **8** (1997), 499–506, Definition 2.3.
* S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local fields*,
  J. London Math. Soc. (2) **112** (2025), e70402, §2.
-/

public section

namespace TauCeti

variable {G H K L : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group K] [TopologicalSpace K] [Group L] [TopologicalSpace L]
  {F : GroupFiltration G} {F' : GroupFiltration H} {F'' : GroupFiltration K}
  {F₄ : GroupFiltration L} {S T : Set ℝ}

/-- The isomorphism `e` carries the steps of `F` onto the steps of `F'` at every index in `S`. -/
def IsFiltered (F : GroupFiltration G) (F' : GroupFiltration H) (S : Set ℝ) (e : G ≃ₜ* H) :
    Prop :=
  ∀ u ∈ S, (F u).map e.toMulEquiv.toMonoidHom = F' u

/-- An isomorphism is filtered exactly when it maps each specified step onto its
counterpart. -/
theorem isFiltered_iff_map_eq {e : G ≃ₜ* H} :
    IsFiltered F F' S e ↔ ∀ u ∈ S, (F u).map e.toMulEquiv.toMonoidHom = F' u :=
  Iff.rfl

/-- An isomorphism is filtered exactly when membership in each specified step is preserved
and reflected. -/
theorem isFiltered_iff {e : G ≃ₜ* H} :
    IsFiltered F F' S e ↔ ∀ u ∈ S, ∀ x, e x ∈ F' u ↔ x ∈ F u := by
  constructor
  · intro h u hu x
    rw [← h u hu, Subgroup.mem_map_equiv]
    simp
  · intro h u hu
    ext y
    rw [Subgroup.mem_map_equiv]
    exact (h u hu (e.symm y)).symm.trans (by rw [e.apply_symm_apply])

namespace IsFiltered

/-- A filtered isomorphism maps a specified step onto its counterpart. -/
theorem map_eq {e : G ≃ₜ* H} (he : IsFiltered F F' S e) {u : ℝ} (hu : u ∈ S) :
    (F u).map e.toMulEquiv.toMonoidHom = F' u :=
  he u hu

/-- Restrict the set of indices at which an isomorphism is filtered. -/
theorem mono {e : G ≃ₜ* H} (he : IsFiltered F F' S e) (hTS : T ⊆ S) :
    IsFiltered F F' T e :=
  fun _ hu ↦ he.map_eq (hTS hu)

/-- The identity preserves all steps. -/
@[simp]
theorem refl : IsFiltered F F S (ContinuousMulEquiv.refl G) :=
  isFiltered_iff.mpr fun _ _ _ ↦ Iff.rfl

/-- The composite of two filtered isomorphisms is filtered on the same set. -/
theorem trans {e : G ≃ₜ* H} {e' : H ≃ₜ* K} (he : IsFiltered F F' S e)
    (he' : IsFiltered F' F'' S e') : IsFiltered F F'' S (e.trans e') :=
  isFiltered_iff.mpr fun u hu x ↦
    (isFiltered_iff.mp he' u hu (e x)).trans (isFiltered_iff.mp he u hu x)

/-- The inverse of a filtered isomorphism is filtered on the same set. -/
theorem symm {e : G ≃ₜ* H} (he : IsFiltered F F' S e) : IsFiltered F' F S e.symm :=
  fun _ hu ↦ (Subgroup.map_symm_eq_iff_map_eq (e := e.toMulEquiv) _).mpr (he.map_eq hu)

end IsFiltered

/-- Inner automorphisms are filtered on every index set. -/
@[simp]
theorem isFiltered_of_conj [SeparatelyContinuousMul G] (g : G) :
    IsFiltered F F S (ContinuousAut.conj g) := fun u _ ↦ by
  have hconj : (ContinuousAut.conj g).toMulEquiv = MulAut.conj g :=
    ContinuousAut.toMulEquiv_conj g
  rw [hconj]
  exact Subgroup.Normal.map_conj_eq (F u) g

open scoped Pointwise in
/-- The subgroup of continuous automorphisms preserving the filtration at each index in `S`. -/
def filteredAut (F : GroupFiltration G) (S : Set ℝ) : Subgroup (ContinuousAut G) :=
  ⨅ u : S, MulAction.stabilizer (ContinuousAut G) (F u)

open scoped Pointwise in
/-- Membership in `filteredAut F S` is the filteredness condition for an automorphism. -/
@[simp]
theorem mem_filteredAut {e : ContinuousAut G} : e ∈ filteredAut F S ↔ IsFiltered F F S e := by
  have haction : MulDistribMulAction.toMonoidEnd (ContinuousAut G) G e =
      e.toMulEquiv.toMonoidHom := MonoidHom.ext fun x ↦ ContinuousAut.smul_def G e x
  simp only [filteredAut, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff,
    Subgroup.pointwise_smul_def, haction, Subtype.forall, IsFiltered]

/-- Continuous group isomorphisms filtered on the specified set of indices. -/
abbrev FilteredEquiv (F : GroupFiltration G) (F' : GroupFiltration H) (S : Set ℝ) :=
  {e : G ≃ₜ* H // IsFiltered F F' S e}

namespace FilteredEquiv

/-- The identity filtered isomorphism. -/
def refl (F : GroupFiltration G) (S : Set ℝ) : FilteredEquiv F F S :=
  ⟨ContinuousMulEquiv.refl G, IsFiltered.refl⟩

@[simp]
theorem coe_refl : (refl F S : G ≃ₜ* G) = ContinuousMulEquiv.refl G :=
  (rfl)

/-- Composition of filtered isomorphisms. -/
def trans (e : FilteredEquiv F F' S) (e' : FilteredEquiv F' F'' S) : FilteredEquiv F F'' S :=
  ⟨e.val.trans e'.val, e.property.trans e'.property⟩

@[simp]
theorem coe_trans (e : FilteredEquiv F F' S) (e' : FilteredEquiv F' F'' S) :
    (e.trans e' : G ≃ₜ* K) = e.val.trans e'.val :=
  (rfl)

/-- The inverse filtered isomorphism. -/
def symm (e : FilteredEquiv F F' S) : FilteredEquiv F' F S :=
  ⟨e.val.symm, e.property.symm⟩

@[simp]
theorem coe_symm (e : FilteredEquiv F F' S) : (e.symm : H ≃ₜ* G) = e.val.symm :=
  (rfl)

/-- A composite of filtered isomorphisms carrying `N` onto `N'` and `N'` onto `N''` carries `N`
onto `N''`. -/
theorem map_trans_eq {N : Subgroup G} {N' : Subgroup H} {N'' : Subgroup K}
    (e : FilteredEquiv F F' S) (f : FilteredEquiv F' F'' S)
    (h : N.map e.val.toMulEquiv.toMonoidHom = N') (h' : N'.map f.val.toMulEquiv.toMonoidHom = N'') :
    N.map (e.trans f).val.toMulEquiv.toMonoidHom = N'' := by
  rw [← h', ← h, Subgroup.map_map]
  exact congrArg (Subgroup.map · N) (MonoidHom.ext fun x ↦ by simp)

/-- Conjugation by an element of the ambient group as a filtered isomorphism. -/
def conj [SeparatelyContinuousMul G] (F : GroupFiltration G) (S : Set ℝ) (g : G) :
    FilteredEquiv F F S :=
  ⟨ContinuousAut.conj g, isFiltered_of_conj g⟩

@[simp]
theorem coe_conj [SeparatelyContinuousMul G] (g : G) :
    (conj F S g : G ≃ₜ* G) = ContinuousAut.conj g :=
  (rfl)

/-- Conjugation carries every normal subgroup onto itself. -/
theorem map_conj_eq [SeparatelyContinuousMul G] (N : Subgroup G) [N.Normal] (g : G) :
    N.map (conj F S g).val.toMulEquiv.toMonoidHom = N :=
  (congrArg (Subgroup.map · N) (MonoidHom.ext fun x ↦ by simp)).trans
    (Subgroup.Normal.map_conj_eq N g)

/-- Composition of filtered isomorphisms is associative. -/
theorem trans_assoc (e : FilteredEquiv F F' S) (f : FilteredEquiv F' F'' S)
    (g : FilteredEquiv F'' F₄ S) : (e.trans f).trans g = e.trans (f.trans g) :=
  Subtype.ext (ContinuousMulEquiv.ext fun x ↦ by simp)

@[simp]
theorem refl_trans (e : FilteredEquiv F F' S) : (refl F S).trans e = e :=
  Subtype.ext (ContinuousMulEquiv.ext fun x ↦ by simp)

@[simp]
theorem trans_refl (e : FilteredEquiv F F' S) : e.trans (refl F' S) = e :=
  Subtype.ext (ContinuousMulEquiv.ext fun x ↦ by simp)

@[simp]
theorem trans_symm (e : FilteredEquiv F F' S) : e.trans e.symm = refl F S :=
  Subtype.ext (by simp)

@[simp]
theorem symm_trans (e : FilteredEquiv F F' S) : e.symm.trans e = refl F' S :=
  Subtype.ext (by simp)

@[simp]
theorem symm_symm (e : FilteredEquiv F F' S) : e.symm.symm = e :=
  Subtype.ext (by simp)

end FilteredEquiv

end TauCeti
