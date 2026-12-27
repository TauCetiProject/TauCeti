/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.LinearAlgebra.Finsupp.Pi
import TauCeti.Algebra.Module.Submodule.LinearMap.Basic

/-!
# Hom spaces and direct sums of isotypic components

Mathlib shows that the isotypic components of a module are independent
(`sSupIndep_isotypicComponents`) and, for a semisimple module, span it
(`sSup_isotypicComponents`); it reads off the consequence for endomorphisms
(`IsSemisimpleModule.endAlgEquiv`). This file records the consequence for the module itself: a
semisimple module is the internal direct sum of its isotypic components. When there are finitely
many components, for instance when the module is Noetherian, composing with
`DFinsupp.linearEquivFunOnFintype` presents it as their product.

Maps from a simple module `S` into `M` land in its `S`-isotypic component
(`LinearMap.apply_mem_isotypicComponent`). Restricting the codomain therefore gives an
equivalence of hom spaces, `Submodule.linearMapSubtypeEquiv` applied to that fact, without any
semisimplicity or finiteness assumption on `M`; in particular it preserves `finrank`
(`TauCeti.finrank_linearMap_isotypicComponent`). A map from a semisimple isotypic module into an
isotypic module of a different type is zero (`IsIsotypicOfType.linearMap_eq_zero`), and arbitrary
dependent products (hence direct sums of copies) preserve `IsIsotypicOfType`
(`IsIsotypicOfType.pi`, `IsIsotypicOfType.finsupp`). The family indexed by the nonzero
components is independent (`TauCeti.iSupIndep_isotypicComponents`). Indexing instead by pairwise
non-isomorphic simple modules allows types that do not occur in the module. The resulting family
is still independent (`TauCeti.iSupIndep_isotypicComponent`). In particular, the isotypic
components of two non-isomorphic simple modules are disjoint
(`TauCeti.disjoint_isotypicComponent`), and a module with finitely many isotypic components receives
nonzero maps from only finitely many of a family of pairwise non-isomorphic simple modules
(`TauCeti.finite_setOf_nontrivial_linearMap`).

## Main definitions

* `IsSemisimpleModule.linearEquivIsotypicComponents`: a semisimple module is linearly
  equivalent to the direct sum of its isotypic components.

## Main statements

* `TauCeti.finrank_linearMap_isotypicComponent`: restricting the target to its isotypic
  component preserves the `finrank` of the hom space out of the simple module.

* `TauCeti.isotypicComponent_mem_isotypicComponents_iff`: the `S`-isotypic component of a module
  belongs to `isotypicComponents R M` if and only if it is nonzero.

* `IsIsotypicOfType.linearMap_eq_zero`: a linear map from a semisimple isotypic module into an
  isotypic module of a different type is zero.

* `IsIsotypicOfType.pi`: a dependent product of modules isotypic of type `N` is isotypic of type
  `N`.

* `IsSemisimpleModule.linearEquivIsotypicComponents_symm_apply`,
  `IsSemisimpleModule.linearEquivIsotypicComponents_symm_single`, and
  `IsSemisimpleModule.linearEquivIsotypicComponents_apply_coe`: the equivalence and its inverse
  on general elements and on a single isotypic component.

* `IsSemisimpleModule.isCompl_isotypicComponent_sSup_sdiff`: an isotypic component is
  complementary to the sum of the other isotypic components.

* `IsSemisimpleModule.exists_forall_smul_eq_ite`: for a semisimple module finite over its
  endomorphism ring, an element of the ring acts as the identity on the simple submodules of a
  given type and as zero on all the others, by Jacobson density.

* `IsSemisimpleModule.smul_eq_ite_of_injective`: such an element acts in the same way on every
  simple module embedded in the semisimple module.

* `IsSemisimpleModule.exists_forall_smul_eq_ite_of_pairwise`: for finitely many pairwise
  non-isomorphic simple modules whose product is finite over its endomorphism ring, an element of
  the ring acts as the identity on one of them and as zero on the others.

* `IsSemisimpleRing.smul_eq_ite_of_forall_ideal`: over a semisimple ring one element acts as the
  identity on every simple module of a given type and as zero on every other simple module. Its
  action on any module is the projection onto the isotypic component:
  `isotypicComponent.smul_mem_of_forall_smul_eq_ite` and
  `isotypicComponent.mem_iff_of_forall_smul_eq_ite`.

* `IsIsotypic.isotypicComponents_eq_singleton_top`: a nonzero isotypic semisimple module is its
  only isotypic component.
-/

public section

namespace TauCeti

section Hom

variable {R M S : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup S] [Module R S]

/-- A module is its own isotypic component: the top submodule is isomorphic to the module. -/
@[simp]
theorem isotypicComponent_self_eq_top : isotypicComponent R S S = ⊤ :=
  eq_top_iff.mpr <| (Submodule.le_isotypicComponent ⊤).trans_eq
    Submodule.topEquiv.isotypicComponent_eq

variable [IsSimpleModule R S]

/-- A map out of a simple module takes its values in the isotypic component of that type. -/
theorem _root_.LinearMap.apply_mem_isotypicComponent (f : S →ₗ[R] M) (s : S) :
    f s ∈ isotypicComponent R M S := by
  have h := LinearMap.le_comap_isotypicComponent (M := S) (N := M) S f
  rw [isotypicComponent_self_eq_top] at h
  exact h Submodule.mem_top

/-- The `finrank` of a hom space out of `S` is unchanged by restricting the target to its
`S`-isotypic component, because every map out of `S` lands there. The scalar semiring acts only
on the target; no field or scalar action on `S` is needed. -/
@[simp]
theorem finrank_linearMap_isotypicComponent {k : Type*} [Semiring k] [SMul k R] [Module k M]
    [IsScalarTower k R M] [SMulCommClass R k M] :
    Module.finrank k (S →ₗ[R] isotypicComponent R M S) = Module.finrank k (S →ₗ[R] M) :=
  ((isotypicComponent R M S).linearMapSubtypeEquiv k
    LinearMap.apply_mem_isotypicComponent).finrank_eq

/-- For a simple module `S`, the `S`-isotypic component of `M` belongs to `isotypicComponents R M`
if and only if it is nonzero. -/
theorem isotypicComponent_mem_isotypicComponents_iff :
    isotypicComponent R M S ∈ isotypicComponents R M ↔ isotypicComponent R M S ≠ ⊥ :=
  ⟨fun h ↦ (bot_lt_isotypicComponents h).ne', fun hne ↦ by_contra fun hc ↦
    hne (sSup_eq_bot.mpr fun m ⟨e⟩ ↦ absurd ⟨m, .congr e, e.isotypicComponent_eq.symm⟩ hc)⟩

end Hom

/-- The nonzero isotypic components of any module form an independent family indexed by
the components themselves. -/
theorem iSupIndep_isotypicComponents (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    iSupIndep fun c : isotypicComponents R M ↦ c.val :=
  (sSupIndep_iff _).mp (sSupIndep_isotypicComponents R M)

end TauCeti

namespace IsIsotypicOfType

variable {R : Type*} [Ring R]

/-- A linear map from a semisimple isotypic module into an isotypic module of a different type is
zero. Neither the target nor the indexing types need to be simple or semisimple. -/
theorem linearMap_eq_zero {P M S N : Type*} [AddCommGroup P] [Module R P] [IsSemisimpleModule R P]
    [AddCommGroup M] [Module R M] [AddCommGroup S] [Module R S] [AddCommGroup N] [Module R N]
    (hP : IsIsotypicOfType R P S) (hM : IsIsotypicOfType R M N)
    (hne : ¬ Nonempty (S ≃ₗ[R] N)) (f : P →ₗ[R] M) : f = 0 := by
  rw [← LinearMap.ker_eq_top, eq_top_iff, ← IsSemisimpleModule.sSup_simples_eq_top, sSup_le_iff]
  rintro T hT
  have : IsSimpleModule R T := hT
  obtain hinj | hzero := (f ∘ₗ T.subtype).injective_or_eq_zero
  · let e := LinearEquiv.ofInjective _ hinj
    have : IsSimpleModule R (LinearMap.range (f ∘ₗ T.subtype)) := .congr e.symm
    exact False.elim (hne ⟨(hP T).some.symm.trans (e.trans (hM _).some)⟩)
  · exact fun x hx ↦ LinearMap.congr_fun hzero ⟨x, hx⟩

/-- An arbitrary dependent product of modules isotypic of type `N` is isotypic of type `N`.
No semisimplicity or finiteness assumption on the factors or index type is required. -/
theorem pi {ι : Type*} {M : ι → Type*} {N : Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [AddCommGroup N] [Module R N] (h : ∀ i, IsIsotypicOfType R (M i) N) :
    IsIsotypicOfType R (∀ i, M i) N := by
  intro T _
  by_contra hne
  have := IsSimpleModule.nontrivial R T
  obtain ⟨x, hx⟩ := exists_ne (0 : T)
  exact hx (Subtype.ext (funext fun i ↦
    LinearMap.congr_fun
      ((of_isSimpleModule R T).linearMap_eq_zero (h i) hne ((LinearMap.proj i).comp T.subtype)) x))

/-- A direct sum of copies of an isotypic module has the same simple type.
No semisimplicity or finiteness assumption on the summands is required. -/
theorem finsupp {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : IsIsotypicOfType R M N) (ι : Type*) :
    IsIsotypicOfType R (ι →₀ M) N :=
  (pi fun _ : ι ↦ h).of_injective Finsupp.lcoeFun DFunLike.coe_injective

/-- **Schur's lemma for multiples of simple modules.** If direct sums of copies of the simple
modules `V` and `V'` are isomorphic, with at least one copy of `V`, then `V ≅ V'`. -/
theorem _root_.LinearEquiv.nonempty_linearEquiv_of_finsupp {V V' ι ι' : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] [IsSimpleModule R V]
    [IsSimpleModule R V'] [Nonempty ι] (e : (ι →₀ V) ≃ₗ[R] (ι' →₀ V')) :
    Nonempty (V ≃ₗ[R] V') := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have h : IsIsotypicOfType R V V' :=
    ((IsIsotypicOfType.of_isSimpleModule R V').finsupp ι').of_injective
      (e.toLinearMap ∘ₗ Finsupp.lsingle j) (e.injective.comp (Finsupp.single_injective j))
  have : IsSimpleModule R (⊤ : Submodule R V) := .congr Submodule.topEquiv
  exact ⟨Submodule.topEquiv.symm.trans (h ⊤).some⟩

end IsIsotypicOfType

namespace IsSemisimpleModule

section DirectSum

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] [IsSemisimpleModule R M]

/-- **A semisimple module is the direct sum of its isotypic components.** The equivalence sends
an element to its family of components, and its inverse adds the components up. This is the
module-level counterpart of `IsSemisimpleModule.endAlgEquiv`. -/
noncomputable def linearEquivIsotypicComponents : M ≃ₗ[R] Π₀ c : isotypicComponents R M, c.val := by
  classical
  exact .symm <| (TauCeti.iSupIndep_isotypicComponents R M).linearEquiv <|
    (sSup_eq_iSup' _).symm.trans <| sSup_isotypicComponents R M

variable {R M} [DecidableEq (isotypicComponents R M)]

/-- The inverse of `linearEquivIsotypicComponents` sums the components in `M`. -/
theorem linearEquivIsotypicComponents_symm_apply (f : Π₀ c : isotypicComponents R M, c.val) :
    (linearEquivIsotypicComponents R M).symm f =
      DFinsupp.lsum ℕ (fun c : isotypicComponents R M ↦ c.val.subtype) f := by
  simp only [linearEquivIsotypicComponents, LinearEquiv.symm_symm, iSupIndep.linearEquiv_apply,
    DFinsupp.lsum_apply_apply]
  -- Only the subtype's decidable equality in the equivalence and the caller's instance differ.
  congr 2
  exact Subsingleton.elim _ _

/-- The inverse of `linearEquivIsotypicComponents` sends the family that is `x` at the isotypic
component `c` and zero elsewhere to `x`, viewed as an element of `M`. -/
@[simp]
theorem linearEquivIsotypicComponents_symm_single (c : isotypicComponents R M) (x : c.val) :
    (linearEquivIsotypicComponents R M).symm (DFinsupp.single c x) = x := by
  simp [linearEquivIsotypicComponents_symm_apply]

/-- `linearEquivIsotypicComponents` sends an element `x` of an isotypic component `c`, viewed as an
element of `M`, to the family that is `x` at `c` and zero elsewhere. -/
@[simp]
theorem linearEquivIsotypicComponents_apply_coe {c : isotypicComponents R M} (x : c.val) :
    linearEquivIsotypicComponents R M x = DFinsupp.single c x := by
  rw [← linearEquivIsotypicComponents_symm_single, LinearEquiv.apply_symm_apply]

-- Not `@[simp]`: the component `c` does not occur in the left-hand side, so `simp` could only
-- find it by solving `x ∈ c.1` for `c`. The simp form is
-- `linearEquivIsotypicComponents_apply_coe`, as with `DirectSum.decompose_coe` and
-- `DirectSum.decompose_of_mem`.
/-- An element `x` of `M` lying in an isotypic component `c` is sent by
`linearEquivIsotypicComponents` to the family that is `x` at `c` and zero elsewhere. -/
theorem linearEquivIsotypicComponents_apply_of_mem {c : isotypicComponents R M} {x : M}
    (hx : x ∈ c.val) : linearEquivIsotypicComponents R M x = DFinsupp.single c ⟨x, hx⟩ :=
  linearEquivIsotypicComponents_apply_coe ⟨x, hx⟩

end DirectSum

section Projection

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **An isotypic component and the other isotypic components are complementary.** In a
semisimple module, the `S`-isotypic component and the sum of all the other isotypic components are
complements. This holds also when `S` does not occur, the component then being zero. -/
theorem isCompl_isotypicComponent_sSup_sdiff [IsSemisimpleModule R M]
    (S : Type*) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    IsCompl (isotypicComponent R M S)
      (sSup (isotypicComponents R M \ {isotypicComponent R M S})) := by
  constructor
  · by_cases hbot : isotypicComponent R M S = ⊥
    · simp [hbot]
    · exact sSupIndep_isotypicComponents R M
        (TauCeti.isotypicComponent_mem_isotypicComponents_iff.mpr hbot)
  · rw [codisjoint_iff, eq_top_iff, ← sSup_isotypicComponents R M]
    refine sSup_le fun d hd ↦ ?_
    by_cases h : d = isotypicComponent R M S
    · exact h ▸ le_sup_left
    · exact (le_sSup (Set.mem_sdiff_of_mem hd h)).trans le_sup_right

open scoped Classical in
/-- **Isotypic projections are actions of ring elements.** For a semisimple module `M` finite over
its endomorphism ring and any module `S`, some `a : R` acts as the identity on every simple
submodule of `M` isomorphic to `S` and as zero on every other simple submodule. When `S` is simple,
its action on `M` is the projection onto the `S`-isotypic component along the sum of the other
isotypic components; when `S` is not simple, `a = 0` works vacuously. -/
theorem exists_forall_smul_eq_ite [IsSemisimpleModule R M] [Module.Finite (Module.End R M) M]
    (S : Type*) [AddCommGroup S] [Module R S] :
    ∃ a : R, ∀ T : Submodule R M, IsSimpleModule R T → ∀ x ∈ T,
      a • x = if Nonempty (T ≃ₗ[R] S) then x else 0 := by
  classical
  by_cases hS : IsSimpleModule R S
  · set c := isotypicComponent R M S
    set c' := sSup (isotypicComponents R M \ {c})
    -- A simple submodule lies in `c` or in `c'`, according to whether it is isomorphic to `S`.
    have hle (T : Submodule R M) (hT : IsSimpleModule R T) :
        (Nonempty (T ≃ₗ[R] S) → T ≤ c) ∧ (¬ Nonempty (T ≃ₗ[R] S) → T ≤ c') := by
      refine ⟨fun h ↦ le_sSup h, fun h ↦ T.le_isotypicComponent.trans (le_sSup ⟨⟨T, hT, rfl⟩, ?_⟩)⟩
      intro hTc
      exact h (isIsotypicOfType_submodule_iff.mp (IsIsotypicOfType.isotypicComponent R M S) T
        (T.le_isotypicComponent.trans (Set.mem_singleton_iff.mp hTc).le))
    have hcompl : IsCompl c c' := isCompl_isotypicComponent_sSup_sdiff S
    -- Both summands are fully invariant, so the projection commutes with every endomorphism.
    have hc : c.IsFullyInvariant := .isotypicComponent R M S
    have hc' : c'.IsFullyInvariant :=
      isFullyInvariant_iff_sSup_isotypicComponents.mpr ⟨_, Set.sdiff_subset, rfl⟩
    let π := c.projection c' hcompl
    have hcomm (f : Module.End R M) (x : M) : π (f x) = f (π x) := by
      have hx : f x = f (π x) + f (x - π x) := by rw [← map_add, add_sub_cancel]
      rw [hx, map_add, Submodule.projection_apply_of_mem_left hcompl
        (hc f (Submodule.projection_apply_mem hcompl x)),
        Submodule.projection_apply_of_mem_right hcompl
          (hc' f (Submodule.sub_projection_mem hcompl x)),
        add_zero]
    let F : Module.End (Module.End R M) M :=
      { toFun := π
        map_add' := π.map_add
        map_smul' := fun f x ↦ hcomm f x }
    obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := R) (M := M) F
    refine ⟨a, fun T hT x hx ↦ ?_⟩
    have hax : a • x = π x := congrArg (fun t : Module.End (Module.End R M) M ↦ t x) ha
    rw [hax]
    split_ifs with h
    · exact Submodule.projection_apply_of_mem_left hcompl ((hle T hT).1 h hx)
    · exact Submodule.projection_apply_of_mem_right hcompl ((hle T hT).2 h hx)
  · refine ⟨0, fun T hT x _ ↦ ?_⟩
    have hne : ¬ Nonempty (T ≃ₗ[R] S) := fun ⟨e⟩ ↦ hS (.congr e.symm)
    simp [hne]

open scoped Classical in
/-- An element acting as in `IsSemisimpleModule.exists_forall_smul_eq_ite` on the simple
submodules of `X` acts in the same way on every simple module embedded in `X`. -/
theorem smul_eq_ite_of_injective {X : Type*} [AddCommGroup X] [Module R X]
    {S : Type*} [AddCommGroup S] [Module R S] {a : R}
    (ha : ∀ T : Submodule R X, IsSimpleModule R T → ∀ x ∈ T,
      a • x = if Nonempty (T ≃ₗ[R] S) then x else 0)
    {Y : Type*} [AddCommGroup Y] [Module R Y] [IsSimpleModule R Y]
    (f : Y →ₗ[R] X) (hf : Function.Injective f) (y : Y) :
    a • y = if Nonempty (S ≃ₗ[R] Y) then y else 0 := by
  let e := LinearEquiv.ofInjective f hf
  have hT : IsSimpleModule R (LinearMap.range f) := IsSimpleModule.congr e.symm
  have hiff : Nonempty (LinearMap.range f ≃ₗ[R] S) ↔ Nonempty (S ≃ₗ[R] Y) :=
    ⟨fun ⟨e'⟩ ↦ ⟨e'.symm.trans e.symm⟩, fun ⟨e'⟩ ↦ ⟨(e'.trans e).symm⟩⟩
  have hy := ha _ hT (f y) (LinearMap.mem_range_self f y)
  rw [← map_smul, hiff] at hy
  apply hf
  split_ifs at hy ⊢ <;> simpa using hy

/-- **Separating pairwise non-isomorphic simple modules.** For finitely many pairwise
non-isomorphic simple modules `T j` whose product is finite over its endomorphism ring, some
`e : R` acts as the identity on `T i` and as zero on every other `T j`: the isotypic projection of
`∏ j, T j` onto its `T i`-component (`IsSemisimpleModule.exists_forall_smul_eq_ite`). -/
theorem exists_forall_smul_eq_ite_of_pairwise {ι : Type*} [Finite ι] [DecidableEq ι]
    {T : ι → Type*} [∀ j, AddCommGroup (T j)] [∀ j, Module R (T j)] [∀ j, IsSimpleModule R (T j)]
    [Module.Finite (Module.End R (∀ j, T j)) (∀ j, T j)]
    (hT : Pairwise fun i j ↦ IsEmpty (T i ≃ₗ[R] T j)) (i : ι) :
    ∃ e : R, ∀ j (y : T j), e • y = if i = j then y else 0 := by
  cases nonempty_fintype ι
  obtain ⟨e, he⟩ := exists_forall_smul_eq_ite (R := R) (M := ∀ j, T j) (T i)
  refine ⟨e, fun j y ↦ ?_⟩
  rw [smul_eq_ite_of_injective he (LinearMap.single R T j) (Pi.single_injective j)]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left ⟨LinearEquiv.refl R _⟩, ite_eq_left rfl]
  · rw [ite_eq_right fun ⟨g⟩ ↦ (hT hij).false g, ite_eq_right hij]

end Projection

end IsSemisimpleModule

section SemisimpleRing

variable {R : Type*} [Ring R] (S : Type*) [AddCommGroup S] [Module R S]

/-- A ring is finitely generated, by `1`, as a module over its endomorphism ring, which contains
the right multiplications. -/
instance Module.finite_moduleEnd_self : Module.Finite (Module.End R R) R :=
  .of_surjective (LinearMap.toSpanSingleton (Module.End R R) R 1) fun x ↦
    ⟨LinearMap.toSpanSingleton R R x, by simp⟩

open scoped Classical in
/-- **Isotypic projections over a semisimple ring.** Over a semisimple ring `R`, let `a : R` act on
the simple left ideals isomorphic to `S` as the identity and on the other simple left ideals as
zero; such elements exist by `IsSemisimpleModule.exists_forall_smul_eq_ite`. Then `a` acts in the
same way on all simple `R`-modules. -/
theorem IsSemisimpleRing.smul_eq_ite_of_forall_ideal [IsSemisimpleRing R] {a : R}
    (ha : ∀ I : Ideal R, IsSimpleModule R I → ∀ x ∈ I,
      a • x = if Nonempty (I ≃ₗ[R] S) then x else 0)
    {Y : Type*} [AddCommGroup Y] [Module R Y] [IsSimpleModule R Y] (y : Y) :
    a • y = if Nonempty (S ≃ₗ[R] Y) then y else 0 := by
  obtain ⟨I, ⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule R Y
  exact IsSemisimpleModule.smul_eq_ite_of_injective ha (I.subtype ∘ₗ e.toLinearMap)
    (I.subtype_injective.comp e.injective) y

namespace isotypicComponent

variable {S} {M : Type*} [AddCommGroup M] [Module R M] {a : R}

open scoped Classical in
/-- An element acting as in `IsSemisimpleRing.smul_eq_ite_of_forall_ideal` on the simple submodules
of a semisimple module maps the module into its `S`-isotypic component. -/
theorem smul_mem_of_forall_smul_eq_ite [IsSemisimpleModule R M]
    (ha : ∀ T : Submodule R M, IsSimpleModule R T → ∀ y : T,
      a • y = if Nonempty (S ≃ₗ[R] T) then y else 0) (x : M) :
    a • x ∈ isotypicComponent R M S := by
  have hx : x ∈ sSup {m : Submodule R M | IsSimpleModule R m} :=
    IsSemisimpleModule.sSup_simples_eq_top R M ▸ Submodule.mem_top
  rw [sSup_eq_iSup'] at hx
  refine Submodule.iSup_induction _ (motive := fun x ↦ a • x ∈ isotypicComponent R M S) hx
    (fun T y hy ↦ ?_) (by simp) fun y z hy hz ↦ by simpa using add_mem hy hz
  have h := congrArg Subtype.val (ha T.val T.property ⟨y, hy⟩)
  rw [Submodule.coe_smul] at h
  rw [h]
  split_ifs with hS
  · rw [hS.some.isotypicComponent_eq]
    exact T.val.le_isotypicComponent hy
  · exact zero_mem _

open scoped Classical in
/-- An element acting as in `IsSemisimpleRing.smul_eq_ite_of_forall_ideal` on the simple submodules
of a semisimple module cuts out the `S`-isotypic component, for simple `S`: the component consists
of the vectors fixed by the element. -/
theorem mem_iff_of_forall_smul_eq_ite [IsSemisimpleModule R M] [IsSimpleModule R S]
    (ha : ∀ T : Submodule R M, IsSimpleModule R T → ∀ y : T,
      a • y = if Nonempty (S ≃ₗ[R] T) then y else 0) {x : M} :
    x ∈ isotypicComponent R M S ↔ a • x = x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ smul_mem_of_forall_smul_eq_ite ha x⟩
  rw [isotypicComponent, sSup_eq_iSup'] at hx
  refine Submodule.iSup_induction _ (motive := fun x ↦ a • x = x) hx (fun T y hy ↦ ?_) (by simp)
    fun y z hy hz ↦ by rw [smul_add, hy, hz]
  obtain ⟨e⟩ := T.property
  have h := congrArg Subtype.val (ha T.val (.congr e) ⟨y, hy⟩)
  rwa [ite_eq_left ⟨e.symm⟩] at h

end isotypicComponent

end SemisimpleRing

namespace TauCeti

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- The isotypic components of two non-isomorphic simple modules are disjoint. -/
theorem disjoint_isotypicComponent (S S' : Type*) [AddCommGroup S] [Module R S]
    [IsSimpleModule R S] [AddCommGroup S'] [Module R S'] [IsSimpleModule R S']
    (h : ¬ Nonempty (S ≃ₗ[R] S')) :
    Disjoint (isotypicComponent R M S) (isotypicComponent R M S') := by
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have : IsSemisimpleModule R ↥(isotypicComponent R M S ⊓ isotypicComponent R M S') :=
    .of_injective _ (Submodule.inclusion_injective inf_le_left)
  have h0 := ((IsIsotypicOfType.isotypicComponent R M S).of_injective _
      (Submodule.inclusion_injective inf_le_left)).linearMap_eq_zero
    (IsIsotypicOfType.isotypicComponent R M S') h (Submodule.inclusion inf_le_right)
  exact congrArg Subtype.val (LinearMap.congr_fun h0 ⟨x, hx, hx'⟩)

/-- The isotypic components of a family of pairwise non-isomorphic simple modules are
independent. -/
theorem iSupIndep_isotypicComponent {κ : Type*} (S : κ → Type*) [∀ j, AddCommGroup (S j)]
    [∀ j, Module R (S j)] [∀ j, IsSimpleModule R (S j)]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[R] S j) → i = j) :
    iSupIndep fun j ↦ isotypicComponent R M (S j) := by
  -- Restricted to the nonzero components, the family is an injective reindexing of
  -- `isotypicComponents R M`.
  rw [← iSupIndep_ne_bot]
  refine (iSupIndep_isotypicComponents R M).comp
    (f := fun j : {j // isotypicComponent R M (S j) ≠ ⊥} ↦
      ⟨_, isotypicComponent_mem_isotypicComponents_iff.mpr j.property⟩) ?_
  intro ⟨i, hi⟩ ⟨j, _⟩ hij
  have hij' : isotypicComponent R M (S i) = isotypicComponent R M (S j) := congrArg Subtype.val hij
  refine Subtype.ext (hS i j (by_contra fun hne ↦ hi ?_))
  have hdisj := disjoint_isotypicComponent R M (S i) (S j) hne
  rw [← hij'] at hdisj
  exact disjoint_self.mp hdisj

/-- A module with finitely many isotypic components (for instance, a Noetherian module) has a
nonzero space of maps from only finitely many of a family of pairwise non-isomorphic simple
modules: each such `S j` yields a distinct nonzero element of `isotypicComponents R M`. -/
theorem finite_setOf_nontrivial_linearMap [Finite (isotypicComponents R M)] {κ : Type*}
    (S : κ → Type*) [∀ j, AddCommGroup (S j)] [∀ j, Module R (S j)] [∀ j, IsSimpleModule R (S j)]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[R] S j) → i = j) :
    {j | Nontrivial (S j →ₗ[R] M)}.Finite := by
  have hne : ∀ j, Nontrivial (S j →ₗ[R] M) → isotypicComponent R M (S j) ≠ ⊥ := by
    intro j _ hbot
    obtain ⟨φ, hφ⟩ := exists_ne (0 : S j →ₗ[R] M)
    obtain ⟨s, hs⟩ : ∃ s, φ s ≠ 0 := not_forall.mp fun h ↦ hφ (LinearMap.ext h)
    exact hs (by simpa [hbot] using φ.apply_mem_isotypicComponent s)
  exact Set.Finite.of_finite_image (f := fun j ↦ isotypicComponent R M (S j))
    ((Set.finite_coe_iff.mp ‹Finite (isotypicComponents R M)›).subset fun _ ⟨j, hj, h⟩ ↦
      h ▸ isotypicComponent_mem_isotypicComponents_iff.mpr (hne j hj))
    ((iSupIndep_isotypicComponent R M S hS).injOn.mono fun j hj ↦ hne j hj)

end TauCeti

namespace IsIsotypic

/-- The only isotypic component of a nonzero isotypic semisimple module is the whole module. -/
theorem isotypicComponents_eq_singleton_top {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] [Nontrivial M] (h : IsIsotypic R M) :
    isotypicComponents R M = {⊤} := by
  ext m
  refine ⟨?_, ?_⟩
  · rintro ⟨S, _, rfl⟩
    exact isotypicComponent_eq_top_iff.mpr (h S)
  · rintro rfl
    obtain ⟨S, -, _⟩ :=
      (IsSemisimpleModule.eq_bot_or_exists_simple_le (⊤ : Submodule R M)).resolve_left top_ne_bot
    exact ⟨S, inferInstance, (isotypicComponent_eq_top_iff.mpr (h S)).symm⟩

end IsIsotypic
