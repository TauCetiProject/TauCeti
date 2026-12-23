/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import TauCeti.RingTheory.Almost.Pure.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Contraction
import TauCeti.Algebra.Exact.Split
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Almost pure maps and finitely presented modules

Let `(V, m)` be a basic setup and let `M → N → Q → 0` be exact with `M → N` almost pure. We prove
that for a finitely presented module `P` and `ε ∈ m`, the `ε`-multiple of every map `P → Q` lifts to
`N`. In other words, the cokernel of `Hom(P, N) → Hom(P, Q)` is almost zero.

If `M → N` is injective and `Q` is finitely presented, the result for `P = Q` says that `M` is an
almost direct summand of `N`: almost purity is equivalent to the existence, for every `ε ∈ m`, of a
section of `N → Q` up to `ε`, or of a retraction of `M → N` up to `ε`. In particular the class of
the extension in `Ext¹(Q, M)` is killed by `m`.

## Main results

* `TauCeti.Almost.BasicSetup.IsAlmostPure.exists_comp_eq_smul_of_comp_eq`: solution of linear
  equations in the source of an almost pure map, up to `ε ∈ m`.
* `TauCeti.Almost.BasicSetup.IsAlmostPure.exists_comp_eq_smul`: lifting of maps from a finitely
  presented module, up to `ε ∈ m`.
* `TauCeti.Almost.BasicSetup.IsAlmostPure.isAlmostZero_quotient_range_compRight`: the map
  `Hom(P, N) → Hom(P, Q)` is almost surjective for finitely presented `P`.
* `TauCeti.Almost.BasicSetup.isAlmostPure_of_forall_exists_comp_eq_smul_id`: a map with a
  retraction up to `ε`, for every `ε ∈ m`, is almost pure.
* `TauCeti.Almost.BasicSetup.isAlmostPure_iff_forall_exists_retraction`,
  `TauCeti.Almost.BasicSetup.isAlmostPure_iff_forall_exists_section`: for a finitely presented
  cokernel, almost purity in terms of almost retractions and almost sections.
* `TauCeti.Almost.BasicSetup.IsAlmostPure.smul_extClass_eq_zero`: `m` kills the class of an almost
  pure extension of a finitely presented module.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), Annexe A.4,
  Lemme A.4.1.
-/

public section

open TensorProduct

universe w v u

namespace TauCeti.Almost.BasicSetup

variable {V : Type u} [CommRing V] {S : BasicSetup V} {M N Q : Type*} [AddCommGroup M] [Module V M]
  [AddCommGroup N] [Module V N] [AddCommGroup Q] [Module V Q] {f : M →ₗ[V] N} {g : N →ₗ[V] Q}
  {ε : V}

/-- **Linear equations in the source of an almost pure map.** Let `D : F → G` be a map of finite
projective modules. If `f` is almost pure and `f ∘ b` extends along `D` to a map `G → N`, then
`ε • b` extends along `D` to a map `G → M`, for every `ε ∈ m`. In coordinates: a finite system of
linear equations with constants in `M` that is solvable in `N` becomes solvable in `M` when its
constants are multiplied by `ε`. -/
theorem IsAlmostPure.exists_comp_eq_smul_of_comp_eq (hf : S.IsAlmostPure f) {F G : Type*}
    [AddCommGroup F] [Module V F] [Module.Finite V F] [Module.Projective V F]
    [AddCommGroup G] [Module V G] [Module.Finite V G] [Module.Projective V G]
    {D : F →ₗ[V] G} {b : F →ₗ[V] M} {y : G →ₗ[V] N} (h : f ∘ₗ b = y ∘ₗ D) (hε : ε ∈ S.ideal) :
    ∃ x : G →ₗ[V] M, x ∘ₗ D = ε • b := by
  obtain ⟨β, rfl⟩ := dualTensorHom_bijective.2 b
  obtain ⟨η, rfl⟩ := dualTensorHom_bijective.2 y
  -- The equation `f ∘ b = y ∘ D` in terms of tensors.
  have hβ : f.lTensor _ β = D.dualMap.rTensor N η := by
    apply dualTensorHom_bijective.1
    rw [← LinearMap.comp_apply, dualTensorHom_comp_lTensor,
      ← LinearMap.comp_apply (dualTensorHom ..), dualTensorHom_comp_rTensor_dualMap]
    exact h
  -- The class of `β` in `T ⊗ M` is killed by `ε`, since it vanishes in `T ⊗ N`.
  let q := (LinearMap.range D.dualMap).mkQ
  have hker : f.lTensor _ (q.rTensor M β) = 0 := by
    rw [LinearMap.lTensor_rTensor_comm, hβ]
    exact (rTensor_exact N D.dualMap.exact_map_mkQ_range
      (Submodule.mkQ_surjective _)).apply_apply_eq_zero η
  have hzero : q.rTensor M (ε • β) = 0 := by
    simpa using congrArg Subtype.val ((hf.isAlmostZero_ker_lTensor _).smul_eq_zero hε ⟨_, hker⟩)
  obtain ⟨ξ, hξ⟩ := (rTensor_exact M D.dualMap.exact_map_mkQ_range
    (Submodule.mkQ_surjective _) _).mp hzero
  refine ⟨dualTensorHom V G M ξ, ?_⟩
  rw [← map_smul, ← hξ]
  exact (LinearMap.congr_fun (dualTensorHom_comp_rTensor_dualMap D) ξ).symm

section Lift

variable {P : Type*} [AddCommGroup P] [Module V P] [Module.FinitePresentation V P]

/-- **Almost lifting along an almost pure map.** Let `M → N → Q → 0` be exact with `M → N` almost
pure, and let `P` be finitely presented. For every `φ : P → Q` and `ε ∈ m`, the map `ε • φ` lifts
to `N`. -/
theorem IsAlmostPure.exists_comp_eq_smul (hf : S.IsAlmostPure f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (φ : P →ₗ[V] Q) (hε : ε ∈ S.ideal) :
    ∃ ψ : P →ₗ[V] N, g ∘ₗ ψ = ε • φ := by
  obtain ⟨n, m, π, D, hπ, hD⟩ := Module.FinitePresentation.exists_fin' V P
  -- Lift `φ` on generators; the values of the lift on the relations come from `M`.
  obtain ⟨y, hy⟩ := Module.projective_lifting_property g (φ ∘ₗ π) hg
  obtain ⟨b, hb⟩ : ∃ b : (Fin m → V) →ₗ[V] M, f ∘ₗ b = y ∘ₗ D := by
    refine exists_comp_eq_of_range_le ?_
    rintro _ ⟨x, rfl⟩
    refine (hfg _).mp ?_
    rw [← LinearMap.comp_apply, ← LinearMap.comp_assoc, hy]
    simp [hD.apply_apply_eq_zero]
  obtain ⟨x, hx⟩ := hf.exists_comp_eq_smul_of_comp_eq hb hε
  -- The corrected lift `ε • y - f ∘ x` respects the relations.
  have hker : LinearMap.ker π ≤ LinearMap.ker (ε • y - f ∘ₗ x) := by
    intro z hz
    obtain ⟨t, rfl⟩ := (hD z).mp hz
    simp [← LinearMap.comp_apply x D, ← LinearMap.comp_apply y D, hx, ← hb]
  refine ⟨π.liftOfSurjective hπ ⟨_, hker⟩, LinearMap.cancel_right hπ |>.mp
    (LinearMap.ext fun z ↦ ?_)⟩
  simp [hfg.apply_apply_eq_zero, ← LinearMap.comp_apply g y, hy]

variable (P) in
/-- Let `M → N → Q → 0` be exact with `M → N` almost pure. For every finitely presented `P`, the map
`Hom(P, N) → Hom(P, Q)` is almost surjective: its cokernel is almost zero. -/
theorem IsAlmostPure.isAlmostZero_quotient_range_compRight (hf : S.IsAlmostPure f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    S.IsAlmostZero
      ((P →ₗ[V] Q) ⧸ LinearMap.range (g.compRight V : (P →ₗ[V] N) →ₗ[V] P →ₗ[V] Q)) :=
  isAlmostZero_iff_isTorsionBySet.mpr <| (Module.isTorsionBySet_quotient_iff _ _).mpr
    fun φ _ hε ↦ hf.exists_comp_eq_smul hfg hg φ hε

end Lift

/-- If for every `ε ∈ m` there is a map `p` with `p ∘ f = ε • id`, then `f` is almost pure. -/
theorem isAlmostPure_of_forall_exists_comp_eq_smul_id
    (h : ∀ ε ∈ S.ideal, ∃ p : N →ₗ[V] M, p ∘ₗ f = ε • LinearMap.id) : S.IsAlmostPure f := by
  refine isAlmostPure_iff.mpr fun P _ _ ↦ isAlmostZero_iff.mpr fun ε hε ⟨x, hx⟩ ↦ Subtype.ext ?_
  obtain ⟨p, hp⟩ := h ε hε
  have hpx := congrArg (p.lTensor P) (LinearMap.mem_ker.mp hx)
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hp] at hpx
  simpa [LinearMap.lTensor_smul] using hpx

section Splitting

variable [Module.FinitePresentation V Q]

/-- Let `0 → M → N → Q → 0` be exact with `Q` finitely presented. Then `M → N` is almost pure iff
for every `ε ∈ m` there is `s : Q → N` with `g ∘ s = ε • id`. -/
theorem isAlmostPure_iff_forall_exists_section (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    S.IsAlmostPure f ↔ ∀ ε ∈ S.ideal, ∃ s : Q →ₗ[V] N, g ∘ₗ s = ε • LinearMap.id :=
  ⟨fun h _ hε ↦ h.exists_comp_eq_smul hfg hg _ hε, fun h ↦
    isAlmostPure_of_forall_exists_comp_eq_smul_id fun ε hε ↦
      (hfg.exists_comp_eq_smul_id_iff hf hg ε).mpr (h ε hε)⟩

/-- **Almost pure submodules with finitely presented quotient are almost direct summands.** Let
`0 → M → N → Q → 0` be exact with `Q` finitely presented. Then `M → N` is almost pure iff for every
`ε ∈ m` there is `p : N → M` with `p ∘ f = ε • id`. -/
theorem isAlmostPure_iff_forall_exists_retraction (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    S.IsAlmostPure f ↔ ∀ ε ∈ S.ideal, ∃ p : N →ₗ[V] M, p ∘ₗ f = ε • LinearMap.id := by
  rw [isAlmostPure_iff_forall_exists_section hf hfg hg]
  exact forall₂_congr fun ε _ ↦
    (hfg.exists_comp_eq_smul_id_iff hf hg ε).symm

end Splitting

section Ext

open CategoryTheory Abelian

/-- **The class of an almost pure extension is almost zero.** Let `0 → M → N → Q → 0` be a short
exact sequence of modules with `M → N` almost pure and `Q` finitely presented. Then every `ε ∈ m`
kills its class in `Ext¹(Q, M)`. -/
theorem IsAlmostPure.smul_extClass_eq_zero [HasExt.{w} (ModuleCat.{v} V)]
    {C : ShortComplex (ModuleCat.{v} V)} [Module.FinitePresentation V C.X₃]
    (h : S.IsAlmostPure C.f.hom) (hC : C.ShortExact) (hε : ε ∈ S.ideal) :
    ε • hC.extClass = 0 := by
  obtain ⟨s, hs⟩ := h.exists_comp_eq_smul
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact C).mp hC.exact)
    hC.moduleCat_surjective_g LinearMap.id hε
  have hs' : ModuleCat.ofHom s ≫ C.g = ε • 𝟙 C.X₃ := by
    ext x
    simpa using LinearMap.congr_fun hs x
  calc ε • hC.extClass = (Ext.mk₀ (ε • 𝟙 C.X₃)).comp hC.extClass (zero_add 1) := by
        rw [Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]
    _ = 0 := by
        rw [← hs', ← Ext.mk₀_comp_mk₀_assoc, hC.comp_extClass, Ext.comp_zero]

end Ext

end TauCeti.Almost.BasicSetup
