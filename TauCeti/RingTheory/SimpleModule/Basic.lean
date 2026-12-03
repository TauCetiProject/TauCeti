/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.SimpleRing.Defs
public import TauCeti.Algebra.Module.Generator
-- Private: `isSimpleRing_iff_isTwoSided_imp` is used only inside the proof of
-- `TauCeti.Module.IsGenerator.of_isSimpleRing`.
import Mathlib.RingTheory.SimpleRing.Congr

/-!
# Simple and semisimple modules: commuting scalars, products, linear maps, idempotents

Mathlib closes `IsSemisimpleModule` under submodules, quotients, `Finsupp`, and finite dependent
products `Π i, M i`. The dependent product covers a binary product only when both factors lie in
the same universe, since the family `M : ι → Type u` is universe-monomorphic; this file supplies
the binary case with the two factors in unrelated universes.

For a **simple** module it records that a scalar commuting with `R`, such as a natural number,
either kills no nonzero element or kills every element. For a surjective ring map `f` onto a
division ring, `R ⧸ ker f` is simple, and it is the only simple module up to isomorphism when `f`
is a local homomorphism.

It also records which elements a linear map from a semisimple module can connect: some
`R`-linear map sends `w : M` to `x : N` exactly when every scalar killing `w` kills `x`. The target
module `N` can be arbitrary. Specializing to endomorphisms gives a containment between torsion
ideals useful in centralizer arguments.

Over a semisimple ring, the torsion ideal of an element is a direct summand of the ring, so the
element generates a copy of the projective left ideal `R f` for an idempotent `f`. Minimal graded
projective covers over an algebra with semisimple degree-zero part are assembled from such
idempotents.
The regular module over a semisimple ring also detects every nonzero module, with no
finite-generation hypothesis.

## Main results

* `TauCeti.forall_smul_eq_zero_of_ne_zero_of_smul_eq_zero`: in a simple module, a scalar commuting
  with `R` that kills one nonzero element kills every element.
* `RingHom.isSimpleModule_quotient_ker`: for a surjection `f` onto a division ring, `R ⧸ ker f`
  is a simple module.
* `RingHom.nonempty_linearEquiv_quotient_ker_of_isLocalHom`: if moreover `f` is a local
  homomorphism, every simple `R`-module is isomorphic to `R ⧸ ker f`.
* `IsSemisimpleModule.prod`: a product of two semisimple modules is semisimple.
* `LinearMap.exists_isIdempotentElem_comp_eq_disjoint_ker`: a linear map out of a semisimple
  module is unchanged by an idempotent endomorphism whose range meets the kernel trivially.
* `IsSemisimpleModule.exists_apply_eq_iff`: a linear map from a semisimple module
  sends `w` to `x` if and only if the torsion ideal of `w` is contained in that of `x`.
* `IsSemisimpleRing.exists_isIdempotentElem_smul_eq_zero_iff`: over a semisimple ring,
  every cyclic submodule `R ∙ v` is isomorphic to `R f` for an idempotent `f` fixing `v`.
* `IsSemisimpleRing.subsingleton_of_subsingleton_linearMap`: vanishing of all linear maps
  to the regular module detects the zero module over a semisimple ring.
* `RingHom.isSemisimpleModule_iff_of_surjective`: semisimplicity is unchanged by pulling the
  action back along a surjective ring map.
* `TauCeti.Module.IsGenerator.of_isSimpleRing`: every nontrivial module over a simple semisimple
  ring is a generator of the module category.
-/

public section

namespace TauCeti

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

section SimpleModule

/-- **In a simple module a commuting scalar that kills one nonzero element kills every element.**
The scalar `c` may act through any action commuting with the `R`-action: a natural number or an
integer, an element of the center of `R`, or an `R`-linear endomorphism of `M`. -/
theorem forall_smul_eq_zero_of_ne_zero_of_smul_eq_zero {S : Type*} [SMul S M]
    [SMulCommClass R S M] [IsSimpleModule R M] {c : S} {m₀ : M} (hm₀ : m₀ ≠ 0) (h : c • m₀ = 0)
    (m : M) : c • m = 0 := by
  obtain ⟨r, rfl⟩ := _root_.IsSimpleModule.toSpanSingleton_surjective R hm₀ m
  simp only [LinearMap.toSpanSingleton_apply, ← smul_comm r c, h, smul_zero]

/-- **The quotient by the kernel of a map onto a division ring is simple.** If `f : R →+* K` is
surjective and `K` is a division ring, then `R ⧸ ker f` is a simple `R`-module. -/
theorem _root_.RingHom.isSimpleModule_quotient_ker {K : Type*} [DivisionRing K] (f : R →+* K)
    (hf : Function.Surjective f) : IsSimpleModule R (R ⧸ RingHom.ker f) :=
  isSimpleModule_iff_isCoatom.mpr (RingHom.ker_isMaximal_of_surjective f hf).out

/-- **Simple modules over a ring with a local map onto a division ring.** If `f : R →+* K` is a
surjective local homomorphism onto a division ring, every simple `R`-module is isomorphic to
`R ⧸ ker f`. -/
theorem _root_.RingHom.nonempty_linearEquiv_quotient_ker_of_isLocalHom {K : Type*}
    [DivisionRing K] (f : R →+* K) [IsLocalHom f] (hf : Function.Surjective f) (M : Type*)
    [AddCommGroup M] [Module R M] [IsSimpleModule R M] :
    Nonempty (M ≃ₗ[R] R ⧸ RingHom.ker f) := by
  -- An element of a maximal left ideal with nonzero image would be a unit, so every maximal left
  -- ideal lies in, and hence equals, `ker f`.
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 ‹_›
  have hle : I ≤ RingHom.ker f := fun x hx ↦ by
    by_contra h
    exact hI.ne_top (I.eq_top_of_isUnit_mem hx (isUnit_of_map_unit f x (isUnit_iff_ne_zero.2 h)))
  exact ⟨e.trans (Submodule.quotEquivOfEq _ _
    (hI.eq_of_le (RingHom.ker_isMaximal_of_surjective f hf).ne_top hle))⟩

end SimpleModule

/-- **A product of two semisimple modules is semisimple.** -/
instance _root_.IsSemisimpleModule.prod [IsSemisimpleModule R M] [IsSemisimpleModule R N] :
    IsSemisimpleModule R (M × N) := by
  -- The plan is that of Mathlib's binary-product `IsSemisimpleRing` instance, one level down:
  -- `M × N` is the join of the two coordinate copies, each of which is a semisimple submodule.
  have hsup := IsSemisimpleModule.sup
    (IsSemisimpleModule.range (LinearMap.inl R M N))
    (IsSemisimpleModule.range (LinearMap.inr R M N))
  rw [LinearMap.sup_range_inl_inr] at hsup
  exact .congr Submodule.topEquiv.symm

/-- **A semisimple module has an idempotent endomorphism cutting out a complement of a kernel.**
For a linear map `q` out of a semisimple module `M`, there is an idempotent `e` with `q ∘ e = q`
whose range meets `ker q` only in `0`: the projection onto a complement of `ker q`. -/
theorem _root_.LinearMap.exists_isIdempotentElem_comp_eq_disjoint_ker [IsSemisimpleModule R M]
    (q : M →ₗ[R] N) :
    ∃ e : Module.End R M, IsIdempotentElem e ∧ q ∘ₗ e = q ∧
      Disjoint (LinearMap.range e) (LinearMap.ker q) := by
  obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.ker q)
  refine ⟨C.projection (LinearMap.ker q) hC.symm, Submodule.isIdempotentElem_projection _,
    LinearMap.ext fun x ↦ ?_, by rw [Submodule.range_projection]; exact hC.symm.disjoint⟩
  have hker := LinearMap.mem_ker.mp (Submodule.sub_projection_mem hC.symm x)
  rw [map_sub, sub_eq_zero] at hker
  exact hker.symm

/-- **Linear maps from a semisimple module with a prescribed value.** Some `R`-linear map from
the semisimple module `M` to an arbitrary module `N` sends `w` to `x` exactly when every scalar
annihilating `w` annihilates `x`, that is, when
`Ideal.torsionOf R M w ≤ Ideal.torsionOf R N x`. -/
theorem _root_.IsSemisimpleModule.exists_apply_eq_iff [IsSemisimpleModule R M] {w : M} {x : N} :
    (∃ f : M →ₗ[R] N, f w = x) ↔ Ideal.torsionOf R M w ≤ Ideal.torsionOf R N x := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨f, rfl⟩ r hr
    rw [Ideal.mem_torsionOf_iff] at hr ⊢
    rw [← f.map_smul, hr, map_zero]
  · -- `r • w ↦ r • x` is well defined on `R ∙ w ≃ R ⧸ torsionOf w`; extend it to all of `M`
    let g : (R ∙ w) →ₗ[R] N :=
      (Ideal.torsionOf R M w).liftQ (LinearMap.toSpanSingleton R N x) h ∘ₗ
        (Ideal.quotTorsionOfEquivSpanSingleton R M w).symm.toLinearMap
    obtain ⟨f, hf⟩ := IsSemisimpleModule.extension_property _
      (R ∙ w).subtype_injective g
    refine ⟨f, ?_⟩
    have hw := Ideal.quotTorsionOfEquivSpanSingleton_apply_mk w (1 : R)
    rw [one_smul] at hw
    have hfw := LinearMap.congr_fun hf ⟨w, Submodule.mem_span_singleton_self w⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply] at hfw
    rw [hfw, ← hw]
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    -- `liftQ` evaluates on the class of `1` to `1 • x` by definition; the `Ideal R` and
    -- `Submodule R R` forms of the kernel condition block rewriting with `Submodule.liftQ_apply`
    exact one_smul R x

/-- **Cyclic modules over a semisimple ring are generated by idempotents.** Over a semisimple ring,
every element `v` of a module is fixed by an idempotent `f` whose left multiples meet the
annihilator `Ideal.torsionOf R M v` only in zero: `c • v = 0` exactly when `c * f = 0`. Thus
`c * f ↦ c • v` identifies the projective left ideal `R f` with the cyclic submodule `R ∙ v`. -/
theorem _root_.IsSemisimpleRing.exists_isIdempotentElem_smul_eq_zero_iff [IsSemisimpleRing R]
    (v : M) :
    ∃ f : R, IsIdempotentElem f ∧ f • v = v ∧ ∀ c : R, c • v = 0 ↔ c * f = 0 := by
  obtain ⟨u, hu, hL⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.torsionOf R M v)
  have hmem (c : R) : c • v = 0 ↔ ∃ r, r * u = c := by
    rw [← Ideal.mem_torsionOf_iff, hL, Ideal.mem_span_singleton']
  have huv : u • v = 0 := (hmem u).2 ⟨1, one_mul u⟩
  refine ⟨1 - u, hu.one_sub, by rw [sub_smul, one_smul, huv, sub_zero], fun c => ?_⟩
  rw [hmem, mul_sub, mul_one, sub_eq_zero]
  constructor
  · rintro ⟨r, rfl⟩
    rw [mul_assoc, hu.eq]
  · exact fun hc => ⟨c, hc.symm⟩

/-- The regular module over a semisimple ring detects nonzero modules: if every linear map
from `M` to `R` is zero, then `M` is zero. No finite-generation hypothesis is needed. -/
theorem _root_.IsSemisimpleRing.subsingleton_of_subsingleton_linearMap [IsSemisimpleRing R]
    (h : Subsingleton (M →ₗ[R] R)) : Subsingleton M := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨e, -, hex, he⟩ :=
    IsSemisimpleRing.exists_isIdempotentElem_smul_eq_zero_iff (R := R) x
  obtain ⟨f, hf⟩ := (IsSemisimpleModule.exists_apply_eq_iff (R := R) (w := x) (x := e)).2
    (fun a ha => (he a).1 ha)
  have he0 : e = 0 := by simpa only [h.elim f 0, LinearMap.zero_apply] using hf.symm
  simpa only [he0, zero_smul] using hex.symm

/-- **Every nontrivial module over a simple semisimple ring is a generator.** Its trace ideal
`⨆ f : M →ₗ[R] R, range f` is a nonzero two-sided ideal of `R` (by
`IsSemisimpleRing.subsingleton_of_subsingleton_linearMap`), hence equals `⊤` by simplicity of `R`.
-/
instance Module.IsGenerator.of_isSimpleRing [IsSimpleRing R] [IsSemisimpleRing R] [Nontrivial M] :
    Module.IsGenerator R M := by
  rw [Module.isGenerator_iff_iSup_range_eq_top]
  let I : Ideal R := ⨆ f : M →ₗ[R] R, LinearMap.range f
  have htwo : I.IsTwoSided := ⟨fun b ha ↦
    Submodule.iSup_induction (p := fun f : M →ₗ[R] R ↦ LinearMap.range f)
      (motive := fun y ↦ y * b ∈ I) ha
      (fun f _ ⟨m, hm⟩ ↦ hm ▸ Submodule.mem_iSup_of_mem ((LinearMap.mulRight R b).comp f) ⟨m, rfl⟩)
      (by rw [zero_mul]; exact I.zero_mem)
      (fun _ _ h₁ h₂ ↦ by rw [add_mul]; exact I.add_mem h₁ h₂)⟩
  have hne : I ≠ ⊥ := by
    intro hbot
    have hsub : Subsingleton (M →ₗ[R] R) := subsingleton_of_forall_eq 0 fun f ↦ by
      ext m
      have hf : f m ∈ I :=
        Submodule.mem_iSup_of_mem (p := fun g : M →ₗ[R] R ↦ LinearMap.range g) f ⟨m, rfl⟩
      rw [hbot] at hf
      exact Ideal.mem_bot.mp hf
    exact not_subsingleton M (IsSemisimpleRing.subsingleton_of_subsingleton_linearMap hsub)
  exact ((isSimpleRing_iff_isTwoSided_imp.mp ‹_›).2 I htwo).resolve_left hne

/-! ### Semisimplicity along a surjective ring map -/

/-- **Semisimplicity along a surjective ring map.** If `σ : R →+* S` is surjective and compatible
with the actions of `R` and `S` on `M`, then `M` is semisimple over `R` exactly when it is
semisimple over `S`. -/
theorem _root_.RingHom.isSemisimpleModule_iff_of_surjective {R S M : Type*} [Ring R] [Ring S]
    [AddCommGroup M] [Module R M] [Module S M] (σ : R →+* S) (hσ : Function.Surjective σ)
    (h : ∀ (r : R) (m : M), σ r • m = r • m) :
    IsSemisimpleModule R M ↔ IsSemisimpleModule S M := by
  have : RingHomSurjective σ := ⟨hσ⟩
  exact LinearMap.isSemisimpleModule_iff_of_bijective (M' := M) (N' := M) (σ := σ)
    ⟨⟨id, fun _ _ ↦ rfl⟩, fun r m ↦ (h r m).symm⟩ Function.bijective_id

end TauCeti
