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
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.LinearAlgebra.Pi.Range

/-!
# Simple and semisimple modules: commuting scalars, products, linear maps, idempotents

Mathlib closes `IsSemisimpleModule` under submodules, quotients, `Finsupp`, and finite dependent
products `Π i, M i`. The dependent product covers a binary product only when both factors lie in
the same universe, since the family `M : ι → Type u` is universe-monomorphic; this file supplies
the binary case with the two factors in unrelated universes.

For a **simple** module it records that a scalar commuting with `R`, such as a natural number,
either kills no nonzero element or kills every element, and the same for an element of `R`
commuting with `R` modulo the annihilator. The image of `R` in the endomorphisms of a simple
module is a prime ring.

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
* `TauCeti.smul_eq_zero_or_of_mul_mul_smul_eq_zero`: the image of `R` in the endomorphisms of a
  simple module is a prime ring.
* `TauCeti.smul_eq_zero_of_forall_commutator_smul_eq_zero`: in a simple module, an element of `R`
  that commutes with `R` modulo the annihilator and kills one nonzero element kills every element.
* `IsSimpleModule.of_lsmul_surjective`: a nonzero module on which a `k`-algebra `A` acts through
  all of `End_k(M)` is simple.
* `LinearMap.isSimpleModule_range_comp_single`: an injective linear map out of a product carries
  each simple factor onto a simple submodule.
* `LinearMap.exists_surjective_of_iInf_ker_le_ker`: if finitely many maps `Q → W` detect a nonzero
  map from `Q` onto a simple module `D`, then `D` is a quotient of a submodule of `W`.
* `TauCeti.exists_linearEquiv_of_forall_isMaximal`: a family containing every quotient of `R` by a
  maximal left ideal contains every simple module, up to isomorphism.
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
* `TauCeti.isSimpleModule_iff_of_isScalarTower_quotient`: an `R ⧸ I`-module is simple over `R`
  exactly when it is simple over `R ⧸ I`.
* `TauCeti.Module.IsGenerator.of_isSimpleRing`: every nontrivial module over a simple semisimple
  ring is a generator of the module category.
-/

public section

namespace TauCeti

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

section SimpleModule

/-- A proper submodule containing the kernel of a linear map to a simple module equals
that kernel. -/
theorem _root_.LinearMap.ker_eq_of_le_of_ne_top [IsSimpleModule R N] (f : M →ₗ[R] N)
    {U : Submodule R M} (hle : LinearMap.ker f ≤ U) (hU : U ≠ ⊤) : LinearMap.ker f = U := by
  have hf : f ≠ 0 := fun h => hU (top_unique ((LinearMap.ker_eq_top.mpr h) ▸ hle))
  have hker := LinearMap.isCoatom_ker_of_surjective (f.surjective_of_ne_zero hf)
  exact ((hker.le_iff.mp hle).resolve_left hU).symm

/-- **A simple quotient detected by finitely many maps occurs in their target.** Let `q : Q → D` be
a nonzero map to a simple module, and let `c i : Q → W` be finitely many maps whose common kernel is
contained in the kernel of `q`. Then `D` is a quotient of a submodule of `W`. -/
theorem _root_.LinearMap.exists_surjective_of_iInf_ker_le_ker {Q W D ι : Type*} [AddCommGroup Q]
    [Module R Q] [AddCommGroup W] [Module R W] [AddCommGroup D] [Module R D] [IsSimpleModule R D]
    {q : Q →ₗ[R] D} (hq : q ≠ 0) (c : ι → Q →ₗ[R] W) (s : Finset ι)
    (h : ⨅ i ∈ s, (c i).ker ≤ q.ker) :
    ∃ (N : Submodule R W) (f : N →ₗ[R] D), Function.Surjective f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd (LinearMap.ker_eq_top.1 (top_le_iff.1 (by simpa using h))) hq
  | insert i s _ ih =>
    by_cases hK : ⨅ j ∈ s, (c j).ker ≤ q.ker
    · exact ih hK
    -- `q` is nonzero on the common kernel `K` of the others and factors there through `c i`.
    set K := ⨅ j ∈ s, (c j).ker
    let g := c i ∘ₗ K.subtype
    have hle : g.ker ≤ (q ∘ₗ K.subtype).ker := fun x hx ↦
      h (by rw [Finset.iInf_insert]; exact ⟨hx, x.property⟩)
    refine ⟨g.range, g.ker.liftQ (q ∘ₗ K.subtype) hle ∘ₗ g.quotKerEquivRange.symm.toLinearMap,
      LinearMap.surjective_of_ne_zero fun h0 ↦ hK fun x hx ↦ ?_⟩
    simpa using LinearMap.congr_fun h0 (g.quotKerEquivRange (Submodule.Quotient.mk ⟨x, hx⟩))

/-- **In a simple module a commuting scalar that kills one nonzero element kills every element.**
The scalar `c` may act through any action commuting with the `R`-action: a natural number or an
integer, an element of the center of `R`, or an `R`-linear endomorphism of `M`. -/
theorem forall_smul_eq_zero_of_ne_zero_of_smul_eq_zero {S : Type*} [SMul S M]
    [SMulCommClass R S M] [IsSimpleModule R M] {c : S} {m₀ : M} (hm₀ : m₀ ≠ 0) (h : c • m₀ = 0)
    (m : M) : c • m = 0 := by
  obtain ⟨r, rfl⟩ := _root_.IsSimpleModule.toSpanSingleton_surjective R hm₀ m
  simp only [LinearMap.toSpanSingleton_apply, ← smul_comm r c, h, smul_zero]

/-- **The image of `R` in the endomorphisms of a simple module is a prime ring.** If `x * r * y`
acts on the simple module `M` by zero for every `r`, then `x` or `y` acts by zero. -/
theorem smul_eq_zero_or_of_mul_mul_smul_eq_zero [IsSimpleModule R M] {x y : R}
    (h : ∀ r : R, ∀ m : M, (x * r * y) • m = 0) :
    (∀ m : M, x • m = 0) ∨ ∀ m : M, y • m = 0 := by
  by_contra! ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
  obtain ⟨r, rfl⟩ := _root_.IsSimpleModule.toSpanSingleton_surjective R hm₂ m₁
  exact hm₁ (by simpa only [LinearMap.toSpanSingleton_apply, mul_smul] using h r m₂)

/-- An element `a` of `R` that kills a nonzero vector `m₀` of the simple module `M` and commutes
with every element of `R` modulo the annihilator of `M` kills all of `M`. Compare
`TauCeti.forall_smul_eq_zero_of_ne_zero_of_smul_eq_zero`, for scalars commuting with `R`. -/
theorem smul_eq_zero_of_forall_commutator_smul_eq_zero [IsSimpleModule R M] {m₀ : M}
    (hm₀ : m₀ ≠ 0) {a : R} (ha : a • m₀ = 0) (hra : ∀ r : R, ∀ m : M, (a * r - r * a) • m = 0)
    (m : M) : a • m = 0 := by
  obtain ⟨r, rfl⟩ := _root_.IsSimpleModule.toSpanSingleton_surjective R hm₀ m
  rw [LinearMap.toSpanSingleton_apply, smul_smul, ← sub_add_cancel (a * r) (r * a), add_smul,
    hra, zero_add, mul_smul, ha, smul_zero]

/-- A family of modules containing every quotient of `R` by a maximal left ideal, up to isomorphism,
contains every simple module up to isomorphism. -/
theorem exists_linearEquiv_of_forall_isMaximal {ι : Type*} {T : ι → Type*}
    [∀ i, AddCommGroup (T i)] [∀ i, Module R (T i)]
    (hT : ∀ I : Ideal R, I.IsMaximal → ∃ i, Nonempty ((R ⧸ I) ≃ₗ[R] T i)) [IsSimpleModule R M] :
    ∃ i, Nonempty (M ≃ₗ[R] T i) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule R M›
  obtain ⟨i, ⟨f⟩⟩ := hT I hI
  exact ⟨i, ⟨e.trans f⟩⟩

/-- A nonzero module on which `A` acts through all of `End_k(M)` is simple: every nonzero vector
is sent to every vector by some `k`-linear endomorphism, hence by some element of `A`. -/
theorem _root_.IsSimpleModule.of_lsmul_surjective {k A M : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [Nontrivial M]
    (hs : Function.Surjective (Algebra.lsmul k k M : A →ₐ[k] Module.End k M)) :
    IsSimpleModule A M :=
  isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, fun x hx z => by
    obtain ⟨f, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective (Module.End k M) hx z
    obtain ⟨a, ha⟩ := hs f
    exact ⟨a, by simp [← ha]⟩⟩

/-- The image of a simple factor under an injective linear map out of a product is simple. -/
theorem _root_.LinearMap.isSimpleModule_range_comp_single {ι : Type*} [DecidableEq ι]
    {T : ι → Type*} [∀ i, AddCommGroup (T i)] [∀ i, Module R (T i)] (e : (∀ i, T i) →ₗ[R] M)
    (he : Function.Injective e) (i : ι) [IsSimpleModule R (T i)] :
    IsSimpleModule R (LinearMap.range (e ∘ₗ LinearMap.single R T i)) :=
  .congr (e.equivRangeCompSingle he i).symm

end SimpleModule

/-- **A product of two semisimple modules is semisimple.** -/
instance _root_.IsSemisimpleModule.prod [IsSemisimpleModule R M] [IsSemisimpleModule R N] :
    IsSemisimpleModule R (M × N) := by
  -- The plan is that of Mathlib's binary-product `IsSemisimpleRing` instance, one level down:
  -- `M × N` is the join of the two coordinate copies, each of which is a semisimple submodule.
  have hsup := IsSemisimpleModule.sup
    (IsSemisimpleModule.range (LinearMap.inl R M N))
    (IsSemisimpleModule.range (LinearMap.inr R M N))
  rw [LinearMap.range_inl, LinearMap.range_inr, Submodule.fst_sup_snd] at hsup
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

/-- **Simplicity over `R` and over `R ⧸ I` agree** for an `R ⧸ I`-module. -/
theorem isSimpleModule_iff_of_isScalarTower_quotient {I : Ideal R} [I.IsTwoSided]
    [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M] :
    IsSimpleModule R M ↔ IsSimpleModule (R ⧸ I) M :=
  LinearMap.isSimpleModule_iff_of_bijective (σ := Ideal.Quotient.mk I)
    ⟨⟨id, fun _ _ ↦ rfl⟩, fun a x ↦ (quotient_mk_smul_of_isScalarTower a x).symm⟩
    Function.bijective_id

end TauCeti
