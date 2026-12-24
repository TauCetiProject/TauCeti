/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Almost.BasicSetup
public import TauCeti.RingTheory.Pure.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# Almost pure linear maps

Let `S = (V, m)` be a basic setup. A linear map `f : M → N` of `V`-modules is *almost pure* if for
every `V`-module `P` the kernel of `P ⊗[V] M → P ⊗[V] N` is almost zero, that is, killed by `m`.
For `m~ = m ⊗[V] m`, the map `f` is almost pure exactly when `m~ ⊗[V] f` is pure. This is the
statement that `f` is almost pure iff the map `M_! → N_!` is pure,
and it transfers the theory of pure maps to almost pure maps: finitely presented test modules
suffice, and test modules of every universe are allowed.

For modules over a `V`-algebra `R`, almost purity is taken for the setup `S.baseChange R`, whose
ideal is `m R`. By `TauCeti.Almost.BasicSetup.isAlmostPure_baseChange_iff` it means that for every
`R`-module `P` the kernel of `P ⊗[R] f` is killed by `m`.

## Main definitions

* `TauCeti.Almost.BasicSetup.IsAlmostPure`: almost pure linear maps.

## Main results

* `TauCeti.Almost.BasicSetup.isAlmostPure_iff_isPure_lTensor_tilde`: `f` is almost pure iff
  `m~ ⊗[V] f` is pure.
* `TauCeti.Almost.BasicSetup.isAlmostPure_iff_forall_finitePresentation`: almost purity can be
  tested on finitely presented modules.
* `TauCeti.Almost.BasicSetup.IsAlmostPure.isAlmostZero_ker_lTensor`: the kernel of `P ⊗[V] f` is
  almost zero for `P` in any universe;
  `TauCeti.Almost.BasicSetup.IsAlmostPure.isAlmostZero_ker_rTensor` is the version for `f ⊗[V] P`.
* `TauCeti.Almost.BasicSetup.isAlmostPure_classical_iff`: for the setup `(V, V)`, almost purity is
  purity; `LinearMap.IsPure.isAlmostPure`: a pure map is almost pure for every setup.
* `TauCeti.Almost.BasicSetup.IsAlmostIso.isAlmostPure`: almost isomorphisms are almost pure, for
  example the inclusion `m → V`.
* `TauCeti.Almost.BasicSetup.IsAlmostPure.comp`,
  `TauCeti.Almost.BasicSetup.IsAlmostPure.of_comp`: almost pure maps are closed under composition,
  and if `g ∘ f` is almost pure, then so is `f`.
* `TauCeti.Almost.BasicSetup.IsAlmostPure.lTensor`,
  `TauCeti.Almost.BasicSetup.IsAlmostPure.rTensor`: almost purity is stable under tensoring with a
  module.
* `TauCeti.Almost.BasicSetup.IsAlmostPure.exists_rTensor_eq_zero_and_lTensor_eq_smul`: the
  equational form of almost purity, for an exact sequence `M → N → Q → 0` and any linear map.
* `TauCeti.Almost.BasicSetup.isAlmostPure_of_forall_exists_comp_eq_smul_id`: a map with a
  retraction up to `ε`, for every `ε ∈ m`, is almost pure.
* `TauCeti.Almost.BasicSetup.IsAlmostPure.baseChange`,
  `TauCeti.Almost.BasicSetup.IsAlmostPure.restrictScalars`: almost purity is stable under base
  change and under restriction of scalars.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), Annexe A.4,
  Lemme A.4.1.
* O. Gabber, L. Ramero, *Almost ring theory*, Lecture Notes in Mathematics 1800, §2.2.
-/

public section

open TensorProduct

universe u v

namespace TauCeti.Almost.BasicSetup

variable {V : Type u} [CommRing V] (S : BasicSetup V) {M N Q : Type*} [AddCommGroup M] [Module V M]
  [AddCommGroup N] [Module V N] [AddCommGroup Q] [Module V Q]

/-- A linear map `f : M →ₗ[V] N` is *almost pure* for the basic setup `(V, m)` if the kernel of
`f.lTensor P : P ⊗[V] M → P ⊗[V] N` is killed by `m` for every `V`-module `P` in the universe of
`V`. By `IsAlmostPure.isAlmostZero_ker_lTensor` the same then holds in every universe. -/
def IsAlmostPure (f : M →ₗ[V] N) : Prop :=
  ∀ (P : Type u) [AddCommGroup P] [Module V P], S.IsAlmostZero (LinearMap.ker (f.lTensor P))

variable {S}

/-- Unfolding `IsAlmostPure`: the kernel of `f.lTensor P` is almost zero for every `P` in the
universe of `V`. -/
theorem isAlmostPure_iff {f : M →ₗ[V] N} :
    S.IsAlmostPure f ↔ ∀ (P : Type u) [AddCommGroup P] [Module V P],
      S.IsAlmostZero (LinearMap.ker (f.lTensor P)) :=
  Iff.rfl

/-- For one test module `P`, the kernel of `P ⊗ f` is almost zero iff `P ⊗ (m~ ⊗ f)` is
injective. -/
private theorem isAlmostZero_ker_lTensor_iff (f : M →ₗ[V] N) (P : Type*) [AddCommGroup P]
    [Module V P] : S.IsAlmostZero (LinearMap.ker (f.lTensor P)) ↔
      Function.Injective ((f.lTensor S.tilde).lTensor P) := by
  rw [isAlmostZero_ker_iff_injective_lTensor_tilde, f.lTensor_lTensor_comm P S.tilde]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, EquivLike.injective_comp,
    EquivLike.comp_injective]

/-- **Almost purity as purity.** A linear map `f` is almost pure iff `m~ ⊗[V] f` is pure
(André, Lemme A.4.1). -/
theorem isAlmostPure_iff_isPure_lTensor_tilde {f : M →ₗ[V] N} :
    S.IsAlmostPure f ↔ LinearMap.IsPure (M := S.tilde ⊗[V] M) (N := S.tilde ⊗[V] N)
      (f.lTensor S.tilde) := by
  rw [isAlmostPure_iff, LinearMap.isPure_iff]
  exact ⟨fun h P _ _ ↦ (isAlmostZero_ker_lTensor_iff f P).mp (h P),
    fun h P _ _ ↦ (isAlmostZero_ker_lTensor_iff f P).mpr (h P)⟩

/-- If `f` is almost pure, then the kernel of `P ⊗[V] f` is almost zero for every module `P`, in
any universe. -/
theorem IsAlmostPure.isAlmostZero_ker_lTensor {f : M →ₗ[V] N} (hf : S.IsAlmostPure f) (P : Type*)
    [AddCommGroup P] [Module V P] : S.IsAlmostZero (LinearMap.ker (f.lTensor P)) :=
  (isAlmostZero_ker_lTensor_iff f P).mpr
    ((isAlmostPure_iff_isPure_lTensor_tilde.mp hf).lTensor_injective P)

/-- **Almost purity can be tested on finitely presented modules.** -/
theorem isAlmostPure_iff_forall_finitePresentation {f : M →ₗ[V] N} :
    S.IsAlmostPure f ↔ ∀ (P : Type u) [AddCommGroup P] [Module V P]
      [Module.FinitePresentation V P], S.IsAlmostZero (LinearMap.ker (f.lTensor P)) := by
  rw [isAlmostPure_iff_isPure_lTensor_tilde, LinearMap.isPure_iff_forall_finitePresentation]
  exact ⟨fun h P _ _ _ ↦ (isAlmostZero_ker_lTensor_iff f P).mpr (h P),
    fun h P _ _ _ ↦ (isAlmostZero_ker_lTensor_iff f P).mp (h P)⟩

/-- The kernel of an almost pure map is almost zero. -/
theorem IsAlmostPure.isAlmostZero_ker {f : M →ₗ[V] N} (hf : S.IsAlmostPure f) :
    S.IsAlmostZero (LinearMap.ker f) :=
  isAlmostZero_ker_iff_injective_lTensor_tilde.mpr
    (isAlmostPure_iff_isPure_lTensor_tilde.mp hf).injective

variable (S) in
/-- A pure map is almost pure for every basic setup. -/
theorem _root_.LinearMap.IsPure.isAlmostPure {f : M →ₗ[V] N} (hf : f.IsPure) :
    S.IsAlmostPure f :=
  isAlmostPure_iff_isPure_lTensor_tilde.mpr (hf.lTensor _)

/-- For the classical setup `(V, V)`, almost purity is purity. -/
@[simp]
theorem isAlmostPure_classical_iff {f : M →ₗ[V] N} :
    (classical V).IsAlmostPure f ↔ f.IsPure := by
  simp_rw [isAlmostPure_iff, LinearMap.isPure_iff, isAlmostZero_classical_iff,
    Submodule.subsingleton_iff_eq_bot, LinearMap.ker_eq_bot]

/-- An almost isomorphism is almost pure. In particular the inclusion `m → V` is almost pure. -/
theorem IsAlmostIso.isAlmostPure {f : M →ₗ[V] N} (hf : S.IsAlmostIso f) : S.IsAlmostPure f :=
  fun P _ _ ↦ (isAlmostIso_iff.mp (hf.lTensor P)).1

/-- Every linear map out of an almost zero module is almost pure. -/
theorem IsAlmostZero.isAlmostPure (h : S.IsAlmostZero M) (f : M →ₗ[V] N) : S.IsAlmostPure f :=
  fun P _ _ ↦ (h.tensorProduct P).of_injective (LinearMap.ker (f.lTensor P)).injective_subtype

/-- For the zero setup `(V, 0)`, every linear map is almost pure. -/
@[simp]
theorem isAlmostPure_zero (f : M →ₗ[V] N) : (zero V).IsAlmostPure f :=
  IsAlmostZero.isAlmostPure (isAlmostZero_iff.mpr fun ε hε x ↦ by
    rw [zero_ideal, Ideal.mem_bot] at hε
    rw [hε, zero_smul]) f

variable (S) in
/-- The identity is almost pure. -/
@[simp]
theorem isAlmostPure_id : S.IsAlmostPure (LinearMap.id : M →ₗ[V] M) :=
  (LinearMap.isPure_id V M).isAlmostPure S

variable (S) in
/-- A linear equivalence is almost pure. -/
@[simp]
theorem _root_.LinearEquiv.isAlmostPure (e : M ≃ₗ[V] N) : S.IsAlmostPure e.toLinearMap :=
  e.isPure.isAlmostPure S

variable (S) in
/-- The inclusion `m → V` is almost pure. -/
@[simp]
theorem isAlmostPure_subtype_ideal : S.IsAlmostPure S.ideal.subtype :=
  S.isAlmostIso_subtype.isAlmostPure

/-- The composite of almost pure maps is almost pure. -/
theorem IsAlmostPure.comp {g : N →ₗ[V] Q} {f : M →ₗ[V] N} (hg : S.IsAlmostPure g)
    (hf : S.IsAlmostPure f) : S.IsAlmostPure (g ∘ₗ f) := by
  rw [isAlmostPure_iff_isPure_lTensor_tilde] at hf hg ⊢
  rw [LinearMap.lTensor_comp]
  exact hg.comp hf

/-- If `g ∘ f` is almost pure, then `f` is almost pure. For ring maps `R → A → B` whose composite
is almost pure, this says that `R → A` is almost pure. -/
theorem IsAlmostPure.of_comp {g : N →ₗ[V] Q} {f : M →ₗ[V] N} (h : S.IsAlmostPure (g ∘ₗ f)) :
    S.IsAlmostPure f := by
  rw [isAlmostPure_iff_isPure_lTensor_tilde] at h ⊢
  rw [LinearMap.lTensor_comp] at h
  exact h.of_comp

/-- **Almost purity is stable under `P ⊗[V] −`.** -/
theorem IsAlmostPure.lTensor {f : M →ₗ[V] N} (hf : S.IsAlmostPure f) (P : Type*) [AddCommGroup P]
    [Module V P] : S.IsAlmostPure (f.lTensor P) := by
  rw [isAlmostPure_iff_isPure_lTensor_tilde] at hf ⊢
  rw [f.lTensor_lTensor_comm P S.tilde]
  exact LinearMap.IsPure.comp (LinearEquiv.isPure _)
    (LinearMap.IsPure.comp (hf.lTensor P) (LinearEquiv.isPure _))

/-- **Almost purity is stable under `− ⊗[V] P`.** -/
theorem IsAlmostPure.rTensor {f : M →ₗ[V] N} (hf : S.IsAlmostPure f) (P : Type*) [AddCommGroup P]
    [Module V P] : S.IsAlmostPure (f.rTensor P) := by
  rw [← LinearMap.comm_comp_lTensor_comp_comm_eq]
  exact (((TensorProduct.comm V P N).isPure.isAlmostPure S).comp (hf.lTensor P)).comp
    ((TensorProduct.comm V M P).isPure.isAlmostPure S)

/-- After tensoring on the right with a module in any universe, an almost pure map has almost zero
kernel. -/
theorem IsAlmostPure.isAlmostZero_ker_rTensor {f : M →ₗ[V] N} (hf : S.IsAlmostPure f) (P : Type*)
    [AddCommGroup P] [Module V P] : S.IsAlmostZero (LinearMap.ker (f.rTensor P)) :=
  (hf.rTensor P).isAlmostZero_ker

/-- **The equational form of almost purity.** Let `M → N → Q → 0` be exact with `M → N` almost
pure, and let `d : A → B` be any linear map. Then for every `η ∈ m`, each element `z` of `A ⊗ Q`
killed by `d ⊗ Q` is, after multiplication by `η`, the image of an element of `A ⊗ N` killed by
`d ⊗ N`. -/
theorem IsAlmostPure.exists_rTensor_eq_zero_and_lTensor_eq_smul {f : M →ₗ[V] N}
    {g : N →ₗ[V] Q} (hf : S.IsAlmostPure f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    {A B : Type*} [AddCommGroup A] [Module V A] [AddCommGroup B] [Module V B] (d : A →ₗ[V] B)
    {z : A ⊗[V] Q} (hz : d.rTensor Q z = 0) {η : V} (hη : η ∈ S.ideal) :
    ∃ y : A ⊗[V] N, d.rTensor N y = 0 ∧ g.lTensor A y = η • z := by
  -- Lift `z` to `y ∈ A ⊗ N`. The image of `y` in `B ⊗ N` dies in `B ⊗ Q`, so it is the image
  -- of some `w ∈ B ⊗ M`.
  obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective A hg z
  obtain ⟨w, hw⟩ : d.rTensor N y ∈ LinearMap.range (f.lTensor B) := by
    rw [← (lTensor_exact B hfg hg).linearMap_ker_eq, LinearMap.mem_ker,
      LinearMap.lTensor_rTensor_comm, hz]
  -- In `(B ⧸ d(A)) ⊗ M` the image of `w` is killed by `f`, so by `η`; so `η • w` comes from
  -- some `v ∈ A ⊗ M`.
  set C := LinearMap.range d
  have hwC : C.mkQ.rTensor M w ∈ LinearMap.ker (f.lTensor (B ⧸ C)) := by
    rw [LinearMap.mem_ker, LinearMap.lTensor_rTensor_comm, hw, ← LinearMap.rTensor_comp_apply,
      LinearMap.range_mkQ_comp, LinearMap.rTensor_zero, LinearMap.zero_apply]
  obtain ⟨v, hv⟩ : η • w ∈ LinearMap.range (d.rTensor M) := by
    rw [← (rTensor_exact M (LinearMap.exact_map_mkQ_range d) C.mkQ_surjective).linearMap_ker_eq,
      LinearMap.mem_ker, map_smul]
    exact congrArg Subtype.val ((hf.isAlmostZero_ker_lTensor (B ⧸ C)).smul_eq_zero hη ⟨_, hwC⟩)
  -- Then `η • y - f(v)` is killed by `d ⊗ N` and maps to `η • z`.
  refine ⟨η • y - f.lTensor A v, ?_, ?_⟩
  · rw [map_sub, map_smul, ← LinearMap.lTensor_rTensor_comm, hv, ← hw, map_smul, sub_self]
  · rw [map_sub, map_smul, ← LinearMap.lTensor_comp_apply, hfg.linearMap_comp_eq_zero,
      LinearMap.lTensor_zero, LinearMap.zero_apply, sub_zero]

/-- If for every `ε ∈ m` there is a map `p` with `p ∘ f = ε • id`, then `f` is almost pure. -/
theorem isAlmostPure_of_forall_exists_comp_eq_smul_id
    (h : ∀ ε ∈ S.ideal, ∃ p : N →ₗ[V] M, p ∘ₗ f = ε • LinearMap.id) : S.IsAlmostPure f := by
  refine isAlmostPure_iff.mpr fun P _ _ ↦ isAlmostZero_iff.mpr fun ε hε ⟨x, hx⟩ ↦ Subtype.ext ?_
  obtain ⟨p, hp⟩ := h ε hε
  have hpx := congrArg (p.lTensor P) (LinearMap.mem_ker.mp hx)
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hp] at hpx
  simpa [LinearMap.lTensor_smul] using hpx

/-! ### Modules over an algebra -/

section BaseChange

variable {R : Type v} [CommRing R] [Algebra V R]

/-- For linear maps over a `V`-algebra `R`, almost purity for the setup `(R, m R)` means that the
kernel of `P ⊗[R] f` is killed by the image of `m` for every `R`-module `P`. -/
theorem isAlmostPure_baseChange_iff {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] {f : X →ₗ[R] Y} :
    (S.baseChange R).IsAlmostPure f ↔ ∀ (P : Type v) [AddCommGroup P] [Module R P], ∀ ε ∈ S.ideal,
      ∀ x : P ⊗[R] X, f.lTensor P x = 0 → algebraMap V R ε • x = 0 := by
  simp_rw [isAlmostPure_iff, isAlmostZero_baseChange_iff]
  simp [Subtype.ext_iff]

variable (R) in
/-- **Almost purity is stable under base change**: if `f` is almost pure for `(V, m)`, then
`R ⊗[V] f` is almost pure for `(R, m R)`. -/
theorem IsAlmostPure.baseChange {f : M →ₗ[V] N} (hf : S.IsAlmostPure f) :
    (S.baseChange R).IsAlmostPure (f.baseChange R) := by
  refine isAlmostPure_baseChange_iff.mpr fun P _ _ ε hε x hx ↦ ?_
  let _ : Module V P := Module.compHom P (algebraMap V R)
  have : IsScalarTower V R P := .of_algebraMap_smul fun _ _ ↦ rfl
  -- `P ⊗[R] (R ⊗[V] -)` is identified with `P ⊗[V] -` by `cancelBaseChange`.
  let eM := AlgebraTensorModule.cancelBaseChange V R R P M
  -- By definition, `f.baseChange R` is `AlgebraTensorModule.lTensor R R f`.
  have hb : f.baseChange R = AlgebraTensorModule.lTensor R R f := rfl
  have hx' : AlgebraTensorModule.lTensor R P (AlgebraTensorModule.lTensor R R f) x = 0 := by
    rw [AlgebraTensorModule.coe_lTensor, ← hb]
    exact hx
  have hker : f.lTensor P (eM x) = 0 := by
    have h := LinearMap.congr_fun
      (AlgebraTensorModule.lTensor_comp_cancelBaseChange V R R (M := P) f) x
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, hx', map_zero,
      AlgebraTensorModule.coe_lTensor] at h
  have h := congrArg Subtype.val
    ((hf.isAlmostZero_ker_lTensor P).smul_eq_zero hε ⟨eM x, LinearMap.mem_ker.mpr hker⟩)
  apply eM.injective
  rw [map_smul, map_zero, algebraMap_smul]
  simpa using h

/-- If `f` is almost pure for `(R, m R)` and `Q ⊗[R] f` kills an element `z`, then the image in `R`
of each `ε ∈ m` kills `z`. -/
theorem IsAlmostPure.algebraMap_smul_eq_zero_of_lTensor_eq_zero {X Y : Type*} [AddCommGroup X]
    [Module R X] [AddCommGroup Y] [Module R Y] {f : X →ₗ[R] Y}
    (hf : (S.baseChange R).IsAlmostPure f) {Q : Type*} [AddCommGroup Q] [Module R Q]
    {z : Q ⊗[R] X} (hz : f.lTensor Q z = 0) {ε : V} (hε : ε ∈ S.ideal) :
    algebraMap V R ε • z = 0 :=
  congrArg Subtype.val (isAlmostZero_baseChange_iff.mp
    (hf.isAlmostZero_ker_lTensor Q) ε hε ⟨z, LinearMap.mem_ker.mpr hz⟩)

/-- **Almost purity is stable under restriction of scalars**: a map of `R`-modules that is almost
pure for `(R, m R)` is almost pure for `(V, m)`. With `IsAlmostPure.comp` this composes almost pure
maps in a tower of algebras. -/
theorem IsAlmostPure.restrictScalars {X Y : Type*} [AddCommGroup X] [Module V X] [Module R X]
    [IsScalarTower V R X] [AddCommGroup Y] [Module V Y] [Module R Y] [IsScalarTower V R Y]
    {f : X →ₗ[R] Y} (hf : (S.baseChange R).IsAlmostPure f) :
    S.IsAlmostPure (f.restrictScalars V) := by
  refine fun P _ _ ↦ isAlmostZero_iff.mpr fun ε hε ⟨x, hx⟩ ↦ Subtype.ext ?_
  -- `P ⊗[V] -` is identified with `(R ⊗[V] P) ⊗[R] -` by `cancelBaseChangeLeft`.
  let e := TensorProduct.cancelBaseChangeLeft V R P X
  have h : f.lTensor (R ⊗[V] P) (e.symm x) = 0 := by
    apply (TensorProduct.cancelBaseChangeLeft V R P Y).injective
    rw [TensorProduct.cancelBaseChangeLeft_lTensor, map_zero, e.apply_symm_apply]
    exact LinearMap.mem_ker.mp hx
  have hε' := congrArg e (hf.algebraMap_smul_eq_zero_of_lTensor_eq_zero h hε)
  rw [algebraMap_smul, map_smul, e.apply_symm_apply, map_zero] at hε'
  simpa using hε'

end BaseChange

end TauCeti.Almost.BasicSetup
