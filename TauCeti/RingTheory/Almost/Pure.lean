/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import TauCeti.RingTheory.Almost.Flat
public import TauCeti.RingTheory.Pure.Basic
import Mathlib.LinearAlgebra.LeftExact
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Almost pure linear maps

Let `S = (R, m)` be a basic setup. A linear map `f : M → N` of `R`-modules is *almost pure* if
for every `R`-module `P` the kernel of `P ⊗ f : P ⊗[R] M → P ⊗[R] N` is almost zero, that is,
killed by every element of `m` (André, *La conjecture du facteur direct*, Annexe A.4). This is
the almost analogue of purity (universal injectivity, `LinearMap.IsPure`): pure maps are almost
pure for every setup, and in the classical setup `m = R` the two notions agree. For a setup over
a ring `V` and a `V`-algebra `R`, almost purity of `R`-linear maps refers to the base-changed
setup `(R, mR)` (`TauCeti.Almost.BasicSetup.baseChange`), whose almost zero modules are the
`R`-modules killed by the image of `m`.

Tensoring with the flat idempotent module `m~ = m ⊗[R] m` reduces almost purity to purity:
`f` is almost pure exactly when `m~ ⊗ f` is pure. The functor `M ↦ m~ ⊗[R] M` is the model
`M ↦ (M^a)_!` of the left adjoint of almostification by firm modules
(`TauCeti.Almost.BasicSetup.firm`), so this says that `f` is almost pure iff `f^a_!` is pure.
Through it the purity API transfers: almost purity can be tested on finitely presented modules,
is independent of the universe of the test modules, and is closed under composition and under
tensoring with any module.

Linear maps out of finitely presented modules lift along the cokernel of an almost pure map, up to
`m`. If `M → N → Q → 0` is exact with `M → N` almost pure, then for every finitely presented `P`
the map `Hom(P, N) → Hom(P, Q)` is almost surjective. In particular, if `Q` is finitely presented,
then for every `η ∈ m` there is `h : Q → N` with `g ∘ h = η • id`: the extension splits up to every
element of `m`. In the classical setup this is the splitting of pure injections with finitely
presented cokernel. Finally, an algebra `T` over `R` whose almostification is faithfully flat has
almost pure structure map `R → T`, the almost analogue of the purity of faithfully flat ring maps.

## Main definitions

* `TauCeti.Almost.BasicSetup.IsAlmostPure`: `f` is almost pure if `f.lTensor P` has almost zero
  kernel for every module `P`.

## Main results

* `TauCeti.Almost.BasicSetup.isAlmostPure_iff_isPure_lTensor_tilde`: `f` is almost pure iff
  `m~ ⊗ f` is pure.
* `TauCeti.Almost.BasicSetup.isAlmostPure_iff_forall_finitePresentation`: almost purity can be
  tested on finitely presented modules, and
  `TauCeti.Almost.BasicSetup.IsAlmostPure.isAlmostZero_ker_lTensor`: an almost pure map has almost
  zero kernel after tensoring with a module in any universe.
* `LinearMap.IsPure.isAlmostPure`, `TauCeti.Almost.BasicSetup.IsAlmostIso.isAlmostPure`: pure maps
  and almost isomorphisms are almost pure.
* `TauCeti.Almost.BasicSetup.isAlmostPure_classical_iff`: in the classical setup almost purity is
  purity; `TauCeti.Almost.BasicSetup.isAlmostPure_zero`: in the zero setup every map is almost
  pure.
* `TauCeti.Almost.BasicSetup.IsAlmostPure.comp`, `TauCeti.Almost.BasicSetup.IsAlmostPure.of_comp`:
  almost pure maps are closed under composition, and if `g ∘ f` is almost pure then so is `f`.
* `TauCeti.Almost.BasicSetup.IsAlmostPure.lTensor`,
  `TauCeti.Almost.BasicSetup.IsAlmostPure.rTensor`: almost pure maps stay almost pure after
  tensoring with any module on either side, and
  `TauCeti.Almost.BasicSetup.IsAlmostPure.isAlmostZero_ker_rTensor`: an almost pure map has almost
  zero kernel after tensoring on the right.
* `TauCeti.Almost.BasicSetup.IsAlmostPure.exists_rTensor_eq_zero_and_lTensor_eq_smul`: the
  equational form of almost purity, for an exact sequence `M → N → Q → 0` and any linear map.
* `TauCeti.Almost.BasicSetup.IsAlmostPure.exists_comp_eq_smul`: if `M → N → Q → 0` is exact and
  `M → N` is almost pure, then linear maps from a finitely presented module to `Q` lift to `N` up to
  every element of `m`; `TauCeti.Almost.BasicSetup.IsAlmostPure.exists_comp_eq_smul_id`: an almost
  pure map with finitely presented cokernel splits up to every element of `m`.
* `TauCeti.Almost.BasicSetup.isAlmostPure_algebraLinearMap`: an algebra with faithfully flat
  almostification has almost pure structure map.
* `TauCeti.Almost.BasicSetup.isAlmostPure_of_isAlmostZero`: every map out of an almost zero
  module is almost pure.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), Annexe A.4,
  Lemme A.4.1.
* O. Gabber, L. Ramero, *Almost ring theory*, Lecture Notes in Mathematics 1800, §2.2 and §2.4.
-/

public section

open TensorProduct

universe u

namespace TauCeti.Almost.BasicSetup

variable {R : Type u} [CommRing R] (S : BasicSetup R)
  {M N Q : Type*} [AddCommGroup M] [_root_.Module R M] [AddCommGroup N] [_root_.Module R N]
  [AddCommGroup Q] [_root_.Module R Q]

/-- A linear map `f : M →ₗ[R] N` is *almost pure* for the basic setup `S = (R, m)` if the kernel
of `f.lTensor P : P ⊗[R] M → P ⊗[R] N` is almost zero for every `R`-module `P` in the universe of
`R`. By `TauCeti.Almost.BasicSetup.IsAlmostPure.isAlmostZero_ker_lTensor` the same then holds for
modules in every universe. -/
def IsAlmostPure (f : M →ₗ[R] N) : Prop :=
  ∀ (P : Type u) [AddCommGroup P] [_root_.Module R P], S.IsAlmostZero (LinearMap.ker (f.lTensor P))

variable {S}

/-- Unfolding `TauCeti.Almost.BasicSetup.IsAlmostPure`: the kernel of `f.lTensor P` is almost zero
for every `P` in the universe of `R`. -/
theorem isAlmostPure_iff {f : M →ₗ[R] N} :
    S.IsAlmostPure f ↔ ∀ (P : Type u) [AddCommGroup P] [_root_.Module R P],
      S.IsAlmostZero (LinearMap.ker (f.lTensor P)) :=
  Iff.rfl

/-- For every module `P`, the kernel of `P ⊗ f` is almost zero iff `P ⊗ (m~ ⊗ f)` is injective:
tensoring with `m~` detects almost zero kernels, and the two tensor products differ by the
exchange of the factors `P` and `m~`. -/
private theorem isAlmostZero_ker_lTensor_iff_injective {f : M →ₗ[R] N} (P : Type*) [AddCommGroup P]
    [_root_.Module R P] : S.IsAlmostZero (LinearMap.ker (f.lTensor P)) ↔
      Function.Injective ((f.lTensor S.tilde).lTensor P) := by
  rw [isAlmostZero_ker_iff_lTensor_injective, LinearMap.lTensor_lTensor_eq_leftComm]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, EquivLike.injective_comp,
    EquivLike.comp_injective]

/-- **Almost purity is purity after tensoring with `m~`.** Since `m~ ⊗[R] M` models `(M^a)_!`,
this says that `f` is almost pure iff `f^a_!` is pure. -/
theorem isAlmostPure_iff_isPure_lTensor_tilde {f : M →ₗ[R] N} :
    S.IsAlmostPure f ↔
      LinearMap.IsPure (M := S.tilde ⊗[R] M) (N := S.tilde ⊗[R] N) (f.lTensor S.tilde) := by
  simp only [isAlmostPure_iff, LinearMap.isPure_iff, isAlmostZero_ker_lTensor_iff_injective]

/-- **Almost purity can be tested on finitely presented modules.** -/
theorem isAlmostPure_iff_forall_finitePresentation {f : M →ₗ[R] N} :
    S.IsAlmostPure f ↔ ∀ (P : Type u) [AddCommGroup P] [_root_.Module R P]
      [_root_.Module.FinitePresentation R P], S.IsAlmostZero (LinearMap.ker (f.lTensor P)) := by
  simp only [isAlmostPure_iff_isPure_lTensor_tilde, LinearMap.isPure_iff_forall_finitePresentation,
    isAlmostZero_ker_lTensor_iff_injective]

namespace IsAlmostPure

variable {f : M →ₗ[R] N}

/-- An almost pure map becomes pure after tensoring with `m~`. -/
theorem isPure_lTensor_tilde (hf : S.IsAlmostPure f) :
    LinearMap.IsPure (M := S.tilde ⊗[R] M) (N := S.tilde ⊗[R] N) (f.lTensor S.tilde) :=
  isAlmostPure_iff_isPure_lTensor_tilde.mp hf

/-- After tensoring with a module in any universe, an almost pure map has almost zero kernel. -/
theorem isAlmostZero_ker_lTensor (hf : S.IsAlmostPure f) (P : Type*) [AddCommGroup P]
    [_root_.Module R P] : S.IsAlmostZero (LinearMap.ker (f.lTensor P)) :=
  (isAlmostZero_ker_lTensor_iff_injective P).mpr (hf.isPure_lTensor_tilde.lTensor_injective P)

/-- An almost pure map has almost zero kernel. -/
theorem isAlmostZero_ker (hf : S.IsAlmostPure f) : S.IsAlmostZero (LinearMap.ker f) := by
  rw [isAlmostZero_ker_iff_lTensor_injective]
  exact hf.isPure_lTensor_tilde.injective

end IsAlmostPure

/-- A pure map is almost pure, for every basic setup. -/
theorem _root_.LinearMap.IsPure.isAlmostPure {f : M →ₗ[R] N} (hf : f.IsPure)
    (S : BasicSetup R) : S.IsAlmostPure f :=
  isAlmostPure_iff_isPure_lTensor_tilde.mpr (hf.lTensor S.tilde)

/-- An almost isomorphism is almost pure: it stays an almost isomorphism after tensoring. -/
theorem IsAlmostIso.isAlmostPure {f : M →ₗ[R] N} (hf : S.IsAlmostIso f) : S.IsAlmostPure f :=
  fun P _ _ ↦ (isAlmostIso_iff.mp (hf.lTensor P)).1

/-- A linear map out of an almost zero module is almost pure. -/
theorem isAlmostPure_of_isAlmostZero (hM : S.IsAlmostZero M) (f : M →ₗ[R] N) :
    S.IsAlmostPure f :=
  fun P _ _ ↦ (hM.tensorProduct P).of_injective (LinearMap.ker (f.lTensor P)).injective_subtype

/-- In the classical setup `m = R`, almost purity is purity. -/
@[simp]
theorem isAlmostPure_classical_iff {f : M →ₗ[R] N} :
    (classical R).IsAlmostPure f ↔ f.IsPure := by
  simp only [isAlmostPure_iff, isAlmostZero_classical_iff, Submodule.subsingleton_iff_eq_bot,
    LinearMap.ker_eq_bot, LinearMap.isPure_iff]

/-- In the zero setup `m = 0`, every linear map is almost pure. -/
@[simp]
theorem isAlmostPure_zero (f : M →ₗ[R] N) : (zero R).IsAlmostPure f :=
  fun _ _ _ ↦ isAlmostZero_zero

variable {f : M →ₗ[R] N} {g : N →ₗ[R] Q}

/-- The composite of almost pure maps is almost pure. -/
theorem IsAlmostPure.comp (hg : S.IsAlmostPure g) (hf : S.IsAlmostPure f) :
    S.IsAlmostPure (g ∘ₗ f) := by
  rw [isAlmostPure_iff_isPure_lTensor_tilde, LinearMap.lTensor_comp]
  exact hg.isPure_lTensor_tilde.comp hf.isPure_lTensor_tilde

/-- If `g ∘ f` is almost pure, then `f` is almost pure. -/
theorem IsAlmostPure.of_comp (h : S.IsAlmostPure (g ∘ₗ f)) : S.IsAlmostPure f := by
  rw [isAlmostPure_iff_isPure_lTensor_tilde, LinearMap.lTensor_comp] at h
  exact isAlmostPure_iff_isPure_lTensor_tilde.mpr h.of_comp

/-- Tensoring an almost pure map on the left with a module gives an almost pure map. -/
theorem IsAlmostPure.lTensor (hf : S.IsAlmostPure f) (P : Type*) [AddCommGroup P]
    [_root_.Module R P] : S.IsAlmostPure (f.lTensor P) := by
  rw [isAlmostPure_iff_isPure_lTensor_tilde, LinearMap.lTensor_lTensor_eq_leftComm]
  refine LinearMap.IsPure.comp ?_ ((hf.isPure_lTensor_tilde.lTensor P).comp ?_) <;>
    exact LinearEquiv.isPure _

/-- Tensoring an almost pure map on the right with a module gives an almost pure map. -/
theorem IsAlmostPure.rTensor (hf : S.IsAlmostPure f) (P : Type*) [AddCommGroup P]
    [_root_.Module R P] : S.IsAlmostPure (f.rTensor P) := by
  rw [← LinearMap.comm_comp_lTensor_comp_comm_eq]
  exact (((TensorProduct.comm R P N).isPure.isAlmostPure S).comp (hf.lTensor P)).comp
    ((TensorProduct.comm R M P).isPure.isAlmostPure S)

/-- After tensoring on the right with a module in any universe, an almost pure map has almost zero
kernel. -/
theorem IsAlmostPure.isAlmostZero_ker_rTensor (hf : S.IsAlmostPure f) (P : Type*)
    [AddCommGroup P] [_root_.Module R P] : S.IsAlmostZero (LinearMap.ker (f.rTensor P)) :=
  (hf.rTensor P).isAlmostZero_ker

/-- **The equational form of almost purity.** Let `M → N → Q → 0` be exact with `M → N` almost
pure, and let `d : A → B` be any linear map. Then for every `η ∈ m`, each element `z` of `A ⊗ Q`
killed by `d ⊗ Q` is, after multiplication by `η`, the image of an element of `A ⊗ N` killed by
`d ⊗ N`. -/
theorem IsAlmostPure.exists_rTensor_eq_zero_and_lTensor_eq_smul (hf : S.IsAlmostPure f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) {A B : Type*} [AddCommGroup A]
    [_root_.Module R A] [AddCommGroup B] [_root_.Module R B] (d : A →ₗ[R] B) {z : A ⊗[R] Q}
    (hz : d.rTensor Q z = 0) {η : R} (hη : η ∈ S.ideal) :
    ∃ y : A ⊗[R] N, d.rTensor N y = 0 ∧ g.lTensor A y = η • z := by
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

/-- **Lifting along almost pure maps up to `m`** (André, Lemme A.4.1). If `M → N → Q → 0` is exact
and `M → N` is almost pure, then for every finitely presented module `P` the map
`Hom(P, N) → Hom(P, Q)` is almost surjective: for every `φ : P → Q` and `η ∈ m` there is a linear
map `h : P → N` with `g ∘ h = η • φ`. -/
theorem IsAlmostPure.exists_comp_eq_smul {P : Type*} [AddCommGroup P] [_root_.Module R P]
    [_root_.Module.FinitePresentation R P] (hf : S.IsAlmostPure f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (φ : P →ₗ[R] Q) {η : R} (hη : η ∈ S.ideal) :
    ∃ h : P →ₗ[R] N, g ∘ₗ h = η • φ := by
  -- Present `P` as the cokernel of `ρ : Rᵐ → Rⁿ`, through `π : Rⁿ → P`. Linear maps out of `Rⁿ`
  -- are the elements of `(Rⁿ)* ⊗ −`, and precomposition with `ρ` is `ρ* ⊗ −`.
  obtain ⟨n, m, π, ρ, hπ, hρπ⟩ := _root_.Module.FinitePresentation.exists_fin' R P
  have hz : ρ.dualMap.rTensor Q ((dualTensorHomEquiv R (Fin n → R) Q).symm (φ ∘ₗ π)) = 0 := by
    refine dualTensorHom_bijective.1 ?_
    simpa [LinearMap.lcomp_apply', LinearMap.comp_assoc, hρπ.linearMap_comp_eq_zero] using
      LinearMap.congr_fun (dualTensorHom_comp_rTensor_dualMap (P := Q) ρ)
        ((dualTensorHomEquiv R _ Q).symm (φ ∘ₗ π))
  obtain ⟨y, hy₀, hy⟩ :=
    hf.exists_rTensor_eq_zero_and_lTensor_eq_smul hfg hg ρ.dualMap hz hη
  -- The map `ψ : Rⁿ → N` given by `y` vanishes on the relations and lifts `η • φ ∘ π`.
  set ψ := dualTensorHom R (Fin n → R) N y
  have hψ : ψ ∘ₗ ρ = 0 := by
    simpa [LinearMap.lcomp_apply', hy₀] using
      (LinearMap.congr_fun (dualTensorHom_comp_rTensor_dualMap (P := N) ρ) y).symm
  have hgψ : g ∘ₗ ψ = η • (φ ∘ₗ π) := by
    simpa [hy] using
      (LinearMap.congr_fun (dualTensorHom_comp_lTensor (M := Fin n → R) g) y).symm
  -- So `ψ` factors through `P`, and the factorisation is the required map.
  obtain ⟨h, hh⟩ := (LinearMap.exact_lcomp_of_exact_of_surjective N hρπ hπ ψ).mp hψ
  rw [LinearMap.lcomp_apply'] at hh
  exact ⟨h, (LinearMap.cancel_right hπ).mp <| by
    rw [LinearMap.comp_assoc, hh, hgψ, LinearMap.smul_comp]⟩

/-- **Almost pure maps split up to `m` against finitely presented cokernels** (André, Lemme A.4.1).
If `M → N → Q → 0` is exact, `M → N` is almost pure and `Q` is finitely presented, then for every
`η ∈ m` there is a linear map `h : Q → N` with `g ∘ h = η • id`. -/
theorem IsAlmostPure.exists_comp_eq_smul_id [_root_.Module.FinitePresentation R Q]
    (hf : S.IsAlmostPure f) (hfg : Function.Exact f g) (hg : Function.Surjective g) {η : R}
    (hη : η ∈ S.ideal) : ∃ h : Q →ₗ[R] N, g ∘ₗ h = η • LinearMap.id :=
  hf.exists_comp_eq_smul hfg hg LinearMap.id hη

/-- **Almost faithfully flat algebras are almost pure.** If `T` is an `R`-algebra whose
almostification is faithfully flat, then the structure map `R → T` is almost pure. This is the
almost analogue of `RingHom.FaithfullyFlat.isPure`. -/
theorem isAlmostPure_algebraLinearMap {T : Type u} [Ring T] [Algebra R T]
    [Almost.Module.FaithfullyFlat ((Almost.Module.toAlmost S).obj (ModuleCat.of R T))] :
    S.IsAlmostPure (Algebra.linearMap R T) := by
  -- Let `K` be the kernel of `P → P ⊗ T`. Tensoring with `T` makes `K → P` zero, because
  -- `T ⊗ P → T ⊗ P ⊗ T` is split injective, so flatness makes `T ⊗ K` almost zero.
  obtain ⟨hflat, hfaith⟩ := (Almost.Module.faithfullyFlat_toAlmost_obj_iff _).mp ‹_›
  intro P _ _
  set u := (Algebra.linearMap R T).lTensor P
  set K := LinearMap.ker u
  -- The map `T ⊗ (P ⊗ R) → T ⊗ (P ⊗ T)` is injective: up to exchanging `T` and `P`, it is `P`
  -- tensored with the split injection `T ⊗ R → T ⊗ T`.
  have hsplit : ((Algebra.linearMap R T).lTensor T).IsPure :=
    LinearMap.isPure_of_comp_eq_id (g := (TensorProduct.rid R T).symm.toLinearMap ∘ₗ
      LinearMap.mul' R T) (by ext; simp)
  have hinj : Function.Injective (u.lTensor T) := by
    rw [LinearMap.lTensor_lTensor_eq_leftComm]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, EquivLike.injective_comp,
      EquivLike.comp_injective]
    exact hsplit.lTensor_injective P
  -- Hence `T ⊗ K → T ⊗ (P ⊗ R)` vanishes, and flatness makes its kernel `T ⊗ K` almost zero.
  have hzero : K.subtype.lTensor T = 0 := by
    refine LinearMap.ext fun x ↦ hinj ?_
    rw [← LinearMap.lTensor_comp_apply, LinearMap.comp_ker_subtype, LinearMap.lTensor_zero,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  have hK := (Almost.Module.flat_toAlmost_obj_iff _).mp hflat (ModuleCat.ofHom K.subtype)
    K.injective_subtype
  rw [ModuleCat.hom_ofHom, hzero, LinearMap.ker_zero] at hK
  -- By faithful flatness, `K` is almost zero. The tensor product `T ⊗ K` of `ModuleCat R` is
  -- `ModuleCat.of R (T ⊗[R] K)` by definition of its monoidal structure, which `exact` unfolds.
  exact hfaith (ModuleCat.of R K) (hK.of_injective (LinearEquiv.ofTop ⊤ rfl).symm.injective)

end TauCeti.Almost.BasicSetup
