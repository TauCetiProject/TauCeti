/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.Almost.Monoidal
public import TauCeti.RingTheory.Almost.ValuationRing

/-!
# Flat and faithfully flat almost modules

Let `S = (V, m)` be a basic setup. An almost `V`-module `M` is *flat* if the functor `M ⊗ -`
on the abelian category `Almost.Module S` is exact. Since the tensor product of almost modules is
always right exact, this means that `M ⊗ -` preserves finite limits, or equivalently
monomorphisms. It is *faithfully flat* if moreover `M ⊗ N ≅ 0` forces `N ≅ 0` (Gabber–Ramero,
Definition 2.4.4). Flat almost modules are the input of almost flat and almost étale algebras,
and of faithfully flat descent for almost modules.

For a `V`-module `M`, almostification computes `M^a ⊗ N^a ≅ (M ⊗[V] N)^a`, so flatness of `M^a`
is a statement about honest tensor products: `M^a` is flat iff for every injective `V`-linear
map `f`, the kernel of `M ⊗ f` is almost zero, that is, `Tor₁^V(M, -)` is almost zero; and
`M^a` is faithfully flat iff moreover `M ⊗[V] N` is almost zero only for almost zero `N`. In
particular a flat (faithfully flat) `V`-module has flat (faithfully flat) almostification
(Gabber–Ramero (2.4.8)), and in the classical setup `m = V` both notions are the usual ones.
Flatness forces `x`-torsion to be almost zero for every regular element `x`, so for a regular
element `x`, the almostification of `V ⧸ (x)` is flat exactly when `V ⧸ (x)` is almost zero.
For the basic setup of a valuation domain, `(V ⧸ (ϖ))^a` is therefore not flat for any nonzero
nonunit `ϖ`, although `V^a` is.

## Main definitions

* `TauCeti.Almost.Module.Flat`: `M ⊗ -` preserves finite limits.
* `TauCeti.Almost.Module.FaithfullyFlat`: `M` is flat and `M ⊗ N ≅ 0` implies `N ≅ 0`.

## Main results

* `TauCeti.Almost.Module.flat_iff_preservesMonomorphisms`: `M` is flat iff `M ⊗ -` preserves
  monomorphisms.
* `TauCeti.Almost.Module.flat_toAlmost_obj_iff`: `M^a` is flat iff `M ⊗[V] f` has almost zero
  kernel for every injective linear map `f`.
* `TauCeti.Almost.Module.faithfullyFlat_toAlmost_obj_iff`: `M^a` is faithfully flat iff it is
  flat and `M ⊗[V] N` is almost zero only for almost zero `N`.
* `TauCeti.Almost.Module.flat_toAlmost_obj` and
  `TauCeti.Almost.Module.faithfullyFlat_toAlmost_obj`: almostification preserves flatness and
  faithful flatness.
* `TauCeti.Almost.Module.flat_toAlmost_obj_classical_iff` and
  `TauCeti.Almost.Module.faithfullyFlat_toAlmost_obj_classical_iff`: in the classical setup the
  notions are Mathlib's `Module.Flat` and `Module.FaithfullyFlat`.
* `TauCeti.Almost.Module.isAlmostZero_torsionBy_of_flat`: if `M^a` is flat, the `x`-torsion of
  `M` is almost zero for every regular `x`.
* `TauCeti.Almost.Module.flat_toAlmost_quotient_span_singleton_iff`: for regular `x`,
  `(V ⧸ (x))^a` is flat iff `V ⧸ (x)` is almost zero.
* `TauCeti.Almost.Module.flat_toAlmost_quotient_span_singleton_ofValuationRing_iff`: for the
  basic setup of a valuation domain and `x ≠ 0`, `(V ⧸ (x))^a` is flat iff `x` is a unit.
* `TauCeti.Almost.Module.Flat.tensorObj` and `TauCeti.Almost.Module.FaithfullyFlat.tensorObj`:
  flatness and faithful flatness are stable under tensor products.
* `TauCeti.Almost.Module.FaithfullyFlat.tensorUnit`: the tensor unit is faithfully flat, and
  `TauCeti.Almost.Module.faithfullyFlat_iff_isZero_tensorUnit_of_isZero`: a zero almost module is
  faithfully flat iff the tensor unit is zero.

## References

* O. Gabber, L. Ramero, *Almost ring theory*, Lecture Notes in Mathematics 1800, §2.4,
  Definition 2.4.4 and (2.4.8)–(2.4.10).
* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §4, Definition/Proposition 4.7.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory TensorProduct

namespace TauCeti.Almost.Module

variable {V : Type u} [CommRing V] {S : BasicSetup V}

/-! ### Flat almost modules -/

/-- An almost module `M` is **flat** if tensoring with `M` is an exact functor, that is, `M ⊗ -`
preserves finite limits; it always preserves finite colimits. -/
class Flat (M : Module S) : Prop where
  /-- Tensoring with a flat almost module preserves finite limits. -/
  preservesFiniteLimits_tensorLeft : PreservesFiniteLimits (tensorLeft M)

attribute [instance] Flat.preservesFiniteLimits_tensorLeft

/-- An almost module is flat iff tensoring with it on the left preserves finite limits. -/
theorem flat_iff_preservesFiniteLimits_tensorLeft (M : Module S) :
    Flat M ↔ PreservesFiniteLimits (tensorLeft M) :=
  ⟨fun h ↦ h.preservesFiniteLimits_tensorLeft, fun h ↦ ⟨h⟩⟩

/-- An almost module is flat iff tensoring with it preserves monomorphisms: tensoring is already
right exact. -/
theorem flat_iff_preservesMonomorphisms (M : Module S) :
    Flat M ↔ (tensorLeft M).PreservesMonomorphisms := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ⟨?_⟩⟩
  have := Functor.preservesHomology_of_preservesMonos_and_cokernels (tensorLeft M)
  exact (tensorLeft M).preservesFiniteLimits_of_preservesHomology

/-- An almost module is flat iff tensoring with it on the right preserves finite limits. -/
theorem flat_iff_preservesFiniteLimits_tensorRight (M : Module S) :
    Flat M ↔ PreservesFiniteLimits (tensorRight M) :=
  ⟨fun _ ↦ preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M),
    fun _ ↦ ⟨preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M).symm⟩⟩

/-- Tensoring on the right with a flat almost module preserves finite limits. -/
instance Flat.preservesFiniteLimits_tensorRight (M : Module S) [Flat M] :
    PreservesFiniteLimits (tensorRight M) :=
  (flat_iff_preservesFiniteLimits_tensorRight M).mp inferInstance

/-- Flatness is invariant under isomorphism. -/
theorem Flat.of_iso {M N : Module S} (e : M ≅ N) [Flat M] : Flat N :=
  ⟨preservesFiniteLimits_of_natIso ((tensoringLeft (Module S)).mapIso e)⟩

/-- A zero almost module is flat. -/
theorem Flat.of_isZero {M : Module S} (hM : IsZero M) : Flat M := by
  refine (flat_iff_preservesMonomorphisms M).mpr ⟨fun {X Y} f _ ↦ ⟨fun g h _ ↦ ?_⟩⟩
  exact ((tensorRight X).map_isZero hM).eq_of_tgt g h

/-- The tensor unit is flat. -/
instance Flat.tensorUnit : Flat (𝟙_ (Module S)) :=
  ⟨preservesFiniteLimits_of_natIso (leftUnitorNatIso (Module S)).symm⟩

/-- The tensor product of two flat almost modules is flat. -/
instance Flat.tensorObj (M N : Module S) [Flat M] [Flat N] : Flat (M ⊗ N) :=
  ⟨preservesFiniteLimits_of_natIso (tensorLeftTensor M N).symm⟩

/-! ### Flatness of almostifications -/

/-- `M^a` is flat iff the composite of `M ⊗[V] -` with almostification preserves finite limits. -/
theorem flat_toAlmost_obj_iff_preservesFiniteLimits (M : ModuleCat.{u} V) :
    Flat ((toAlmost S).obj M) ↔ PreservesFiniteLimits (tensorLeft M ⋙ toAlmost S) := by
  rw [flat_iff_preservesFiniteLimits_tensorLeft,
    ← ObjectProperty.SerreClassLocalization.preservesFiniteLimits_comp_iff (toAlmost S)
      S.almostZero]
  exact ⟨fun _ ↦ preservesFiniteLimits_of_natIso (Functor.Monoidal.commTensorLeft (toAlmost S) M),
    fun _ ↦ preservesFiniteLimits_of_natIso
      (Functor.Monoidal.commTensorLeft (toAlmost S) M).symm⟩

/-- **The almost flatness criterion.** For a `V`-module `M`, the almost module `M^a` is flat iff
`M ⊗[V] f` has almost zero kernel for every injective `V`-linear map `f`, that is, iff
`Tor₁^V(M, -)` is almost zero (Gabber–Ramero (2.4.10)). -/
theorem flat_toAlmost_obj_iff (M : ModuleCat.{u} V) :
    Flat ((toAlmost S).obj M) ↔ ∀ ⦃X Y : ModuleCat.{u} V⦄ (f : X ⟶ Y),
      Function.Injective f.hom → S.IsAlmostZero (LinearMap.ker (f.hom.lTensor M)) := by
  rw [flat_toAlmost_obj_iff_preservesFiniteLimits]
  refine ⟨fun _ X Y f hf ↦ ?_, fun h ↦ ?_⟩
  · have : Mono f := (ModuleCat.mono_iff_injective f).mpr hf
    have := (tensorLeft M ⋙ toAlmost S).map_mono f
    rwa [Functor.comp_map, curriedTensor_obj_map, mono_toAlmost_map_iff,
      ModuleCat.hom_whiskerLeft] at this
  · have : (tensorLeft M ⋙ toAlmost S).PreservesMonomorphisms := ⟨fun {X Y} f hf ↦ by
      rw [Functor.comp_map, curriedTensor_obj_map, mono_toAlmost_map_iff,
        ModuleCat.hom_whiskerLeft]
      exact h f ((ModuleCat.mono_iff_injective f).mp hf)⟩
    have := Functor.preservesHomology_of_preservesMonos_and_cokernels (tensorLeft M ⋙ toAlmost S)
    exact (tensorLeft M ⋙ toAlmost S).preservesFiniteLimits_of_preservesHomology

/-- **Almostification preserves flatness** (Gabber–Ramero (2.4.8)). -/
instance flat_toAlmost_obj (M : ModuleCat.{u} V) [_root_.Module.Flat V M] :
    Flat ((toAlmost S).obj M) :=
  (flat_toAlmost_obj_iff_preservesFiniteLimits M).mpr inferInstance

/-- In the classical setup `m = V`, almost flatness is flatness. -/
@[simp]
theorem flat_toAlmost_obj_classical_iff (M : ModuleCat.{u} V) :
    Flat ((toAlmost (BasicSetup.classical V)).obj M) ↔ _root_.Module.Flat V M := by
  simp_rw [flat_toAlmost_obj_iff, BasicSetup.isAlmostZero_classical_iff,
    _root_.Module.Flat.iff_lTensor_preserves_injective_linearMap, Submodule.subsingleton_iff_eq_bot,
    LinearMap.ker_eq_bot]
  exact ⟨fun h X Y _ _ _ _ f hf ↦ h (ModuleCat.ofHom f) hf, fun h X Y f hf ↦ h f.hom hf⟩

/-- **Flatness kills regular torsion, almost.** If `M^a` is flat, then for every regular element
`x` of `V`, the `x`-torsion of `M` is almost zero: it is the kernel of `M ⊗[V] (x • -)`. -/
theorem isAlmostZero_torsionBy_of_flat {M : ModuleCat.{u} V} [Flat ((toAlmost S).obj M)] {x : V}
    (hx : IsSMulRegular V x) : S.IsAlmostZero (Submodule.torsionBy V M x) := by
  have h := (flat_toAlmost_obj_iff (S := S) M).mp inferInstance
    (ModuleCat.ofHom (x • LinearMap.id : V →ₗ[V] V)) fun a b hab ↦ hx (by simpa using hab)
  rw [BasicSetup.isAlmostZero_iff] at h ⊢
  intro ε hε ⟨y, hy⟩
  have hy' : (TensorProduct.rid V M).symm y ∈
      LinearMap.ker ((x • LinearMap.id : V →ₗ[V] V).lTensor M) := by
    rw [Submodule.mem_torsionBy_iff] at hy
    simp only [LinearMap.mem_ker, LinearMap.lTensor_smul, LinearMap.lTensor_id,
      LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.rid_symm_apply, smul_tmul', hy,
      zero_tmul]
  have := congrArg (TensorProduct.rid V M) (congrArg Subtype.val (h ε hε ⟨_, hy'⟩))
  ext
  simpa using this

/-- For a regular element `x` of `V`, the almostification of `V ⧸ (x)` is flat iff `V ⧸ (x)` is
almost zero: otherwise its own `x`-torsion witnesses non-flatness. -/
theorem flat_toAlmost_quotient_span_singleton_iff {x : V} (hx : IsSMulRegular V x) :
    Flat ((toAlmost S).obj (ModuleCat.of V (V ⧸ Ideal.span {x}))) ↔
      S.IsAlmostZero (V ⧸ Ideal.span {x}) := by
  refine ⟨fun _ ↦ ?_, fun h ↦ Flat.of_isZero ((isZero_toAlmost_obj_iff S _).mpr h)⟩
  have h := isAlmostZero_torsionBy_of_flat (S := S) (M := ModuleCat.of V (V ⧸ Ideal.span {x})) hx
  rw [BasicSetup.isAlmostZero_iff] at h ⊢
  intro ε hε y
  have hy : y ∈ Submodule.torsionBy V (V ⧸ Ideal.span {x}) x := by
    induction y using Submodule.Quotient.induction_on with
    | H v => simp [Submodule.mem_torsionBy_iff, Algebra.smul_def]
  simpa using congrArg Subtype.val (h ε hε ⟨y, hy⟩)

/-- For the basic setup of a valuation domain and a nonzero `x`, the almostification of `V ⧸ (x)`
is flat exactly when `x` is a unit. For instance, for a nonzero `ϖ` in the maximal ideal, `V^a` is
flat but `(V ⧸ (ϖ))^a` is not. -/
theorem flat_toAlmost_quotient_span_singleton_ofValuationRing_iff [IsDomain V] [ValuationRing V]
    (h : ¬ (IsLocalRing.maximalIdeal V).FG) {x : V} (hx : x ≠ 0) :
    Flat ((toAlmost (BasicSetup.ofValuationRing h)).obj
      (ModuleCat.of V (V ⧸ Ideal.span {x}))) ↔ IsUnit x := by
  rw [flat_toAlmost_quotient_span_singleton_iff (IsSMulRegular.of_ne_zero hx),
    BasicSetup.ofValuationRing_isAlmostZero_quotient_span_singleton_iff]

/-! ### Faithfully flat almost modules -/

/-- An almost module `M` is **faithfully flat** if it is flat and `M ⊗ N ≅ 0` only for `N ≅ 0`. -/
class FaithfullyFlat (M : Module S) : Prop extends Flat M where
  /-- Tensoring with a faithfully flat almost module detects zero objects. -/
  isZero_of_isZero_tensorObj ⦃N : Module S⦄ : IsZero (M ⊗ N) → IsZero N

/-- Tensoring with a faithfully flat almost module detects zero objects. -/
theorem FaithfullyFlat.isZero_tensorObj_iff (M : Module S) [FaithfullyFlat M] (N : Module S) :
    IsZero (M ⊗ N) ↔ IsZero N :=
  ⟨fun h ↦ FaithfullyFlat.isZero_of_isZero_tensorObj h, fun h ↦ (tensorLeft M).map_isZero h⟩

/-- Faithful flatness is invariant under isomorphism. -/
theorem FaithfullyFlat.of_iso {M N : Module S} (e : M ≅ N) [FaithfullyFlat M] :
    FaithfullyFlat N where
  toFlat := Flat.of_iso e
  isZero_of_isZero_tensorObj P hP :=
    FaithfullyFlat.isZero_of_isZero_tensorObj (M := M) (hP.of_iso (whiskerRightIso e P))

/-- The tensor unit is faithfully flat. -/
instance FaithfullyFlat.tensorUnit : FaithfullyFlat (𝟙_ (Module S)) where
  isZero_of_isZero_tensorObj N hN := hN.of_iso (λ_ N).symm

/-- A zero almost module is faithfully flat exactly when the tensor unit is zero. -/
theorem faithfullyFlat_iff_isZero_tensorUnit_of_isZero {M : Module S} (hM : IsZero M) :
    FaithfullyFlat M ↔ IsZero (𝟙_ (Module S)) := by
  refine ⟨fun _ ↦ ?_, fun h ↦ { toFlat := Flat.of_isZero hM, isZero_of_isZero_tensorObj N _ := ?_ }⟩
  · exact (FaithfullyFlat.isZero_tensorObj_iff M _).mp (hM.of_iso (ρ_ M))
  · exact ((tensorRight N).map_isZero h).of_iso (λ_ N).symm

/-- The tensor product of two faithfully flat almost modules is faithfully flat. -/
instance FaithfullyFlat.tensorObj (M N : Module S) [FaithfullyFlat M] [FaithfullyFlat N] :
    FaithfullyFlat (M ⊗ N) where
  isZero_of_isZero_tensorObj P hP := (isZero_tensorObj_iff N P).mp
    ((isZero_tensorObj_iff M _).mp (hP.of_iso (α_ M N P).symm))

/-- **The almost faithful flatness criterion.** For a `V`-module `M`, the almost module `M^a` is
faithfully flat iff it is flat and `M ⊗[V] N` is almost zero only for almost zero `N`
(Gabber–Ramero (2.4.10)). -/
theorem faithfullyFlat_toAlmost_obj_iff (M : ModuleCat.{u} V) :
    FaithfullyFlat ((toAlmost S).obj M) ↔ Flat ((toAlmost S).obj M) ∧
      ∀ N : ModuleCat.{u} V, S.IsAlmostZero (M ⊗ N : ModuleCat.{u} V) → S.IsAlmostZero N := by
  -- `M^a ⊗ N^a ≅ (M ⊗[V] N)^a`, and `M^a ⊗ N^a` is zero iff `M ⊗[V] N` is almost zero.
  have key (N : ModuleCat.{u} V) :
      IsZero ((toAlmost S).obj M ⊗ (toAlmost S).obj N) ↔ S.IsAlmostZero (M ⊗ N : ModuleCat V) :=
    ((Functor.Monoidal.μIso (toAlmost S) M N).isZero_iff).trans (isZero_toAlmost_obj_iff S _)
  refine ⟨fun hM ↦ ⟨hM.toFlat, fun N hN ↦ ?_⟩, fun ⟨hM, h⟩ ↦ ⟨fun X hX ↦ ?_⟩⟩
  · exact (isZero_toAlmost_obj_iff S N).mp
      ((FaithfullyFlat.isZero_tensorObj_iff _ _).mp ((key N).mpr hN))
  · have e := (toAlmost S).objObjPreimageIso X
    exact ((isZero_toAlmost_obj_iff S _).mpr
      (h _ ((key _).mp (hX.of_iso (whiskerLeftIso _ e))))).of_iso e.symm

/-- **Almostification preserves faithful flatness** (Gabber–Ramero (2.4.8)): if `M` is faithfully
flat and `M ⊗[V] N` is almost zero, then each `ε ∈ m` acts on `M ⊗[V] N`, as `M ⊗ (ε • -)`, by
zero, so `ε` kills `N`. -/
instance faithfullyFlat_toAlmost_obj (M : ModuleCat.{u} V) [_root_.Module.FaithfullyFlat V M] :
    FaithfullyFlat ((toAlmost S).obj M) := by
  refine (faithfullyFlat_toAlmost_obj_iff M).mpr ⟨inferInstance, fun N hMN ↦ ?_⟩
  rw [BasicSetup.isAlmostZero_iff] at hMN ⊢
  intro ε hε y
  have h0 : (ε • LinearMap.id : N →ₗ[V] N).lTensor M = 0 := by
    ext m n
    simpa [LinearMap.lTensor_smul] using hMN ε hε (m ⊗ₜ n)
  simpa using LinearMap.congr_fun
    ((_root_.Module.FaithfullyFlat.zero_iff_lTensor_zero V M _).mpr h0) y

/-- In the classical setup `m = V`, almost faithful flatness is faithful flatness. -/
@[simp]
theorem faithfullyFlat_toAlmost_obj_classical_iff (M : ModuleCat.{u} V) :
    FaithfullyFlat ((toAlmost (BasicSetup.classical V)).obj M) ↔
      _root_.Module.FaithfullyFlat V M := by
  rw [faithfullyFlat_toAlmost_obj_iff, flat_toAlmost_obj_classical_iff,
    _root_.Module.FaithfullyFlat.iff_flat_and_lTensor_reflects_triviality]
  simp_rw [BasicSetup.isAlmostZero_classical_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h N _ _ hN ↦ h (ModuleCat.of V N) hN, fun h N hN ↦ h N hN⟩

end TauCeti.Almost.Module
