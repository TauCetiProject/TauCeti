/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.RingTheory.Regular.Category
public import TauCeti.Algebra.Module.Torsion.LTensor
public import TauCeti.Algebra.Module.Torsion.Map
public import TauCeti.CategoryTheory.Monoidal.Tor.Basic
public import TauCeti.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Homology.SquareZero.Cone
public import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ProjectiveDimension
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Regular.SMul
import TauCeti.RingTheory.Regular.ProjectiveDimension

/-!
# `Tor` against the quotient by a regular element

Let `f` be an element of a commutative ring `R` which is regular on `R`, that is, not a zero
divisor. Multiplication by `f` gives the free resolution `0 → R → R → R ⧸ (f) → 0` of the cyclic
module `R ⧸ (f)`, so for every `R`-module `X`, Mathlib's `Tor`, which derives the tensor product
in its second variable, is computed by the two-term complex `X → X` of multiplication by `f`:

* `Tor₁^R(X, R ⧸ (f))` is the `f`-torsion `X[f] = {x | f • x = 0}` of `X`
  (`ModuleCat.torOneQuotientSpanSingletonIso`), naturally in `X`
  (`ModuleCat.Tor_map_app_comp_torOneQuotientSpanSingletonIso_hom`);
* `Torₙ^R(X, R ⧸ (f))` vanishes for `n ≥ 2` (`ModuleCat.isZero_Tor_add_two_quotientSpanSingleton`).

In particular, when `f` kills `X`, `Tor₁^R(X, R ⧸ (f))` is `X` itself
(`ModuleCat.torOneQuotientSpanSingletonIsoOfIsTorsionBy`). For `X = R ⧸ (f)` this is the
classical computation `Tor₁^R(R ⧸ (f), R ⧸ (f)) ≅ R ⧸ (f)`
(`ModuleCat.torOneQuotientSpanSingletonSelfIso`): the class lost when one forms the homology of
the resolution before reducing modulo `f`.

In the first variable, `R ⧸ (f)` has projective dimension at most one over `R`, so
`Torₙ^R(R ⧸ (f), X)` vanishes for `n ≥ 2` as well
(`ModuleCat.isZero_Tor_add_two_quotientSpanSingleton_left`).

This is how `Tor` measures the failure of a nonflat change of coefficients to commute with
homology. The complex `R → R` of multiplication by `f` has homology `R ⧸ (f)` in degree zero only,
but after tensoring with `X` it has homology `X ⧸ f X ≅ X ⊗ R ⧸ (f)` in degree zero and `X[f]` in
degree one, and the degree-one class is `Tor₁^R(X, R ⧸ (f))`. Written as the cone
`(x, y) ↦ (0, f • x)` of multiplication by `f` on `X` (`LinearMap.mappingCone`), its homology is
`Tor₁^R(X, R ⧸ (f)) × X ⊗ R ⧸ (f)` (`ModuleCat.mappingConeSMulHomologyEquiv`). Twisted Floer
complexes, with coefficients in a group ring, change their coefficients along the augmentation in
exactly this way.

In the first variable, `Tor` against a module `C` survives quotients by sequences that are weakly
regular on both sides: if `r₁, …, rₖ` is weakly regular on `X` and on `X ⊗ C`, and
`Torₙ₊₁^R(X, C) = 0` for all `n`, then `Torₙ₊₁^R(X ⧸ (r₁, …, rₖ) X, C) = 0` for all `n`
(`ModuleCat.isZero_Tor_succ_quotient_ofList_smul_top`). One element at a time this is the long
exact sequence of `0 → X → X → X ⧸ r X → 0`, in which `r` stays injective on `X ⊗ C`.

## Main results

* `ModuleCat.torOneQuotientSpanSingletonIso`: `Tor₁^R(X, R ⧸ (f)) ≅ X[f]` for `f` regular.
* `ModuleCat.Tor_map_app_comp_torOneQuotientSpanSingletonIso_hom`: its naturality in `X`.
* `ModuleCat.isZero_Tor_add_two_quotientSpanSingleton`: `Torₙ^R(X, R ⧸ (f)) = 0` for `n ≥ 2`.
* `ModuleCat.isZero_Tor_add_two_quotientSpanSingleton_left`: `Torₙ^R(R ⧸ (f), X) = 0` for
  `n ≥ 2`, since `R ⧸ (f)` has projective dimension at most one.
* `ModuleCat.torOneQuotientSpanSingletonIsoOfIsTorsionBy`: `Tor₁^R(X, R ⧸ (f)) ≅ X` when `f`
  kills `X`, with `ModuleCat.torOneQuotientSpanSingletonIsoOfIsTorsionBy_hom` relating it to
  `ModuleCat.torOneQuotientSpanSingletonIso`.
* `ModuleCat.torOneQuotientSpanSingletonSelfIso`: `Tor₁^R(R ⧸ (f), R ⧸ (f)) ≅ R ⧸ (f)`, with
  `ModuleCat.torOneQuotientSpanSingletonSelfIso_hom`.
* `ModuleCat.mappingConeSMulHomologyEquiv`: the homology of the cone of multiplication by `f` on
  `X` is `Tor₁^R(X, R ⧸ (f)) × X ⊗ R ⧸ (f)`, with `ModuleCat.mappingConeSMulHomologyEquiv_mk`.
* `ModuleCat.isZero_Tor_succ_quotSMulTop` and
  `ModuleCat.isZero_Tor_succ_quotient_ofList_smul_top`: vanishing of `Torₙ₊₁^R(-, C)` passes to the
  quotient by an element, or a sequence, weakly regular on the module and on its tensor product
  with `C`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Section 3.1 (`Tor` of a cyclic module
  `R ⧸ (f)` for a nonzerodivisor `f`, computed from the resolution by multiplication by `f`).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Submodule

universe u

namespace ModuleCat

variable {R : Type u} [CommRing R] {f : R}

private instance (f : R) : Projective (smulShortComplex (of R R) f).X₁ :=
  projective_of_free (Module.Free.chooseBasis R R)

private instance (f : R) : Projective (smulShortComplex (of R R) f).X₂ :=
  projective_of_free (Module.Free.chooseBasis R R)

/-- For `f` regular on `R`, multiplication by `f` gives the short exact sequence
`0 → R → R → R ⧸ f • R → 0`. -/
private theorem shortExact_smulShortComplex (hf : IsSMulRegular R f) :
    (smulShortComplex (of R R) f).ShortExact :=
  IsSMulRegular.smulShortComplex_shortExact (M := of R R) hf

/-- `QuotSMulTop.equivQuotSpanSingleton` with its domain written as the last object of
`ModuleCat.smulShortComplex`, so that it composes syntactically with
`CategoryTheory.ShortComplex.ShortExact.torOneIsoKernel` in the rewrites below. -/
private def quotSMulTopIso (f : R) :
    (smulShortComplex (of R R) f).X₃ ≅ of R (R ⧸ Ideal.span {f}) :=
  (QuotSMulTop.equivQuotSpanSingleton f).toModuleIso

private theorem kerLTensorLsmulEquiv_hom_subtype (X : ModuleCat.{u} R) (f : R) :
    (TauCeti.kerLTensorLsmulEquiv X f).toModuleIso.hom ≫ ofHom (torsionBy R X f).subtype =
      ofHom (LinearMap.ker ((LinearMap.lsmul R R f).lTensor X)).subtype ≫
        ofHom (TensorProduct.rid R X).toLinearMap :=
  hom_ext <| LinearMap.ext <| TauCeti.coe_kerLTensorLsmulEquiv_apply X f

/-- **`Tor₁` against `R ⧸ (f)`.** For an element `f` of `R` regular on `R`, `Tor₁^R(X, R ⧸ (f))`
is the `f`-torsion `X[f]` of `X`. -/
def torOneQuotientSpanSingletonIso (hf : IsSMulRegular R f) (X : ModuleCat.{u} R) :
    ((Tor (ModuleCat.{u} R) 1).obj X).obj (of R (R ⧸ Ideal.span {f})) ≅
      of R (torsionBy R X f) :=
  ((Tor (ModuleCat.{u} R) 1).obj X).mapIso (quotSMulTopIso f).symm ≪≫
    (shortExact_smulShortComplex hf).torOneIsoKernel X ≪≫ kernelIsoKer _ ≪≫
      (TauCeti.kerLTensorLsmulEquiv X f).toModuleIso

/-- The identification `Tor₁^R(X, R ⧸ (f)) ≅ X[f]` is natural in `X`: a map `g : X ⟶ Y` acts on
`Tor₁` as it acts on `f`-torsion, by restriction (`TauCeti.torsionByMap`). -/
@[reassoc]
theorem Tor_map_app_comp_torOneQuotientSpanSingletonIso_hom (hf : IsSMulRegular R f)
    {X Y : ModuleCat.{u} R} (g : X ⟶ Y) :
    ((Tor (ModuleCat.{u} R) 1).map g).app (of R (R ⧸ Ideal.span {f})) ≫
        (torOneQuotientSpanSingletonIso hf Y).hom =
      (torOneQuotientSpanSingletonIso hf X).hom ≫
        ofHom (TauCeti.torsionByMap f g.hom) := by
  simp only [torOneQuotientSpanSingletonIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc]
  rw [← NatTrans.naturality_assoc,
    (shortExact_smulShortComplex hf).Tor_map_app_comp_torOneIsoKernel_hom_assoc]
  congr 2
  rw [← cancel_epi (kernelIsoKer _).inv, ← cancel_mono (ofHom (torsionBy R Y f).subtype)]
  have hrid : g ▷ (smulShortComplex (of R R) f).X₁ ≫ ofHom (TensorProduct.rid R Y).toLinearMap =
      ofHom (TensorProduct.rid R X).toLinearMap ≫ g :=
    ModuleCat.hom_ext <| TensorProduct.ext' fun x (r : R) => by
      -- `rw`, not `simp`: the right factor carries the `R`-module structure of `X₁`, and only
      -- `rw` matches `TensorProduct.rid_tmul` against it up to instances.
      rw [hom_comp, hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply, hom_ofHom, hom_ofHom,
            LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, TensorProduct.rid_tmul, map_smul]
  have hrestrict : ofHom (TauCeti.torsionByMap f g.hom) ≫ ofHom (torsionBy R Y f).subtype =
      ofHom (torsionBy R X f).subtype ≫ g :=
    ModuleCat.hom_ext <| LinearMap.ext fun _ => TauCeti.coe_torsionByMap_apply f g.hom _
  -- The kernels of `X ◁ S.f` and `Y ◁ S.f` as kernels of the linear maps `x ⊗ r ↦ x ⊗ f r`.
  have hY : (kernelIsoKer (Y ◁ (smulShortComplex (of R R) f).f)).hom ≫
      ofHom (LinearMap.ker ((LinearMap.lsmul R R f).lTensor Y)).subtype =
      kernel.ι (Y ◁ (smulShortComplex (of R R) f).f) :=
    kernelIsoKer_hom_ker_subtype _
  have hX : (kernelIsoKer (X ◁ (smulShortComplex (of R R) f).f)).inv ≫
      kernel.ι (X ◁ (smulShortComplex (of R R) f).f) =
      ofHom (LinearMap.ker ((LinearMap.lsmul R R f).lTensor X)).subtype :=
    kernelIsoKer_inv_kernel_ι _
  simp only [Category.assoc, hrestrict, kerLTensorLsmulEquiv_hom_subtype,
    reassoc_of% kerLTensorLsmulEquiv_hom_subtype,
    reassoc_of% hY, kernel.lift_ι_assoc, hrid, reassoc_of% hX, Iso.inv_hom_id_assoc]

/-- `Torₙ^R(X, R ⧸ (f))` vanishes for `n ≥ 2` when `f` is regular on `R`. -/
theorem isZero_Tor_add_two_quotientSpanSingleton (hf : IsSMulRegular R f)
    (X : ModuleCat.{u} R) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 2)).obj X).obj (of R (R ⧸ Ideal.span {f}))) :=
  ((shortExact_smulShortComplex hf).isZero_Tor_add_two X n).of_iso
    (((Tor (ModuleCat.{u} R) (n + 2)).obj X).mapIso (quotSMulTopIso f).symm)

/-- `Torₙ^R(R ⧸ (f), X)`, with `R ⧸ (f)` in the first variable, vanishes for `n ≥ 2` when `f` is
regular on `R`: `R ⧸ (f)` has projective dimension at most one over `R`. -/
theorem isZero_Tor_add_two_quotientSpanSingleton_left (hf : IsSMulRegular R f)
    (X : ModuleCat.{u} R) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 2)).obj (of R (R ⧸ Ideal.span {f}))).obj X) := by
  have : HasProjectiveDimensionLE (of (R ⧸ Ideal.span {f}) (R ⧸ Ideal.span {f})) 0 :=
    projective_iff_hasProjectiveDimensionLT_one.1 inferInstance
  exact isZero_Tor_of_hasProjectiveDimensionLE _ X
    (hasProjectiveDimensionLE_of_isScalarTower_quotient
      ((TauCeti.isSMulRegular_iff_mem_nonZeroDivisors f).1 hf) 0 _) (by omega)

/-- If `f` is regular on `R` and kills `X`, then `Tor₁^R(X, R ⧸ (f))` is `X`. This applies to
`X = R ⧸ (f)`. -/
def torOneQuotientSpanSingletonIsoOfIsTorsionBy (hf : IsSMulRegular R f) {X : ModuleCat.{u} R}
    (hX : Module.IsTorsionBy R X f) :
    ((Tor (ModuleCat.{u} R) 1).obj X).obj (of R (R ⧸ Ideal.span {f})) ≅ X :=
  torOneQuotientSpanSingletonIso hf X ≪≫
    (LinearEquiv.ofTop _ ((Module.isTorsionBy_iff_torsionBy_eq_top f).mp hX)).toModuleIso

/-- When `f` kills `X`, the identification `Tor₁^R(X, R ⧸ (f)) ≅ X` is
`torOneQuotientSpanSingletonIso` followed by the inclusion of the `f`-torsion `X[f] = X`. -/
@[simp, reassoc]
theorem torOneQuotientSpanSingletonIsoOfIsTorsionBy_hom (hf : IsSMulRegular R f)
    {X : ModuleCat.{u} R} (hX : Module.IsTorsionBy R X f) :
    (torOneQuotientSpanSingletonIsoOfIsTorsionBy hf hX).hom =
      (torOneQuotientSpanSingletonIso hf X).hom ≫ ofHom (torsionBy R X f).subtype := by
  simp only [torOneQuotientSpanSingletonIsoOfIsTorsionBy, Iso.trans_hom,
    LinearEquiv.toModuleIso_hom]
  exact congrArg _ <| hom_ext <| LinearMap.ext <|
    LinearEquiv.ofTop_apply (h := (Module.isTorsionBy_iff_torsionBy_eq_top f).mp hX)

/-- **`Tor₁^R(R ⧸ (f), R ⧸ (f)) ≅ R ⧸ (f)`** for `f` regular on `R`: the kernel of multiplication by
`f` on `R ⧸ (f)` is everything. -/
def torOneQuotientSpanSingletonSelfIso (hf : IsSMulRegular R f) :
    ((Tor (ModuleCat.{u} R) 1).obj (of R (R ⧸ Ideal.span {f}))).obj
      (of R (R ⧸ Ideal.span {f})) ≅ of R (R ⧸ Ideal.span {f}) :=
  torOneQuotientSpanSingletonIsoOfIsTorsionBy hf (Module.isTorsionBy_quotient_span_singleton f)

/-- The identification `Tor₁^R(R ⧸ (f), R ⧸ (f)) ≅ R ⧸ (f)` is `torOneQuotientSpanSingletonIso`
followed by the inclusion of the `f`-torsion of `R ⧸ (f)`, which is everything. -/
@[simp, reassoc]
theorem torOneQuotientSpanSingletonSelfIso_hom (hf : IsSMulRegular R f) :
    (torOneQuotientSpanSingletonSelfIso hf).hom =
      (torOneQuotientSpanSingletonIso hf (of R (R ⧸ Ideal.span {f}))).hom ≫
        ofHom (torsionBy R (R ⧸ Ideal.span {f}) f).subtype := by
  rw [torOneQuotientSpanSingletonSelfIso, torOneQuotientSpanSingletonIsoOfIsTorsionBy_hom]

open scoped Pointwise TensorProduct in
/-- **`Tor₁` and the cone of multiplication by a regular element.** For `f` regular on `R`, the
complex `R → R` of multiplication by `f` resolves `R ⧸ (f)`. With coefficients in `X` it becomes
the cone `(x, y) ↦ (0, f • x)` of multiplication by `f` on `X`, and its homology is
`Tor₁^R(X, R ⧸ (f)) × X ⊗ R ⧸ (f)`: the `f`-torsion `X[f]` in the source of `f` is `Tor₁`, and
the cokernel `X ⧸ f X` is `X ⊗ R ⧸ (f)`. -/
def mappingConeSMulHomologyEquiv (hf : IsSMulRegular R f) (X : Type u) [AddCommGroup X]
    [Module R X] :
    (LinearMap.mappingCone (0 : X →ₗ[R] X) 0 (DistribSMul.toLinearMap R X f)).homology
        (LinearMap.mappingCone_zero_zero_comp_self _) ≃ₗ[R]
      ((Tor (ModuleCat.{u} R) 1).obj (of R X)).obj (of R (R ⧸ Ideal.span {f})) ×
        X ⊗[R] (R ⧸ Ideal.span {f}) :=
  LinearMap.mappingConeZeroZeroHomologyEquiv _ ≪≫ₗ
    -- `torsionBy R X f` is by definition the kernel of `DistribSMul.toLinearMap R X f`.
    LinearEquiv.prodCongr
      (LinearEquiv.ofEq _ _ rfl ≪≫ₗ (torOneQuotientSpanSingletonIso hf (of R X)).toLinearEquiv.symm)
      (Submodule.quotEquivOfEq _ (f • ⊤) (LinearMap.range_eq_map _) ≪≫ₗ
        QuotSMulTop.equivTensorQuot f X)

open scoped TensorProduct in
/-- The class of a cycle `(x, y)` of the cone of multiplication by `f` on `X`, with `f • x = 0`,
goes to the class of `x` in `Tor₁^R(X, R ⧸ (f))` and to `y ⊗ 1` in `X ⊗ R ⧸ (f)`. -/
@[simp]
theorem mappingConeSMulHomologyEquiv_mk (hf : IsSMulRegular R f) (X : Type u) [AddCommGroup X]
    [Module R X] (z : LinearMap.ker
      (LinearMap.mappingCone (0 : X →ₗ[R] X) 0 (DistribSMul.toLinearMap R X f))) :
    mappingConeSMulHomologyEquiv hf X (Submodule.Quotient.mk z) =
      ((torOneQuotientSpanSingletonIso hf (of R X)).inv
          ⟨(z : X × X).1, by
            simpa using LinearMap.mem_ker_mappingCone_zero_zero_iff.mp z.property⟩,
        (z : X × X).2 ⊗ₜ 1) := by
  simp only [mappingConeSMulHomologyEquiv, LinearEquiv.trans_apply,
    LinearMap.mappingConeZeroZeroHomologyEquiv_mk, LinearEquiv.prodCongr_apply,
    Submodule.quotEquivOfEq_mk, QuotSMulTop.equivTensorQuot_mk]
  -- `LinearEquiv.ofEq _ _ rfl` only changes the type of the membership proof, and
  -- `Iso.toLinearEquiv.symm` applies `Iso.inv`.
  rfl

/-! ### `Tor` of a quotient by a weakly regular sequence in the first variable -/

open scoped TensorProduct in
/-- Let `x` be regular on `X` and on `X ⊗ C`. If `Torₙ₊₁^R(X, C)` vanishes for every `n`, then so
does `Torₙ₊₁^R(X ⧸ x X, C)`, by the long exact sequence of `0 → X → X → X ⧸ x X → 0`. -/
theorem isZero_Tor_succ_quotSMulTop {X C : ModuleCat.{u} R} {x : R}
    (hX : IsSMulRegular X x) (hXC : IsSMulRegular (X ⊗[R] C) x)
    (hTor : ∀ n, IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj X).obj C)) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj (of R (QuotSMulTop x X))).obj C) := by
  have hS := hX.smulShortComplex_shortExact
  cases n with
  | zero =>
    refine hS.isZero_Tor_one_X₃ C (hTor 0) ?_
    have hf : (X.smulShortComplex x).f.hom.rTensor C = x • LinearMap.id := by
      -- The objects of `smulShortComplex X x` are `of R X`, so `hom_id` needs that object.
      rw [ModuleCat.smulShortComplex_f_eq_smul_id, ModuleCat.hom_smul, LinearMap.rTensor_smul,
        ModuleCat.hom_id (M := of R X), LinearMap.rTensor_id]
    rw [hf]
    exact hXC
  | succ n => exact hS.isZero_Tor_succ_X₃ C (hTor (n + 1)) (hTor n)

open RingTheory.Sequence Ideal in
open scoped TensorProduct in
/-- **`Tor` of the quotient by a weakly regular sequence.** Let `r₁, …, rₖ` be weakly regular on
`X` and on `X ⊗ C`. If `Torₙ₊₁^R(X, C)` vanishes for every `n`, then so does
`Torₙ₊₁^R(X ⧸ (r₁, …, rₖ) X, C)`. For `X = R`: a sequence that is weakly regular on `R` and on `C`
has `Torₙ₊₁^R(R ⧸ (r₁, …, rₖ), C) = 0`. -/
theorem isZero_Tor_succ_quotient_ofList_smul_top {X C : ModuleCat.{u} R} {rs : List R}
    (hX : IsWeaklyRegular X rs) (hXC : IsWeaklyRegular (X ⊗[R] C) rs)
    (hTor : ∀ n, IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj X).obj C)) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj
      (of R (X ⧸ ofList rs • (⊤ : Submodule R X)))).obj C) := by
  induction rs generalizing X with
  | nil =>
    refine (hTor n).of_iso (((Tor _ (n + 1)).mapIso (LinearEquiv.toModuleIso ?_)).app C)
    exact Submodule.quotEquivOfEqBot _ (by rw [ofList_nil, Submodule.bot_smul])
  | cons r rs ih =>
    rw [isWeaklyRegular_cons_iff] at hX hXC
    have hXC' : IsWeaklyRegular (QuotSMulTop r X ⊗[R] C) rs :=
      (QuotSMulTop.quotSMulTopTensorEquivQuotSMulTop r C X).isWeaklyRegular_congr rs |>.2 hXC.2
    refine (ih (X := of R (QuotSMulTop r X)) hX.2 hXC'
      (isZero_Tor_succ_quotSMulTop hX.1 hXC.1 hTor)).of_iso
      (((Tor _ (n + 1)).mapIso (LinearEquiv.toModuleIso ?_)).app C)
    exact Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner X r rs

end ModuleCat
