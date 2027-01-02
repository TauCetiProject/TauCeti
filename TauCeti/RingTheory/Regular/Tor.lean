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
public import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
public import TauCeti.CategoryTheory.Monoidal.Tor.Basic
public import TauCeti.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Homology.SquareZero.Cone
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Support
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import TauCeti.LinearAlgebra.Span.Singleton
import TauCeti.RingTheory.Regular.Category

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
exact sequence of `0 → X → X → X ⧸ r X → 0`, in which `r` stays injective on `X ⊗ C`. For `X = R`, a
sequence that is weakly regular on `R` and on `C` has `Torₙ₊₁^R(R ⧸ (r₁, …, rₖ), C) = 0`
(`ModuleCat.isZero_Tor_succ_quotient_ofList`). If the sequence is only weakly regular on the
localization `C_𝔭` at a prime `𝔭`, then `𝔭` is not in the support of these modules
(`ModuleCat.notMem_support_Tor_succ_quotient_ofList`).

For modules `M` and `N` and `r` regular on `R`, elements `m` of `M[r]` and `n` of `N[r]` define
Mac Lane's element `⟨m, r, n⟩` of `Tor₁^R(M, N)` (`ModuleCat.torOneMk`): the image of the element of
`Tor₁^R(M, R ⧸ (r))` that corresponds to `m`, under the map `R ⧸ (r) → N` with `1 ↦ n`. Over a
principal ideal domain, for instance for abelian groups, these elements generate `Tor₁^R(M, N)`, and
it is enough to take one `r` from each class of associated nonzero elements
(`ModuleCat.eq_top_of_forall_torOneMk_mem`). The element `⟨m, r, n⟩` is bilinear
in `m` and `n` and natural, satisfies `⟨m, r * s, n⟩ = ⟨m, r, s • n⟩` and
`⟨m, r * s, n⟩ = ⟨s • m, r, n⟩`, and can be computed in any short projective presentation
`0 → X₁ → X₂ → N → 0` (`ModuleCat.ι_torOneIsoKernel_hom_torOneMk`). For cyclic modules
`M ≅ R ⧸ (d * a)` and `N ≅ R ⧸ (d * b)` with generators `u` and `v`, where `d`, `a` and `b` are
regular on `R` and `a` and `b` are coprime, the element `⟨a • u, d, b • v⟩` generates
`Tor₁^R(M, N) ≅ R ⧸ (d)`.

## Main results

* `ModuleCat.torOneQuotientSpanSingletonIso`: `Tor₁^R(X, R ⧸ (f)) ≅ X[f]` for `f` regular.
* `ModuleCat.Tor_map_app_comp_torOneQuotientSpanSingletonIso_hom`: its naturality in `X`.
* `ModuleCat.isZero_Tor_add_two_quotientSpanSingleton`: `Torₙ^R(X, R ⧸ (f)) = 0` for `n ≥ 2`.
* `ModuleCat.torOneQuotientSpanSingletonIsoOfIsTorsionBy`: `Tor₁^R(X, R ⧸ (f)) ≅ X` when `f`
  kills `X`, with `ModuleCat.torOneQuotientSpanSingletonIsoOfIsTorsionBy_hom` relating it to
  `ModuleCat.torOneQuotientSpanSingletonIso`.
* `ModuleCat.torOneQuotientSpanSingletonSelfIso`: `Tor₁^R(R ⧸ (f), R ⧸ (f)) ≅ R ⧸ (f)`, with
  `ModuleCat.torOneQuotientSpanSingletonSelfIso_hom`.
* `ModuleCat.mappingConeSMulHomologyEquiv`: the homology of the cone of multiplication by `f` on
  `X` is `Tor₁^R(X, R ⧸ (f)) × X ⊗ R ⧸ (f)`, with `ModuleCat.mappingConeSMulHomologyEquiv_mk`.
* `ModuleCat.ι_torOneIsoKernel_hom_map_torOneQuotientSpanSingletonIso_inv`: the elements of
  `Tor₁^R(X, R ⧸ (f)) ≅ X[f]` in a projective presentation.
* `ModuleCat.torOneMk`: Mac Lane's element `⟨m, r, n⟩`, as a bilinear map
  `M[r] → N[r] → Tor₁^R(M, N)`, with its naturality `ModuleCat.Tor_map_app_torOneMk` and
  `ModuleCat.Tor_obj_map_torOneMk`, and the relations `ModuleCat.torOneMk_eq_of_mul_eq_mul`,
  `ModuleCat.torOneMk_mul_left` and `ModuleCat.torOneMk_mul_right`.
* `ModuleCat.ι_torOneIsoKernel_hom_torOneMk`: the element `⟨m, r, n⟩` in a projective presentation.
* `ModuleCat.span_torOneMk_eq_top_and_torsionOf_eq`: such an element generates `Tor₁^R` of two
  cyclic modules, with its annihilator.
* `ModuleCat.exists_Tor_map_span_singleton_eq_torOneMk`: the same for cyclic submodules.
* `ModuleCat.eq_top_of_forall_torOneMk_mem`: over a principal ideal domain, a submodule of
  `Tor₁^R(M, N)` containing the elements `⟨m, r, n⟩` is everything.
* `ModuleCat.isZero_Tor_succ_quotSMulTop` and
  `ModuleCat.isZero_Tor_succ_quotient_ofList_smul_top`: vanishing of `Torₙ₊₁^R(-, C)` passes to the
  quotient by an element, or a sequence, weakly regular on the module and on its tensor product
  with `C`.
* `ModuleCat.isZero_Tor_succ_quotient_ofList`: `Torₙ₊₁^R(R ⧸ (r₁, …, rₖ), C) = 0` for a sequence
  weakly regular on `R` and on `C`.
* `ModuleCat.notMem_support_Tor_succ_quotient_ofList`: a prime `𝔭` is not in the support of
  `Torₙ₊₁^R(R ⧸ (r₁, …, rₖ), C)` if the sequence is weakly regular on `R` and on `C_𝔭`.

## References

* S. Mac Lane, *Homology*, Grundlehren der mathematischen Wissenschaften 114, Springer (1963),
  Chapter V, Section 6 (the elements `⟨m, r, n⟩`, which generate the torsion product `Tor₁`,
  and their relations).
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

private theorem quotSMulTopIso_inv_mk (f s : R) :
    (quotSMulTopIso f).inv (Ideal.Quotient.mk (Ideal.span {f}) s) =
      (smulShortComplex (of R R) f).g s :=
  -- `quotSMulTopIso f` is `equivQuotSpanSingleton f`, and the second map of `smulShortComplex` is
  -- the quotient map, both by definition
  QuotSMulTop.equivQuotSpanSingleton_symm_mk f s

private theorem quotSMulTopIso_hom_g_one (f : R) :
    (quotSMulTopIso f).hom ((smulShortComplex (of R R) f).g (1 : R)) =
      (1 : R ⧸ Ideal.span {f}) := by
  rw [← quotSMulTopIso_inv_mk, Iso.inv_hom_id_apply, map_one]

/-- The inverse of `torOneQuotientSpanSingletonIso` sends `x` in `X[f]` to `x ⊗ 1` in the kernel of
`X ⊗ R → X ⊗ R`. -/
private theorem torOneQuotientSpanSingletonIso_inv_comp_ι (hf : IsSMulRegular R f)
    (X : ModuleCat.{u} R) :
    (torOneQuotientSpanSingletonIso hf X).inv ≫
        ((Tor (ModuleCat.{u} R) 1).obj X).map (quotSMulTopIso f).inv ≫
          ((shortExact_smulShortComplex hf).torOneIsoKernel X).hom ≫
            kernel.ι (X ◁ (smulShortComplex (of R R) f).f) =
      ofHom ((TensorProduct.mk R X R).flip 1 ∘ₗ (torsionBy R X f).subtype) := by
  -- The kernel of `X ◁ S.f` as the kernel of the linear map `x ⊗ r ↦ x ⊗ f r`.
  have hX : (kernelIsoKer (X ◁ (smulShortComplex (of R R) f).f)).inv ≫
      kernel.ι (X ◁ (smulShortComplex (of R R) f).f) =
      ofHom (LinearMap.ker ((LinearMap.lsmul R R f).lTensor X)).subtype :=
    kernelIsoKer_inv_kernel_ι _
  simp only [torOneQuotientSpanSingletonIso, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv,
    Category.assoc, Iso.hom_inv_id_map_assoc, Iso.inv_hom_id_assoc, hX]
  -- `LinearEquiv.toModuleIso` has `ofHom` of the inverse equivalence as inverse, by definition
  exact hom_ext <| LinearMap.ext <| TauCeti.coe_kerLTensorLsmulEquiv_symm_apply X f

open scoped TensorProduct in
/-- **The elements of `Tor₁^R(X, R ⧸ (f)) ≅ X[f]` in a projective presentation.** Let
`0 → X₁ → X₂ → X₃ → 0` be a short exact sequence with `X₁` and `X₂` projective, which identifies
`Tor₁^R(X, X₃)` with the kernel of `X ⊗ X₁ → X ⊗ X₂`, and let `g : R ⧸ (f) → X₃`. If `x₂` lifts
`g 1` and `x₁` lifts `f • x₂`, then `g` sends the element of `Tor₁^R(X, R ⧸ (f))` that corresponds
to `x` in `X[f]` to `x ⊗ x₁`. For the presentation `0 → R → R → R ⧸ f • R → 0`, it is `x ⊗ 1`. -/
theorem ι_torOneIsoKernel_hom_map_torOneQuotientSpanSingletonIso_inv (hf : IsSMulRegular R f)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Projective S.X₁] [Projective S.X₂]
    {X : ModuleCat.{u} R} (g : of R (R ⧸ Ideal.span {f}) ⟶ S.X₃) {x₂ : S.X₂}
    (h₂ : S.g x₂ = g (1 : R ⧸ Ideal.span {f})) {x₁ : S.X₁} (h₁ : S.f x₁ = f • x₂)
    (x : torsionBy R X f) :
    kernel.ι (X ◁ S.f) ((hS.torOneIsoKernel X).hom (((Tor (ModuleCat.{u} R) 1).obj X).map g
      ((torOneQuotientSpanSingletonIso hf X).inv x))) = (x : X) ⊗ₜ[R] x₁ := by
  -- The map of presentations with `1 ↦ x₁` and `1 ↦ x₂`. The first two objects of
  -- `smulShortComplex (of R R) f` are `of R R` by definition; its maps are evaluated by lemmas.
  let φ : smulShortComplex (of R R) f ⟶ S :=
    { τ₁ := ofHom (LinearMap.toSpanSingleton R S.X₁ x₁)
      τ₂ := ofHom (LinearMap.toSpanSingleton R S.X₂ x₂)
      τ₃ := (quotSMulTopIso f).hom ≫ g
      comm₁₂ := hom_ext <| LinearMap.ext_ring <| by
        refine .trans ?_ (congrArg (LinearMap.toSpanSingleton R S.X₂ x₂)
          (smulShortComplex_f_apply (of R R) f (1 : R))).symm
        simp only [hom_comp, LinearMap.comp_apply, hom_ofHom, LinearMap.toSpanSingleton_apply,
          one_smul, smul_eq_mul, mul_one, h₁]
      comm₂₃ := hom_ext <| LinearMap.ext_ring <| by
        refine .trans ?_ (congrArg g (quotSMulTopIso_hom_g_one f)).symm
        simp only [hom_comp, LinearMap.comp_apply, hom_ofHom, LinearMap.toSpanSingleton_apply,
          one_smul, h₂] }
  have hφ := (shortExact_smulShortComplex hf).Tor_obj_map_comp_torOneIsoKernel_hom hS X φ
  have hg : g = (quotSMulTopIso f).inv ≫ φ.τ₃ := by simp [φ]
  have h : (torOneQuotientSpanSingletonIso hf X).inv ≫
      ((Tor (ModuleCat.{u} R) 1).obj X).map g ≫ (hS.torOneIsoKernel X).hom ≫ kernel.ι (X ◁ S.f) =
      ofHom ((TensorProduct.mk R X R).flip 1 ∘ₗ (torsionBy R X f).subtype) ≫ X ◁ φ.τ₁ := by
    rw [hg, Functor.map_comp, Category.assoc, reassoc_of% hφ, kernel.lift_ι,
      reassoc_of% torOneQuotientSpanSingletonIso_inv_comp_ι hf X]
  refine (ConcreteCategory.congr_hom h x).trans ?_
  -- `rw`, not `simp`, which does not match `comp_apply` against these objects
  rw [comp_apply, ConcreteCategory.hom_ofHom, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, subtype_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply]
  -- `φ.τ₁` is by definition the map `1 ↦ x₁`
  exact congrArg _ (LinearMap.toSpanSingleton_apply_one R S.X₁ x₁)

/-! ### Mac Lane's elements `⟨m, r, n⟩` of `Tor₁` -/

section TorOneMk

variable {r : R}

/-- **Mac Lane's elements of `Tor₁`.** For `r` regular on `R`, the bilinear map
`M[r] × N[r] → Tor₁^R(M, N)` whose value at `m` and `n` is Mac Lane's element `⟨m, r, n⟩` of
`Tor₁^R(M, N)`: the image, under the map `R ⧸ (r) → N` that sends `1` to `n`, of the element of
`Tor₁^R(M, R ⧸ (r))` that corresponds to `m` under `ModuleCat.torOneQuotientSpanSingletonIso`. It
is computed by `ModuleCat.ι_torOneIsoKernel_hom_torOneMk` in any short projective presentation of
`N`. -/
def torOneMk (hr : IsSMulRegular R r) (M N : ModuleCat.{u} R) :
    torsionBy R M r →ₗ[R] torsionBy R N r →ₗ[R] ((Tor (ModuleCat.{u} R) 1).obj M).obj N :=
  LinearMap.mk₂ R
    (fun m n ↦ ((Tor (ModuleCat.{u} R) 1).obj M).map
      (ofHom ((Ideal.quotientSpanSingletonLinearMapEquivTorsionBy N r).symm n))
        ((torOneQuotientSpanSingletonIso hr M).inv m))
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul])
    (fun _ _ _ ↦ by
      rw [map_add, ofHom_add, Functor.map_add]
      exact LinearMap.congr_fun (hom_add _ _) _)
    (fun c _ n ↦ by
      have h : ofHom ((Ideal.quotientSpanSingletonLinearMapEquivTorsionBy N r).symm (c • n)) =
          c • ofHom ((Ideal.quotientSpanSingletonLinearMapEquivTorsionBy N r).symm n) :=
        hom_ext <| by rw [hom_smul, hom_ofHom, hom_ofHom, map_smul]
      rw [h, Functor.map_smul]
      exact LinearMap.congr_fun (hom_smul _ _) _)

/-- The defining formula of `ModuleCat.torOneMk`. -/
theorem torOneMk_apply (hr : IsSMulRegular R r) {M N : ModuleCat.{u} R}
    (m : torsionBy R M r) (n : torsionBy R N r) :
    torOneMk hr M N m n = ((Tor (ModuleCat.{u} R) 1).obj M).map
      (ofHom ((Ideal.quotientSpanSingletonLinearMapEquivTorsionBy N r).symm n))
        ((torOneQuotientSpanSingletonIso hr M).inv m) :=
  LinearMap.mk₂_apply ..

/-- The element `⟨m, r, n⟩` is natural in its first variable. This is not a `simp` lemma because
`CategoryTheory.Tor_map` rewrites the left-hand side. -/
theorem Tor_map_app_torOneMk (hr : IsSMulRegular R r) {M M' : ModuleCat.{u} R}
    (g : M ⟶ M') (N : ModuleCat.{u} R) (m : torsionBy R M r) (n : torsionBy R N r) :
    ((Tor (ModuleCat.{u} R) 1).map g).app N (torOneMk hr M N m n) =
      torOneMk hr M' N (TauCeti.torsionByMap r g.hom m) n := by
  have h : (torOneQuotientSpanSingletonIso hr M).inv ≫
      ((Tor (ModuleCat.{u} R) 1).map g).app (of R (R ⧸ Ideal.span {r})) =
        ofHom (TauCeti.torsionByMap r g.hom) ≫ (torOneQuotientSpanSingletonIso hr M').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
      Tor_map_app_comp_torOneQuotientSpanSingletonIso_hom]
  have hm := ConcreteCategory.congr_hom h m
  rw [comp_apply, comp_apply, ofHom_apply] at hm
  rw [torOneMk_apply, torOneMk_apply, ← hm, ← comp_apply, NatTrans.naturality, comp_apply]

/-- The element `⟨m, r, n⟩` is natural in its second variable. -/
@[simp]
theorem Tor_obj_map_torOneMk (hr : IsSMulRegular R r) (M : ModuleCat.{u} R)
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') (m : torsionBy R M r) (n : torsionBy R N r) :
    ((Tor (ModuleCat.{u} R) 1).obj M).map g (torOneMk hr M N m n) =
      torOneMk hr M N' m (TauCeti.torsionByMap r g.hom n) := by
  have h : ofHom ((Ideal.quotientSpanSingletonLinearMapEquivTorsionBy N r).symm n) ≫ g =
      ofHom ((Ideal.quotientSpanSingletonLinearMapEquivTorsionBy N' r).symm
        (TauCeti.torsionByMap r g.hom n)) :=
    hom_ext <| (LinearEquiv.eq_symm_apply _).mpr <| Subtype.ext <| by simp
  rw [torOneMk_apply, torOneMk_apply, ← h, Functor.map_comp, comp_apply]

open scoped TensorProduct in
/-- **The element `⟨m, r, n⟩` in a projective presentation.** Let `0 → X₁ → X₂ → N → 0` be a short
exact sequence with `X₁` and `X₂` projective, which identifies `Tor₁^R(M, N)` with the kernel of
`M ⊗ X₁ → M ⊗ X₂`. If `x₂` lifts `n` and `x₁` lifts `r • x₂`, then `⟨m, r, n⟩` is `m ⊗ x₁`. -/
theorem ι_torOneIsoKernel_hom_torOneMk (hr : IsSMulRegular R r)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Projective S.X₁] [Projective S.X₂]
    {M : ModuleCat.{u} R} (m : torsionBy R M r) (n : torsionBy R S.X₃ r) {x₂ : S.X₂}
    (h₂ : S.g x₂ = n) {x₁ : S.X₁} (h₁ : S.f x₁ = r • x₂) :
    kernel.ι (M ◁ S.f) ((hS.torOneIsoKernel M).hom (torOneMk hr M S.X₃ m n)) =
      (m : M) ⊗ₜ[R] x₁ := by
  rw [torOneMk_apply]
  exact ι_torOneIsoKernel_hom_map_torOneQuotientSpanSingletonIso_inv hr hS _
    (h₂.trans (Ideal.quotientSpanSingletonLinearMapEquivTorsionBy_symm_apply_one _ n).symm) h₁ m

/-- **The element `⟨m, r, s⟩` of `Tor₁^R(M, R ⧸ (f))`.** If `r * s = f * t`, the identification
`Tor₁^R(M, R ⧸ (f)) ≅ M[f]` sends `⟨m, r, n⟩`, for `m` in `M[r]` and `n` the class of `s`, to
`t • m`. For instance, for `f = r` and `s = t = 1`, the element `⟨m, r, 1⟩` of
`Tor₁^R(M, R ⧸ (r))` corresponds to `m`. -/
theorem coe_torOneQuotientSpanSingletonIso_hom_torOneMk (hr : IsSMulRegular R r)
    (hf : IsSMulRegular R f) {s t : R} (hst : r * s = f * t) {M : ModuleCat.{u} R}
    (m : torsionBy R M r) (n : torsionBy R (of R (R ⧸ Ideal.span {f})) r)
    (hn : (n : R ⧸ Ideal.span {f}) = Ideal.Quotient.mk _ s) :
    ((torOneQuotientSpanSingletonIso hf M).hom (torOneMk hr M _ m n) : M) = t • (m : M) := by
  let S := smulShortComplex (of R R) f
  have hS : S.ShortExact := shortExact_smulShortComplex hf
  let m' : torsionBy R M f := ⟨t • m, (mem_torsionBy_iff f _).mpr <| by
    rw [smul_smul, ← hst, mul_comm, mul_smul, (mem_torsionBy_iff r _).mp m.property, smul_zero]⟩
  suffices h : torOneMk hr M _ m n = (torOneQuotientSpanSingletonIso hf M).inv m' by
    rw [h, Iso.inv_hom_id_apply]
  -- Compare the two sides in the kernel of `M ⊗ R → M ⊗ R`: they are `m ⊗ t` and `t • m ⊗ 1`.
  have hg : S.g s = (TauCeti.torsionByMap r (quotSMulTopIso f).inv.hom n : S.X₃) := by
    rw [TauCeti.coe_torsionByMap_apply, hn]
    exact (quotSMulTopIso_inv_mk f s).symm
  have h₁ : S.f t = r • s := (smulShortComplex_f_apply (of R R) f t).trans hst.symm
  have hmt : (m : M) ⊗ₜ[R] t = (t • (m : M)) ⊗ₜ[R] (1 : R) := by
    rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  have h := ((ι_torOneIsoKernel_hom_torOneMk hr hS m _ hg h₁).trans hmt).trans
    (ConcreteCategory.congr_hom (torOneQuotientSpanSingletonIso_inv_comp_ι hf M) m').symm
  rw [← Tor_obj_map_torOneMk] at h
  exact ConcreteCategory.injective_of_mono_of_preservesPullback
    (((Tor (ModuleCat.{u} R) 1).obj M).map (quotSMulTopIso f).inv ≫ (hS.torOneIsoKernel M).hom ≫
      kernel.ι (M ◁ S.f)) h

/-- **Mac Lane's relation, in full**: `⟨m, r, s • n'⟩ = ⟨t • m, f, n'⟩` if `r * s = f * t`. The
elements `n` and `m'` are `s • n'` in `N[r]` and `t • m` in `M[f]`. The cases `t = 1` and `s = 1`
are `ModuleCat.torOneMk_mul_right` and `ModuleCat.torOneMk_mul_left`. -/
theorem torOneMk_eq_of_mul_eq_mul (hr : IsSMulRegular R r) (hf : IsSMulRegular R f)
    {s t : R} (hst : r * s = f * t) {M N : ModuleCat.{u} R} (m : torsionBy R M r)
    (n : torsionBy R N r) (m' : torsionBy R M f) (n' : torsionBy R N f)
    (hn : (n : N) = s • (n' : N)) (hm : (m' : M) = t • (m : M)) :
    torOneMk hr M N m n = torOneMk hf M N m' n' := by
  let n₀ : torsionBy R (of R (R ⧸ Ideal.span {f})) r := ⟨Ideal.Quotient.mk _ s,
    Submodule.Quotient.mk_mem_torsionBy_iff.mpr (Ideal.mem_span_singleton.mpr ⟨t, hst⟩)⟩
  have hn₀ : TauCeti.torsionByMap r
      (ofHom ((Ideal.quotientSpanSingletonLinearMapEquivTorsionBy N f).symm n')).hom n₀ = n :=
    Subtype.ext <| (TauCeti.coe_torsionByMap_apply _ _ _).trans <|
      (Ideal.quotientSpanSingletonLinearMapEquivTorsionBy_symm_apply_mk _ n' s).trans hn.symm
  rw [torOneMk_apply hf, ← hn₀, ← Tor_obj_map_torOneMk]
  congr 1
  refine (Iso.hom_inv_id_apply (torOneQuotientSpanSingletonIso hf M) _).symm.trans (congrArg _ ?_)
  exact Subtype.ext <|
    (coe_torOneQuotientSpanSingletonIso_hom_torOneMk hr hf hst m n₀ rfl).trans hm.symm

/-- **Mac Lane's relation `⟨m, r * s, n⟩ = ⟨m, r, s • n⟩`** for `m` in `M[r]` and `n` in
`N[r * s]`. The elements `m'` and `n'` are `m` in `M[r * s]` and `s • n` in `N[r]`. -/
theorem torOneMk_mul_right {s : R} (hr : IsSMulRegular R r) (hrs : IsSMulRegular R (r * s))
    {M N : ModuleCat.{u} R} (m : torsionBy R M r) (n : torsionBy R N (r * s))
    (m' : torsionBy R M (r * s)) (hm : (m' : M) = m) (n' : torsionBy R N r)
    (hn : (n' : N) = s • (n : N)) :
    torOneMk hrs M N m' n = torOneMk hr M N m n' :=
  (torOneMk_eq_of_mul_eq_mul hr hrs (mul_one _).symm _ _ _ _ hn
    (hm.trans (one_smul R _).symm)).symm

/-- **Mac Lane's relation `⟨m, r * s, n⟩ = ⟨s • m, r, n⟩`** for `m` in `M[r * s]` and `n` in
`N[r]`. The elements `m'` and `n'` are `s • m` in `M[r]` and `n` in `N[r * s]`. -/
theorem torOneMk_mul_left {s : R} (hr : IsSMulRegular R r) (hrs : IsSMulRegular R (r * s))
    {M N : ModuleCat.{u} R} (m : torsionBy R M (r * s)) (n : torsionBy R N r)
    (m' : torsionBy R M r) (hm : (m' : M) = s • (m : M)) (n' : torsionBy R N (r * s))
    (hn : (n' : N) = n) :
    torOneMk hrs M N m n' = torOneMk hr M N m' n :=
  torOneMk_eq_of_mul_eq_mul hrs hr (mul_one _) _ _ _ _ (hn.trans (one_smul R _).symm) hm

/-- If `v` generates `N ≅ R ⧸ (d * b)`, then `Tor₁^R(M, N)` is `M[d * b]`, and the element
`⟨m, d, b • v⟩` corresponds to `m`. -/
private theorem exists_linearEquiv_torOneMk {d b : R} (hd : IsSMulRegular R d)
    (hb : IsSMulRegular R b) {M N : ModuleCat.{u} R} {v : N} (hv : span R {v} = ⊤)
    (hvb : Ideal.torsionOf R N v = Ideal.span {d * b}) (m : torsionBy R M d)
    (n : torsionBy R N d) (hn : (n : N) = b • v) :
    ∃ e : ((Tor (ModuleCat.{u} R) 1).obj M).obj N ≃ₗ[R] torsionBy R M (d * b),
      (e (torOneMk hd M N m n) : M) = m := by
  let e₀ : (R ⧸ Ideal.span {d * b}) ≃ₗ[R] N :=
    quotEquivOfEq _ _ hvb.symm ≪≫ₗ Ideal.quotTorsionOfEquivSpanSingleton R N v ≪≫ₗ
      LinearEquiv.ofTop _ hv
  have he₀ : e₀ (Ideal.Quotient.mk _ b) = b • v := by
    simp [e₀, ← Ideal.Quotient.mk_eq_mk, quotEquivOfEq_mk]
  let n' : torsionBy R (of R (R ⧸ Ideal.span {d * b})) d := ⟨Ideal.Quotient.mk _ b,
    Submodule.Quotient.mk_mem_torsionBy_iff.mpr (Ideal.mem_span_singleton_self _)⟩
  have hn' : TauCeti.torsionByMap d e₀.toModuleIso.hom.hom n' = n :=
    Subtype.ext <| by
      rw [TauCeti.coe_torsionByMap_apply, LinearEquiv.toModuleIso_hom, hom_ofHom, hn]
      exact he₀
  let E := ((Tor (ModuleCat.{u} R) 1).obj M).mapIso e₀.toModuleIso
  have h : E.hom (torOneMk hd M _ m n') = torOneMk hd M N m n :=
    (Tor_obj_map_torOneMk hd M e₀.toModuleIso.hom m n').trans (congrArg _ hn')
  refine ⟨(E.symm ≪≫ torOneQuotientSpanSingletonIso (hd.mul hb) M).toLinearEquiv, ?_⟩
  rw [← h, Iso.toLinearEquiv_apply, Iso.trans_hom, Iso.symm_hom, comp_apply, Iso.hom_inv_id_apply,
    coe_torOneQuotientSpanSingletonIso_hom_torOneMk hd (hd.mul hb) (mul_one _).symm m n' rfl,
    one_smul]

/-- **`Tor₁` of two cyclic modules.** Let `u` generate `M ≅ R ⧸ (d * a)` and `v` generate
`N ≅ R ⧸ (d * b)`, where `d`, `a` and `b` are regular on `R` and `a` and `b` are coprime. Then the
element `⟨a • u, d, b • v⟩` generates `Tor₁^R(M, N)`, and its annihilator is `(d)`. Hence
`Tor₁^R(M, N) ≅ R ⧸ (d)`. -/
theorem span_torOneMk_eq_top_and_torsionOf_eq {d a b : R} (hd : IsSMulRegular R d)
    (ha : IsSMulRegular R a) (hb : IsSMulRegular R b) (hab : IsCoprime a b) {M N : ModuleCat.{u} R}
    {u : M} {v : N} (hu : span R {u} = ⊤) (hv : span R {v} = ⊤)
    (hua : Ideal.torsionOf R M u = Ideal.span {d * a})
    (hvb : Ideal.torsionOf R N v = Ideal.span {d * b}) (m : torsionBy R M d) (hm : (m : M) = a • u)
    (n : torsionBy R N d) (hn : (n : N) = b • v) :
    span R {torOneMk hd M N m n} = ⊤ ∧
      Ideal.torsionOf R _ (torOneMk hd M N m n) = Ideal.span {d} := by
  obtain ⟨e, he⟩ := exists_linearEquiv_torOneMk hd hb hv hvb m n hn
  constructor
  · refine (span_singleton_eq_top_iff R _).mpr fun x ↦ ?_
    obtain ⟨c, hc⟩ := (span_singleton_eq_top_iff R u).mp hu (e x : M)
    have h : (d * b) • c • u = 0 := by
      rw [hc]
      exact (mem_torsionBy_iff _ _).mp (e x).property
    rw [smul_smul, ← Ideal.mem_torsionOf_iff, hua, Ideal.mem_span_singleton] at h
    have hac : a ∣ b * c := hd.isLeftRegular.dvd_cancel_left.mp (by rwa [mul_assoc] at h)
    obtain ⟨t, rfl⟩ := hab.dvd_of_dvd_mul_left hac
    refine ⟨t, e.injective <| Subtype.ext ?_⟩
    rw [map_smul, coe_smul, he, hm, ← hc, smul_smul, mul_comm]
  · ext c
    have hu₀ : c • a • u = 0 ↔ d * a ∣ c * a := by
      rw [smul_smul, ← Ideal.mem_torsionOf_iff, hua, Ideal.mem_span_singleton]
    have he₀ : c • torOneMk hd M N m n = 0 ↔ c • a • u = 0 := by
      rw [← e.map_eq_zero_iff, ← coe_eq_zero]
      simp only [map_smul, coe_smul, he, hm]
    rw [Ideal.mem_torsionOf_iff, he₀, hu₀, Ideal.mem_span_singleton, mul_comm d a, mul_comm c a]
    exact ha.isLeftRegular.dvd_cancel_left

/-- **The elements `⟨a • u, d, b • v⟩` come from cyclic submodules.** Let `u` in `M` and `v` in `N`
have annihilators `(d * a)` and `(d * b)`, where `d`, `a` and `b` are regular on `R` and `a` and `b`
are coprime. Then `⟨a • u, d, b • v⟩` is the image, under the inclusions of the cyclic submodules
generated by `u` and `v`, of a generator of `Tor₁^R(R ∙ u, R ∙ v)` with annihilator `(d)`. -/
theorem exists_Tor_map_span_singleton_eq_torOneMk {d a b : R} (hd : IsSMulRegular R d)
    (ha : IsSMulRegular R a) (hb : IsSMulRegular R b) (hab : IsCoprime a b) {M N : ModuleCat.{u} R}
    {u : M} {v : N} (hu : Ideal.torsionOf R M u = Ideal.span {d * a})
    (hv : Ideal.torsionOf R N v = Ideal.span {d * b}) (m : torsionBy R M d) (hm : (m : M) = a • u)
    (n : torsionBy R N d) (hn : (n : N) = b • v) :
    ∃ g : ((Tor (ModuleCat.{u} R) 1).obj (of R (span R {u}))).obj (of R (span R {v})),
      span R {g} = ⊤ ∧ Ideal.torsionOf R _ g = Ideal.span {d} ∧
        ((Tor (ModuleCat.{u} R) 1).obj M).map (ofHom (span R {v}).subtype)
          (((Tor (ModuleCat.{u} R) 1).map (ofHom (span R {u}).subtype)).app _ g) =
            torOneMk hd M N m n := by
  let gen {K : ModuleCat.{u} R} (x : K) : of R (span R {x}) := ⟨x, mem_span_singleton_self x⟩
  have hann {K : ModuleCat.{u} R} (x : K) :
      Ideal.torsionOf R _ (gen x) = Ideal.torsionOf R K x := by
    ext c
    exact (Ideal.mem_torsionOf_iff ..).trans
      (coe_eq_zero.symm.trans (Ideal.mem_torsionOf_iff ..).symm)
  have hmem {K : ModuleCat.{u} R} {x : K} {c : R}
      (h : Ideal.torsionOf R K x = Ideal.span {d * c}) : c • gen x ∈ torsionBy R _ d :=
    (mem_torsionBy_iff _ _).mpr <| by
      rw [smul_smul, ← Ideal.mem_torsionOf_iff, hann, h, Ideal.mem_span_singleton]
  let m' : torsionBy R (of R (span R {u})) d := ⟨a • gen u, hmem hu⟩
  let n' : torsionBy R (of R (span R {v})) d := ⟨b • gen v, hmem hv⟩
  obtain ⟨hg, hgd⟩ := span_torOneMk_eq_top_and_torsionOf_eq hd ha hb hab
    (span_singleton_mk_eq_top R u) (span_singleton_mk_eq_top R v)
    ((hann u).trans hu) ((hann v).trans hv) m' rfl n' rfl
  refine ⟨torOneMk hd _ _ m' n', hg, hgd, ?_⟩
  rw [Tor_map_app_torOneMk, Tor_obj_map_torOneMk]
  congr 2
  · exact Subtype.ext <| (TauCeti.coe_torsionByMap_apply ..).trans hm.symm
  · exact Subtype.ext <| (TauCeti.coe_torsionByMap_apply ..).trans hn.symm

/-- **The elements `⟨m, r, n⟩` generate `Tor₁` over a principal ideal domain** `R`. Let `T` contain
an associate of every nonzero element of `R`. Then a submodule of `Tor₁^R(M, N)` containing
`⟨m, t, n⟩` for all `t ∈ T`, `m` in `M[t]` and `n` in `N[t]` is everything. For a discrete valuation
ring `T` can be the set of powers of a uniformizer. -/
theorem eq_top_of_forall_torOneMk_mem [IsDomain R] [IsPrincipalIdealRing R] {T : Set R}
    (hT : ∀ r : R, r ≠ 0 → ∃ t ∈ T, Associated r t) {M N : ModuleCat.{u} R}
    {S : Submodule R (((Tor (ModuleCat.{u} R) 1).obj M).obj N)}
    (hS : ∀ t ∈ T, ∀ (ht : IsSMulRegular R t) (m : torsionBy R M t) (n : torsionBy R N t),
      torOneMk ht M N m n ∈ S) : S = ⊤ := by
  -- embed `Tor₁(M, N)` in `M ⊗ X₁`, for a projective presentation `0 → X₁ → X₂ → N → 0`
  have hP := Projective.kernelShortComplex_shortExact N
  let ι : ((Tor (ModuleCat.{u} R) 1).obj M).obj N →ₗ[R]
      (M ⊗ (Projective.kernelShortComplex N).X₁ : ModuleCat.{u} R) :=
    ((hP.torOneIsoKernel M).hom ≫ kernel.ι _).hom
  have hι : Function.Injective ι :=
    (ModuleCat.mono_iff_injective ((hP.torOneIsoKernel M).hom ≫ kernel.ι _)).1 inferInstance
  have hf : Function.Injective (Projective.kernelShortComplex N).f.hom :=
    (ModuleCat.mono_iff_injective _).1 hP.mono_f
  have hker : LinearMap.range ι ≤
      LinearMap.ker ((Projective.kernelShortComplex N).f.hom.lTensor M) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← ModuleCat.hom_whiskerLeft]
    exact ConcreteCategory.congr_hom (show ((hP.torOneIsoKernel M).hom ≫ kernel.ι _) ≫
      (M ◁ (Projective.kernelShortComplex N).f) = 0 by simp) x
  rw [← top_le_iff, ← comap_map_eq_of_injective hι S, ← map_le_iff_le_comap, Submodule.map_top]
  refine hker.trans ((TauCeti.ker_lTensor_eq_span_of_injective hf).trans_le (span_le.2 ?_))
  rintro _ ⟨r, m, x₁, x₂, hr, hm, hx, rfl⟩
  -- replace `r` by its associate in `T`, and `m ⊗ x₁` by the element `⟨m, r, n⟩` it represents
  obtain ⟨t, ht, u, rfl⟩ := hT r hr
  have ht' : IsSMulRegular R (r * u) := .of_ne_zero (by simpa using hr)
  have hx' : (Projective.kernelShortComplex N).f x₁ = (r * u) • ((↑u⁻¹ : R) • x₂) := by
    rw [smul_smul, mul_assoc, Units.mul_inv, mul_one]
    exact hx
  let n : torsionBy R N (r * u) := ⟨(Projective.kernelShortComplex N).g ((↑u⁻¹ : R) • x₂), by
    rw [mem_torsionBy_iff, ← map_smul, ← hx']
    exact ConcreteCategory.congr_hom (Projective.kernelShortComplex N).zero x₁⟩
  let m' : torsionBy R M (r * u) :=
    ⟨m, by rw [mem_torsionBy_iff, mul_comm, mul_smul, hm, smul_zero]⟩
  exact ⟨_, hS _ ht ht' m' n, ι_torOneIsoKernel_hom_torOneMk ht' hP m' n rfl hx'⟩

end TorOneMk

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
`Torₙ₊₁^R(X ⧸ (r₁, …, rₖ) X, C)`. -/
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

open RingTheory.Sequence in
/-- **A sequence regular on both sides kills `Tor`.** If `r₁, …, rₖ` is weakly regular on `R` and on
the `R`-module `C`, then `Torₙ₊₁^R(R ⧸ (r₁, …, rₖ), C) = 0` for every `n`. -/
theorem isZero_Tor_succ_quotient_ofList {C : ModuleCat.{u} R} {rs : List R}
    (hR : IsWeaklyRegular R rs) (hC : IsWeaklyRegular C rs) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj (of R (R ⧸ Ideal.ofList rs))).obj C) := by
  refine (isZero_Tor_succ_quotient_ofList_smul_top (X := of R R) hR
    ((TensorProduct.lid R C).isWeaklyRegular_congr rs |>.2 hC)
    (fun n ↦ isZero_Tor_succ_of_flat (of R R) C n) n).of_iso
      (((Tor _ (n + 1)).mapIso (LinearEquiv.toModuleIso ?_)).app C)
  exact Submodule.quotEquivOfEq _ _ (by rw [smul_eq_mul, Ideal.mul_top])

open RingTheory.Sequence in
/-- **The support of `Tor` against a regular sequence.** Let `r₁, …, rₖ` be weakly regular on
`R`. If it is weakly regular on the localization of `C` at a prime `p`, then `p` is not in the
support of `Torₙ₊₁^R(R ⧸ (r₁, …, rₖ), C)`. -/
theorem notMem_support_Tor_succ_quotient_ofList {C : ModuleCat.{u} R} {rs : List R}
    (hR : IsWeaklyRegular R rs) {p : PrimeSpectrum R}
    (hC : IsWeaklyRegular (LocalizedModule p.asIdeal.primeCompl C) rs) (n : ℕ) :
    p ∉ Module.support R
      (((Tor (ModuleCat.{u} R) (n + 1)).obj (of R (R ⧸ Ideal.ofList rs))).obj C) := by
  let S := p.asIdeal.primeCompl
  let D := of R (Localization S)
  have hD : Module.Flat R D := IsLocalization.flat (Localization S) S
  have e (M : ModuleCat.{u} R) : LocalizedModule S M ≃ₗ[R] TensorProduct R M (Localization S) :=
    (LocalizedModule.equivTensorProduct S M).restrictScalars R ≪≫ₗ TensorProduct.comm R _ _
  have h := (isZero_Tor_succ_quotient_ofList (C := C ⊗ D) hR
    (((e C).isWeaklyRegular_congr rs).1 hC) n).of_iso
      ((TauCeti.torFlipCompTensorRightIso C D (n + 1)).app _)
  rw [Module.notMem_support_iff]
  exact (e _).toEquiv.subsingleton_congr.2 (subsingleton_of_isZero h)

end ModuleCat
