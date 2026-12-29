/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Option
public import TauCeti.Topology.LocallyConstant.CompactSupport.Eval
public import TauCeti.Topology.LocallyConstant.CompactSupport.Prod
public import TauCeti.Topology.LocallyConstant.CompactSupport.ScalarRight
import TauCeti.Topology.LocallyConstant.Algebra
import TauCeti.Topology.PiCurry

/-!
# The Künneth formula for locally constant functions with compact support

Let `R` be a commutative semiring. For spaces `X` and `Y`, with `Y` Hausdorff, the functions
`(x, y) ↦ f x * g y` identify `C_c^∞(X, R) ⊗ C_c^∞(Y, R)` with `C_c^∞(X × Y, R)`
(`LocallyConstant.compactlySupported.tensorEquiv`). For a finite family of Hausdorff spaces `X i`,
the functions `x ↦ ∏ i, f i (x i)` identify `⨂ i, C_c^∞(X i, R)` with `C_c^∞(∏ i, X i, R)`
(`LocallyConstant.compactlySupported.piTensorEquiv`). For compact spaces and two factors the
corresponding statement for algebras is `TauCeti.locallyConstantTensorAlgEquiv`.

For the points of a group over finitely many local fields this describes the test functions on the
product in terms of those on the factors.

## Main definitions

* `LocallyConstant.compactlySupported.tensorEquiv`: `C_c^∞(X) ⊗ C_c^∞(Y) ≃ C_c^∞(X × Y)`.
* `LocallyConstant.compactlySupported.piTensorHom`: the map `⨂ i, C_c^∞(X i) → C_c^∞(∏ i, X i)`,
  for arbitrary spaces.
* `LocallyConstant.compactlySupported.piTensorEquiv`: the resulting equivalence for Hausdorff
  spaces.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.2, for the spaces `C_c^∞(X)`.
-/

public section

open Function Set TauCeti
open scoped TensorProduct

namespace LocallyConstant.compactlySupported

/-! ### Two factors -/

section Prod

variable (R : Type*) [CommSemiring R] (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space Y]

/-- **The Künneth formula for test functions**: if `Y` is Hausdorff, the functions
`(x, y) ↦ f x * g y` identify `C_c^∞(X, R) ⊗ C_c^∞(Y, R)` with `C_c^∞(X × Y, R)`. -/
noncomputable def tensorEquiv :
    compactlySupported R X R ⊗[R] compactlySupported R Y R ≃ₗ[R] compactlySupported R (X × Y) R :=
  scalarRight R R (compactlySupported R X R) Y ≪≫ₗ
    { toFun F := ofSliceLeft (F : LocallyConstant Y (compactlySupported R X R))
        (LocallyConstant.isLocallyConstant _) (mem_compactlySupported.1 F.property)
      map_add' F F' := compactlySupported.ext fun p ↦ by simp
      map_smul' c F := compactlySupported.ext fun p ↦ by simp
      invFun f := ⟨⟨fun y ↦ sliceLeft R R y f, isLocallyConstant_sliceLeft f⟩,
        mem_compactlySupported.2 (hasCompactSupport_sliceLeft f)⟩
      left_inv F := compactlySupported.ext fun y ↦ by simp
      right_inv f := by simp }

variable {R X Y}

/-- `tensorEquiv` sends `f ⊗ₜ g` to the function `(x, y) ↦ f x * g y`. -/
@[simp]
theorem tensorEquiv_tmul_apply (f : compactlySupported R X R) (g : compactlySupported R Y R)
    (p : X × Y) :
    (tensorEquiv R X Y (f ⊗ₜ g) : LocallyConstant (X × Y) R) p =
      (f : LocallyConstant X R) p.1 * (g : LocallyConstant Y R) p.2 := by
  rw [mul_comm]
  simp [tensorEquiv]

end Prod

/-! ### Finitely many factors -/

section Pi

universe u v

variable (R : Type*) [CommSemiring R]

section Hom

variable {ι : Type*} [Fintype ι] (X : ι → Type*) [∀ i, TopologicalSpace (X i)]

variable {R X} in
/-- The test function `x ↦ ∏ i, f i (x i)` on a finite product. -/
private noncomputable def piProd (f : ∀ i, compactlySupported R (X i) R) :
    compactlySupported R (∀ i, X i) R :=
  ⟨⟨fun x ↦ ∏ i, (f i : LocallyConstant (X i) R) (x i),
      IsLocallyConstant.finsetProd _ fun i _ ↦
        (f i : LocallyConstant (X i) R).isLocallyConstant.comp_continuous (continuous_apply i)⟩,
    mem_compactlySupported.2 <|
      (LocallyConstant.isLocallyConstant _).hasCompactSupport_of_support_subset
        (isCompact_univ_pi fun i ↦ (mem_compactlySupported.1 (f i).property).isCompact)
        fun _ hx i _ ↦ subset_tsupport _ fun h ↦ hx (Finset.prod_eq_zero (Finset.mem_univ i) h)⟩

variable {R X} in
private theorem piProd_apply (f : ∀ i, compactlySupported R (X i) R) (x : ∀ i, X i) :
    (piProd f : LocallyConstant (∀ i, X i) R) x = ∏ i, (f i : LocallyConstant (X i) R) (x i) :=
  rfl

/-- The value of `piProd f` at a point is multilinear in `f`. -/
private noncomputable def piProdEval (x : ∀ i, X i) :
    (Π i, compactlySupported R (X i) R) →ₘₗ[R] R :=
  (MultilinearMap.mkPiAlgebra R ι R).compLinearMap fun i ↦ evalₗ R R (x i)

private theorem piProdEval_apply (f : ∀ i, compactlySupported R (X i) R) (x : ∀ i, X i) :
    piProdEval R X x f = (piProd f : LocallyConstant (∀ i, X i) R) x := by
  simp [piProdEval, piProd_apply]

/-- The map `⨂ i, C_c^∞(X i, R) → C_c^∞(∏ i, X i, R)` sending `⨂ₜ i, f i` to
`x ↦ ∏ i, f i (x i)`. It is an equivalence for Hausdorff spaces, `piTensorEquiv`. -/
noncomputable def piTensorHom :
    (⨂[R] i, compactlySupported R (X i) R) →ₗ[R] compactlySupported R (∀ i, X i) R :=
  PiTensorProduct.lift
    { toFun := piProd
      map_update_add' f i a b := compactlySupported.ext fun x ↦ by
        rw [Submodule.coe_add, FunLike.coe_add, Pi.add_apply]
        simp only [← piProdEval_apply, MultilinearMap.map_update_add]
      map_update_smul' f i c a := compactlySupported.ext fun x ↦ by
        rw [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply]
        simp only [← piProdEval_apply, MultilinearMap.map_update_smul, RingHom.id_apply] }

variable {R X}

/-- `piTensorHom` sends `⨂ₜ i, f i` to the function `x ↦ ∏ i, f i (x i)`. -/
@[simp]
theorem piTensorHom_tprod_apply (f : ∀ i, compactlySupported R (X i) R) (x : ∀ i, X i) :
    (piTensorHom R X (⨂ₜ[R] i, f i) : LocallyConstant (∀ i, X i) R) x =
      ∏ i, (f i : LocallyConstant (X i) R) (x i) := by
  rw [piTensorHom, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk, piProd_apply]

end Hom

/-- **The Künneth formula for finitely many factors**: for Hausdorff spaces, `piTensorHom` is
bijective. -/
theorem piTensorHom_bijective {ι : Type u} [Fintype ι] (X : ι → Type v)
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] : Bijective (piTensorHom R X) := by
  -- Induction on the index type, splitting off one factor by `tensorEquiv`.
  refine Finite.induction_empty_option (P := fun ι : Type u ↦ ∀ [Fintype ι] (X : ι → Type v)
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)], Bijective (piTensorHom R X))
    (fun {α β} e ih _ X _ _ ↦ ?_) (fun X _ _ ↦ ?_) (fun {α} _ ih hα X _ _ ↦ ?_) ι X
  · let _ := Fintype.ofEquiv β e.symm
    let E := PiTensorProduct.reindex R (fun b ↦ compactlySupported R (X b) R) e.symm ≪≫ₗ
      .ofBijective _ (ih fun a ↦ X (e a)) ≪≫ₗ congrLeftₗ R R (Homeomorph.piCongrLeft e)
    suffices h : piTensorHom R X = E from h ▸ E.bijective
    refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ compactlySupported.ext fun x ↦ ?_
    simp [E, ← e.prod_comp]
  · let E := PiTensorProduct.isEmptyEquiv PEmpty (R := R)
      (s := fun i ↦ compactlySupported R (X i) R)
    -- Evaluation at the only point of the empty product is the equivalence `E`.
    have h (t) (x : ∀ i, X i) : (piTensorHom R X t : LocallyConstant (∀ i, X i) R) x = E t := by
      rw [← evalₗ_apply (R := R)]
      exact LinearMap.congr_fun (f := evalₗ R R x ∘ₗ piTensorHom R X) (g := E.toLinearMap)
        (PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ by simp [E]) t
    refine ⟨fun a b hab ↦ E.injective ?_, fun f ↦
      ⟨E.symm ((f : LocallyConstant (∀ i, X i) R) isEmptyElim), compactlySupported.ext fun x ↦ ?_⟩⟩
    · rw [← h a isEmptyElim, hab, h]
    · rw [h, E.apply_symm_apply, Subsingleton.elim x]
  · obtain rfl := Subsingleton.elim hα instFintypeOption
    let E := PiTensorProduct.optionEquiv (fun o ↦ compactlySupported R (X o) R) ≪≫ₗ
      TensorProduct.congr (.ofBijective _ (ih fun a ↦ X (some a))) (.refl R _) ≪≫ₗ
      tensorEquiv R _ _ ≪≫ₗ
      congrLeftₗ R R ((Homeomorph.prodComm _ _).trans (piOptionEquivProdHomeomorph X).symm)
    suffices h : piTensorHom R X = E from h ▸ E.bijective
    refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ compactlySupported.ext fun x ↦ ?_
    rw [LinearMap.compMultilinearMap_apply, piTensorHom_tprod_apply, Fintype.prod_option, mul_comm]
    simp [E]

/-- **The Künneth formula for test functions on a finite product**: for Hausdorff spaces, the
functions `x ↦ ∏ i, f i (x i)` identify `⨂ i, C_c^∞(X i, R)` with `C_c^∞(∏ i, X i, R)`. -/
noncomputable def piTensorEquiv {ι : Type*} [Fintype ι] (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] :
    (⨂[R] i, compactlySupported R (X i) R) ≃ₗ[R] compactlySupported R (∀ i, X i) R :=
  .ofBijective _ (piTensorHom_bijective R X)

variable {R} in
@[simp]
theorem piTensorEquiv_apply {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    (t : ⨂[R] i, compactlySupported R (X i) R) : piTensorEquiv R X t = piTensorHom R X t :=
  (rfl)

end Pi

end LocallyConstant.compactlySupported
