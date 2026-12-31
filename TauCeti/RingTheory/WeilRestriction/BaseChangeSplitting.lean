/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TotallySplit
public import TauCeti.RingTheory.WeilRestriction.Basic
public import TauCeti.RingTheory.PiTensorProduct.Map
public import TauCeti.Algebra.Algebra.Hom.RingHom
import TauCeti.Algebra.Algebra.Tower
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Splitting the coordinate algebra of a Weil restriction

If a field extension `Ω/K` splits the finite `K`-algebra `B`, the base change of
`Res_{B/K} C` to `Ω` is the tensor product of the algebras obtained by extending scalars in
`C` along the algebra maps `B →ₐ[K] Ω`. Thus the corresponding affine scheme becomes the
product of its conjugates. The isomorphism is obtained from the representing property on
every commutative `Ω`-algebra. See Bruhat and Tits, *Groupes réductifs sur un corps local II*,
Publ. Math. IHÉS 60 (1984), §1.5.14–1.5.16.

The opaque factors can be used with the standard scalar-extension API through
`conjugateTensorProductAlgEquiv`. The semilinear equivalence `conjugateMapRingEquiv`
transports the entire factor along a scalar automorphism. Its compatibility with the
splitting is `map_comp_baseChangeSplittingAlgEquiv_symm_comp_singleAlgHom`.

A map from the base change is determined by its values at the images of the universal point under
the maps `B →ₐ[K] Ω` (`algHom_ext_of_map_universalPoint`).
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct
open TauCeti.Algebra.IsFiniteSplit

namespace TauCeti.Algebra.WeilRestriction

section Conjugate

variable {K B Ω : Type*} [CommRing K] [CommRing B] [Algebra K B]
  [CommRing Ω] [Algebra K Ω]
variable (C : Type*) [CommRing C] [Algebra B C]

/-- The conjugate of a `B`-algebra `C` along a map `τ : B →ₐ[K] Ω` is the base
change `Ω ⊗[B] C` for the scalar map `τ`. -/
def Conjugate (τ : B →ₐ[K] Ω) : Type _ :=
  letI := τ.toRingHom.toAlgebra
  Ω ⊗[B] C

-- Elaborate the tensor product construction locally so that `Conjugate` stays opaque to importers.
noncomputable instance (τ : B →ₐ[K] Ω) : CommRing (Conjugate C τ) :=
  private_decl% (by
    unfold Conjugate
    letI := τ.toRingHom.toAlgebra
    infer_instance)

noncomputable instance (τ : B →ₐ[K] Ω) : Algebra Ω (Conjugate C τ) :=
  private_decl% (letI : Algebra B Ω := τ.toRingHom.toAlgebra
    id (α := Algebra Ω (Conjugate C τ))
      (Algebra.TensorProduct.leftAlgebra : Algebra Ω (Ω ⊗[B] C)))

/-- The inclusion of `C` into its conjugate along `τ`. -/
noncomputable def conjugateInclude (τ : B →ₐ[K] Ω) : C →+* Conjugate C τ :=
  private_decl% (letI : Algebra B Ω := τ.toRingHom.toAlgebra
    (includeRight : C →ₐ[B] Ω ⊗[B] C).toRingHom)

/-- The conjugate is the usual scalar extension along `τ`. This comparison exposes the
standard tensor-product API while keeping the conjugate carrier opaque. -/
noncomputable def conjugateTensorProductAlgEquiv (τ : B →ₐ[K] Ω) :
    letI : Algebra B Ω := τ.toRingHom.toAlgebra
    Conjugate C τ ≃ₐ[Ω] Ω ⊗[B] C :=
  private_decl% (letI : Algebra B Ω := τ.toRingHom.toAlgebra
    AlgEquiv.refl)

/-- The comparison with scalar extension sends the inclusion of `C` to `1 ⊗ c`. -/
@[simp]
theorem conjugateTensorProductAlgEquiv_conjugateInclude (τ : B →ₐ[K] Ω) (c : C) :
    letI : Algebra B Ω := τ.toRingHom.toAlgebra
    conjugateTensorProductAlgEquiv C τ (conjugateInclude C τ c) = 1 ⊗ₜ[B] c :=
  (rfl)

variable {T : Type*} [CommRing T] [Algebra Ω T]

/-- An `Ω`-algebra map from the conjugate along `τ` to `T` corresponds to a ring map
`C → T` extending the composite `B → Ω → T`. -/
def conjugateHomEquiv (τ : B →ₐ[K] Ω) :
    (Conjugate C τ →ₐ[Ω] T) ≃
      {f : C →+* T // f.comp (algebraMap B C) = (algebraMap Ω T).comp (τ : B →+* Ω)} :=
  private_decl% (by
    letI := τ.toRingHom.toAlgebra
    letI := ((algebraMap Ω T).comp (τ : B →+* Ω)).toAlgebra
    letI : IsScalarTower B Ω T := IsScalarTower.of_algebraMap_eq' rfl
    let e : (C →ₐ[B] T) ≃
        {f : C →+* T // f.comp (algebraMap B C) = (algebraMap Ω T).comp (τ : B →+* Ω)} :=
      AlgHom.equivRingHomSubtype B C T
    exact id (α := (Conjugate C τ →ₐ[Ω] T) ≃ _)
      ((liftEquivRight B Ω C T).symm.trans e))

variable {C} in
/-- Restriction to `C` evaluates a map on the inclusion into the conjugate. -/
@[simp]
theorem conjugateHomEquiv_apply (τ : B →ₐ[K] Ω)
    (f : Conjugate C τ →ₐ[Ω] T) (c : C) :
    (conjugateHomEquiv C τ f : C →+* T) c = f (conjugateInclude C τ c) := by
  let := τ.toRingHom.toAlgebra
  let := ((algebraMap Ω T).comp (τ : B →+* Ω)).toAlgebra
  have : IsScalarTower B Ω T := IsScalarTower.of_algebraMap_eq' rfl
  exact RingHom.congr_fun
    (AlgHom.coe_equivRingHomSubtype_apply ((liftEquivRight B Ω C T).symm f)) c

variable {C} in
/-- The map induced by `f` from the conjugate agrees with `f` on the copy of `C`. -/
@[simp]
theorem conjugateHomEquiv_symm_apply (τ : B →ₐ[K] Ω)
    (f : {f : C →+* T // f.comp (algebraMap B C) = (algebraMap Ω T).comp τ}) (c : C) :
    (conjugateHomEquiv C τ).symm f (conjugateInclude C τ c) = f.val c := by
  rw [← conjugateHomEquiv_apply, Equiv.apply_symm_apply]

variable {C} in
/-- Two maps out of a conjugate agree if their restrictions to `C` agree. -/
@[ext]
theorem Conjugate.algHom_ext {τ : B →ₐ[K] Ω} {f g : Conjugate C τ →ₐ[Ω] T}
    (h : f.toRingHom.comp (conjugateInclude C τ) = g.toRingHom.comp (conjugateInclude C τ)) :
    f = g :=
  (conjugateHomEquiv C τ).injective <| Subtype.ext <| RingHom.ext fun c ↦ by
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      conjugateHomEquiv_apply] using
      RingHom.congr_fun h c

/-- The inclusion of `C` sends a base scalar `b` to the scalar `τ b` in the conjugate. -/
@[simp]
theorem conjugateInclude_algebraMap (τ : B →ₐ[K] Ω) (b : B) :
    conjugateInclude C τ (algebraMap B C b) = algebraMap Ω (Conjugate C τ) (τ b) := by
  simpa only [RingHom.comp_apply, AlgHom.coe_toRingHom, conjugateHomEquiv_apply, AlgHom.id_apply]
    using RingHom.congr_fun (conjugateHomEquiv C τ (AlgHom.id Ω (Conjugate C τ))).property b

/-- Two ring maps out of a conjugate agree if they agree on the scalar coefficients
and on the included copy of `C`. No algebra structure on the target is required. -/
theorem Conjugate.ringHom_ext {S : Type*} [Semiring S] (τ : B →ₐ[K] Ω)
    {f g : Conjugate C τ →+* S}
    (hΩ : ∀ ω, f (algebraMap Ω (Conjugate C τ) ω) =
      g (algebraMap Ω (Conjugate C τ) ω))
    (hC : ∀ c, f (conjugateInclude C τ c) = g (conjugateInclude C τ c)) : f = g := by
  let : Algebra B Ω := τ.toRingHom.toAlgebra
  exact Algebra.TensorProduct.ringHom_ext (RingHom.ext hΩ) (RingHom.ext hC)

private noncomputable def conjugateMap (σ : Ω →ₐ[K] Ω) (τ τ' : B →ₐ[K] Ω)
    (h : σ.comp τ = τ') : Conjugate C τ →+* Conjugate C τ' := by
  letI : Algebra B Ω := τ.toRingHom.toAlgebra
  exact (liftRingHom ((algebraMap Ω (Conjugate C τ')).comp σ.toRingHom)
    (conjugateInclude C τ') (RingHom.ext fun b ↦ by
      simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra,
        conjugateInclude_algebraMap]
      exact congrArg (algebraMap Ω (Conjugate C τ')) (AlgHom.congr_fun h b))).comp
    (conjugateTensorProductAlgEquiv C τ).toRingHom

private theorem conjugateMap_include (σ : Ω →ₐ[K] Ω) (τ τ' : B →ₐ[K] Ω)
    (h : σ.comp τ = τ') (c : C) :
    conjugateMap C σ τ τ' h (conjugateInclude C τ c) = conjugateInclude C τ' c := by
  let : Algebra B Ω := τ.toRingHom.toAlgebra
  -- Keep `τ.toRingHom` in the chosen `Algebra B Ω` instance during simplification.
  simp [-AlgHom.toRingHom_eq_coe, conjugateMap, liftRingHom_tmul]

private theorem conjugateMap_algebraMap (σ : Ω →ₐ[K] Ω) (τ τ' : B →ₐ[K] Ω)
    (h : σ.comp τ = τ') (ω : Ω) :
    conjugateMap C σ τ τ' h (algebraMap Ω (Conjugate C τ) ω) =
      algebraMap Ω (Conjugate C τ') (σ ω) := by
  let : Algebra B Ω := τ.toRingHom.toAlgebra
  simp [-AlgHom.toRingHom_eq_coe, conjugateMap, Algebra.TensorProduct.algebraMap_apply,
    liftRingHom_tmul, AlgHom.toRingHom_eq_coe σ]

/-- Acting by `σ` on the scalar factor gives the semilinear ring equivalence from the
conjugate at `τ` to the conjugate at `σ • τ`. -/
noncomputable def conjugateMapRingEquiv (σ : Ω ≃ₐ[K] Ω) (τ : B →ₐ[K] Ω) :
    Conjugate C τ ≃+* Conjugate C (σ • τ) := by
  let h : σ.symm.toAlgHom.comp (σ • τ) = τ := by ext b; simp
  let f := conjugateMap C σ.toAlgHom τ (σ • τ) (AlgEquiv.smul_algHom_def σ τ).symm
  let g := conjugateMap C σ.symm.toAlgHom (σ • τ) τ h
  apply RingEquiv.ofRingHom f g
  · apply Conjugate.ringHom_ext C
    · intro ω
      simp [f, g, conjugateMap_algebraMap]
    · intro c
      simp [f, g, conjugateMap_include]
  · apply Conjugate.ringHom_ext C
    · intro ω
      simp [f, g, conjugateMap_algebraMap]
    · intro c
      simp [f, g, conjugateMap_include]

/-- The semilinear equivalence fixes the included copy of `C`. -/
@[simp]
theorem conjugateMapRingEquiv_conjugateInclude (σ : Ω ≃ₐ[K] Ω) (τ : B →ₐ[K] Ω) (c : C) :
    conjugateMapRingEquiv C σ τ (conjugateInclude C τ c) =
      conjugateInclude C (σ • τ) c :=
  conjugateMap_include C σ.toAlgHom τ _ (AlgEquiv.smul_algHom_def σ τ).symm c

/-- The equivalence between conjugates acts on scalar coefficients by `σ`. -/
@[simp]
theorem conjugateMapRingEquiv_algebraMap (σ : Ω ≃ₐ[K] Ω) (τ : B →ₐ[K] Ω) (ω : Ω) :
    conjugateMapRingEquiv C σ τ (algebraMap Ω (Conjugate C τ) ω) =
      algebraMap Ω (Conjugate C (σ • τ)) (σ ω) :=
  conjugateMap_algebraMap C σ.toAlgHom τ _ (AlgEquiv.smul_algHom_def σ τ).symm ω

end Conjugate

section UniversalPoint

variable {K B Ω C : Type*} [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B] [CommRing Ω] [Algebra K Ω] [CommRing C] [Algebra B C]
  {T : Type*} [CommRing T] [Algebra K T] [Algebra Ω T] [IsScalarTower K Ω T]

/-- The component at `φ : B →ₐ[K] Ω` of the map `C → B ⊗[K] T` attached to a point `f` of the Weil
restriction over an `Ω`-algebra `T` is the value of `f`, extended to `Ω`, at the image of the
universal point under `φ`. -/
theorem productMap_homEquiv_apply (φ : B →ₐ[K] Ω) (f : WeilRestriction K B C →ₐ[K] T) (c : C) :
    productMap ((IsScalarTower.toAlgHom K Ω T).comp φ) (AlgHom.id K T) (homEquiv K B C T f c) =
      AlgHom.liftEquiv K Ω _ T f
        (Algebra.TensorProduct.map φ (AlgHom.id K _) (universalPoint K B C c)) := by
  have h : (productMap ((IsScalarTower.toAlgHom K Ω T).comp φ) (AlgHom.id K T)).comp
        (lTensor B f) =
      ((AlgHom.liftEquiv K Ω _ T f).restrictScalars K).comp
        (Algebra.TensorProduct.map φ (AlgHom.id K _)) :=
    Algebra.TensorProduct.ext' fun b w ↦ by simp [Algebra.smul_def]
  rw [homEquiv_apply, AlgHom.comp_apply]
  exact DFunLike.congr_fun h _

end UniversalPoint

section Ext

variable {K B Ω C : Type*} [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B] [Field Ω] [Algebra K Ω] [Algebra.IsFiniteSplit Ω (Ω ⊗[K] B)]
  [CommRing C] [Algebra B C] {T : Type*} [CommRing T] [Algebra Ω T]

/-- **A map from the base change of a Weil restriction is determined by the conjugates of the
universal point.** Let `Ω` be a field that splits `B` over `K`. Two maps of `Ω`-algebras from
`Ω ⊗[K] WeilRestriction K B C` are equal if they agree at the images of the universal point under
all maps `φ : B →ₐ[K] Ω`. -/
theorem algHom_ext_of_map_universalPoint {f g : Ω ⊗[K] WeilRestriction K B C →ₐ[Ω] T}
    (h : ∀ (φ : B →ₐ[K] Ω) (c : C),
      f (Algebra.TensorProduct.map φ (AlgHom.id K _) (universalPoint K B C c)) =
        g (Algebra.TensorProduct.map φ (AlgHom.id K _) (universalPoint K B C c))) : f = g := by
  let _ : Algebra K T := Algebra.compHom T (algebraMap K Ω)
  have : IsScalarTower K Ω T := .of_algebraMap_eq' rfl
  refine (AlgHom.liftEquiv K Ω _ T).symm.injective <| (homEquiv K B C T).injective <|
    (algHomTensorProductEquivPi K Ω B C T).injective <| funext fun φ ↦ Subtype.ext <|
      RingHom.ext fun c ↦ ?_
  rw [algHomTensorProductEquivPi_apply, algHomTensorProductEquivPi_apply,
    productMap_homEquiv_apply, productMap_homEquiv_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, h]

end Ext

variable (K B Ω C : Type*) [Field K] [CommRing B] [Algebra K B]
  [Field Ω] [Algebra K Ω] [CommRing C] [Algebra B C]
variable {T T' : Type*} [CommRing T] [Algebra Ω T] [CommRing T'] [Algebra Ω T']
variable [Module.Finite K B] [Algebra.IsFiniteSplit Ω (Ω ⊗[K] B)]
variable [Algebra K T] [IsScalarTower K Ω T] [Algebra K T'] [IsScalarTower K Ω T']

private noncomputable def baseChangeSplittingHomEquiv :
    ((Ω ⊗[K] WeilRestriction K B C) →ₐ[Ω] T) ≃
      ((τ : B →ₐ[K] Ω) → Conjugate C τ →ₐ[Ω] T) :=
  (liftEquivRight K Ω (WeilRestriction K B C) T).symm.trans <|
    (homEquiv K B C T).trans <|
      (algHomTensorProductEquivPi K Ω B C T).trans <|
        Equiv.piCongrRight fun τ ↦ (conjugateHomEquiv C τ).symm

variable {K B Ω C}

private theorem baseChangeSplittingHomEquiv_apply
    (f : (Ω ⊗[K] WeilRestriction K B C) →ₐ[Ω] T) (τ : B →ₐ[K] Ω) (c : C) :
    baseChangeSplittingHomEquiv K B Ω C f τ (conjugateInclude C τ c) =
      Algebra.TensorProduct.productMap
        ((IsScalarTower.toAlgHom K Ω T).comp τ) (AlgHom.id K T)
        (homEquiv K B C T ((f.restrictScalars K).comp includeRight) c) := by
  simp only [baseChangeSplittingHomEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
    liftEquivRight_symm_apply, conjugateHomEquiv_symm_apply, algHomTensorProductEquivPi_apply]

private theorem baseChangeSplittingHomEquiv_comp (g : T →ₐ[Ω] T')
    (f : (Ω ⊗[K] WeilRestriction K B C) →ₐ[Ω] T) (τ : B →ₐ[K] Ω) :
    baseChangeSplittingHomEquiv K B Ω C (g.comp f) τ =
      g.comp (baseChangeSplittingHomEquiv K B Ω C f τ) := by
  apply Conjugate.algHom_ext
  apply RingHom.ext
  intro c
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply,
    baseChangeSplittingHomEquiv_apply]
  rw [AlgHom.restrictScalars_comp, AlgHom.comp_assoc, homEquiv_comp]
  let φ := (IsScalarTower.toAlgHom K Ω T').comp τ
  let ψ := (IsScalarTower.toAlgHom K Ω T).comp τ
  let gK := g.restrictScalars K
  have hφ : gK.comp ψ = φ := AlgHom.ext fun b ↦ g.commutes (τ b)
  exact AlgHom.congr_fun (AlgHom.productMap_comp_lTensor_of_comp_eq gK hφ)
    (homEquiv K B C T ((f.restrictScalars K).comp includeRight) c)

variable (K B Ω C)

/-- Over a splitting field of `B`, the base change of `Res_{B/K} C` is the tensor product
over `Ω` of the conjugates of `C` along the `K`-algebra maps `B →ₐ[K] Ω`. -/
noncomputable def baseChangeSplittingAlgEquiv :
    Ω ⊗[K] WeilRestriction K B C ≃ₐ[Ω] ⨂[Ω] τ : B →ₐ[K] Ω, Conjugate C τ := by
  classical
  letI := Fintype.ofFinite (B →ₐ[K] Ω)
  let T := ⨂[Ω] τ : B →ₐ[K] Ω, Conjugate C τ
  letI : Algebra K T := Algebra.compHom T (algebraMap K Ω)
  -- Use the scalar action from the composite algebra in the tower instance.
  letI : SMul K T := (inferInstance : Algebra K T).toSMul
  letI : IsScalarTower K Ω T := IsScalarTower.of_algebraMap_eq' rfl
  let forward := (baseChangeSplittingHomEquiv K B Ω C (T := T)).symm PiTensorProduct.singleAlgHom
  let parts := baseChangeSplittingHomEquiv K B Ω C (AlgHom.id Ω (Ω ⊗[K] WeilRestriction K B C))
  let backward := PiTensorProduct.productMap parts
  have hforward τ : baseChangeSplittingHomEquiv K B Ω C forward τ =
      PiTensorProduct.singleAlgHom τ :=
    congrFun (Equiv.apply_symm_apply (baseChangeSplittingHomEquiv K B Ω C) _) τ
  have hleft : backward.comp forward = AlgHom.id Ω _ := by
    apply (baseChangeSplittingHomEquiv K B Ω C).injective
    funext τ
    rw [baseChangeSplittingHomEquiv_comp, hforward, PiTensorProduct.productMap_comp_singleAlgHom]
  have hright : forward.comp backward = AlgHom.id Ω _ := by
    apply PiTensorProduct.algHom_ext
    intro τ
    rw [AlgHom.comp_assoc, PiTensorProduct.productMap_comp_singleAlgHom, AlgHom.id_comp]
    simpa only [parts, ← baseChangeSplittingHomEquiv_comp, AlgHom.comp_id] using hforward τ
  exact AlgEquiv.ofAlgHom forward backward hright hleft

variable {K B Ω C}

private theorem baseChangeSplittingAlgEquiv_symm_toAlgHom :
    letI := Fintype.ofFinite (B →ₐ[K] Ω)
    (baseChangeSplittingAlgEquiv K B Ω C).symm.toAlgHom =
      PiTensorProduct.productMap
        (baseChangeSplittingHomEquiv K B Ω C (AlgHom.id Ω (Ω ⊗[K] WeilRestriction K B C))) := by
  classical
  rfl

private theorem baseChangeSplittingAlgEquiv_symm_comp_singleAlgHom
    [DecidableEq (B →ₐ[K] Ω)] (τ : B →ₐ[K] Ω) :
    (baseChangeSplittingAlgEquiv K B Ω C).symm.toAlgHom.comp
        (PiTensorProduct.singleAlgHom τ) =
      baseChangeSplittingHomEquiv K B Ω C (AlgHom.id Ω (Ω ⊗[K] WeilRestriction K B C)) τ := by
  let := Fintype.ofFinite (B →ₐ[K] Ω)
  rw [baseChangeSplittingAlgEquiv_symm_toAlgHom,
    PiTensorProduct.productMap_comp_singleAlgHom]

/-- The inverse of the splitting sends the copy of `c` in the `τ`-factor to the
universal point at `c` evaluated along `τ` on the coefficient factor. -/
@[simp↓]
theorem baseChangeSplittingAlgEquiv_symm_singleAlgHom_conjugateInclude
    [DecidableEq (B →ₐ[K] Ω)] (τ : B →ₐ[K] Ω) (c : C) :
    (baseChangeSplittingAlgEquiv K B Ω C).symm
        (PiTensorProduct.singleAlgHom τ (conjugateInclude C τ c)) =
      Algebra.TensorProduct.productMap
        ((IsScalarTower.toAlgHom K Ω (Ω ⊗[K] WeilRestriction K B C)).comp τ)
        includeRight (universalPoint K B C c) := by
  rw [← AlgEquiv.toAlgHom_apply, ← AlgHom.comp_apply,
    baseChangeSplittingAlgEquiv_symm_comp_singleAlgHom,
    baseChangeSplittingHomEquiv_apply, homEquiv_apply]
  rw [AlgHom.comp_apply]
  let g := ((AlgHom.id Ω (Ω ⊗[K] WeilRestriction K B C)).restrictScalars K).comp
    (includeRight : WeilRestriction K B C →ₐ[K] Ω ⊗[K] WeilRestriction K B C)
  have hlTensor : (lTensor (S := B) B g).restrictScalars K = lTensor (S := K) B g := by
    apply Algebra.TensorProduct.ext'
    intro b r
    simp only [AlgHom.restrictScalars_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rw [← AlgHom.restrictScalars_apply K (lTensor (S := B) B g), hlTensor, ← AlgHom.comp_apply,
    AlgHom.productMap_comp_lTensor, AlgHom.id_comp]
  have hid :
      (AlgHom.id Ω (Ω ⊗[K] WeilRestriction K B C)).restrictScalars K = AlgHom.id K _ :=
    AlgHom.ext fun _ ↦ rfl
  simp only [g, hid, AlgHom.id_comp]

/-- The scalar action commutes with the complete inclusion of each conjugate factor,
using the semilinear equivalence between the factors at `τ` and `σ • τ`. -/
theorem map_comp_baseChangeSplittingAlgEquiv_symm_comp_singleAlgHom
    [DecidableEq (B →ₐ[K] Ω)] (σ : Ω ≃ₐ[K] Ω) (τ : B →ₐ[K] Ω) :
    (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id K (WeilRestriction K B C))).toRingHom.comp
        ((baseChangeSplittingAlgEquiv K B Ω C).symm.toRingHom.comp
          (PiTensorProduct.singleAlgHom τ).toRingHom) =
      ((baseChangeSplittingAlgEquiv K B Ω C).symm.toRingHom.comp
        (PiTensorProduct.singleAlgHom (σ • τ)).toRingHom).comp
          (conjugateMapRingEquiv C σ τ).toRingHom := by
  apply Conjugate.ringHom_ext C τ
  · intro ω
    simp [RingHom.comp_apply, conjugateMapRingEquiv_algebraMap]
  · intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
      AlgEquiv.coe_toRingEquiv, RingHom.coe_coe, conjugateMapRingEquiv_conjugateInclude,
      baseChangeSplittingAlgEquiv_symm_singleAlgHom_conjugateInclude]
    have hinclude : IsScalarTower.toAlgHom K Ω (Ω ⊗[K] WeilRestriction K B C) =
        (includeLeft : Ω →ₐ[K] Ω ⊗[K] WeilRestriction K B C) := by
      ext ω
      simp
    simpa only [hinclude, AlgEquiv.smul_algHom_def, AlgHom.comp_apply] using
      AlgHom.congr_fun (τ.map_comp_productMap_includeRight σ.toAlgHom)
        (universalPoint K B C c)

/-- Acting by `σ` on the scalar factor carries the included copy of `c` at `τ` to
its copy at `σ • τ`. -/
theorem map_baseChangeSplittingAlgEquiv_symm_singleAlgHom_conjugateInclude
    [DecidableEq (B →ₐ[K] Ω)] (σ : Ω ≃ₐ[K] Ω) (τ : B →ₐ[K] Ω) (c : C) :
    Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id K (WeilRestriction K B C))
        ((baseChangeSplittingAlgEquiv K B Ω C).symm
          (PiTensorProduct.singleAlgHom τ (conjugateInclude C τ c))) =
      (baseChangeSplittingAlgEquiv K B Ω C).symm
        (PiTensorProduct.singleAlgHom (σ • τ)
          (conjugateInclude C (σ • τ) c)) := by
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
    RingHom.coe_coe, conjugateMapRingEquiv_conjugateInclude] using
    RingHom.congr_fun (map_comp_baseChangeSplittingAlgEquiv_symm_comp_singleAlgHom σ τ)
      (conjugateInclude C τ c)

end TauCeti.Algebra.WeilRestriction
