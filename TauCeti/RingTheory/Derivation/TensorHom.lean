/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.RingTheory.Derivation.CyclicVector

/-!
# Tensor products, internal Hom and extensions of differential modules

Let `(R, f ↦ f′)` be a commutative differential ring, and let `(V, D)` and `(W, E)` be differential
modules over it (`TauCeti.IsDifferentialModuleMap`), so `D (f • v) = f′ • v + f • D v` and
likewise for `E`. This file builds the linear-algebra constructions on differential modules.

* The tensor product `V ⊗[R] W` carries `v ⊗ w ↦ D v ⊗ w + v ⊗ E w`
  (`TauCeti.IsDifferentialModuleMap.tensorMap`). This is well defined because `D` and `E` have
  the same derivative term: both `(f • v) ⊗ w` and `v ⊗ (f • w)` are sent to
  `f′ • (v ⊗ w) + f • (D v ⊗ w + v ⊗ E w)`.
* The internal Hom `V →ₗ[R] W` carries `φ ↦ E ∘ φ - φ ∘ D`
  (`TauCeti.IsDifferentialModuleMap.homMap`). The derivative terms of `E (φ (f • v))` and
  `φ (D (f • v))` cancel, so `E ∘ φ - φ ∘ D` is again `R`-linear. Its kernel, the horizontal
  elements of the internal Hom, consists of the linear maps commuting with the differentials
  (`TauCeti.IsDifferentialModuleMap.homMap_eq_zero_iff`): `H⁰(Hom(V, W))` is the group of
  morphisms of differential modules.
* The dual `Module.Dual R V` is the internal Hom into `(R, f ↦ f′)`, with
  `(D λ) v = (λ v)′ - λ (D v)` (`TauCeti.IsDifferentialModuleMap.dualDifferential`).
* For a differential algebra `B` over `R`, the base change `B ⊗[R] V` carries
  `b ⊗ v ↦ b′ ⊗ v + b ⊗ D v` (`TauCeti.IsDifferentialModuleMap.baseChangeMap`), a differential
  module over `B`. This is the tensor product with `(B, b ↦ b′)`, a differential module over `R`
  (`TauCeti.isDifferentialModuleMap_deriv`).

The canonical maps of linear algebra commute with these differentials: the unit, symmetry and
associativity isomorphisms of the tensor product, the contraction `V^∨ ⊗ V → R`, the map
`V^∨ ⊗ W → Hom(V, W)` and the evaluation `V → V^∨∨`. For `V` finite projective the last two are
isomorphisms (`dualTensorHomEquiv`, `Module.evalEquiv`), so `Hom(V, W) ≅ V^∨ ⊗ W` and
`V ≅ V^∨∨` as differential modules.

Finally, extensions. For `φ : V →ₗ[R] W`, the map `(w, v) ↦ (E w + φ v, D v)`
(`TauCeti.IsDifferentialModuleMap.extensionMap`) is a differential module structure on `W × V`
for which the inclusion of `W` and the projection to `V` commute with the differentials: an
extension of `(V, D)` by `(W, E)`, which for `φ = 0` is the direct sum. Every such structure on
`W × V` has this form for a unique `φ` (`TauCeti.IsDifferentialModuleMap.exists_eq_extensionMap`,
`TauCeti.IsDifferentialModuleMap.extensionMap_injective`). Two of them, for `φ` and `ψ`, are
equivalent as extensions, by an `R`-linear automorphism of `W × V` that commutes with the
differentials and induces the identity on `W` and on `V`, exactly when `φ - ψ` lies in the image of
the differential of `Hom(V, W)`
(`TauCeti.IsDifferentialModuleMap.exists_linearEquiv_extensionMap_iff`).
For `V` finite projective this is detected in `V^∨ ⊗ W`: `φ - ψ`, read there, lies in the image of
its differential
(`TauCeti.IsDifferentialModuleMap.exists_linearEquiv_extensionMap_iff_mem_range_tensorMap`). When
`V` is projective, every extension `0 → W → M → V → 0` of differential modules is identified with
one of these structures on `W × V` by an `R`-linear splitting compatible with the inclusion and the
projection (`TauCeti.IsDifferentialModuleMap.exists_linearEquiv_extensionMap`). Informally, these
results identify `Ext¹(V, W)` with `H¹(Hom(V, W))`, the cokernel of the differential of the
internal Hom, and for `V` finite projective with `H¹(V^∨ ⊗ W)`; this file defines neither `Ext¹`
nor `H¹` as objects. For instance, the unipotent module `R²` with `D e₁ = 0` and `D e₂ = a e₁` is
a split extension of `(R, f ↦ f′)` by itself exactly when `a` is a derivative
(`TauCeti.IsDifferentialModuleMap.exists_linearEquiv_extensionMap_mulLeft_iff`).

## Main definitions

* `TauCeti.IsDifferentialModuleMap.tensorMap`: the differential of `V ⊗[R] W`.
* `TauCeti.IsDifferentialModuleMap.homMap`: the differential of `V →ₗ[R] W`.
* `TauCeti.IsDifferentialModuleMap.dualDifferential`: the differential of `Module.Dual R V`.
* `TauCeti.IsDifferentialModuleMap.baseChangeMap`: the differential of `B ⊗[R] V`.
* `TauCeti.IsDifferentialModuleMap.extensionMap`: the extension of `(V, D)` by `(W, E)` with
  class `φ`.

## Main results

* `TauCeti.IsDifferentialModuleMap.tensor`, `TauCeti.IsDifferentialModuleMap.hom`,
  `TauCeti.IsDifferentialModuleMap.dual`, `TauCeti.IsDifferentialModuleMap.baseChange`,
  `TauCeti.IsDifferentialModuleMap.extension`: these are differential module structures.
* `TauCeti.IsDifferentialModuleMap.homMap_eq_zero_iff`: the horizontal elements of the internal
  Hom are the morphisms of differential modules.
* `TauCeti.IsDifferentialModuleMap.dualTensorHom_tensorMap`,
  `TauCeti.IsDifferentialModuleMap.dualDifferential_eval`: `V^∨ ⊗ W → Hom(V, W)` and `V → V^∨∨`
  commute with the differentials.
* `TauCeti.IsDifferentialModuleMap.exists_linearEquiv_extensionMap`: for `V` projective, every
  extension of `V` by `W` is isomorphic to an extension structure on `W × V`.
* `TauCeti.IsDifferentialModuleMap.exists_eq_extensionMap`,
  `TauCeti.IsDifferentialModuleMap.exists_linearEquiv_extensionMap_iff`,
  `TauCeti.IsDifferentialModuleMap.exists_linearEquiv_extensionMap_iff_mem_range_tensorMap`:
  extension structures on `W × V` have a class `φ : V →ₗ[R] W`, and two are equivalent exactly
  when their classes differ by an element of the image of the differential of `Hom(V, W)`, or of
  `V^∨ ⊗ W` when `V` is finite projective.
* `TauCeti.IsDifferentialModuleMap.exists_linearEquiv_extensionMap_mulLeft_iff`: the unipotent
  extension with class `a` splits exactly when `a` is a derivative.

## References

* K. S. Kedlaya, *Local monodromy of p-adic differential equations: an overview*, Int. J. Number
  Theory 1 (2005), Definition 4.1.10.
* K. S. Kedlaya, *p-adic Differential Equations*, Cambridge Studies in Advanced Mathematics 125,
  Cambridge University Press, 2010, Chapter 5.
-/

public section

open Module TensorProduct
open scoped Differential

namespace TauCeti

variable {R : Type*} [CommRing R] [Differential R]

/-- The derivation `b ↦ b′` of a differential algebra `B` over `R` makes `B` a differential
module over `R`. For `B = R` this is the trivial differential module of rank one. -/
theorem isDifferentialModuleMap_deriv {B : Type*} [CommRing B] [Differential B] [Algebra R B]
    [DifferentialAlgebra R B] :
    IsDifferentialModuleMap R ((Differential.deriv : Derivation ℤ B B) : B →+ B) where
  leibniz f b := by
    simp [Algebra.smul_def, Derivation.leibniz, deriv_algebraMap, mul_comm]

namespace IsDifferentialModuleMap

variable {V W X : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup X] [Module R X] {D : V →+ V} {E : W →+ W} {F : X →+ X}

/-! ### The tensor product -/

section Tensor

variable (hD : IsDifferentialModuleMap R D) (hE : IsDifferentialModuleMap R E)

/-- The differential `v ⊗ w ↦ D v ⊗ w + v ⊗ E w` of the tensor product of two differential
modules. -/
def tensorMap : V ⊗[R] W →+ V ⊗[R] W :=
  liftAddHom
    (AddMonoidHom.mk' (fun v ↦ (TensorProduct.mk R V W (D v)).toAddMonoidHom +
        (TensorProduct.mk R V W v).toAddMonoidHom.comp E) fun v v' ↦ by
      ext w
      simp only [map_add, AddMonoidHom.add_apply, LinearMap.toAddMonoidHom_coe,
        AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.add_apply, mk_apply]
      abel)
    fun f v w ↦ by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, LinearMap.toAddMonoidHom_coe,
        AddMonoidHom.coe_comp, Function.comp_apply, mk_apply, hD.leibniz, hE.leibniz, add_tmul,
        tmul_add, smul_tmul]
      abel

@[simp]
theorem tensorMap_tmul (v : V) (w : W) : hD.tensorMap hE (v ⊗ₜ w) = D v ⊗ₜ w + v ⊗ₜ E w :=
  (rfl)

/-- The tensor product of two differential modules is a differential module. -/
protected theorem tensor : IsDifferentialModuleMap R (hD.tensorMap hE) where
  leibniz f x := by
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
      simp only [smul_tmul', tensorMap_tmul, hD.leibniz, add_tmul, smul_add]
      abel
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]; abel

/-- The unit isomorphism `R ⊗ V ≃ V` commutes with the differentials. -/
theorem lid_tensorMap (x : R ⊗[R] V) :
    TensorProduct.lid R V (isDifferentialModuleMap_deriv.tensorMap hD x) =
      D (TensorProduct.lid R V x) := by
  induction x using TensorProduct.inductionOn with
  | tmul f v => simp [hD.leibniz]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The symmetry `V ⊗ W ≃ W ⊗ V` commutes with the differentials. -/
theorem comm_tensorMap (x : V ⊗[R] W) :
    TensorProduct.comm R V W (hD.tensorMap hE x) =
      hE.tensorMap hD (TensorProduct.comm R V W x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v w => simp [add_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The associativity isomorphism `(V ⊗ W) ⊗ X ≃ V ⊗ (W ⊗ X)` commutes with the
differentials. -/
theorem assoc_tensorMap (hF : IsDifferentialModuleMap R F) (x : (V ⊗[R] W) ⊗[R] X) :
    TensorProduct.assoc R V W X ((hD.tensor hE).tensorMap hF x) =
      hD.tensorMap (hE.tensor hF) (TensorProduct.assoc R V W X x) := by
  induction x using TensorProduct.inductionOn with
  | tmul y z =>
    induction y using TensorProduct.inductionOn with
    | tmul v w => simp [add_tmul, tmul_add, add_assoc]
    | add y y' hy hy' => simp only [add_tmul, map_add, hy, hy']
  | add x y hx hy => simp only [map_add, hx, hy]

end Tensor

/-! ### The internal Hom and the dual -/

section Hom

variable (hD : IsDifferentialModuleMap R D) (hE : IsDifferentialModuleMap R E)

/-- The differential `φ ↦ E ∘ φ - φ ∘ D` of the internal Hom of two differential modules. -/
def homMap : (V →ₗ[R] W) →+ (V →ₗ[R] W) where
  toFun φ :=
    { toFun v := E (φ v) - φ (D v)
      map_add' v v' := by simp only [map_add]; abel
      map_smul' f v := by
        simp only [map_smul, hE.leibniz, hD.leibniz, map_add, RingHom.id_apply]
        rw [smul_sub]
        abel }
  map_zero' := by
    ext
    simp
  map_add' φ ψ := by
    ext
    simp only [LinearMap.add_apply, map_add, LinearMap.coe_mk, AddHom.coe_mk]
    abel

@[simp]
theorem homMap_apply (φ : V →ₗ[R] W) (v : V) : hD.homMap hE φ v = E (φ v) - φ (D v) :=
  (rfl)

/-- The internal Hom of two differential modules is a differential module. -/
protected theorem hom : IsDifferentialModuleMap R (hD.homMap hE) where
  leibniz f φ := by
    ext v
    simp [hE.leibniz, smul_sub, add_sub_assoc]

/-- **The horizontal elements of the internal Hom are the morphisms of differential modules**:
`φ` is killed by the differential of `Hom(V, W)` exactly when it commutes with `D` and `E`. -/
theorem homMap_eq_zero_iff {φ : V →ₗ[R] W} : hD.homMap hE φ = 0 ↔ ∀ v, E (φ v) = φ (D v) := by
  simp [LinearMap.ext_iff, sub_eq_zero]

/-- The differential `λ ↦ (v ↦ (λ v)′ - λ (D v))` of the dual of a differential module. -/
def dualDifferential : Dual R V →+ Dual R V :=
  hD.homMap isDifferentialModuleMap_deriv

@[simp]
theorem dualDifferential_apply (l : Dual R V) (v : V) :
    hD.dualDifferential l v = (l v)′ - l (D v) :=
  (rfl)

/-- The dual of a differential module is a differential module. -/
protected theorem dual : IsDifferentialModuleMap R hD.dualDifferential :=
  hD.hom isDifferentialModuleMap_deriv

/-- The contraction `V^∨ ⊗ V → R` commutes with the differentials: `(λ v)′ = (D λ) v + λ (D v)`. -/
theorem contractLeft_tensorMap (x : Dual R V ⊗[R] V) :
    contractLeft R V (hD.dual.tensorMap hD x) = (contractLeft R V x)′ := by
  induction x using TensorProduct.inductionOn with
  | tmul l v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The map `V^∨ ⊗ W → Hom(V, W)`, `λ ⊗ w ↦ (v ↦ λ v • w)`, commutes with the differentials. It
is an isomorphism when `V` is finite projective (`dualTensorHomEquiv`). -/
theorem dualTensorHom_tensorMap (x : Dual R V ⊗[R] W) :
    dualTensorHom R V W (hD.dual.tensorMap hE x) = hD.homMap hE (dualTensorHom R V W x) := by
  induction x using TensorProduct.inductionOn with
  | tmul l w =>
    ext v
    simp [hE.leibniz, sub_smul]
    abel
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The evaluation map `V → V^∨∨` commutes with the differentials. It is an isomorphism when `V`
is finite projective (`Module.evalEquiv`). -/
theorem dualDifferential_eval (v : V) :
    hD.dual.dualDifferential (Dual.eval R V v) = Dual.eval R V (D v) := by
  ext l
  simp

end Hom

/-! ### Base change -/

section BaseChange

variable (B : Type*) [CommRing B] [Differential B] [Algebra R B] [DifferentialAlgebra R B]
  (hD : IsDifferentialModuleMap R D)

/-- The differential `b ⊗ v ↦ b′ ⊗ v + b ⊗ D v` of the base change `B ⊗[R] V` of a differential
module along a differential algebra `B` over `R`. -/
def baseChangeMap : B ⊗[R] V →+ B ⊗[R] V :=
  isDifferentialModuleMap_deriv.tensorMap hD

@[simp]
theorem baseChangeMap_tmul (b : B) (v : V) :
    hD.baseChangeMap B (b ⊗ₜ v) = b′ ⊗ₜ v + b ⊗ₜ D v :=
  (rfl)

/-- The base change of a differential module along a differential algebra `B` is a differential
module over `B`. -/
protected theorem baseChange : IsDifferentialModuleMap B (hD.baseChangeMap B) where
  leibniz c x := by
    induction x using TensorProduct.inductionOn with
    | tmul b v =>
      simp only [smul_tmul', smul_eq_mul, baseChangeMap_tmul, Derivation.leibniz, add_tmul,
        smul_add]
      rw [mul_comm b c′]
      abel
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]; abel

/-- The map `v ↦ 1 ⊗ v` into the base change commutes with the differentials. -/
theorem baseChangeMap_one_tmul (v : V) :
    hD.baseChangeMap B ((1 : B) ⊗ₜ v) = (1 : B) ⊗ₜ D v := by
  simp

end BaseChange

/-! ### Extensions -/

section Extension

omit [Differential R] in
variable (D E) in
/-- The differential `(w, v) ↦ (E w + φ v, D v)` on `W × V`: the extension of `(V, D)` by
`(W, E)` with extension class `φ : V →ₗ[R] W`. -/
def extensionMap (φ : V →ₗ[R] W) : W × V →+ W × V :=
  (E.comp (AddMonoidHom.fst W V) + φ.toAddMonoidHom.comp (AddMonoidHom.snd W V)).prod
    (D.comp (AddMonoidHom.snd W V))

omit [Differential R] in
@[simp]
theorem extensionMap_apply (φ : V →ₗ[R] W) (x : W × V) :
    extensionMap D E φ x = (E x.1 + φ x.2, D x.2) :=
  (rfl)

/-- The extension with class `φ` is a differential module. -/
protected theorem extension (hD : IsDifferentialModuleMap R D) (hE : IsDifferentialModuleMap R E)
    (φ : V →ₗ[R] W) : IsDifferentialModuleMap R (extensionMap D E φ) where
  leibniz f x := by
    ext <;> simp [hD.leibniz, hE.leibniz, add_assoc]

omit [Differential R] in
/-- The extension class is determined by the extension. -/
theorem extensionMap_injective : Function.Injective (extensionMap (R := R) D E) := by
  intro φ ψ h
  ext v
  simpa using congr_arg Prod.fst (DFunLike.congr_fun h (0, v))

/-- **Every extension of `V` by `W` on `W × V` has an extension class.** A differential module
structure `G` on `W × V` for which the inclusion of `W` and the projection to `V` commute with the
differentials is `TauCeti.IsDifferentialModuleMap.extensionMap D E φ` for some `φ`, namely
`v ↦ (G (0, v)).1`. -/
theorem exists_eq_extensionMap {G : W × V →+ W × V} (hG : IsDifferentialModuleMap R G)
    (hinl : ∀ w, G (w, 0) = (E w, 0)) (hsnd : ∀ x, (G x).2 = D x.2) :
    ∃ φ : V →ₗ[R] W, G = extensionMap D E φ := by
  refine ⟨{ toFun v := (G (0, v)).1, map_add' v v' := ?_, map_smul' f v := ?_ }, ?_⟩
  · rw [← Prod.fst_add, ← map_add, Prod.mk_add_mk, add_zero]
  · have := hG.leibniz f (0, v)
    rw [Prod.smul_mk, smul_zero] at this
    simp [this]
  · ext x
    · rw [← Prod.fst_add_snd x, map_add, hinl]
      simp
    · simp [hsnd]

/-- **Every extension with projective quotient lives on `W × V`.** Let `(M, G)` be a differential
module and `0 → W → M → V → 0` an exact sequence of `R`-modules whose maps `i` and `p` commute
with the differentials. If `V` is projective, an `R`-linear splitting identifies `M` with `W × V`,
compatibly with `i` and `p`, carrying `G` to `TauCeti.IsDifferentialModuleMap.extensionMap D E φ`
for some class `φ`. -/
theorem exists_linearEquiv_extensionMap [Module.Projective R V] {M : Type*} [AddCommGroup M]
    [Module R M] {G : M →+ M} (hG : IsDifferentialModuleMap R G) {i : W →ₗ[R] M}
    {p : M →ₗ[R] V} (hi : Function.Injective i) (hp : Function.Surjective p)
    (hip : Function.Exact i p) (hGi : ∀ w, G (i w) = i (E w)) (hGp : ∀ m, p (G m) = D (p m)) :
    ∃ (φ : V →ₗ[R] W) (e : (W × V) ≃ₗ[R] M), (∀ w, e (w, 0) = i w) ∧ (∀ x, p (e x) = x.2) ∧
      ∀ x, e (extensionMap D E φ x) = G (e x) := by
  obtain ⟨e, hie, hpe⟩ := hip.exists_linearEquiv_prod_of_projective hi hp
  have hi' (w : W) : e.symm (w, 0) = i w := by rw [hie]; rfl
  have hp' (m : M) : (e m).2 = p m := by rw [hpe]; rfl
  -- Transport `G` to `W × V` along `e`.
  let G' : W × V →+ W × V :=
    e.toLinearMap.toAddMonoidHom.comp (G.comp e.symm.toLinearMap.toAddMonoidHom)
  have hG'_apply (x : W × V) : G' x = e (G (e.symm x)) := rfl
  have hG' : IsDifferentialModuleMap R G' :=
    ⟨fun f x ↦ by
      simp only [hG'_apply, map_smul, hG.leibniz, map_add, LinearEquiv.apply_symm_apply]⟩
  obtain ⟨φ, hφ⟩ := exists_eq_extensionMap hG'
    (fun w ↦ by rw [hG'_apply, hi', hGi, ← hi', LinearEquiv.apply_symm_apply])
    (fun x ↦ by rw [hG'_apply, hp', hGp, ← hp', LinearEquiv.apply_symm_apply])
  refine ⟨φ, e.symm, hi', fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← hp', LinearEquiv.apply_symm_apply]
  · rw [← hφ, hG'_apply, LinearEquiv.symm_apply_apply]

/-- **Equivalent extensions on `W × V` differ by a coboundary of `Hom(V, W)`.** The extensions of
`V` by `W` on `W × V` with classes `φ` and `ψ` are equivalent, by an `R`-linear automorphism of
`W × V` that commutes with the differentials and induces the identity on `W` and on `V`, exactly
when `φ - ψ` lies in the image of the differential of `Hom(V, W)`. -/
theorem exists_linearEquiv_extensionMap_iff (hD : IsDifferentialModuleMap R D)
    (hE : IsDifferentialModuleMap R E) (φ ψ : V →ₗ[R] W) :
    (∃ T : (W × V) ≃ₗ[R] (W × V), (∀ w, T (w, 0) = (w, 0)) ∧ (∀ x, (T x).2 = x.2) ∧
        ∀ x, extensionMap D E ψ (T x) = T (extensionMap D E φ x)) ↔
      φ - ψ ∈ Set.range (hD.homMap hE) := by
  constructor
  · rintro ⟨T, hinl, hsnd, hT⟩
    -- `T` is the shear `(w, v) ↦ (w + χ v, v)` for `χ v = (T (0, v)).1`.
    have hT' (w : W) (v : V) : T (w, v) = (w + (T (0, v)).1, v) := by
      rw [show ((w, v) : W × V) = (w, 0) + (0, v) by simp, map_add, hinl]
      ext <;> simp [hsnd]
    refine ⟨(LinearMap.fst R W V).comp (T.toLinearMap.comp (LinearMap.inr R W V)), ?_⟩
    ext v
    have h := congr_arg Prod.fst (hT (0, v))
    simp only [extensionMap_apply, map_zero, zero_add, hsnd, hT' (φ v) (D v)] at h
    simp only [homMap_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_inr,
      LinearMap.coe_fst, LinearEquiv.coe_toLinearMap, LinearMap.sub_apply,
      sub_eq_sub_iff_add_eq_add]
    exact h
  · rintro ⟨χ, hχ⟩
    -- The shear `(w, v) ↦ (w + χ v, v)`, with inverse `(w, v) ↦ (w - χ v, v)`.
    let S : W × V →ₗ[R] W × V := LinearMap.inl R W V ∘ₗ χ ∘ₗ LinearMap.snd R W V
    have hS (x : W × V) : S x = (χ x.2, 0) := rfl
    refine ⟨LinearEquiv.ofLinearMap (LinearMap.id + S) (LinearMap.id - S) (by ext <;> simp [hS])
      (by ext <;> simp [hS]), by simp [hS], by simp [hS], fun x ↦ ?_⟩
    have := LinearMap.congr_fun hχ x.2
    simp only [homMap_apply, LinearMap.sub_apply, sub_eq_sub_iff_add_eq_add] at this
    ext
    · simp only [LinearEquiv.coe_ofLinearMap, extensionMap_apply, LinearMap.add_apply,
        LinearMap.id_coe, id_eq, hS, Prod.fst_add, map_add, map_zero, add_zero]
      rw [add_assoc, add_comm (ψ x.2), this, add_assoc]
    · simp [hS]

/-- **Equivalence of extensions on `W × V` is detected in `V^∨ ⊗ W`.** For `V` finite projective,
the extensions of `V` by `W` on `W × V` with classes `φ` and `ψ` are equivalent exactly when
`φ - ψ`, read in `V^∨ ⊗ W` through `dualTensorHomEquiv`, lies in the image of the differential of
`V^∨ ⊗ W`. Together with `TauCeti.IsDifferentialModuleMap.exists_linearEquiv_extensionMap`, this
is the informal identification `Ext¹(V, W) = H¹(V^∨ ⊗ W)`. -/
theorem exists_linearEquiv_extensionMap_iff_mem_range_tensorMap [Module.Finite R V]
    [Module.Projective R V] (hD : IsDifferentialModuleMap R D) (hE : IsDifferentialModuleMap R E)
    (φ ψ : V →ₗ[R] W) :
    (∃ T : (W × V) ≃ₗ[R] (W × V), (∀ w, T (w, 0) = (w, 0)) ∧ (∀ x, (T x).2 = x.2) ∧
        ∀ x, extensionMap D E ψ (T x) = T (extensionMap D E φ x)) ↔
      (dualTensorHomEquiv R V W).symm (φ - ψ) ∈ Set.range (hD.dual.tensorMap hE) := by
  have key (y : Dual R V ⊗[R] W) : dualTensorHomEquiv R V W y = dualTensorHom R V W y := by
    rw [← toLinearMap_dualTensorHomEquiv, LinearEquiv.coe_toLinearMap]
  rw [exists_linearEquiv_extensionMap_iff hD hE]
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨(dualTensorHomEquiv R V W).symm χ, (dualTensorHomEquiv R V W).injective ?_⟩
    rw [key, dualTensorHom_tensorMap, ← key, LinearEquiv.apply_symm_apply, ← hχ,
      LinearEquiv.apply_symm_apply]
  · rintro ⟨y, hy⟩
    refine ⟨dualTensorHom R V W y, ?_⟩
    rw [← dualTensorHom_tensorMap, hy, ← key, LinearEquiv.apply_symm_apply]

/-- On the trivial differential module `(R, f ↦ f′)`, the differential of `Hom(R, R)` sends
multiplication by `c` to multiplication by `c′`. -/
theorem homMap_deriv_mulLeft (c : R) :
    isDifferentialModuleMap_deriv.homMap isDifferentialModuleMap_deriv (LinearMap.mulLeft R c) =
      LinearMap.mulLeft R c′ := by
  ext
  simp

/-- **Unipotent extensions of rank two.** The extension of the trivial differential module
`(R, f ↦ f′)` by itself with class `a`, the module `R²` with `D e₁ = 0` and `D e₂ = a e₁` in the
basis `e₁ = (1, 0)`, `e₂ = (0, 1)`, splits, that is, is equivalent to the extension with class
`0`, exactly when `a` is a derivative. -/
theorem exists_linearEquiv_extensionMap_mulLeft_iff (a : R) :
    (∃ T : (R × R) ≃ₗ[R] (R × R), (∀ f, T (f, 0) = (f, 0)) ∧ (∀ x, (T x).2 = x.2) ∧
        ∀ x, extensionMap (R := R) (Differential.deriv : Derivation ℤ R R)
            (Differential.deriv : Derivation ℤ R R) 0 (T x) =
          T (extensionMap (Differential.deriv : Derivation ℤ R R)
            (Differential.deriv : Derivation ℤ R R) (LinearMap.mulLeft R a) x)) ↔
      ∃ c : R, c′ = a := by
  rw [exists_linearEquiv_extensionMap_iff isDifferentialModuleMap_deriv
    isDifferentialModuleMap_deriv, sub_zero]
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨χ 1, ?_⟩
    simpa using LinearMap.congr_fun hχ 1
  · rintro ⟨c, rfl⟩
    exact ⟨LinearMap.mulLeft R c, homMap_deriv_mulLeft c⟩

end Extension

end IsDifferentialModuleMap

end TauCeti
