/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.GroupAction.AlgHom

import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import TauCeti.Algebra.Algebra.Subalgebra.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.TensorProduct.LiftEquiv

/-!
# Maps between tensor products of algebras

The base change `Algebra.TensorProduct.map (AlgHom.id R S) f : S ⊗[R] B → S ⊗[R] C` of an
algebra map `f : B →ₐ[R] C` agrees with `LinearMap.lTensor S` applied to the underlying
linear map of `f`, and similarly on the right with `LinearMap.rTensor S`. This lets results
about base change of linear maps, such as flatness preserving injectivity and exactness, be
applied to base change of algebra maps.

For an `S`-algebra `B` over `R` which need not be commutative, the multiplication maps
`S ⊗[R] B → B` and `B ⊗[R] S → B` are `S`-algebra maps, because `S` acts through its central
image in `B`. Mathlib's `Algebra.TensorProduct.lmul''` and `Algebra.TensorProduct.productMap`
require a commutative target.

For commutative `R`-algebras `A` and `B`, the tensor product `A ⊗[R] B` is the pushout of
`A ← R → B` in commutative semirings. Mathlib's `Algebra.TensorProduct.productMap` expresses this
universal property for algebra homomorphisms into an `R`-algebra, and
`Algebra.TensorProduct.ringHom_ext` is its uniqueness half for ring homomorphisms.
`Algebra.TensorProduct.liftRingHomOfCommute` is the existence half for ring homomorphisms: ring
homomorphisms `x : A →+* T` and `y : B →+* T` which agree on `R` and have commuting images
induce `a ⊗ b ↦ x a * y b`, for any semirings `A`, `B` and `T`, with no `R`-algebra structure
on `T` involved; `Algebra.TensorProduct.liftRingHom` is its case of a commutative `T`. This is
the form needed when `T` already carries an `R`-algebra structure which `x` and `y` do not
respect, for instance when `T` is itself a tensor product over `R` and `x` twists the first
factor by a ring automorphism.

Mathlib's `LinearMap.tensorProduct` and `LinearMap.tensorProductEnd` send `a ⊗ f` to `a` times the
base change of `f`, but their generated computation lemmas unfold to `TensorProduct.liftAux`; this
file records their values on pure tensors as `simp` lemmas of higher priority than the generated
ones, so the public `LinearMap.baseChange` API applies.

## Main declarations

* `Subalgebra.toSubmodule_baseChange`: the underlying submodule of `C.baseChange T` is
  `(Subalgebra.toSubmodule C).baseChange T`.
* `Subalgebra.toSubmodule_comap_includeRight`: the underlying submodule of the inverse image of a
  subalgebra under `s ↦ 1 ⊗ s`.
* `Subalgebra.baseChange_bot`: the base change of the bottom subalgebra is the bottom subalgebra.
* `Subalgebra.baseChange_adjoin`: base change commutes with `Algebra.adjoin`.
* `AlgHom.lTensor_toLinearMap_apply`: `f.toLinearMap.lTensor S` is
  `Algebra.TensorProduct.map (AlgHom.id R S) f`.
* `AlgHom.rTensor_toLinearMap_apply`: `f.toLinearMap.rTensor S` is
  `Algebra.TensorProduct.map f (AlgHom.id R S)`.
* `Subalgebra.rTensor_val_apply`: for a subalgebra `A` of `S`, extension of scalars from `A` to `S`
  is a homomorphism of `A`-algebras.
* `AlgHom.coe_range_map_id_eq_range_rTensor`: the range of `Algebra.TensorProduct.map f
  (AlgHom.id R S)` is the range of `f.toLinearMap.rTensor S`.
* `Algebra.TensorProduct.rTensor_comp`, `Subalgebra.rTensor_val_comp_rTensor_inclusion`:
  composition of right tensor-product maps and its specialization to coefficient inclusions.
* `Ideal.map_rTensor_map_rTensor`, `Ideal.map_rTensor_inclusion_map_rTensor_inclusion`:
  extension of an ideal along successive coefficient tensor maps equals extension along the
  composite.
* `AlgHom.lTensor_rTensor_comm`: scalar extension of an algebra map commutes with changing the
  coefficient algebra.
* `Algebra.TensorProduct.lift_comp_assoc_comp_rTensor`: for `c : A →ₐ[R] B ⊗[R] C`, evaluation
  on `B ⊗ (C ⊗ D)` at `p`, `g` and `h` after `c ⊗ D` and the associator is evaluation
  at the point `(p, g) ∘ c` of `A` and at `h`.
* `AlgHom.productMap_comp_map`: precomposition of a product map with a tensor product of maps.
* `AlgHom.productMap_comp_lTensor`: precomposition of a product map along its second factor.
* `AlgHom.productMap_comp_lTensor_of_comp_eq`: naturality of a product map under a compatible
  map of coefficient algebras.
* `AlgHom.productMap_comp_lTensor_algEquiv`: precomposition on the scalar factor by an
  automorphism transports the other factor by the inverse automorphism.
* `AlgHom.map_comp_productMap_includeRight`: changing the coefficient algebra of a product map
  postcomposes its first factor and preserves the canonical inclusion of the second factor.
* `AlgHom.apply_one_tmul_algebraMap`: an algebra map out of `K ⊗[R] S` sends
  `1 ⊗ₜ algebraMap A S a` to the image of `a` in `L` through `A → K → L`.
* `LinearMap.tensorProduct_tmul`, `LinearMap.tensorProductEnd_tmul`: the extension of linear maps
  and of endomorphisms sends `a ⊗ f` to `a • f.baseChange A`.
* `Algebra.TensorProduct.mulLeft`, `Algebra.TensorProduct.mulRight`: the
  multiplication maps `s ⊗ b ↦ s • b` and `b ⊗ t ↦ b * t`.
* `Algebra.TensorProduct.liftRingHomOfCommute x y h hxy`: the ring homomorphism
  `a ⊗ b ↦ x a * y b` for ring homomorphisms with commuting images, and
  `Algebra.TensorProduct.liftRingHom x y h` for a commutative target.
* `Algebra.TensorProduct.productMap_eq_lift`: the product map is the tensor lift.
* `Algebra.TensorProduct.congr_pow`: the powers of a tensor product of automorphisms.
* `Algebra.TensorProduct.map_productMap_eq_zero_of_comp_eq`: if `p : T → U` equalizes
  `f, g : S → T`, then `p` kills `productMap f g e` (`s ⊗ t ↦ f s * g t`) for every `e` in the
  kernel of multiplication `S ⊗[R] S → S`.
* `Algebra.TensorProduct.productMap_mem_of_comp_eq`: if `f, g` agree modulo an ideal `J` of `T`,
  then `productMap f g e ∈ J` for every such `e`.
* `AlgHom.productMap_comp_includeLeft_includeRight`: an algebra map `g` out of `H₁ ⊗[R] H₂` is
  the `productMap` of its restrictions along the two canonical inclusions; `H₁` and `H₂` need not
  be commutative.
* `Algebra.TensorProduct.mulLeft_map`, `Algebra.TensorProduct.mulLeft_map_includeRight`:
  naturality of tensor multiplication and cancellation of an inserted middle factor `1`.
* `Algebra.TensorProduct.mulLeftAlgebra`: the algebra structure over `S ⊗[R] B` of a commutative
  `S`-algebra `B`, given by `Algebra.TensorProduct.mulLeft`.
* `Algebra.TensorProduct.map_rTensor_eq_rTensor_lTensor`: `g ⊗ φ` after `f ⊗ id` is
  `(g ∘ f) ⊗ id` after `id ⊗ φ`, for algebra maps `g, φ` and a linear map `f`.
* `Algebra.TensorProduct.map_baseChange_apply`: `φ ⊗ id` after the base change of a linear map
  `L` is the base change of `L` after `φ ⊗ id`.
* `Algebra.TensorProduct.map_assoc_tmul_one`: applying `f : B ⊗[R] C → D` after
  reassociating `y ⊗ 1` is the base change of `b ↦ f (b ⊗ 1)`. For `f` the identity,
  `TensorProduct.assoc_symm_map_id_includeLeft` says that the base change of `b ↦ b ⊗ 1` is
  `y ↦ y ⊗ 1`.
* `Algebra.TensorProduct.assoc_comp_includeLeft_comp_includeLeft`,
  `Algebra.TensorProduct.assoc_comp_includeLeft_comp_includeRight`,
  `Algebra.TensorProduct.assoc_comp_includeRight`: the associator restricted to each of the three
  tensor factors.
* `Algebra.TensorProduct.map_comm_comp_map_includeLeft`,
  `Algebra.TensorProduct.map_comm_comp_map_includeRight`: the flip of the first two factors
  after `includeLeft ⊗ id` or `includeRight ⊗ id`.
* `AlgHom.map_map_comp_assoc_comp_map`: naturality of reassociation after mapping
  the first factor into a tensor product.
* `Algebra.TensorProduct.map_comp_map_of_comp_eq_left`,
  `Algebra.TensorProduct.map_comp_map_of_comp_eq_right`: `g ⊗ id` and `id ⊗ g` commute with
  tensor maps when `g` commutes with their factors.
* `Algebra.TensorProduct.mapRingHom_id_eq_map`, `Algebra.TensorProduct.mapRingHom_id_surjective`,
  `Algebra.TensorProduct.ker_mapRingHom_id`: over the identity of the base, `mapRingHom` is
  `Algebra.TensorProduct.map`; for surjective maps it is surjective, and its kernel is generated
  by the two kernels.
* `Algebra.TensorProduct.coe_rid`: the right unitor `A ⊗[R] R ≃ₐ[S] A` is, as a function, the
  linear right unitor over `R`, whatever the scalars `S`.
* `Algebra.TensorProduct.map_aeval_eq_aeval_map`: base change `ψ ⊗ id` along an algebra map
  `ψ : P → T` carries polynomial evaluation over `P` to evaluation of the mapped polynomial.
* `AlgHom.sectionBaseChange`: the base change `T ⊗[A] B →ₐ[T] T` of an `A`-algebra map
  `s : B →ₐ[A] A`, that is, the pullback to `Spec T` of the section of `Spec B → Spec A` given by
  `s`, with its value `AlgHom.sectionBaseChange_sum_tmul` on sums of pure tensors, its
  naturality `AlgHom.sectionBaseChange_rTensor` in `T`, and its transitivity
  `AlgHom.sectionBaseChange_sectionBaseChange` along `A → A' → T`.
* `AlgHom.semilinearTwist y σ φ hφ`: the twist `(σ⁻¹ ⊗ T) ∘ y ∘ φ` of an algebra map
  `y : D →ₐ[C] C ⊗[A] T` by a ring homomorphism `φ` semilinear over an automorphism `σ` of `C`.
* `AlgHom.baseChangeRingHom f`: the ring homomorphism `a ↦ f (1 ⊗ a)` from `A` to `B` underlying
  `f : S ⊗[R] A →ₐ[S] B`, with `s • f.baseChangeRingHom a = f (s ⊗ a)`
  (`AlgHom.smul_baseChangeRingHom`).
* `AlgEquiv.ofCommRight e he`: swaps the tensor factors of `e : T ⊗[A] B ≃ₐ[T] S` sending
  `1 ⊗ b` to `algebraMap B S b`, producing a `B`-algebra equivalence `B ⊗[A] T ≃ₐ[B] S`.
* `AlgEquiv.ofCommRight_comp_lTensor`: compatibility of `AlgEquiv.ofCommRight` with
  towers `A → B → C` via `Algebra.TensorProduct.cancelBaseChange`.

The unit isomorphism `R ⊗[R] L ≃ L` is natural in `L`
(`Algebra.TensorProduct.lid_comp_map_id`).
-/

public section

open TensorProduct

/-- Right tensor-product maps preserve composition of algebra homomorphisms. -/
theorem Algebra.TensorProduct.rTensor_comp {R S S' A C D : Type*}
    [CommSemiring R] [CommSemiring S'] [Semiring S] [Semiring A] [Semiring C] [Semiring D]
    [Algebra R S] [Algebra R A] [Algebra R C] [Algebra R D]
    [Algebra R S'] [Algebra S' A] [Algebra S' C] [Algebra S' D]
    [IsScalarTower R S' A] [IsScalarTower R S' C] [IsScalarTower R S' D]
    (g : C →ₐ[S'] D) (f : A →ₐ[S'] C) :
    Algebra.TensorProduct.rTensor (R := R) S (g.comp f) =
      (Algebra.TensorProduct.rTensor (R := R) S g).comp
        (Algebra.TensorProduct.rTensor (R := R) S f) := by
  simpa only [AlgHom.comp_id] using
    (Algebra.TensorProduct.map_comp g f (AlgHom.id R S) (AlgHom.id R S))

namespace Subalgebra

variable {R B S : Type*} [CommSemiring R] [CommSemiring B] [CommSemiring S] [Algebra R B]
  [Algebra R S]

/-- Tensoring the inclusion into a larger coefficient subalgebra and then its value map
is the tensor of the original coefficient map. -/
@[simp]
theorem rTensor_val_comp_rTensor_inclusion {A C : Subalgebra R B} (h : A ≤ C) :
    (Algebra.TensorProduct.rTensor (R := R) S C.val).comp
      (Algebra.TensorProduct.rTensor (R := R) S (Subalgebra.inclusion h)) =
      Algebra.TensorProduct.rTensor (R := R) S A.val := by
  rw [← Algebra.TensorProduct.rTensor_comp, Subalgebra.val_comp_inclusion]

end Subalgebra

namespace Ideal

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- Extending an ideal along two tensor-product algebra maps is extension along their
composite. -/
theorem map_rTensor_map_rTensor {A C D : Type*} [CommSemiring A] [CommSemiring C] [CommSemiring D]
    [Algebra R A] [Algebra R C] [Algebra R D] (f : A →ₐ[R] C) (g : C →ₐ[R] D)
    (J : Ideal (A ⊗[R] S)) :
    (J.map (Algebra.TensorProduct.rTensor S f).toRingHom).map
      (Algebra.TensorProduct.rTensor S g).toRingHom =
      J.map (Algebra.TensorProduct.rTensor S (g.comp f)).toRingHom := by
  simp only [Ideal.map_map, AlgHom.toRingHom_eq_coe]
  rw [← AlgHom.comp_toRingHom, ← Algebra.TensorProduct.rTensor_comp]

/-- Extending an ideal along two coefficient inclusions agrees with extension along the
composite inclusion. -/
theorem map_rTensor_inclusion_map_rTensor_inclusion {B : Type*} [CommSemiring B] [Algebra R B]
    {A C D : Subalgebra R B} (hAC : A ≤ C) (hCD : C ≤ D) (J : Ideal (A ⊗[R] S)) :
    (J.map (Algebra.TensorProduct.rTensor S (Subalgebra.inclusion hAC)).toRingHom).map
      (Algebra.TensorProduct.rTensor S (Subalgebra.inclusion hCD)).toRingHom =
      J.map (Algebra.TensorProduct.rTensor S (Subalgebra.inclusion (hAC.trans hCD))).toRingHom := by
  rw [map_rTensor_map_rTensor, Subalgebra.inclusion_comp_inclusion]

end Ideal

/-- The underlying submodule of a base-changed subalgebra is the base change of its
underlying submodule. -/
theorem Subalgebra.toSubmodule_baseChange {R S : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] (T : Type*) [CommSemiring T] [Algebra R T] (C : Subalgebra R S) :
    Subalgebra.toSubmodule (C.baseChange T) = (Subalgebra.toSubmodule C).baseChange T :=
  -- Both ranges use the tensor map induced by the identity on `T` and the inclusion of `C`.
  -- The algebra tensor map and the base change of the linear inclusion have the same function.
  rfl

/-- The underlying submodule of the inverse image of a subalgebra of `T ⊗[R] S` under
`s ↦ 1 ⊗ s` is the inverse image of its underlying submodule. -/
theorem Subalgebra.toSubmodule_comap_includeRight {R S T : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] [CommSemiring T] [Algebra R T] (D : Subalgebra T (T ⊗[R] S)) :
    Subalgebra.toSubmodule
        ((D.restrictScalars R).comap (Algebra.TensorProduct.includeRight : S →ₐ[R] T ⊗[R] S)) =
      ((Subalgebra.toSubmodule D).restrictScalars R).comap (TensorProduct.mk R T S 1) := by
  ext x
  simp only [Subalgebra.mem_toSubmodule, Subalgebra.mem_comap, Subalgebra.mem_restrictScalars,
    Algebra.TensorProduct.includeRight_apply, Submodule.mem_comap, Submodule.restrictScalars_mem,
    TensorProduct.mk_apply]

/-- Base change of subalgebras is monotone. -/
theorem Subalgebra.baseChange_mono {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (T : Type*) [CommSemiring T] [Algebra R T] {C D : Subalgebra R S} (h : C ≤ D) :
    C.baseChange T ≤ D.baseChange T := by
  rw [← Subalgebra.toSubmodule.le_iff_le, Subalgebra.toSubmodule_baseChange,
    Subalgebra.toSubmodule_baseChange]
  exact Submodule.baseChange_mono T (Subalgebra.toSubmodule.monotone h)

/-- The base change of the bottom subalgebra is the bottom subalgebra: `t ⊗ r = (r t) ⊗ 1` for
`r` in the image of `R`. -/
@[simp]
theorem Subalgebra.baseChange_bot {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (T : Type*) [CommSemiring T] [Algebra R T] :
    (⊥ : Subalgebra R S).baseChange T = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨x, rfl⟩
  induction x using TensorProduct.inductionOn with
  | tmul t s =>
    obtain ⟨r, hr⟩ := Algebra.mem_bot.1 s.property
    have : t ⊗ₜ[R] (s : S) = algebraMap T (T ⊗[R] S) (r • t) := by
      rw [← hr, Algebra.algebraMap_eq_smul_one, ← smul_tmul,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
    simpa [this] using (⊥ : Subalgebra T (T ⊗[R] S)).algebraMap_mem (r • t)
  | add x y hx hy => simpa using add_mem hx hy

/-- Base change commutes with `Algebra.adjoin`. -/
@[simp]
theorem Subalgebra.baseChange_adjoin {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (T : Type*) [CommSemiring T] [Algebra R T] (s : Set S) :
    (Algebra.adjoin R s).baseChange T =
      Algebra.adjoin T (Algebra.TensorProduct.includeRight '' s) := by
  have htop := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (R := R) (A := T)
    _ (Algebra.adjoin_adjoin_coe_preimage (R := R) (s := s))
  rw [Subalgebra.baseChange, ← Algebra.adjoin_image_eq_range _ htop, Set.image_image]
  simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.coe_val]
  simp only [← Algebra.TensorProduct.includeRight_apply, ← Set.image_image (f := Subtype.val)]
  rw [Set.image_preimage_eq_of_subset (by simp)]

/-- Base change of the underlying linear map of an algebra map is the base change of the
algebra map. -/
theorem AlgHom.lTensor_toLinearMap_apply {R B C : Type*} (S : Type*) [CommSemiring R]
    [Semiring S] [Algebra R S] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
    (f : B →ₐ[R] C) (x : S ⊗[R] B) :
    f.toLinearMap.lTensor S x = Algebra.TensorProduct.map (AlgHom.id R S) f x := by
  induction x using TensorProduct.inductionOn with
  | tmul s b => simp
  | add x y hx hy => simp [hx, hy]

/-- Right base change of the underlying linear map of an algebra map is the right base change of
the algebra map. -/
theorem AlgHom.rTensor_toLinearMap_apply {R B C : Type*} (S : Type*) [CommSemiring R]
    [Semiring S] [Algebra R S] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
    (f : B →ₐ[R] C) (x : B ⊗[R] S) :
    f.toLinearMap.rTensor S x = Algebra.TensorProduct.map f (AlgHom.id R S) x := by
  induction x using TensorProduct.inductionOn with
  | tmul b s => simp
  | add x y hx hy => simp [hx, hy]

/-- For a subalgebra `A` of `S`, extension of scalars `A ⊗[R] H → S ⊗[R] H` along the inclusion is a
homomorphism of `A`-algebras. -/
theorem Subalgebra.rTensor_val_apply {R S H : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Semiring H] [Algebra R H] {A : Subalgebra R S} (x : A ⊗[R] H) :
    A.val.toLinearMap.rTensor H x = Algebra.TensorProduct.rTensor H (Algebra.ofId A S) x := by
  induction x with
  | tmul a h => simp [Algebra.ofId_apply, Subalgebra.algebraMap_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The range of the right base change of an algebra map, as a set, is the range of the right base
change of its underlying linear map. -/
theorem AlgHom.coe_range_map_id_eq_range_rTensor {R B C : Type*} (S : Type*) [CommSemiring R]
    [Semiring S] [Algebra R S] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
    (f : B →ₐ[R] C) :
    ((Algebra.TensorProduct.map f (AlgHom.id R S)).range : Set (C ⊗[R] S)) =
      LinearMap.range (f.toLinearMap.rTensor S) := by
  ext x
  simp [AlgHom.rTensor_toLinearMap_apply]

/-- The natural map `A ⊗[R] (M →ₗ[R] N) → (A ⊗[R] M →ₗ[A] A ⊗[R] N)` sends `a ⊗ f` to
`a • f.baseChange A`, so that `LinearMap.baseChange_tmul` computes its values on pure tensors. -/
@[simp high]
theorem LinearMap.tensorProduct_tmul {R A M N : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (a : A)
    (f : M →ₗ[R] N) : LinearMap.tensorProduct R A M N (a ⊗ₜ f) = a • f.baseChange A := by
  simp only [LinearMap.tensorProduct_apply, TensorProduct.liftAux_tmul,
    LinearMap.coe_restrictScalars, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    LinearMap.baseChangeHom_apply]

/-- The natural algebra map `A ⊗[R] Module.End R M → Module.End A (A ⊗[R] M)` sends `a ⊗ f` to
`a • f.baseChange A`. -/
@[simp high]
theorem LinearMap.tensorProductEnd_tmul {R A M : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module R M] (a : A) (f : Module.End R M) :
    LinearMap.tensorProductEnd R A M (a ⊗ₜ f) = a • f.baseChange A :=
  LinearMap.tensorProduct_tmul a f

/-- Extension of scalars of an algebra map commutes with changing the coefficient algebra. -/
theorem AlgHom.lTensor_rTensor_comm {R B C D E : Type*} [CommSemiring R]
    [CommSemiring B] [Algebra R B] [CommSemiring C] [Algebra R C]
    [Semiring D] [Algebra R D] [Semiring E] [Algebra R E]
    (φ : D →ₐ[R] E) (ρ : B →ₐ[R] C) (x : B ⊗[R] D) :
    Algebra.TensorProduct.lTensor (S := C) C φ (Algebra.TensorProduct.rTensor D ρ x) =
      Algebra.TensorProduct.rTensor E ρ (Algebra.TensorProduct.lTensor (S := B) B φ x) := by
  have hC : (Algebra.TensorProduct.lTensor (S := C) C φ).restrictScalars R =
      Algebra.TensorProduct.map (AlgHom.id R C) φ := by ext <;> simp
  have hB : (Algebra.TensorProduct.lTensor (S := B) B φ).restrictScalars R =
      Algebra.TensorProduct.map (AlgHom.id R B) φ := by ext <;> simp
  rw [← AlgHom.coe_restrictScalars' R (Algebra.TensorProduct.lTensor (S := C) C φ), hC,
    ← AlgHom.coe_restrictScalars' R (Algebra.TensorProduct.lTensor (S := B) B φ), hB,
    ← AlgHom.lTensor_toLinearMap_apply, ← AlgHom.lTensor_toLinearMap_apply,
    Algebra.TensorProduct.rTensor, Algebra.TensorProduct.rTensor,
    ← AlgHom.rTensor_toLinearMap_apply, ← AlgHom.rTensor_toLinearMap_apply]
  exact LinearMap.lTensor_rTensor_comm ρ.toLinearMap φ.toLinearMap x

open Algebra.TensorProduct in
/-- Precomposing a product map with a tensor product of algebra maps precomposes each factor. -/
@[simp]
theorem AlgHom.productMap_comp_map {R A B C D E : Type*}
    [CommSemiring R] [Semiring A] [Semiring B] [Semiring C] [Semiring D] [CommSemiring E]
    [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R D] [Algebra R E]
    (f : A →ₐ[R] E) (g : B →ₐ[R] E) (h : C →ₐ[R] A) (k : D →ₐ[R] B) :
    (productMap f g).comp (map h k) = productMap (f.comp h) (g.comp k) :=
  Algebra.TensorProduct.ext' (by simp)

open Algebra.TensorProduct in
/-- Precomposing a product map with scalar extension precomposes its second factor. -/
theorem AlgHom.productMap_comp_lTensor {R A B C D : Type*}
    [CommSemiring R] [Semiring A] [Semiring B] [Semiring C] [CommSemiring D]
    [Algebra R A] [Algebra R B]
    [Algebra R C] [Algebra R D] (f : A →ₐ[R] D) (g : C →ₐ[R] D) (h : B →ₐ[R] C) :
    (productMap f g).comp (lTensor (S := R) A h) = productMap f (g.comp h) :=
  Algebra.TensorProduct.ext' (by simp)

open Algebra.TensorProduct in
/-- A compatible map of coefficient algebras commutes with evaluation by a product map. -/
theorem AlgHom.productMap_comp_lTensor_of_comp_eq {R A D D' : Type*}
    [CommSemiring R] [Semiring A] [CommSemiring D] [CommSemiring D']
    [Algebra R A] [Algebra R D] [Algebra R D']
    (g : D →ₐ[R] D') {ψ : A →ₐ[R] D} {φ : A →ₐ[R] D'} (hφ : g.comp ψ = φ) :
    (productMap φ (AlgHom.id R D')).comp (lTensor (S := R) A g) =
      g.comp (productMap ψ (AlgHom.id R D)) := by
  rw [AlgHom.productMap_comp_lTensor, AlgHom.id_comp, comp_productMap, hφ, AlgHom.comp_id]

open Algebra.TensorProduct in
/-- Precomposing the scalar factor of a product map by an automorphism is the automorphism
applied to the product map whose other factor is transported by its inverse. -/
theorem AlgHom.productMap_comp_lTensor_algEquiv {R A B : Type*}
    [CommSemiring R] [Semiring A] [CommSemiring B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (σ : B ≃ₐ[R] B) :
    (productMap f (AlgHom.id R B)).comp (lTensor (S := R) A σ.toAlgHom) =
      σ.toAlgHom.comp (productMap (σ⁻¹ • f) (AlgHom.id R B)) := by
  apply AlgHom.productMap_comp_lTensor_of_comp_eq
  ext a
  simp

open Algebra.TensorProduct in
/-- Changing the coefficient algebra of a product map postcomposes its first factor and
preserves the canonical inclusion of the second factor. -/
theorem AlgHom.map_comp_productMap_includeRight {R A S T B : Type*}
    [CommSemiring R] [Semiring A] [CommSemiring S] [CommSemiring T] [CommSemiring B]
    [Algebra R A] [Algebra R S] [Algebra R T] [Algebra R B]
    (f : A →ₐ[R] S) (σ : S →ₐ[R] T) :
    (map σ (AlgHom.id R B)).comp
        (productMap ((includeLeft : S →ₐ[R] S ⊗[R] B).comp f) includeRight) =
      productMap ((includeLeft : T →ₐ[R] T ⊗[R] B).comp (σ.comp f)) includeRight := by
  rw [comp_productMap, ← AlgHom.comp_assoc, map_comp_includeLeft, AlgHom.comp_assoc,
    map_comp_includeRight, AlgHom.comp_id]

namespace Algebra.TensorProduct

/-- The product map is the tensor lift given by commutativity of the target. -/
theorem productMap_eq_lift {R A B S : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [CommSemiring S] [Algebra R A] [Algebra R B] [Algebra R S]
    (f : A →ₐ[R] S) (g : B →ₐ[R] S) :
    productMap f g = lift f g (fun _ _ ↦ .all _ _) :=
  (productMap_eq_comp_map f g).trans (lmul'_comp_map f g)

/-- The powers of the tensor product `e₁ ⊗ e₂` of two algebra automorphisms are the automorphisms
`e₁ ^ n ⊗ e₂ ^ n`. -/
theorem congr_pow {R S A B : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A]
    [Algebra R A] [Algebra S A] [IsScalarTower R S A] [Semiring B] [Algebra R B]
    (e₁ : A ≃ₐ[S] A) (e₂ : B ≃ₐ[R] B) (n : ℕ) :
    congr e₁ e₂ ^ n = congr (e₁ ^ n) (e₂ ^ n) := by
  induction n with
  | zero => simp only [pow_zero, AlgEquiv.aut_one, congr_refl]
  | succ n ih => simp only [pow_succ, ih, AlgEquiv.aut_mul, congr_trans]

/-- Specializing the left tensor factor to a scalar evaluates the product map. -/
theorem lid_map_toLinearMap_apply {R A C B : Type*} [CommSemiring R] [Semiring A]
    [Semiring C] [CommSemiring B] [Algebra R A] [Algebra R C] [Algebra R B]
    (f : A →ₐ[R] R) (g : C →ₐ[R] B) (z : A ⊗[R] C) :
    _root_.TensorProduct.lid R B (_root_.TensorProduct.map f.toLinearMap g.toLinearMap z) =
      productMap ((Algebra.ofId R B).comp f) g z := by
  have he : (_root_.TensorProduct.lid R B).toLinearMap ∘ₗ
      _root_.TensorProduct.map f.toLinearMap g.toLinearMap =
      (productMap ((Algebra.ofId R B).comp f) g).toLinearMap := by
    apply _root_.TensorProduct.ext'
    intro a c
    simp [Algebra.smul_def]
  exact LinearMap.congr_fun he z

section LiftRingHomOfCommute

variable {R A B T : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] [Semiring T]

/-- The ring homomorphism `A ⊗[R] B →+* T`, `a ⊗ b ↦ x a * y b`, induced by ring homomorphisms
`x : A →+* T` and `y : B →+* T` which agree on `R` and have commuting images. This is the
ring-homomorphism form of `Algebra.TensorProduct.lift`: no `R`-algebra structure on `T` is
involved, and `T` need not be commutative. -/
noncomputable def liftRingHomOfCommute (x : A →+* T) (y : B →+* T)
    (h : x.comp (algebraMap R A) = y.comp (algebraMap R B))
    (hxy : ∀ a b, Commute (x a) (y b)) : A ⊗[R] B →+* T :=
  let C := Subsemiring.centralizer (Set.range (x.comp (algebraMap R A)))
  let x' : A →+* C := x.codRestrict C fun a ↦ by
    rintro _ ⟨r, rfl⟩
    exact ((Algebra.commute_algebraMap_left r a).map x).eq
  let y' : B →+* C := y.codRestrict C fun b ↦ by
    rintro _ ⟨r, rfl⟩
    have hr : x (algebraMap R A r) = y (algebraMap R B r) := congr($h r)
    rw [RingHom.comp_apply, hr]
    exact ((Algebra.commute_algebraMap_left r b).map y).eq
  letI : Algebra R C := (x'.comp (algebraMap R A)).toAlgebra' fun r c ↦
    Subtype.ext (c.property _ ⟨r, rfl⟩)
  C.subtype.comp (lift (S := R) { x' with commutes' := fun _ ↦ rfl }
    { y' with commutes' := fun r ↦ Subtype.ext (congr($h r).symm) }
    fun a b ↦ Subtype.ext (hxy a b).eq).toRingHom

variable (x : A →+* T) (y : B →+* T) (h : x.comp (algebraMap R A) = y.comp (algebraMap R B))
  (hxy : ∀ a b, Commute (x a) (y b))

@[simp]
theorem liftRingHomOfCommute_tmul (a : A) (b : B) :
    liftRingHomOfCommute x y h hxy (a ⊗ₜ b) = x a * y b := by
  -- `lift_tmul` gives `x' a * y' b` in the centralizer, whose subtype coercion is `x a * y b`.
  unfold liftRingHomOfCommute
  rfl

@[simp]
theorem liftRingHomOfCommute_comp_includeLeftRingHom :
    (liftRingHomOfCommute x y h hxy).comp includeLeftRingHom = x := by
  ext a
  simp

@[simp]
theorem liftRingHomOfCommute_comp_includeRight :
    (liftRingHomOfCommute x y h hxy).comp (includeRight : B →ₐ[R] A ⊗[R] B) = y := by
  ext b
  simp

end LiftRingHomOfCommute

section LiftRingHom

variable {R A B T : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] [CommSemiring T]

/-- The ring homomorphism `A ⊗[R] B →+* T`, `a ⊗ b ↦ x a * y b`, induced by ring homomorphisms
`x : A →+* T` and `y : B →+* T` into a commutative semiring which agree on `R`: the case of
`liftRingHomOfCommute` where the images commute automatically. The sources `A` and `B` need not
be commutative, and no `R`-algebra structure on `T` is involved. -/
noncomputable def liftRingHom (x : A →+* T) (y : B →+* T)
    (h : x.comp (algebraMap R A) = y.comp (algebraMap R B)) : A ⊗[R] B →+* T :=
  liftRingHomOfCommute x y h fun _ _ ↦ .all _ _

variable (x : A →+* T) (y : B →+* T) (h : x.comp (algebraMap R A) = y.comp (algebraMap R B))

@[simp]
theorem liftRingHom_tmul (a : A) (b : B) : liftRingHom x y h (a ⊗ₜ b) = x a * y b := by
  simp [liftRingHom]

@[simp]
theorem liftRingHom_comp_includeLeftRingHom :
    (liftRingHom x y h).comp includeLeftRingHom = x := by
  ext a
  simp

@[simp]
theorem liftRingHom_comp_includeRight :
    (liftRingHom x y h).comp (includeRight : B →ₐ[R] A ⊗[R] B) = y := by
  ext b
  simp

end LiftRingHom

section MapInclude

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C]

/-- The flip of the first two factors after `includeLeft ⊗ id` is `includeRight ⊗ id`. -/
theorem map_comm_comp_map_includeLeft :
    (map (Algebra.TensorProduct.comm R A B).toAlgHom (AlgHom.id R C)).comp
        (map (includeLeft : A →ₐ[R] A ⊗[R] B) (AlgHom.id R C)) =
      map (includeRight : A →ₐ[R] B ⊗[R] A) (AlgHom.id R C) := by
  rw [← map_comp, AlgHom.comp_id, comm_comp_includeLeft]

/-- The flip of the first two factors after `includeRight ⊗ id` is `includeLeft ⊗ id`. -/
theorem map_comm_comp_map_includeRight :
    (map (Algebra.TensorProduct.comm R A B).toAlgHom (AlgHom.id R C)).comp
        (map (includeRight : B →ₐ[R] A ⊗[R] B) (AlgHom.id R C)) =
      map (includeLeft : B →ₐ[R] B ⊗[R] A) (AlgHom.id R C) := by
  rw [← map_comp, AlgHom.comp_id, comm_comp_includeRight]

variable {D E F : Type*} [Semiring D] [Algebra R D] [Semiring E] [Algebra R E] [Semiring F]
  [Algebra R F]

/-- After splitting the first factor by `c`, mapping the three factors commutes with
reassociation. -/
theorem _root_.AlgHom.map_map_comp_assoc_comp_map {G : Type*} [Semiring G] [Algebra R G]
    (c : A →ₐ[R] B ⊗[R] C) (f : B →ₐ[R] D) (g : C →ₐ[R] E) (h : F →ₐ[R] G) :
    (map f (map g h)).comp ((Algebra.TensorProduct.assoc R R R B C F).toAlgHom.comp
      (map c (AlgHom.id R F))) =
      (Algebra.TensorProduct.assoc R R R D E G).toAlgHom.comp (map ((map f g).comp c) h) := by
  apply AlgHom.toLinearMap_injective
  simp only [AlgHom.comp_toLinearMap, toLinearMap_map, AlgHom.toLinearMap_id,
    AlgEquiv.toAlgHom_toLinearMap, assoc_toLinearEquiv, TensorProduct.AlgebraTensorModule.map_eq]
  exact (CoassocSimps.assoc_comp_map_map_comp
    f.toLinearMap g.toLinearMap h.toLinearMap c.toLinearMap).symm

/-- A map `g' ⊗ id` after `φ ⊗ χ` is `ψ ⊗ χ` after `g ⊗ id` when `ψ ∘ g = g' ∘ φ`. -/
theorem map_comp_map_of_comp_eq_left {φ : A →ₐ[R] B} {g : A →ₐ[R] C} {g' : B →ₐ[R] D}
    {ψ : C →ₐ[R] D} (χ : E →ₐ[R] F) (hg : ψ.comp g = g'.comp φ) :
    (map g' (AlgHom.id R F)).comp (map φ χ) = (map ψ χ).comp (map g (AlgHom.id R E)) := by
  rw [← map_comp, ← map_comp, ← hg, AlgHom.id_comp, AlgHom.comp_id]

/-- A map `id ⊗ g'` after `χ ⊗ φ` is `χ ⊗ ψ` after `id ⊗ g` when `ψ ∘ g = g' ∘ φ`. -/
theorem map_comp_map_of_comp_eq_right {φ : A →ₐ[R] B} {g : A →ₐ[R] C} {g' : B →ₐ[R] D}
    {ψ : C →ₐ[R] D} (χ : E →ₐ[R] F) (hg : ψ.comp g = g'.comp φ) :
    (map (AlgHom.id R F) g').comp (map χ φ) = (map χ ψ).comp (map (AlgHom.id R E) g) := by
  rw [← map_comp, ← map_comp, ← hg, AlgHom.id_comp, AlgHom.comp_id]

end MapInclude

/-- Applying `liftRingHom` after tensor reassociation separates the first factor from the
remaining two factors. -/
theorem liftRingHom_assoc_symm_tmul {R A B C T : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
    [CommSemiring T] (x : A ⊗[R] B →+* T) (τ : C →+* T)
    (hτ : x.comp (algebraMap R (A ⊗[R] B)) = τ.comp (algebraMap R C)) (a : A) (v : B ⊗[R] C) :
    liftRingHom x τ hτ ((_root_.TensorProduct.assoc R A B C).symm (a ⊗ₜ v)) =
      x (a ⊗ₜ 1) * liftRingHom (x.comp (includeRight : B →ₐ[R] A ⊗[R] B).toRingHom) τ
        -- `includeRight` is an `R`-algebra map, so `x ∘ includeRight` agrees with `τ` on `R`
        (by rw [RingHom.comp_assoc, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, hτ]) v := by
  induction v using TensorProduct.inductionOn with
  | add v v' hv hv' => simp [mul_add, tmul_add, hv, hv']
  | tmul b c => simp [← mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]

variable {R S A B : Type*} [CommSemiring R] [CommSemiring S] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B]

section AssocTower

variable {R S T A B C D : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [CommSemiring T]
  [Algebra R T] [Algebra S T] [Semiring A] [Algebra R A] [Algebra S A]
  [Algebra T A] [IsScalarTower R S A] [IsScalarTower R T A] [IsScalarTower S T A] [Semiring B]
  [Algebra R B] [Algebra S B] [IsScalarTower R S B] [Semiring C] [Algebra R C] [Semiring D]
  [Algebra S D]

/-- Reassociating `y ⊗ 1 ∈ (A ⊗[S] B) ⊗[R] C` and applying `f : B ⊗[R] C → D` to the last two
factors is the base change of `b ↦ f (b ⊗ 1)`. -/
theorem map_assoc_tmul_one (f : B ⊗[R] C →ₐ[S] D) (y : A ⊗[S] B) :
    map (AlgHom.id T A) f (Algebra.TensorProduct.assoc R S T A B C (y ⊗ₜ 1)) =
      map (AlgHom.id T A) (f.comp includeLeft) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

/-- After reassociation, the base change of `b ↦ b ⊗ₜ 1` is `y ↦ y ⊗ₜ 1`. -/
@[simp]
theorem _root_.TensorProduct.assoc_symm_map_id_includeLeft (y : A ⊗[S] B) :
    (Algebra.TensorProduct.assoc R S T A B C).symm
        (map (AlgHom.id T A) (includeLeft : B →ₐ[S] B ⊗[R] C) y) = y ⊗ₜ 1 := by
  rw [AlgEquiv.symm_apply_eq, ← AlgHom.id_comp includeLeft, ← map_assoc_tmul_one, map_id,
    AlgHom.id_apply]

end AssocTower

/-- Applying `g ⊗ φ` after `f ⊗ id`, for algebra maps `g, φ` and a linear map `f` into the source
of `g`, is applying `id ⊗ φ` and then `(g ∘ f) ⊗ id`. For `g` the identity this lets tensor
constructions on the image of `f` pass through a change of the coefficient algebra. -/
theorem map_rTensor_eq_rTensor_lTensor {M C D : Type*} [AddCommMonoid M] [Module R M]
    [Semiring C] [Algebra R C] [Semiring D] [Algebra R D] (g : A →ₐ[R] C) (φ : B →ₐ[R] D)
    (f : M →ₗ[R] A) (z : M ⊗[R] B) :
    map g φ (f.rTensor B z) = (g.toLinearMap ∘ₗ f).rTensor D (φ.toLinearMap.lTensor M z) := by
  induction z using TensorProduct.inductionOn with
  | tmul m b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Applying `φ ⊗ id` after the base change of a linear map `L` is base changing `L` after
`φ ⊗ id`: base change of linear maps is natural in the coefficient algebra. -/
theorem map_baseChange_apply {P T C D : Type*} [CommSemiring P] [Algebra R P] [CommSemiring T]
    [Algebra R T] [Semiring C] [Algebra R C] [Semiring D] [Algebra R D] (φ : P →ₐ[R] T)
    (L : C →ₗ[R] D) (z : P ⊗[R] C) :
    map φ (AlgHom.id R D) (L.baseChange P z) = L.baseChange T (map φ (AlgHom.id R C) z) := by
  simpa only [AlgHom.rTensor_toLinearMap_apply] using LinearMap.rTensor_baseChange φ z L

section AssocInclude

variable {C : Type*} [Semiring C] [Algebra R C]

/-- Restricting the associator `(A ⊗[R] B) ⊗[R] C ≃ A ⊗[R] (B ⊗[R] C)` to the left factor `A`
gives the inclusion of the left factor. -/
theorem assoc_comp_includeLeft_comp_includeLeft :
    (((Algebra.TensorProduct.assoc R R R A B C).toAlgHom.comp includeLeft).comp includeLeft :
      A →ₐ[R] A ⊗[R] (B ⊗[R] C)) = includeLeft :=
  AlgHom.ext fun _ ↦ rfl

/-- Restricting the associator `(A ⊗[R] B) ⊗[R] C ≃ A ⊗[R] (B ⊗[R] C)` to the middle factor `B`
gives the inclusion of `B` into the left factor of `B ⊗[R] C`. -/
theorem assoc_comp_includeLeft_comp_includeRight :
    (((Algebra.TensorProduct.assoc R R R A B C).toAlgHom.comp includeLeft).comp includeRight :
      B →ₐ[R] A ⊗[R] (B ⊗[R] C)) = includeRight.comp includeLeft :=
  AlgHom.ext fun _ ↦ rfl

/-- Restricting the associator `(A ⊗[R] B) ⊗[R] C ≃ A ⊗[R] (B ⊗[R] C)` to the right factor `C`
gives the inclusion of `C` into the right factor of `B ⊗[R] C`. -/
theorem assoc_comp_includeRight :
    ((Algebra.TensorProduct.assoc R R R A B C).toAlgHom.comp includeRight :
      C →ₐ[R] A ⊗[R] (B ⊗[R] C)) = includeRight.comp includeRight :=
  AlgHom.ext fun _ ↦ rfl

end AssocInclude

variable [Algebra S B]

/-- The image of `S` in the right factor is central in `A ⊗[R] B`. -/
theorem commute_one_tmul_algebraMap (x : A ⊗[R] B) (t : S) :
    Commute x (1 ⊗ₜ algebraMap S B t) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact (Commute.one_right a).tmul (Algebra.commute_algebraMap_right t b)
  | add x y hx hy => exact hx.add_left hy

variable [Algebra R S] [IsScalarTower R S B]

/-- The multiplication map `S ⊗[R] B →ₐ[S] B`, `s ⊗ b ↦ s • b`, for an `S`-algebra `B` which
need not be commutative. -/
noncomputable def mulLeft : S ⊗[R] B →ₐ[S] B :=
  lift (Algebra.ofId S B) (AlgHom.id R B)
    (fun s b ↦ by rw [Algebra.ofId_apply]; exact Algebra.commute_algebraMap_left s _)

@[simp]
theorem mulLeft_tmul (s : S) (b : B) :
    (mulLeft (s ⊗ₜ[R] b) : B) = algebraMap S B s * b := by
  simp [mulLeft]

/-- Tensor multiplication commutes with an algebra map over `S`. -/
@[simp]
theorem mulLeft_map {C : Type*} [Semiring C] [Algebra R C] [Algebra S C]
    [IsScalarTower R S C] (f : B →ₐ[S] C) (x : S ⊗[R] B) :
    mulLeft (map (AlgHom.id R S) (f.restrictScalars R) x) = f (mulLeft x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Algebra S B] [IsScalarTower R S B] in
/-- Multiplying the first two factors cancels insertion of `1` in the middle factor. -/
@[simp]
theorem mulLeft_map_includeRight (x : S ⊗[R] B) :
    mulLeft (map (AlgHom.id R S) (includeRight : B →ₐ[R] S ⊗[R] B) x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul s b => simp [algebraMap_apply, tmul_mul_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

section MulLeftAlgebra

variable (R S B : Type*) [CommSemiring R] [CommSemiring S] [CommSemiring B] [Algebra R S]
  [Algebra R B] [Algebra S B] [IsScalarTower R S B]

/-- The algebra structure of `B` over `S ⊗[R] B` given by the multiplication map `s ⊗ b ↦ s b`, for
a commutative `S`-algebra `B`. It is not a global instance, since it could conflict with other
algebra structures of `B` over `S ⊗[R] B`, and is meant to be used with
`attribute [local instance]`. -/
@[instance_reducible]
noncomputable def mulLeftAlgebra : Algebra (S ⊗[R] B) B :=
  (mulLeft : S ⊗[R] B →ₐ[S] B).toRingHom.toAlgebra

attribute [local instance] mulLeftAlgebra rightAlgebra

variable {R S B}

/-- The structure map of `Algebra.TensorProduct.mulLeftAlgebra` is
`Algebra.TensorProduct.mulLeft`. -/
theorem algebraMap_mulLeftAlgebra_apply (x : S ⊗[R] B) :
    algebraMap (S ⊗[R] B) B x = mulLeft x := (rfl)

/-- The structure map of `Algebra.TensorProduct.mulLeftAlgebra` is `s ⊗ b ↦ s b`. -/
@[simp]
theorem algebraMap_mulLeftAlgebra_tmul (s : S) (b : B) :
    algebraMap (S ⊗[R] B) B (s ⊗ₜ b) = algebraMap S B s * b := by
  rw [algebraMap_mulLeftAlgebra_apply, mulLeft_tmul]

/-- The composite `S → S ⊗[R] B → B` is the structure map of the `S`-algebra `B`. -/
theorem isScalarTower_mulLeftAlgebra_left : IsScalarTower S (S ⊗[R] B) B :=
  .of_algebraMap_eq fun s ↦ by
    rw [algebraMap_apply, algebraMap_mulLeftAlgebra_tmul, mul_one, Algebra.algebraMap_self_apply]

/-- The composite `B → S ⊗[R] B → B` is the identity. -/
theorem isScalarTower_mulLeftAlgebra_right : IsScalarTower B (S ⊗[R] B) B :=
  .of_algebraMap_eq fun b ↦ by
    rw [right_algebraMap_apply, algebraMap_mulLeftAlgebra_tmul, map_one, one_mul,
      Algebra.algebraMap_self_apply]

end MulLeftAlgebra

/-- The multiplication map `B ⊗[R] S →ₐ[S] B`, `b ⊗ t ↦ b * t`, for an `S`-algebra `B` which
need not be commutative. -/
noncomputable def mulRight : B ⊗[R] S →ₐ[S] B :=
  lift (AlgHom.id S B) (IsScalarTower.toAlgHom R S B)
    (fun b t ↦ by rw [IsScalarTower.coe_toAlgHom']; exact Algebra.commute_algebraMap_right t b)

@[simp]
theorem mulRight_tmul (b : B) (t : S) :
    (mulRight (b ⊗ₜ[R] t) : B) = b * algebraMap S B t := by
  simp [mulRight]

/-- Multiplication on a self-tensor product is surjective. -/
theorem lmul'_surjective (R A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] :
    Function.Surjective (lmul' R : A ⊗[R] A →ₐ[R] A) :=
  fun x ↦ ⟨x ⊗ₜ[R] 1, by simp⟩

/-- Multiplication on a self-tensor product is natural in the algebra. -/
@[simp]
theorem lmul'_map_self {R A C : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring C] [Algebra R A] [Algebra R C] (f : A →ₐ[R] C) (x : A ⊗[R] A) :
    lmul' R (map f f x) = f (lmul' R x) := by
  have h : (lmul' R).comp (map f f) = f.comp (lmul' R) := by ext <;> simp
  exact DFunLike.congr_fun h x

section Product

/-- If two algebra maps `f, g : S → T` agree after composing with `p : T → U`, then `p` kills
`productMap f g e` (the map `s ⊗ t ↦ f s * g t` applied to `e`) for every element `e` of the
kernel of multiplication `S ⊗[R] S → S`. -/
theorem map_productMap_eq_zero_of_comp_eq {R S T U : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring T] [Semiring U] [Algebra R S] [Algebra R T] [Algebra R U]
    {e : S ⊗[R] S} (he : lmul' R e = 0)
    {f g : S →ₐ[R] T} (p : T →ₐ[R] U) (hfg : p.comp f = p.comp g) :
    p (productMap f g e) = 0 := by
  have hp : p.comp (productMap f g) =
      (p.comp f).comp (lmul' R) := by
    ext s
    · simp
    · simpa using DFunLike.congr_fun hfg.symm s
  simpa only [AlgHom.comp_apply, he, map_zero] using DFunLike.congr_fun hp e

/-- If two algebra maps `f, g : S → T` agree modulo an ideal `J` of `T`, then `productMap f g`
(the map `s ⊗ t ↦ f s * g t`) sends every element of the kernel of multiplication
`S ⊗[R] S → S` into `J`. -/
theorem productMap_mem_of_comp_eq {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommRing T]
    [Algebra R S] [Algebra R T]
    {e : S ⊗[R] S} (he : lmul' R e = 0) (J : Ideal T)
    {f g : S →ₐ[R] T}
    (hfg : (Ideal.Quotient.mkₐ R J).comp f = (Ideal.Quotient.mkₐ R J).comp g) :
    productMap f g e ∈ J :=
  Ideal.Quotient.eq_zero_iff_mem.mp
    (map_productMap_eq_zero_of_comp_eq he (Ideal.Quotient.mkₐ R J) hfg)

end Product

section MapRingHom

section CommSemiring

variable {R S S' T T' : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring S']
  [CommSemiring T] [CommSemiring T'] [Algebra R S] [Algebra R S'] [Algebra R T] [Algebra R T']
  {fS : S →+* S'} {fT : T →+* T'} (HS : fS.comp (algebraMap R S) = algebraMap R S')
  (HT : fT.comp (algebraMap R T) = algebraMap R T')

/-- Over the identity of `R`, the ring homomorphism `mapRingHom` of ring homomorphisms commuting
with the structure maps is `Algebra.TensorProduct.map` of the corresponding `R`-algebra maps. -/
theorem mapRingHom_id_eq_map :
    mapRingHom (RingHom.id R) fS fT HS HT =
      (map ({ fS with commutes' := RingHom.congr_fun HS } : S →ₐ[R] S')
        ({ fT with commutes' := RingHom.congr_fun HT } : T →ₐ[R] T') : S ⊗[R] T →+* S' ⊗[R] T') :=
  ringHom_ext (by ext; simp) (by ext; simp)

/-- `mapRingHom` of surjective ring homomorphisms over the identity of `R` is surjective. -/
theorem mapRingHom_id_surjective (hS : Function.Surjective fS) (hT : Function.Surjective fT) :
    Function.Surjective (mapRingHom (RingHom.id R) fS fT HS HT) := by
  rw [mapRingHom_id_eq_map HS HT, RingHom.coe_coe, ← AlgHom.coe_toLinearMap, toLinearMap_map,
    AlgebraTensorModule.map_eq]
  exact _root_.TensorProduct.map_surjective hS hT

end CommSemiring

variable {R S S' T T' : Type*} [CommRing R] [CommRing S] [CommRing S'] [CommRing T] [CommRing T']
  [Algebra R S] [Algebra R S'] [Algebra R T] [Algebra R T'] {fS : S →+* S'} {fT : T →+* T'}
  (HS : fS.comp (algebraMap R S) = algebraMap R S')
  (HT : fT.comp (algebraMap R T) = algebraMap R T')

/-- **Right exactness of the tensor product for ring homomorphisms.** The kernel of `mapRingHom`
of surjective ring homomorphisms `fS`, `fT` over the identity of `R` is generated by the images of
`ker fS` and `ker fT` (`Algebra.TensorProduct.map_ker`). -/
theorem ker_mapRingHom_id (hS : Function.Surjective fS) (hT : Function.Surjective fT) :
    RingHom.ker (mapRingHom (RingHom.id R) fS fT HS HT) =
      (RingHom.ker fS).map (includeLeft : S →ₐ[R] S ⊗[R] T) ⊔
        (RingHom.ker fT).map (includeRight : T →ₐ[R] S ⊗[R] T) := by
  rw [mapRingHom_id_eq_map HS HT, map_ker _ _ hS hT]
  -- the kernels of `fS` and `fT` as `R`-algebra maps are their kernels as ring maps
  rfl

end MapRingHom

/-- The right unitor `A ⊗[R] R ≃ A` is the same function whichever scalars `S` it is linear
over: it is the linear right unitor `a ⊗ r ↦ r • a` over `R`. -/
theorem coe_rid (R S A : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A]
    [Algebra R A] [Algebra S A] [IsScalarTower R S A] :
    ⇑(Algebra.TensorProduct.rid R S A) = _root_.TensorProduct.rid R A := by
  funext x
  induction x using TensorProduct.inductionOn with
  | tmul a r => simp
  | add x y hx hy => simp [hx, hy]

section Aeval

open scoped Polynomial

variable {R P T B : Type*} [CommSemiring R] [CommSemiring P] [Algebra R P] [CommSemiring T]
  [Algebra R T] [Semiring B] [Algebra R B]

/-- Base change along `ψ : P →ₐ[R] T` carries the value of a polynomial `q` over `P` at an element
`z` of `P ⊗[R] B` to the value of `q.map ψ` at the image of `z` in `T ⊗[R] B`. -/
theorem map_aeval_eq_aeval_map (ψ : P →ₐ[R] T) (q : P[X]) (z : P ⊗[R] B) :
    map ψ (AlgHom.id R B) (Polynomial.aeval z q) =
      Polynomial.aeval (map ψ (AlgHom.id R B) z) (q.map (ψ : P →+* T)) := by
  refine Polynomial.map_aeval_eq_aeval_map (ψ := (map ψ (AlgHom.id R B)).toRingHom) ?_ q z
  ext a
  simp [algebraMap_apply]

end Aeval

/-- The unit isomorphism `R ⊗[R] L ≃ L` intertwines `id ⊗ f` and `f`. -/
theorem lid_comp_map_id {R L L' : Type*} [CommSemiring R] [Semiring L] [Algebra R L]
    [Semiring L'] [Algebra R L'] (f : L →ₐ[R] L') :
    (Algebra.TensorProduct.lid R L' : R ⊗[R] L' →ₐ[R] L').comp
        (Algebra.TensorProduct.map (AlgHom.id R R) f) =
      f.comp (Algebra.TensorProduct.lid R L : R ⊗[R] L →ₐ[R] L) :=
  Algebra.TensorProduct.ext' fun r x ↦ by simp

end Algebra.TensorProduct

namespace Algebra.TensorProduct

variable {R H A S : Type*} [CommSemiring R] [Semiring H] [Algebra R H] [Semiring A] [Algebra R A]
  [CommSemiring S] [Algebra R S]

/-- For `c : A →ₐ[R] B ⊗[R] C`, evaluation at `p`, `g` and `h` after `c ⊗ D` and the associator
is evaluation at the point `(p, g) ∘ c` of `A` and at `h`. -/
theorem lift_comp_assoc_comp_rTensor {B C D : Type*} [Semiring B] [Semiring C] [Semiring D]
    [Algebra R B] [Algebra R C] [Algebra R D] (p : B →ₐ[R] S) (g : C →ₐ[R] S) (h : D →ₐ[R] S)
    (c : A →ₐ[R] B ⊗[R] C) :
    (lift p
        (lift g h fun _ _ ↦ .all _ _) fun _ _ ↦ .all _ _).toLinearMap ∘ₗ
        (_root_.TensorProduct.assoc R B C D).toLinearMap ∘ₗ c.toLinearMap.rTensor D =
      (lift ((lift p g fun _ _ ↦ .all _ _).comp c) h
        fun _ _ ↦ .all _ _).toLinearMap := by
  have h1 : (lift p
      (lift g h fun _ _ ↦ .all _ _) fun _ _ ↦ .all _ _).toLinearMap ∘ₗ
        (_root_.TensorProduct.assoc R B C D).toLinearMap =
      (lift (lift p g fun _ _ ↦ .all _ _) h
        fun _ _ ↦ .all _ _).toLinearMap :=
    _root_.TensorProduct.ext_threefold fun a x y ↦ by simp [mul_assoc]
  rw [← LinearMap.comp_assoc, h1]
  exact _root_.TensorProduct.ext' fun a x ↦ by simp

end Algebra.TensorProduct

namespace AlgHom

/-- Applying an algebra homomorphism after the right tensor unitor is the same as applying the
unitor after tensoring its underlying linear map on the right. -/
theorem apply_tensorProduct_rid {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (t : A ⊗[R] R) :
    f (Algebra.TensorProduct.rid R R A t) =
      Algebra.TensorProduct.rid R R B (f.toLinearMap.rTensor R t) := by
  simpa only [← Algebra.TensorProduct.coe_rid R R A, ← Algebra.TensorProduct.coe_rid R R B,
    AlgHom.toLinearMap_apply] using (LinearMap.rid_rTensor_apply f.toLinearMap t).symm

/-- An algebra map `χ : K ⊗[R] S →ₐ[K] L` sends `1 ⊗ₜ algebraMap A S a`, for `a` in a ring `A`
below `R`, to the image `algebraMap K L (algebraMap A K a)` of `a` in `L` through `A → K → L`. -/
theorem apply_one_tmul_algebraMap {A R K S L : Type*} [CommSemiring A] [CommSemiring R]
    [Algebra A R] [CommSemiring K] [Algebra R K] [Algebra A K] [IsScalarTower A R K] [Semiring S]
    [Algebra R S] [Algebra A S] [IsScalarTower A R S] [Semiring L] [Algebra K L]
    (χ : K ⊗[R] S →ₐ[K] L) (a : A) :
    χ (1 ⊗ₜ algebraMap A S a) = algebraMap K L (algebraMap A K a) := by
  rw [IsScalarTower.algebraMap_apply A R S, ← Algebra.TensorProduct.algebraMap_apply',
    IsScalarTower.algebraMap_apply R K (K ⊗[R] S), χ.commutes,
    ← IsScalarTower.algebraMap_apply A R K]

section ProductMap

variable {R H₁ H₂ A : Type*} [CommSemiring R] [Semiring H₁] [Semiring H₂] [CommSemiring A]
  [Algebra R H₁] [Algebra R H₂] [Algebra R A]

/-- An algebra map out of a tensor product is recovered from its two restrictions. -/
@[simp]
theorem productMap_comp_includeLeft_includeRight (g : H₁ ⊗[R] H₂ →ₐ[R] A) :
    Algebra.TensorProduct.productMap (g.comp Algebra.TensorProduct.includeLeft)
        (g.comp Algebra.TensorProduct.includeRight) = g :=
  Algebra.TensorProduct.ext' fun _ _ ↦ by simp [← map_mul]

end ProductMap

variable {A B : Type*} [CommSemiring A] [Semiring B] [Algebra A B]

/-- The base change `T ⊗[A] B →ₐ[T] T`, `t ⊗ b ↦ t * s b`, of an `A`-algebra map
`s : B →ₐ[A] A`. Geometrically, `s` is a section of `Spec B → Spec A`, and this is its pullback
along `Spec T → Spec A`. -/
noncomputable def sectionBaseChange (s : B →ₐ[A] A) (T : Type*) [CommSemiring T] [Algebra A T] :
    T ⊗[A] B →ₐ[T] T :=
  liftEquiv A T B T ((Algebra.ofId A T).comp s)

@[simp]
theorem sectionBaseChange_tmul (s : B →ₐ[A] A) {T : Type*} [CommSemiring T] [Algebra A T] (t : T)
    (b : B) : s.sectionBaseChange T (t ⊗ₜ b) = t * algebraMap A T (s b) := by
  simp [sectionBaseChange]

/-- The base change of a section `s` takes `∑ j ∈ u, tⱼ ⊗ bⱼ` to `∑ j ∈ u, s(bⱼ) • tⱼ`; for
`tⱼ = Xⱼ` and a basis `b`, the generic element goes to the linear form with coefficients
`s(bⱼ)`. -/
theorem sectionBaseChange_sum_tmul (s : B →ₐ[A] A) {T : Type*} [CommSemiring T] [Algebra A T]
    {κ : Type*} (u : Finset κ) (t : κ → T) (b : κ → B) :
    s.sectionBaseChange T (∑ j ∈ u, t j ⊗ₜ b j) = ∑ j ∈ u, s (b j) • t j := by
  simp [Algebra.smul_def, mul_comm]

/-- The base change of a section is natural in the base: it commutes with
`Algebra.TensorProduct.rTensor B φ` for an `A`-algebra map `φ : T →ₐ[A] T'`. -/
@[simp]
theorem sectionBaseChange_rTensor (s : B →ₐ[A] A) {T T' : Type*} [CommSemiring T] [Algebra A T]
    [CommSemiring T'] [Algebra A T'] (φ : T →ₐ[A] T') (x : T ⊗[A] B) :
    s.sectionBaseChange T' (Algebra.TensorProduct.rTensor B φ x) = φ (s.sectionBaseChange T x) := by
  simpa only [sectionBaseChange, ← AlgHom.comp_assoc, Algebra.comp_ofId] using
    liftEquiv_rTensor_apply ((Algebra.ofId A T).comp s) φ φ (fun _ ↦ rfl) x

/-- Base change of a section is transitive: along `A → A' → T`, base changing `s` to `A'` and
then to `T` is base changing `s` to `T`, through the identification
`T ⊗[A'] (A' ⊗[A] B) ≃ T ⊗[A] B`. -/
@[simp]
theorem sectionBaseChange_sectionBaseChange {B : Type*} [CommSemiring B] [Algebra A B]
    (s : B →ₐ[A] A) {A' T : Type*} [CommSemiring A'] [Algebra A A'] [CommSemiring T]
    [Algebra A T] [Algebra A' T] [IsScalarTower A A' T] (x : T ⊗[A'] (A' ⊗[A] B)) :
    (s.sectionBaseChange A').sectionBaseChange T x =
      s.sectionBaseChange T (Algebra.TensorProduct.cancelBaseChange A A' T T B x) := by
  induction x using TensorProduct.inductionOn with
  | tmul t y =>
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [sectionBaseChange_tmul, Algebra.TensorProduct.cancelBaseChange_tmul,
        Algebra.smul_def, IsScalarTower.algebraMap_apply A A' T, map_mul]
      ac_rfl
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
  | add x y hx hy => simp only [map_add, hx, hy]

section SemilinearTwist

variable {C D T : Type*} [CommSemiring C] [Algebra A C] [Semiring D] [Semiring T] [Algebra A T]
  [Algebra C D]

/-- The **semilinear twist** of an algebra map `y : D →ₐ[C] C ⊗[A] T`, where `C` is a commutative
`A`-algebra, by a ring homomorphism `φ : E →+* D` semilinear over an `A`-algebra automorphism
`σ` of `C`, in the sense that `φ (c • e) = σ c • φ e`: the composite `(σ⁻¹ ⊗ T) ∘ y ∘ φ`. Neither
`y ∘ φ` nor `σ⁻¹ ⊗ T` is `C`-linear, but their composite is. -/
noncomputable def semilinearTwist {E : Type*} [Semiring E] [Algebra C E] (y : D →ₐ[C] C ⊗[A] T)
    (σ : C ≃ₐ[A] C) (φ : E →+* D) (hφ : ∀ c, φ (algebraMap C E c) = algebraMap C D (σ c)) :
    E →ₐ[C] C ⊗[A] T where
  toRingHom := (Algebra.TensorProduct.rTensor T (σ.symm : C →ₐ[A] C)).toRingHom.comp
    ((y : D →+* C ⊗[A] T).comp φ)
  commutes' c := by simp [hφ]

@[simp]
theorem semilinearTwist_apply {E : Type*} [Semiring E] [Algebra C E] (y : D →ₐ[C] C ⊗[A] T)
    (σ : C ≃ₐ[A] C) (φ : E →+* D) (hφ : ∀ c, φ (algebraMap C E c) = algebraMap C D (σ c))
    (e : E) :
    y.semilinearTwist σ φ hφ e = Algebra.TensorProduct.rTensor T (σ.symm : C →ₐ[A] C) (y (φ e)) :=
  (rfl)

end SemilinearTwist

section BaseChangeRingHom

variable {R S A B : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A]
  [Algebra R A] [Semiring B] [Algebra S B]

/-- The ring homomorphism `a ↦ f (1 ⊗ a)` from `A` to an `S`-algebra `B` underlying a homomorphism
of `S`-algebras `f : S ⊗[R] A →ₐ[S] B`. No `R`-algebra structure on `B` is needed. -/
noncomputable def baseChangeRingHom (f : S ⊗[R] A →ₐ[S] B) : A →+* B :=
  (f : S ⊗[R] A →+* B).comp Algebra.TensorProduct.includeRightRingHom

@[simp]
theorem baseChangeRingHom_apply (f : S ⊗[R] A →ₐ[S] B) (a : A) :
    f.baseChangeRingHom a = f (1 ⊗ₜ a) :=
  (rfl)

/-- The multiples of the image of `a` are the images of the tensors `s ⊗ a`. -/
theorem smul_baseChangeRingHom (f : S ⊗[R] A →ₐ[S] B) (s : S) (a : A) :
    s • f.baseChangeRingHom a = f (s ⊗ₜ a) := by
  rw [baseChangeRingHom_apply, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end BaseChangeRingHom

end AlgHom

namespace AlgEquiv

open scoped TensorProduct

variable {A B T S : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring T] [Semiring S]
  [Algebra A B] [Algebra A T] [Algebra B S] [Algebra T S]

/-- From a `T`-algebra equivalence `e : T ⊗[A] B ≃ₐ[T] S` sending `1 ⊗ b` to `algebraMap B S b`,
precomposing with `Algebra.TensorProduct.comm` produces a `B`-algebra equivalence
`B ⊗[A] T ≃ₐ[B] S`. -/
noncomputable def ofCommRight (e : T ⊗[A] B ≃ₐ[T] S)
    (he : ∀ b : B, e (1 ⊗ₜ[A] b) = algebraMap B S b) : B ⊗[A] T ≃ₐ[B] S :=
  AlgEquiv.ofCommutes
    (e := (Algebra.TensorProduct.comm A B T).toRingEquiv.trans e.toRingEquiv)
    fun b ↦ by simp [Algebra.TensorProduct.algebraMap_apply, he]

/-- `AlgEquiv.ofCommRight` swaps tensor factors and applies `e`. -/
@[simp]
theorem ofCommRight_apply (e : T ⊗[A] B ≃ₐ[T] S)
    (he : ∀ b : B, e (1 ⊗ₜ[A] b) = algebraMap B S b) (z : B ⊗[A] T) :
    e.ofCommRight he z = e (Algebra.TensorProduct.comm A B T z) := (rfl)

/-- The inverse of `AlgEquiv.ofCommRight` applies `e.symm` and swaps tensor factors. -/
@[simp]
theorem ofCommRight_symm_apply (e : T ⊗[A] B ≃ₐ[T] S)
    (he : ∀ b : B, e (1 ⊗ₜ[A] b) = algebraMap B S b) (s : S) :
    (e.ofCommRight he).symm s = (Algebra.TensorProduct.comm A B T).symm (e.symm s) := (rfl)

/-- In a tower `A → B → C`, when `e₁₃ : T ⊗[A] C ≃ₐ[T] S₂` factors through `e₁₂ : T ⊗[A] B ≃ₐ[T] S₁`
and `e₂₃ : S₁ ⊗[B] C ≃ₐ[S₁] S₂`, their swapped equivalences form a commutative
triangle with `Algebra.TensorProduct.cancelBaseChange`. -/
theorem ofCommRight_comp_lTensor {C S₁ S₂ : Type*} [CommSemiring C] [CommSemiring S₁]
    [Semiring S₂] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    [Algebra B S₁] [Algebra T S₁] [Algebra C S₂] [Algebra S₁ S₂] [Algebra T S₂]
    (e₁₂ : T ⊗[A] B ≃ₐ[T] S₁) (he₁₂ : ∀ b : B, e₁₂ (1 ⊗ₜ[A] b) = algebraMap B S₁ b)
    (e₂₃ : S₁ ⊗[B] C ≃ₐ[S₁] S₂) (he₂₃ : ∀ c : C, e₂₃ (1 ⊗ₜ[B] c) = algebraMap C S₂ c)
    (e₁₃ : T ⊗[A] C ≃ₐ[T] S₂) (he₁₃ : ∀ c : C, e₁₃ (1 ⊗ₜ[A] c) = algebraMap C S₂ c)
    (htower : ∀ (t : T) (c : C), e₁₃ (t ⊗ₜ[A] c) = e₂₃ (e₁₂ (t ⊗ₜ[A] 1) ⊗ₜ[B] c)) :
    (e₂₃.ofCommRight he₂₃ : C ⊗[B] S₁ →ₐ[C] S₂).comp
        (Algebra.TensorProduct.lTensor (S := C) C
          (e₁₂.ofCommRight he₁₂ : B ⊗[A] T →ₐ[B] S₁)) =
      (e₁₃.ofCommRight he₁₃ : C ⊗[A] T →ₐ[C] S₂).comp
        (Algebra.TensorProduct.cancelBaseChange A B C C T).toAlgHom := by
  refine AlgHom.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul c u =>
    induction u using TensorProduct.inductionOn with
    | tmul b t =>
      have hb : e₁₂ (t ⊗ₜ[A] b) = b • e₁₂ (t ⊗ₜ[A] 1) := by
        calc
          e₁₂ (t ⊗ₜ[A] b) = e₁₂ ((1 ⊗ₜ[A] b) * (t ⊗ₜ[A] 1)) := by simp
          _ = algebraMap B S₁ b * e₁₂ (t ⊗ₜ[A] 1) := by rw [map_mul, he₁₂]
          _ = b • e₁₂ (t ⊗ₜ[A] 1) := (Algebra.smul_def b _).symm
      simp [hb, htower]
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

end AlgEquiv

namespace AlgHom

/-- Extending scalars preserves centrality of the image of an algebra map. -/
theorem tensorProductMap_mul_comm
    {R T B C : Type*} [CommSemiring R] [CommSemiring T] [Semiring B] [Semiring C]
    [Algebra R T] [Algebra R B] [Algebra R C] (φ : B →ₐ[R] C)
    (hφ : ∀ b c, φ b * c = c * φ b)
    (x : TensorProduct R T B) (y : TensorProduct R T C) :
    Algebra.TensorProduct.map (AlgHom.id R T) φ x * y =
      y * Algebra.TensorProduct.map (AlgHom.id R T) φ x := by
  induction x using TensorProduct.inductionOn with
  | tmul t b =>
    induction y using TensorProduct.inductionOn with
    | tmul t' c =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, hφ, mul_comm t t']
    | add y z hy hz => simp only [mul_add, add_mul, hy, hz]
  | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]

/-- Generators of an algebra relative to an algebra map remain generators after scalar
extension, over the scalar extension of its coefficient algebra. The central-image hypothesis
supplies the coefficient-algebra structures even when the target semiring is noncommutative. -/
theorem adjoin_one_tmul_image_eq_top_of_map
    {R T B C : Type*} [CommSemiring R] [CommSemiring T] [CommSemiring B] [Semiring C]
    [Algebra R T] [Algebra R B] [Algebra R C] (φ : B →ₐ[R] C)
    (hφ : ∀ b c, φ b * c = c * φ b) (s : Set C)
    (hs : letI := φ.toRingHom.toAlgebra' hφ; Algebra.adjoin B s = ⊤) :
    let ψ := Algebra.TensorProduct.map (AlgHom.id R T) φ
    letI := ψ.toRingHom.toAlgebra' (φ.tensorProductMap_mul_comm hφ)
    Algebra.adjoin (TensorProduct R T B)
      ((fun c ↦ TensorProduct.tmul R (1 : T) c) '' s) = ⊤ := by
  let ψ := Algebra.TensorProduct.map (AlgHom.id R T) φ
  let := ψ.toRingHom.toAlgebra' (φ.tensorProductMap_mul_comm hφ)
  let D := Algebra.adjoin (TensorProduct R T B)
    ((fun c ↦ TensorProduct.tmul R (1 : T) c) '' s)
  have hright (c : C) : TensorProduct.tmul R (1 : T) c ∈ D := by
    let := φ.toRingHom.toAlgebra' hφ
    have hc : c ∈ Algebra.adjoin B s := by rw [hs]; trivial
    induction hc using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap b =>
      exact D.algebraMap_mem (TensorProduct.tmul R (1 : T) b)
    | add x y _ _ ihx ihy =>
      simpa only [TensorProduct.tmul_add] using D.add_mem ihx ihy
    | mul x y _ _ ihx ihy =>
      simpa only [Algebra.TensorProduct.tmul_mul_tmul, one_mul] using D.mul_mem ihx ihy
  apply top_unique
  intro z _
  change z ∈ D -- Expose membership in the named adjoin before tensor induction.
  induction z using TensorProduct.inductionOn with
  | tmul t c =>
    have ht : TensorProduct.tmul R t (1 : C) ∈ D := by
      have heq :
          algebraMap (TensorProduct R T B) (TensorProduct R T C)
            (TensorProduct.tmul R t (1 : B)) =
          TensorProduct.tmul R t (1 : C) := by
        -- Expose the algebra map induced by the relative tensor homomorphism.
        change ψ (TensorProduct.tmul R t (1 : B)) = _
        simp only [ψ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
      rw [← heq]
      exact D.algebraMap_mem _
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using
      D.mul_mem ht (hright c)
  | add x y ihx ihy => exact D.add_mem (ihx trivial) (ihy trivial)

end AlgHom
