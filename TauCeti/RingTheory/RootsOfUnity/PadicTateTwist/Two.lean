/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist
public import TauCeti.Topology.Algebra.Module.ModuleTopology
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Topology.Algebra.Module.Compact
import TauCeti.Algebra.Group.TypeTags.Hom
import TauCeti.Topology.Algebra.Module.AutomaticContinuity

/-!
# The second `p`-adic Tate twist

For a domain `Ω` the second `p`-adic Tate twist is `ℤ_p(2) = ℤ_p(1) ⊗ ℤ_p(1)`, the tensor square
over `ℤ_p` of `ℤ_p(1) = lim μ_{p^n}(Ω)`. It is a finitely generated free `ℤ_p`-module, and with its
`ℤ_p`-module topology it is compact and Hausdorff. If `Ω` is an algebra over `F`, then its
`F`-automorphisms act diagonally, `σ (x ⊗ y) = σ x ⊗ σ y`, which is multiplication by the square of
the cyclotomic character. For an extension of fields this action of `Gal(Ω/F)` is jointly
continuous.

For `Ω` a separable closure of `F` and `p` invertible in `F`, this is the coefficient module of the
adic Tate symbol on `K₂(F)`. The canonical isomorphism `ℤ_p(2) ≅ lim μ_{p^n}^{⊗2}` depends on no
choice of roots of unity, and neither does the definition here.

## Main definitions

* `TauCeti.PadicTateTwistTwo p Ω`: the module `ℤ_p(2)`, with its topology and Galois action.
* `TauCeti.PadicTateTwistTwo.tmul`: the pairing `ℤ_p(1) × ℤ_p(1) → ℤ_p(2)`, `(x, y) ↦ x ⊗ y`.
* `TauCeti.PadicTateTwistTwo.equivTensorProduct`: the `ℤ_p`-linear identification of `ℤ_p(2)` with
  the tensor square.
* `TauCeti.PadicTateTwistTwo.lift`: the additive map out of `ℤ_p(2)` given by a `ℤ_p`-balanced
  pairing.
* `TauCeti.PadicTateTwistTwo.map`: the `ℤ_p`-linear map `ℤ_p(2) → ℤ_p(2)` induced by a homomorphism
  `Ω → Ω'`, and `TauCeti.PadicTateTwistTwo.mapEquiv` for an isomorphism.

## Main results

* `TauCeti.PadicTateTwistTwo.eq_lift`: the universal property, uniqueness of `lift`;
  `TauCeti.PadicTateTwistTwo.addMonoidHom_ext` is the corresponding extensionality lemma.
* `TauCeti.PadicTateTwistTwo.map_bijective_of_isSepClosed`: an extension of a separably closed field
  to a domain induces a bijection on `ℤ_p(2)`.
* `TauCeti.PadicTateTwistTwo.galois_smul_tmul`: the Galois action is diagonal.
* `TauCeti.PadicTateTwistTwo.smul_eq_cyclotomicCharacter_sq_smul`: it is multiplication by the
  square of the cyclotomic character.
* `TauCeti.PadicTateTwistTwo.continuous_tmul`: the pairing is jointly continuous.
* `TauCeti.PadicTateTwistTwo.map_galois_smul`: `map f` intertwines automorphisms that `f`
  intertwines.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §1.
-/

public section

noncomputable section

namespace TauCeti

open scoped TensorProduct TauCeti.ModuleTopology

variable (p : ℕ) [Fact p.Prime] (Ω : Type*)

section Basic

variable [CommMonoid Ω]

/-- The second `p`-adic Tate twist `ℤ_p(2) = ℤ_p(1) ⊗ ℤ_p(1)`. It is a separate definition because
the Galois group acts on it diagonally, not through the first factor. -/
def PadicTateTwistTwo : Type _ := PadicTateTwist p Ω ⊗[ℤ_[p]] PadicTateTwist p Ω

namespace PadicTateTwistTwo

instance : AddCommGroup (PadicTateTwistTwo p Ω) :=
  inferInstanceAs (AddCommGroup (PadicTateTwist p Ω ⊗[ℤ_[p]] PadicTateTwist p Ω))

instance : Module ℤ_[p] (PadicTateTwistTwo p Ω) :=
  inferInstanceAs (Module ℤ_[p] (PadicTateTwist p Ω ⊗[ℤ_[p]] PadicTateTwist p Ω))

/-- `ℤ_p(2)` carries the `ℤ_p`-module topology. -/
instance : TopologicalSpace (PadicTateTwistTwo p Ω) := moduleTopology ℤ_[p] _

instance : IsModuleTopology ℤ_[p] (PadicTateTwistTwo p Ω) := ⟨rfl⟩

instance : IsTopologicalAddGroup (PadicTateTwistTwo p Ω) :=
  IsModuleTopology.isTopologicalAddGroup ℤ_[p] _

variable {p Ω}

variable (p Ω) in
/-- The pairing `ℤ_p(1) × ℤ_p(1) → ℤ_p(2)`, `(x, y) ↦ x ⊗ y`. -/
def tmul : PadicTateTwist p Ω →+ PadicTateTwist p Ω →+ PadicTateTwistTwo p Ω :=
  LinearMap.toAddMonoidHom'.comp (TensorProduct.mk ℤ_[p] _ _).toAddMonoidHom

-- `PadicTateTwistTwo p Ω` is by definition the tensor product, and `tmul p Ω x y` is by definition
-- `x ⊗ₜ y`. The next proofs, up to `lift_tmul`, quote the lemmas on `TensorProduct` through this
-- identification.

variable (p Ω) in
/-- The identification of `ℤ_p(2)` with the tensor square `ℤ_p(1) ⊗ ℤ_p(1)`, as `ℤ_p`-modules. -/
def equivTensorProduct :
    PadicTateTwistTwo p Ω ≃ₗ[ℤ_[p]] PadicTateTwist p Ω ⊗[ℤ_[p]] PadicTateTwist p Ω :=
  LinearEquiv.refl _ _

@[simp]
theorem equivTensorProduct_tmul (x y : PadicTateTwist p Ω) :
    equivTensorProduct p Ω (tmul p Ω x y) = x ⊗ₜ y :=
  (rfl)

@[simp]
theorem equivTensorProduct_symm_tmul (x y : PadicTateTwist p Ω) :
    (equivTensorProduct p Ω).symm (x ⊗ₜ y) = tmul p Ω x y :=
  (rfl)

/-- The pairing is `ℤ_p`-linear in the second variable. -/
@[simp]
theorem tmul_smul (a : ℤ_[p]) (x y : PadicTateTwist p Ω) :
    tmul p Ω x (a • y) = a • tmul p Ω x y :=
  TensorProduct.tmul_smul a x y

/-- The pairing is `ℤ_p`-linear in the first variable. As a `simp` lemma this is used from right to
left, so that `simp` moves scalars out of both variables. -/
@[simp ←]
theorem smul_tmul' (a : ℤ_[p]) (x y : PadicTateTwist p Ω) :
    a • tmul p Ω x y = tmul p Ω (a • x) y :=
  TensorProduct.smul_tmul' a x y

/-- `ℤ_p(2)` is generated by the elements `x ⊗ y`. -/
@[elab_as_elim]
theorem induction_on {motive : PadicTateTwistTwo p Ω → Prop} (z : PadicTateTwistTwo p Ω)
    (tmul : ∀ x y, motive (tmul p Ω x y)) (add : ∀ z w, motive z → motive w → motive (z + w)) :
    motive z :=
  TensorProduct.inductionOn z tmul add

/-- Additive maps out of `ℤ_p(2)` are determined by their values on the elements `x ⊗ y`. -/
@[ext]
theorem addMonoidHom_ext {D : Type*} [AddCommGroup D] {φ ψ : PadicTateTwistTwo p Ω →+ D}
    (h : ∀ x y, φ (tmul p Ω x y) = ψ (tmul p Ω x y)) : φ = ψ :=
  AddMonoidHom.ext fun z ↦ by
    induction z using induction_on with
    | tmul x y => exact h x y
    | add z w hz hw => rw [map_add, map_add, hz, hw]

section Lift

variable {D : Type*} [AddCommGroup D] (f : PadicTateTwist p Ω →+ PadicTateTwist p Ω →+ D)
  (hf : ∀ (a : ℤ_[p]) (x y : PadicTateTwist p Ω), f (a • x) y = f x (a • y))

/-- The additive map `ℤ_p(2) → D`, `x ⊗ y ↦ f x y`, given by a `ℤ_p`-balanced pairing `f`. -/
def lift : PadicTateTwistTwo p Ω →+ D := TensorProduct.liftAddHom f hf

@[simp]
theorem lift_tmul (x y : PadicTateTwist p Ω) : lift f hf (tmul p Ω x y) = f x y :=
  TensorProduct.liftAddHom_tmul f hf x y

/-- `lift f` is the only additive map `ℤ_p(2) → D` sending `x ⊗ y` to `f x y`. -/
theorem eq_lift {φ : PadicTateTwistTwo p Ω →+ D} (hφ : ∀ x y, φ (tmul p Ω x y) = f x y) :
    φ = lift f hf :=
  addMonoidHom_ext fun x y ↦ by rw [hφ, lift_tmul]

end Lift

section Map

variable {Ω' Ω'' : Type*} [CommMonoid Ω'] [CommMonoid Ω'']

/-- The `ℤ_p`-linear map `ℤ_p(2) → ℤ_p(2)` induced by a homomorphism `f : Ω → Ω'`: the tensor square
of the map `ℤ_p(1) → ℤ_p(1)` that `f` induces on compatible systems of roots of unity. -/
def map (f : Ω →* Ω') : PadicTateTwistTwo p Ω →ₗ[ℤ_[p]] PadicTateTwistTwo p Ω' :=
  (equivTensorProduct p Ω').symm.toLinearMap ∘ₗ
    TensorProduct.map (TateModule.mapLinearMap (Units.map f).toAdditive)
      (TateModule.mapLinearMap (Units.map f).toAdditive) ∘ₗ (equivTensorProduct p Ω).toLinearMap

@[simp]
theorem map_tmul (f : Ω →* Ω') (x y : PadicTateTwist p Ω) :
    map f (tmul p Ω x y) = tmul p Ω' (TateModule.map (Units.map f).toAdditive x)
      (TateModule.map (Units.map f).toAdditive y) := by
  simp [map]

@[simp]
theorem map_id : map (p := p) (MonoidHom.id Ω) = LinearMap.id :=
  LinearMap.toAddMonoidHom_injective <| addMonoidHom_ext fun x y ↦ by simp

theorem map_comp (g : Ω' →* Ω'') (f : Ω →* Ω') :
    map (p := p) (g.comp f) = map g ∘ₗ map f :=
  LinearMap.toAddMonoidHom_injective <| addMonoidHom_ext fun x y ↦ by simp [Units.map_comp]

@[simp]
theorem map_map (g : Ω' →* Ω'') (f : Ω →* Ω') (z : PadicTateTwistTwo p Ω) :
    map g (map f z) = map (g.comp f) z := by
  rw [map_comp, LinearMap.comp_apply]

/-- The map induced on `ℤ_p(2)` is continuous. -/
theorem continuous_map (f : Ω →* Ω') : Continuous (map (p := p) f) :=
  IsModuleTopology.continuous_of_linearMap _

/-- If `f` induces a bijection on `ℤ_p(1)`, then it induces one on `ℤ_p(2)`. -/
theorem map_bijective {f : Ω →* Ω'}
    (hf : Function.Bijective (TateModule.map (p := p) (Units.map f).toAdditive)) :
    Function.Bijective (map (p := p) f) := by
  let e := LinearEquiv.ofBijective (TateModule.mapLinearMap (p := p) (Units.map f).toAdditive) <| by
    rwa [funext (TateModule.mapLinearMap_apply _)]
  have h : map (p := p) f =
      ((equivTensorProduct p Ω).trans ((TensorProduct.congr e e).trans
        (equivTensorProduct p Ω').symm)).toLinearMap :=
    LinearMap.toAddMonoidHom_injective <| addMonoidHom_ext fun x y ↦ by simp [e]
  rw [h]
  exact LinearEquiv.bijective _

/-- An extension of a separably closed field to a domain induces a bijection on `ℤ_p(2)`. -/
theorem map_bijective_of_isSepClosed {Ω Ω' : Type*} [Field Ω] [IsSepClosed Ω] [CommRing Ω']
    [IsDomain Ω'] (f : Ω →+* Ω') : Function.Bijective (map (p := p) (f : Ω →* Ω')) :=
  map_bijective (PadicTateTwist.map_bijective_of_isSepClosed f)

/-- The `ℤ_p`-linear equivalence `ℤ_p(2) ≃ ℤ_p(2)` induced by an isomorphism `e : Ω ≃* Ω'`. -/
def mapEquiv (e : Ω ≃* Ω') : PadicTateTwistTwo p Ω ≃ₗ[ℤ_[p]] PadicTateTwistTwo p Ω' :=
  LinearEquiv.ofLinearMap (map e.toMonoidHom) (map e.symm.toMonoidHom)
    (by rw [← map_comp, MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_eq_coe,
      MulEquiv.toMonoidHom_comp_toMonoidHom_symm, map_id])
    (by rw [← map_comp, MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_eq_coe,
      MulEquiv.toMonoidHom_symm_comp_toMonoidHom, map_id])

@[simp]
theorem mapEquiv_apply (e : Ω ≃* Ω') (z : PadicTateTwistTwo p Ω) :
    mapEquiv e z = map (e : Ω →* Ω') z :=
  (rfl)

@[simp]
theorem mapEquiv_symm (e : Ω ≃* Ω') : (mapEquiv (p := p) e).symm = mapEquiv e.symm :=
  (rfl)

/-- The equivalence induced on `ℤ_p(2)` is continuous, and so is its inverse, by
`TauCeti.PadicTateTwistTwo.mapEquiv_symm`. -/
theorem continuous_mapEquiv (e : Ω ≃* Ω') : Continuous (mapEquiv (p := p) e) :=
  IsModuleTopology.continuous_of_linearMap (mapEquiv (p := p) e).toLinearMap

end Map

end PadicTateTwistTwo

end Basic

namespace PadicTateTwistTwo

section Domain

variable [CommRing Ω] [IsDomain Ω]

instance : Module.Free ℤ_[p] (PadicTateTwistTwo p Ω) :=
  inferInstanceAs (Module.Free ℤ_[p] (PadicTateTwist p Ω ⊗[ℤ_[p]] PadicTateTwist p Ω))

instance : Module.Finite ℤ_[p] (PadicTateTwistTwo p Ω) :=
  inferInstanceAs (Module.Finite ℤ_[p] (PadicTateTwist p Ω ⊗[ℤ_[p]] PadicTateTwist p Ω))

instance : T2Space (PadicTateTwistTwo p Ω) := t2Space_moduleTopology

instance : CompactSpace (PadicTateTwistTwo p Ω) :=
  Module.Finite.compactSpace ℤ_[p] _

variable {p Ω}

/-- The pairing `ℤ_p(1) × ℤ_p(1) → ℤ_p(2)` is jointly continuous. -/
theorem continuous_tmul :
    Continuous fun q : PadicTateTwist p Ω × PadicTateTwist p Ω ↦ tmul p Ω q.1 q.2 := by
  have : IsModuleTopology ℤ_[p] (PadicTateTwist p Ω) := isModuleTopology_of_finite_of_compactSpace
  let B : PadicTateTwist p Ω →ₗ[ℤ_[p]] PadicTateTwist p Ω →ₗ[ℤ_[p]] PadicTateTwistTwo p Ω :=
    TensorProduct.mk ℤ_[p] _ _
  -- by definition `tmul` has the same underlying function as `B`
  exact IsModuleTopology.continuous_bilinear_of_finite_left B

end Domain

section Galois

variable {p Ω}

variable {F : Type*} [CommSemiring F] [CommSemiring Ω] [Algebra F Ω]

/-- The automorphisms of an `F`-algebra `Ω` act diagonally on `ℤ_p(2)`, `σ (x ⊗ y) = σ x ⊗ σ y`:
this is the tensor square of their representation on `ℤ_p(1)`. -/
instance : DistribMulAction (Ω ≃ₐ[F] Ω) (PadicTateTwistTwo p Ω) :=
  letI : DistribMulAction (Ω ≃ₐ[F] Ω) (PadicTateTwist p Ω ⊗[ℤ_[p]] PadicTateTwist p Ω) :=
    DistribMulAction.compHom _ (Representation.tprod
      (PadicTateTwist.galoisRepresentation (p := p) (F := F) (K := Ω))
      PadicTateTwist.galoisRepresentation)
  inferInstanceAs (DistribMulAction (Ω ≃ₐ[F] Ω) (PadicTateTwist p Ω ⊗[ℤ_[p]] PadicTateTwist p Ω))

/-- The Galois action on `ℤ_p(2)` is diagonal. -/
@[simp]
theorem galois_smul_tmul (σ : Ω ≃ₐ[F] Ω) (x y : PadicTateTwist p Ω) :
    σ • tmul p Ω x y = tmul p Ω (σ • x) (σ • y) := by
  rw [← PadicTateTwist.galoisRepresentation_apply, ← PadicTateTwist.galoisRepresentation_apply]
  -- the instance is `DistribMulAction.compHom` of the tensor square of the representation, which
  -- is `TensorProduct.map` on underlying maps
  rfl

/-- **The map induced on `ℤ_p(2)` is equivariant**: if `f : Ω → Ω'` intertwines an automorphism `σ`
of `Ω` with an automorphism `σ'` of `Ω'`, then so does `map f`. -/
theorem map_galois_smul {F' Ω' : Type*} [CommSemiring F'] [CommSemiring Ω'] [Algebra F' Ω']
    {f : Ω →* Ω'} {σ : Ω ≃ₐ[F] Ω} {σ' : Ω' ≃ₐ[F'] Ω'} (h : ∀ x, f (σ x) = σ' (f x))
    (z : PadicTateTwistTwo p Ω) : map f (σ • z) = σ' • map f z := by
  have hu (a : Additive Ωˣ) :
      (Units.map f).toAdditive (σ • a) = σ' • (Units.map f).toAdditive a :=
    Additive.toMul.injective (Units.ext (by simpa using h _))
  induction z using induction_on with
  | tmul x y =>
    rw [galois_smul_tmul, map_tmul, map_tmul, galois_smul_tmul,
      TateModule.map_smul_of_equivariant hu, TateModule.map_smul_of_equivariant hu]
  | add z w hz hw => simp only [smul_add, map_add, hz, hw]

/-- The Galois action on `ℤ_p(2)` is `ℤ_p`-linear. -/
instance : SMulCommClass (Ω ≃ₐ[F] Ω) ℤ_[p] (PadicTateTwistTwo p Ω) where
  smul_comm σ a z := by
    induction z using induction_on with
    | tmul x y =>
      rw [smul_tmul', galois_smul_tmul, galois_smul_tmul, smul_comm σ a x, smul_tmul']
    | add z w hz hw => simp only [smul_add, hz, hw]

/-- **The automorphisms of a domain `Ω` over `F` act on `ℤ_p(2)` through the square of the
cyclotomic character.** -/
theorem smul_eq_cyclotomicCharacter_sq_smul {Ω : Type*} [CommRing Ω] [IsDomain Ω] [Algebra F Ω]
    (σ : Ω ≃ₐ[F] Ω) (z : PadicTateTwistTwo p Ω) :
    σ • z = ((cyclotomicCharacter Ω p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) ^ 2 • z := by
  induction z using induction_on with
  | tmul x y =>
    rw [galois_smul_tmul, PadicTateTwist.smul_eq_cyclotomicCharacter_smul,
      PadicTateTwist.smul_eq_cyclotomicCharacter_smul, ← smul_tmul', tmul_smul, smul_smul, sq]
  | add z w hz hw => rw [smul_add, smul_add, hz, hw]

/-- The Galois action on `ℤ_p(2)` is jointly continuous, for every field extension `Ω/F`. -/
instance {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] :
    ContinuousSMul (Ω ≃ₐ[F] Ω) (PadicTateTwistTwo p Ω) where
  continuous_smul := by
    have hχ : Continuous fun σ : Ω ≃ₐ[F] Ω ↦
        ((cyclotomicCharacter Ω p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) :=
      Units.continuous_val.comp (cyclotomicCharacter.continuous p F Ω)
    simp_rw [smul_eq_cyclotomicCharacter_sq_smul]
    exact ((hχ.comp continuous_fst).pow 2).smul continuous_snd

end Galois

end PadicTateTwistTwo

end TauCeti

end
