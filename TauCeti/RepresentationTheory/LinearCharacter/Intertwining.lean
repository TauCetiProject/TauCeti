/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.GFinite
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
public import TauCeti.RepresentationTheory.LinearCharacter.WeightSpace
import Mathlib.RingTheory.FiniteType
import TauCeti.RingTheory.Artinian.Socle
import TauCeti.RingTheory.Support.Fiber

/-!
# Intertwining maps between tensor products of lines

Let `χ : G →* kˣ` be a linear character and `Representation.ofLinearCharacter χ` its line. An
intertwining map out of the line of `χ` into a representation `τ` is determined by the image of
`1`, which is a vector on which `G` acts through `χ`; conversely every such vector `u` gives the
intertwining map `c ↦ c • u`. So `Hom_G(χ, τ)` is the weight space of `χ` in `τ`.

The tensor product of the lines of `χ₁` and `χ₂` is the line of `χ₁ χ₂`, along the multiplication
`k ⊗ k ≃ k` (`Representation.ofLinearCharacterTprodEquiv`). Combining the two, the intertwining
maps `χ₁ ⊗ χ₂ → τ` are identified with the weight space of `χ₁ χ₂` in `τ` by evaluation at
`1 ⊗ 1`. For a third line `ψ` this is the simplest model space `Hom_G(χ₁ ⊗ χ₂, ψ)` of a
restriction problem:

* if `χ₁ χ₂ = ψ`, evaluation at `1 ⊗ 1` is a linear equivalence with `k`, whose inverse sends `c`
  to `x ⊗ y ↦ x * y * c`; in particular the model has rank `1`;
* if `χ₁ χ₂ ≠ ψ` and `k` has no zero divisors, the model is zero.

For instance, the circle group `U(1)` acting on two lines by `z` and `z⁻¹` has a one-dimensional
space of invariant functionals on their tensor product, while acting by `z` on both lines it has
none. More generally, over a commutative ring without zero divisors, an intertwining map from
any representation to the line of `ψ` vanishes on every vector fixed by some `g` with `ψ g ≠ 1`;
in particular an intertwining map `ρ ⊗ σ → ψ` vanishes on `v ⊗ w` as soon as some such `g` fixes
`v` and `w`.

Dually, for a representation `ρ` of a group, an intertwining map from `ρ` to the line of `χ` is a
linear form `ℓ` with `ℓ (ρ g v) = χ g * ℓ v`, that is, a `χ⁻¹`-eigenvector of the contragredient
of `ρ`.

A finitely generated representation of a commutative group over an algebraically closed field has
such a form for some `χ`, as soon as it has a nonzero vector whose stabilizer has a finitely
generated quotient; the representation need not be finite-dimensional. Conversely, if such a form
for `χ` is nonzero at a vector whose orbit spans a finite-dimensional space, then `χ` has a nonzero
eigenvector in the representation.

## Main definitions

* `Representation.intertwiningMapOfLinearCharacterEquiv`: `Hom_G(χ, τ)` is the weight space of
  `χ` in `τ`, by evaluation at `1`.
* `Representation.dualCharEigenspaceEquiv`: `Hom_G(ρ, χ)` is the `χ⁻¹`-eigenspace of the
  contragredient of `ρ`.
* `Representation.intertwiningMapOfLinearCharacterTprodEquiv`: `Hom_G(χ₁ ⊗ χ₂, τ)` is the weight
  space of `χ₁ χ₂` in `τ`, by evaluation at `1 ⊗ 1`.
* `Representation.intertwiningMapOfLinearCharacterTprodEquivOfMulEq`: for `χ₁ χ₂ = ψ`,
  `Hom_G(χ₁ ⊗ χ₂, ψ)` is `k`, by evaluation at `1 ⊗ 1`.

## Main results

* `Representation.subsingleton_intertwiningMap_ofLinearCharacter_tprod`: for `χ₁ χ₂ ≠ ψ`, the
  only intertwining map `χ₁ ⊗ χ₂ → ψ` is zero.
* `Representation.finrank_intertwiningMap_ofLinearCharacter_tprod`: over a commutative domain, the
  space of intertwining maps `χ₁ ⊗ χ₂ → ψ` has `finrank` `1` if `χ₁ χ₂ = ψ` and `0` otherwise.
* `Representation.IntertwiningMap.apply_eq_zero_of_apply_eq_self`: an intertwining map into the
  line of `ψ` vanishes on every vector fixed by some `g` with `ψ g ≠ 1`;
  `Representation.IntertwiningMap.apply_tmul_eq_zero_of_apply_eq_self` is its form on `v ⊗ w`.
* `Representation.exists_linearCharacter_intertwiningMap_ne_zero`: a finitely generated
  representation of a commutative group over an algebraically closed field has a nonzero
  intertwining map to the line of a character that is trivial on the stabilizer of a given nonzero
  vector, if the quotient by this stabilizer is finitely generated.
* `Representation.IntertwiningMap.exists_ne_zero_forall_apply_eq_smul`: for a representation of a
  commutative group over a field, if an intertwining map to the line of `χ` is nonzero at a
  `G`-finite vector, then there is a nonzero `χ`-eigenvector.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical L-values,
  and restriction problems in the representation theory of classical groups*, Astérisque 346
  (2012), §14.
-/

public section

open Module TensorProduct

namespace Representation

variable {k G U : Type*} [Monoid G]

section CommSemiring

variable [CommSemiring k] [AddCommMonoid U] [Module k U]

/-- **Intertwining maps out of a line are weight vectors.** An intertwining map from the line of a
linear character `χ` to a representation `τ` is determined by the image of `1`, which lies in the
weight space of `χ`; the inverse sends a weight vector `u` to `c ↦ c • u`. -/
noncomputable def intertwiningMapOfLinearCharacterEquiv (χ : G →* kˣ)
    (τ : Representation k G U) :
    IntertwiningMap (ofLinearCharacter χ) τ ≃ₗ[k] τ.weightSpace ((Units.coeHom k).comp χ) where
  toFun f := ⟨f 1, mem_weightSpace.2 fun g ↦ by simp [← f.isIntertwining, ← map_smul]⟩
  invFun u := (LinearMap.toSpanSingleton k U u).intertwiningMap_of_isIntertwiningMap _ _
    fun g c ↦ by
      have hu := mem_weightSpace.1 u.property g
      simp only [MonoidHom.comp_apply, Units.coeHom_apply] at hu
      simp [map_smul, hu, smul_smul, mul_comm]
  map_add' f f' := rfl
  map_smul' c f := rfl
  left_inv f := IntertwiningMap.ext <| LinearMap.ext fun c ↦ by
    simp [← map_smul]
  right_inv u := Subtype.ext (by simp)

@[simp]
theorem coe_intertwiningMapOfLinearCharacterEquiv_apply (χ : G →* kˣ)
    (τ : Representation k G U) (f : IntertwiningMap (ofLinearCharacter χ) τ) :
    (intertwiningMapOfLinearCharacterEquiv χ τ f : U) = f 1 :=
  (rfl)

@[simp]
theorem intertwiningMapOfLinearCharacterEquiv_symm_apply_apply (χ : G →* kˣ)
    (τ : Representation k G U) (u : τ.weightSpace ((Units.coeHom k).comp χ)) (c : k) :
    (intertwiningMapOfLinearCharacterEquiv χ τ).symm u c = c • (u : U) :=
  (rfl)

/-- **Intertwining maps out of a tensor product of two lines are weight vectors.** Evaluation at
`1 ⊗ 1` identifies the intertwining maps from the tensor product of the lines of `χ₁` and `χ₂` to
a representation `τ` with the weight space of `χ₁ χ₂` in `τ`. -/
noncomputable def intertwiningMapOfLinearCharacterTprodEquiv (χ₁ χ₂ : G →* kˣ)
    (τ : Representation k G U) :
    IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂)) τ ≃ₗ[k]
      τ.weightSpace ((Units.coeHom k).comp (χ₁ * χ₂)) :=
  (Equiv.intertwiningMapCongr (ofLinearCharacterTprodEquiv χ₁ χ₂) (Equiv.refl τ)).trans
    (intertwiningMapOfLinearCharacterEquiv (χ₁ * χ₂) τ)

@[simp]
theorem coe_intertwiningMapOfLinearCharacterTprodEquiv_apply (χ₁ χ₂ : G →* kˣ)
    (τ : Representation k G U)
    (f : IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂)) τ) :
    (intertwiningMapOfLinearCharacterTprodEquiv χ₁ χ₂ τ f : U) = f (1 ⊗ₜ 1) := by
  simp [intertwiningMapOfLinearCharacterTprodEquiv]

@[simp]
theorem intertwiningMapOfLinearCharacterTprodEquiv_symm_apply_tmul (χ₁ χ₂ : G →* kˣ)
    (τ : Representation k G U) (u : τ.weightSpace ((Units.coeHom k).comp (χ₁ * χ₂))) (x y : k) :
    (intertwiningMapOfLinearCharacterTprodEquiv χ₁ χ₂ τ).symm u (x ⊗ₜ y) = (x * y) • (u : U) := by
  simp [intertwiningMapOfLinearCharacterTprodEquiv]

/-- **The model `Hom_G(χ₁ ⊗ χ₂, ψ)` is a line when `χ₁ χ₂ = ψ`.** Evaluation at `1 ⊗ 1` identifies
the intertwining maps from the tensor product of the lines of `χ₁` and `χ₂` to the line of `ψ`
with `k`; the inverse sends `c` to the map `x ⊗ y ↦ x * y * c`. -/
noncomputable def intertwiningMapOfLinearCharacterTprodEquivOfMulEq {χ₁ χ₂ ψ : G →* kˣ}
    (h : χ₁ * χ₂ = ψ) :
    IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂)) (ofLinearCharacter ψ)
      ≃ₗ[k] k :=
  (intertwiningMapOfLinearCharacterTprodEquiv χ₁ χ₂ (ofLinearCharacter ψ)).trans
    (LinearEquiv.ofTop _ (h ▸ weightSpace_ofLinearCharacter_self (χ₁ * χ₂)))

@[simp]
theorem intertwiningMapOfLinearCharacterTprodEquivOfMulEq_apply {χ₁ χ₂ ψ : G →* kˣ}
    (h : χ₁ * χ₂ = ψ)
    (f : IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂))
      (ofLinearCharacter ψ)) :
    intertwiningMapOfLinearCharacterTprodEquivOfMulEq h f = f (1 ⊗ₜ 1) := by
  simp [intertwiningMapOfLinearCharacterTprodEquivOfMulEq]

@[simp]
theorem intertwiningMapOfLinearCharacterTprodEquivOfMulEq_symm_apply_tmul {χ₁ χ₂ ψ : G →* kˣ}
    (h : χ₁ * χ₂ = ψ) (c x y : k) :
    (intertwiningMapOfLinearCharacterTprodEquivOfMulEq h).symm c (x ⊗ₜ y) = x * y * c := by
  simp [intertwiningMapOfLinearCharacterTprodEquivOfMulEq, LinearEquiv.ofTop_symm_apply]

end CommSemiring

section CommRing

variable [CommRing k] [NoZeroDivisors k]

/-- **The model `Hom_G(χ₁ ⊗ χ₂, ψ)` is zero when `χ₁ χ₂ ≠ ψ`**, over a commutative ring without zero
divisors: the image of `1 ⊗ 1` would be a nonzero vector of the line of `ψ` on which `G` acts
through `χ₁ χ₂`. -/
theorem subsingleton_intertwiningMap_ofLinearCharacter_tprod {χ₁ χ₂ ψ : G →* kˣ}
    (h : χ₁ * χ₂ ≠ ψ) :
    Subsingleton
      (IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂))
        (ofLinearCharacter ψ)) := by
  have : Subsingleton
      ((ofLinearCharacter ψ).weightSpace ((Units.coeHom k).comp (χ₁ * χ₂))) := by
    rw [weightSpace_ofLinearCharacter_eq_bot (Ne.symm h)]
    infer_instance
  exact
    (intertwiningMapOfLinearCharacterTprodEquiv χ₁ χ₂ (ofLinearCharacter ψ)).toEquiv.subsingleton

/-- **Equivariant functionals vanish on vectors fixed by an element acting nontrivially on the
target line.** If `g` fixes `x` and `ψ g ≠ 1`, every intertwining map from `ρ` to the line of `ψ`
vanishes on `x`. -/
theorem IntertwiningMap.apply_eq_zero_of_apply_eq_self {V : Type*} [AddCommMonoid V] [Module k V]
    {ρ : Representation k G V} {ψ : G →* kˣ} (f : IntertwiningMap ρ (ofLinearCharacter ψ))
    {g : G} (hψ : ψ g ≠ 1) {x : V} (hx : ρ g x = x) : f x = 0 := by
  have h := IntertwiningMap.isIntertwining _ _ f g x
  rw [hx, ofLinearCharacter_apply] at h
  have h' : ((ψ g : k) - 1) * f x = 0 := by linear_combination -h
  exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 fun h1 ↦ hψ (Units.val_eq_one.1 h1))

/-- **Equivariant functionals on a tensor product vanish on pure tensors of fixed vectors.** If `g`
fixes `v` and `w` and `ψ g ≠ 1`, every intertwining map from `ρ ⊗ σ` to the line of `ψ` vanishes
on `v ⊗ w`. -/
theorem IntertwiningMap.apply_tmul_eq_zero_of_apply_eq_self {V W : Type*} [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} {ψ : G →* kˣ}
    (f : IntertwiningMap (ρ.tprod σ) (ofLinearCharacter ψ)) {g : G} (hψ : ψ g ≠ 1) {v : V}
    {w : W} (hv : ρ g v = v) (hw : σ g w = w) : f (v ⊗ₜ w) = 0 :=
  f.apply_eq_zero_of_apply_eq_self hψ (by rw [tprod_apply, map_tmul, hv, hw])

end CommRing

/-- **The dimension of the model `Hom_G(χ₁ ⊗ χ₂, ψ)`.** Over a commutative domain, the
intertwining maps from the tensor product of the lines of `χ₁` and `χ₂` to the line of `ψ` have
`finrank` `1` if `χ₁ χ₂ = ψ` and `0` otherwise. -/
theorem finrank_intertwiningMap_ofLinearCharacter_tprod [CommRing k] [IsDomain k]
    (χ₁ χ₂ ψ : G →* kˣ)
    [Decidable (χ₁ * χ₂ = ψ)] :
    finrank k
        (IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂))
          (ofLinearCharacter ψ)) =
      if χ₁ * χ₂ = ψ then 1 else 0 := by
  split_ifs with h
  · rw [(intertwiningMapOfLinearCharacterTprodEquivOfMulEq h).finrank_eq, finrank_self]
  · have := subsingleton_intertwiningMap_ofLinearCharacter_tprod h
    exact finrank_zero_of_subsingleton

section Dual

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- **Equivariant functionals are eigenvectors of the contragredient.** The linear forms `ℓ` with
`ℓ (ρ g v) = χ g * ℓ v` are the intertwining maps from `ρ` to the line of `χ`. -/
def dualCharEigenspaceEquiv (ρ : Representation k G V) (χ : G →* kˣ) :
    ρ.dual.charEigenspace χ⁻¹ ≃ₗ[k] IntertwiningMap ρ (ofLinearCharacter χ) where
  toFun ℓ := (ℓ : Dual k V).intertwiningMap_of_isIntertwiningMap _ _ fun g v ↦ by
    simpa using (mem_charEigenspace_dual_iff ρ χ⁻¹).1 ℓ.property g v
  invFun f := ⟨f.toLinearMap, (mem_charEigenspace_dual_iff ρ χ⁻¹).2 fun g v ↦ by
    simpa using f.isIntertwining _ _ g v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem dualCharEigenspaceEquiv_apply_apply (ρ : Representation k G V) (χ : G →* kˣ)
    (ℓ : ρ.dual.charEigenspace χ⁻¹) (v : V) :
    dualCharEigenspaceEquiv ρ χ ℓ v = (ℓ : Dual k V) v :=
  (rfl)

@[simp]
theorem coe_dualCharEigenspaceEquiv_symm_apply (ρ : Representation k G V) (χ : G →* kˣ)
    (f : IntertwiningMap ρ (ofLinearCharacter χ)) :
    ((dualCharEigenspaceEquiv ρ χ).symm f : Dual k V) = f.toLinearMap :=
  (rfl)

end Dual

open scoped MonoidAlgebra in
/-- **Equivariant linear forms on a finitely generated representation of a commutative group.** Let
`ρ` be a finitely generated representation of a commutative group `T` over an algebraically closed
field, and `s` a nonzero vector whose stabilizer `S` has a finitely generated quotient `T ⧸ S`. Then
there is a nonzero intertwining map from `ρ` to the line of a linear character that is trivial on
`S`. -/
theorem exists_linearCharacter_intertwiningMap_ne_zero {k T V : Type*} [Field k] [IsAlgClosed k]
    [CommGroup T] [AddCommGroup V] [Module k V] (ρ : Representation k T V)
    [Module.Finite k[T] ρ.asModule] {s : V} (hs : s ≠ 0) [Group.FG (T ⧸ ρ.stabilizer s)] :
    ∃ χ : T →* kˣ, (∀ t, ρ t s = s → χ t = 1) ∧
      ∃ ℓ : IntertwiningMap ρ (ofLinearCharacter χ), ℓ ≠ 0 := by
  let s' : ρ.asModule := ρ.asModuleEquiv.symm s
  let I := Ideal.torsionOf k[T] ρ.asModule s'
  have hof (t : T) : MonoidAlgebra.of k T t • s' = ρ.asModuleEquiv.symm (ρ t s) :=
    (asModuleEquiv_symm_map_rho ρ t s).symm
  have hI (t : T) (ht : ρ t s = s) : MonoidAlgebra.of k T t - 1 ∈ I := by
    rw [Ideal.mem_torsionOf_iff, sub_smul, one_smul, hof, ht, sub_self]
  -- The cyclic module generated by `s` is a module over the group algebra of `T ⧸ S`.
  let q : (T ⧸ ρ.stabilizer s) →* k[T] ⧸ I :=
    QuotientGroup.lift _ ((Ideal.Quotient.mk I : k[T] →* k[T] ⧸ I).comp (MonoidAlgebra.of k T))
      fun t ht ↦ (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (hI t ht)
  have : Algebra.FiniteType k (k[T] ⧸ I) := by
    refine .of_surjective (MonoidAlgebra.lift k _ _ q) fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨MonoidAlgebra.mapDomainAlgHom k k (QuotientGroup.mk' (ρ.stabilizer s)) x, ?_⟩
    rw [← AlgHom.comp_apply, ← Ideal.Quotient.mkₐ_eq_mk k]
    congr 1
    ext t
    simpa [q, -QuotientGroup.lift_mk] using
      QuotientGroup.lift_mk' (ρ.stabilizer s) (φ := (Ideal.Quotient.mk I : k[T] →* k[T] ⧸ I).comp
        (MonoidAlgebra.of k T)) _ t
  obtain ⟨χ, hχ, ℓ, hℓ, h⟩ := Module.exists_algHom_linearMap_ne_zero (k := k) (R := k[T])
    (M := ρ.asModule) (s := s') ((map_ne_zero_iff _ ρ.asModuleEquiv.symm.injective).2 hs)
  let ψ : T →* kˣ := ((χ : k[T] →* k).comp (MonoidAlgebra.of k T)).toHomUnits
  refine ⟨ψ, fun t ht ↦ Units.ext ?_, ?_⟩
  · have h1 : χ (MonoidAlgebra.of k T t - 1) = 0 := hχ _ (hI t ht)
    rw [map_sub, map_one, sub_eq_zero] at h1
    exact h1
  · refine ⟨(ℓ ∘ₗ ρ.asModuleEquiv.symm.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _
      fun t v ↦ ?_, fun h0 ↦ hℓ ?_⟩
    · have := h (MonoidAlgebra.of k T t) (ρ.asModuleEquiv.symm v)
      rw [← asModuleEquiv_symm_map_rho] at this
      simpa [ψ] using this
    · ext v
      exact congr($h0 (ρ.asModuleEquiv v))

open scoped MonoidAlgebra in
/-- **From equivariant linear forms to eigenvectors.** Let `ρ` be a representation of a commutative
group over a field, and `ℓ` an intertwining map from `ρ` to the line of a linear character `χ`. If
`ℓ y ≠ 0` for a vector `y` whose orbit spans a finite-dimensional space, then `χ` has a nonzero
eigenvector in `ρ`. In general the eigenvector cannot be a multiple of `y`, and there is none
without the finiteness: take the group algebra of `ℤ` acting on itself, with its augmentation. -/
theorem IntertwiningMap.exists_ne_zero_forall_apply_eq_smul {k T V : Type*} [Field k] [CommGroup T]
    [AddCommGroup V] [Module k V] {ρ : Representation k T V} {χ : T →* kˣ}
    (ℓ : IntertwiningMap ρ (ofLinearCharacter χ)) {y : V} (hy : ρ.IsGFinite y) (hℓy : ℓ y ≠ 0) :
    ∃ v ≠ 0, ∀ t, ρ t v = (χ t : k) • v := by
  let I := Ideal.torsionOf k[T] ρ.asModule (ρ.asModuleEquiv.symm y)
  have hI (r : k[T]) : r ∈ I ↔ ρ.asAlgebraHom r y = 0 := Iff.rfl
  let ψ : k[T] →ₐ[k] k := MonoidAlgebra.lift k k T ((Units.coeHom k).comp χ)
  have hℓ (r : k[T]) : ℓ (ρ.asAlgebraHom r y) = ψ r * ℓ y := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb, add_mul]
    | single t c =>
      have := ℓ.isIntertwining _ _ t y
      simp [ψ, asAlgebraHom_single, this, mul_assoc]
  have hψ (r : k[T]) (hr : r ∈ I) : ψ r = 0 := by
    have h := hℓ r
    rw [(hI r).1 hr, map_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_right hℓy
  -- The cyclic module `k[T] ⧸ I` generated by `y` is finite-dimensional.
  have : Module.Finite k (k[T] ⧸ I) := by
    have := hy.finiteDimensional_cyclicSubrepresentation
    let f : (k[T] ⧸ I) →ₗ[k[T]] ρ.asModule := I.liftQ (LinearMap.toSpanSingleton _ _ _) le_rfl
    have hf : Function.Injective f := LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ rfl)
    let g : (k[T] ⧸ I) →ₗ[k] V := ρ.asModuleEquiv.toLinearMap ∘ₗ f.restrictScalars k
    refine Module.Finite.of_injective (g.codRestrict (ρ.cyclicSubrepresentation y).toSubmodule
      fun x ↦ ?_) fun a b h ↦ hf (ρ.asModuleEquiv.injective congr($(h).val))
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact mem_cyclicSubrepresentation_iff_exists_asAlgebraHom.2 ⟨x, rfl⟩
  have : IsArtinianRing (k[T] ⧸ I) := .of_finite k _
  obtain ⟨r, hr0, hr⟩ := (Ideal.Quotient.liftₐ I ψ hψ).exists_ne_zero_forall_smul_eq_smul
    (V := k[T] ⧸ I)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨ρ.asAlgebraHom r y, fun h ↦ hr0 (Ideal.Quotient.eq_zero_iff_mem.2 h), fun t ↦ ?_⟩
  have h : MonoidAlgebra.single t 1 * r - (χ t : k) • r ∈ I := by
    have hχ := DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I ψ hψ) (MonoidAlgebra.single t 1)
    rw [← Ideal.Quotient.eq, map_mul, ← Ideal.Quotient.mkₐ_eq_mk k, map_smul]
    exact (hr _).trans (congrArg (· • _) (hχ.trans (by simp [ψ])))
  simpa [sub_eq_zero] using (hI _).1 h

end Representation
