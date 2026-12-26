/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology
public import TauCeti.RepresentationTheory.Langlands.Parameter.Basic
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Semisimple
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Langlands parameters with values in a torus

Let `G = Spec H` be an affine group over a topological field `K` all of whose `K`-points are
semisimple, for example a torus, and let `W` act on `G`. Let `S` be an affine group that has only
the trivial homomorphism to `G`. This holds if `S` is trivial, and also if `S = SL₂` and `G` is
commutative. Then a Langlands parameter `W × S(K) → G(K) ⋊ W` is determined by its restriction to
`W`, and the parameters are the continuous crossed cocycles `W → G(K)`.

If moreover `W` acts trivially on `G`, then these are the continuous homomorphisms `W → G(K)`. If
`G` is also commutative, then `G(K)` acts trivially on them by conjugation, so the classes of
parameters are the continuous homomorphisms `W → G(K)`. For `G = 𝔾ₘ`, which is the dual group of
`GL₁`, they are the continuous characters `W → Kˣ`.

## Main definitions

* `TauCeti.Langlands.Parameter.weilCocycleEquiv`: parameters as crossed cocycles of `W`.
* `TauCeti.Langlands.Parameter.characterEquiv`: parameters for a trivial action as homomorphisms
  `W → G(K)`.
* `TauCeti.Langlands.ParameterClass.characterEquiv`: the same for classes of parameters.
* `TauCeti.Langlands.ParameterClass.multiplicativeGroupEquiv`: classes of parameters with values in
  `𝔾ₘ` as continuous characters `W → Kˣ`.
* `TauCeti.Langlands.ParameterClass.multiplicativeGroupEquivOfAbelianization`: classes of parameters
  with values in `𝔾ₘ` as continuous characters of a group identified with the topological
  abelianization of `W`.

## Main results

* `TauCeti.Langlands.Parameter.coe_weilCocycleEquiv_smul`: conjugation of parameters is gauge of
  crossed cocycles. So the classes of parameters are the classes of continuous crossed cocycles.

## References

* A. Borel, *Automorphic L-functions*, §§8–9.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra
open scoped LaurentPolynomial

namespace TauCeti.Langlands

universe u

variable {K : Type u} [Field K] [TopologicalSpace K] {H S : _root_.CommHopfAlgCat.{u} K}
  {W Q : Type*} [Group W] [TopologicalSpace W] [Group Q] [TopologicalSpace Q]
  {ρ : Q →* Aut H} [Finite ρ.range] {η : W →ₜ* Q}

namespace Parameter

section Cocycle

variable [Subsingleton (H ⟶ S)]

/-- If every homomorphism `S → G` is trivial, then a parameter is trivial on `S(K)`. -/
@[simp]
theorem apply_one_left_of_subsingleton (φ : Parameter ρ η S) (g : WithConv (S →ₐ[K] K)) :
    φ (1, g) = 1 := by
  rw [apply_one_left, Subsingleton.elim φ.algebraicHom (_root_.CommHopfAlgCat.ofHom
    ((Bialgebra.unitBialgHom K S).comp (Bialgebra.counitBialgHom K H))),
    _root_.CommHopfAlgCat.hom_ofHom, BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom,
    map_one]

/-- If every homomorphism `S → G` is trivial, then a parameter is determined by its restriction to
`W`. -/
theorem apply_eq_of_subsingleton (φ : Parameter ρ η S) (x : W × WithConv (S →ₐ[K] K)) :
    φ x = φ (x.1, 1) := by
  rw [apply_eq_mul, ← apply_one_left, apply_one_left_of_subsingleton, mul_one]

variable [PerfectField K] [NeZero (Nat.card (ρ.comp (η : W →* Q)).range : K)]

/-- **Parameters with values in a torus are crossed cocycles of `W`.** Let `G` be an affine group
all of whose `K`-points are semisimple, for example a torus, and let every homomorphism `S → G` be
trivial. The restriction to `W` identifies Langlands parameters with the continuous crossed cocycles
`W → G(K)`. -/
def weilCocycleEquiv (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) : Parameter ρ η S ≃
    {c : CrossedCocycle (pointsAction (ρ.comp (η : W →* Q)) K) // Continuous c} where
  toFun φ :=
    ⟨{  toFun w := (φ (w, 1)).left
        map_mul' v w := by simpa using φ.cocycle.apply_mul (v, 1) (w, 1) },
      continuous_left.comp ((map_continuous φ).comp (continuous_id.prodMk continuous_const))⟩
  invFun c :=
    { toFun x := ⟨c.val x.1, x.1⟩
      map_one' := SemidirectProduct.ext c.val.apply_one rfl
      map_mul' x y := SemidirectProduct.ext (c.val.apply_mul x.1 y.1) rfl
      continuous_toFun := (c.property.comp continuous_fst).semidirectProduct_mk continuous_fst
      right_apply' _ := rfl
      isSemisimple' _ := LGroup.forall_isSemisimple_iff.mpr hs _
      exists_algebraic' := ⟨_root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom K S).comp (Bialgebra.counitBialgHom K H)), fun g ↦ by
          rw [_root_.CommHopfAlgCat.hom_ofHom, BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom]
          exact SemidirectProduct.ext c.val.apply_one rfl⟩ }
  left_inv φ := ext fun x ↦ by
    rw [φ.apply_eq_of_subsingleton x]
    apply SemidirectProduct.ext
    exacts [rfl, (φ.right_apply (x.1, 1)).symm]
  right_inv c := rfl

@[simp]
theorem coe_weilCocycleEquiv_apply (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g)
    (φ : Parameter ρ η S) (w : W) : (weilCocycleEquiv hs φ).val w = (φ (w, 1)).left := (rfl)

@[simp]
theorem weilCocycleEquiv_symm_apply (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) (c)
    (x : W × WithConv (S →ₐ[K] K)) :
    (weilCocycleEquiv (ρ := ρ) (η := η) hs).symm c x = ⟨c.val x.1, x.1⟩ := (rfl)

/-- Conjugation of parameters is gauge of crossed cocycles of `W`. -/
theorem coe_weilCocycleEquiv_smul [DiscreteTopology Q] [IsTopologicalGroup W]
    [IsTopologicalSemiring K] (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g)
    (h : WithConv (H →ₐ[K] K)) (φ : Parameter ρ η S) :
    (weilCocycleEquiv hs (h • φ)).val = h • (weilCocycleEquiv hs φ).val :=
  CrossedCocycle.ext fun w ↦ by simp [mul_assoc]

end Cocycle

section TrivialAction

variable (hρ : ∀ w, ρ (η w) = 1)

include hρ in
omit [TopologicalSpace K] [Finite ρ.range] in
private theorem comp_eq_one : ρ.comp (η : W →* Q) = 1 := MonoidHom.ext hρ

include hρ in
/-- If `G` is commutative and `W` acts trivially on it, then `G(K)` acts trivially on parameters by
conjugation. -/
theorem smul_eq_self [Coalgebra.IsCocomm K H] [DiscreteTopology Q] [IsTopologicalGroup W]
    [IsTopologicalSemiring K] (h : WithConv (H →ₐ[K] K)) (φ : Parameter ρ η S) : h • φ = φ :=
  ext fun x ↦ SemidirectProduct.ext
    (by simp [comp_eq_one hρ, mul_comm h]) (by simp)

variable [Subsingleton (H ⟶ S)] [PerfectField K]

/-- **Parameters with values in a torus with trivial action are homomorphisms.** Let `W` act
trivially on an affine group `G` all of whose `K`-points are semisimple, for example on a torus, and
let every homomorphism `S → G` be trivial. The `G(K)`-coordinate on `W` identifies Langlands
parameters with the continuous homomorphisms `W → G(K)`. -/
def characterEquiv (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) :
    Parameter ρ η S ≃ (W →ₜ* WithConv (H →ₐ[K] K)) :=
  haveI : NeZero (Nat.card (ρ.comp (η : W →* Q)).range : K) := ⟨by
    rw [comp_eq_one hρ, MonoidHom.range_one, Subgroup.card_bot, Nat.cast_one]
    exact one_ne_zero⟩
  (weilCocycleEquiv hs).trans
    { toFun c :=
        { toFun := c.val
          map_one' := c.val.apply_one
          map_mul' v w := by simp [c.val.apply_mul, comp_eq_one hρ]
          continuous_toFun := c.property }
      invFun χ := ⟨⟨χ, fun v w ↦ by simp [comp_eq_one hρ]⟩, χ.continuous⟩
      left_inv _ := rfl
      right_inv _ := rfl }

@[simp]
theorem characterEquiv_apply (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g)
    (φ : Parameter ρ η S) (w : W) : characterEquiv hρ hs φ w = (φ (w, 1)).left := (rfl)

@[simp]
theorem characterEquiv_symm_apply (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g)
    (χ : W →ₜ* WithConv (H →ₐ[K] K)) (x : W × WithConv (S →ₐ[K] K)) :
    (characterEquiv (ρ := ρ) (η := η) hρ hs).symm χ x = ⟨χ x.1, x.1⟩ := (rfl)

end TrivialAction

end Parameter

namespace ParameterClass

variable [DiscreteTopology Q] [IsTopologicalGroup W] [IsTopologicalSemiring K]
  [Subsingleton (H ⟶ S)] [PerfectField K] (hρ : ∀ w, ρ (η w) = 1)

/-- **Classes of parameters with values in a torus with trivial action are homomorphisms.** If `W`
acts trivially on a commutative affine group `G` all of whose `K`-points are semisimple, and every
homomorphism `S → G` is trivial, then the classes of Langlands parameters are the continuous
homomorphisms `W → G(K)`. -/
def characterEquiv [Coalgebra.IsCocomm K H]
    (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) :
    ParameterClass ρ η S ≃ (W →ₜ* WithConv (H →ₐ[K] K)) where
  toFun := Quotient.lift (Parameter.characterEquiv hρ hs) <| by
    rintro _ φ ⟨h, rfl⟩
    exact congrArg _ (φ.smul_eq_self hρ h)
  invFun χ := Quotient.mk _ ((Parameter.characterEquiv hρ hs).symm χ)
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h φ => exact congrArg _ ((Parameter.characterEquiv hρ hs).symm_apply_apply φ)
  right_inv χ := (Parameter.characterEquiv hρ hs).apply_symm_apply χ

@[simp]
theorem characterEquiv_mk [Coalgebra.IsCocomm K H]
    (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) (φ : Parameter ρ η S) :
    characterEquiv hρ hs (Quotient.mk _ φ) = Parameter.characterEquiv hρ hs φ := (rfl)

end ParameterClass

section MultiplicativeGroup

variable [DiscreteTopology Q] [IsTopologicalGroup W] [IsTopologicalSemiring K]
  [Subsingleton (_root_.CommHopfAlgCat.of K K[T;T⁻¹] ⟶ S)] [PerfectField K]
  {ρ : Q →* Aut (_root_.CommHopfAlgCat.of K K[T;T⁻¹])} [Finite ρ.range]

/-- **Langlands parameters of `GL₁`.** If `W` acts trivially on `𝔾ₘ` and `S` has no nontrivial
character, then the classes of Langlands parameters with values in `𝔾ₘ` are the continuous
characters `W → Kˣ`. -/
def ParameterClass.multiplicativeGroupEquiv (hρ : ∀ w, ρ (η w) = 1) :
    ParameterClass ρ η S ≃ (W →ₜ* Kˣ) :=
  (ParameterClass.characterEquiv hρ MultiplicativeGroup.isSemisimplePoint).trans
    (MultiplicativeGroup.pointsContinuousMulEquiv K K).continuousMonoidHomCongrRightEquiv

@[simp]
theorem ParameterClass.multiplicativeGroupEquiv_mk (hρ : ∀ w, ρ (η w) = 1) (φ : Parameter ρ η S)
    (w : W) : ParameterClass.multiplicativeGroupEquiv hρ (Quotient.mk _ φ) w =
      MultiplicativeGroup.pointsMulEquiv (φ (w, 1)).left := by
  rw [multiplicativeGroupEquiv, Equiv.trans_apply, characterEquiv_mk,
    ContinuousMulEquiv.continuousMonoidHomCongrRightEquiv_apply_apply,
    MultiplicativeGroup.pointsContinuousMulEquiv_apply, Parameter.characterEquiv_apply]

/-- **Langlands parameters of `GL₁` by reciprocity.** Let the topological abelianization of `W` be
identified with a group `A` by `e`. For the Weil group of a local field `F` of characteristic zero,
`A` is `Fˣ` and `e` is the reciprocity isomorphism. If `W` acts trivially on `𝔾ₘ` and `S` has no
nontrivial character, then the classes of Langlands parameters with values in `𝔾ₘ` are the
continuous characters `A → Kˣ`. -/
def ParameterClass.multiplicativeGroupEquivOfAbelianization [T1Space Kˣ] {A : Type*} [Group A]
    [TopologicalSpace A] (e : A ≃ₜ* TopologicalAbelianization W) (hρ : ∀ w, ρ (η w) = 1) :
    ParameterClass ρ η S ≃ (A →ₜ* Kˣ) :=
  ((ParameterClass.multiplicativeGroupEquiv hρ).trans TopologicalAbelianization.lift).trans
    { toFun χ := χ.comp e.toContinuousMonoidHom
      invFun χ := χ.comp e.symm.toContinuousMonoidHom
      left_inv χ := ContinuousMonoidHom.ext fun x ↦ congrArg χ (e.apply_symm_apply x)
      right_inv χ := ContinuousMonoidHom.ext fun x ↦ congrArg χ (e.symm_apply_apply x) }

/-- The character of `A` attached to a parameter `φ` takes at `x` the value of `φ` at any element of
`W` whose class corresponds to `x`. -/
theorem ParameterClass.multiplicativeGroupEquivOfAbelianization_mk [T1Space Kˣ] {A : Type*}
    [Group A] [TopologicalSpace A] (e : A ≃ₜ* TopologicalAbelianization W)
    (hρ : ∀ w, ρ (η w) = 1) (φ : Parameter ρ η S) {x : A} {w : W}
    (h : e x = (w : TopologicalAbelianization W)) :
    ParameterClass.multiplicativeGroupEquivOfAbelianization e hρ (Quotient.mk _ φ) x =
      MultiplicativeGroup.pointsMulEquiv (φ (w, 1)).left :=
  (congrArg (TopologicalAbelianization.lift (multiplicativeGroupEquiv hρ ⟦φ⟧)) h).trans
    ((TopologicalAbelianization.lift_mk _ w).trans (multiplicativeGroupEquiv_mk hρ φ w))

end MultiplicativeGroup

end TauCeti.Langlands
