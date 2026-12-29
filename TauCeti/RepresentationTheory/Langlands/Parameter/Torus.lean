/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology
public import TauCeti.RepresentationTheory.Langlands.Parameter.LanglandsGroup
public import TauCeti.Topology.Algebra.ContinuousMulEquiv
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift

/-!
# Langlands parameters with values in a torus

Let `G = Spec H` be an affine group over a topological field `K` all of whose `K`-points are
semisimple, for example a torus, and let `W` act on `G`. Let `S` be an affine group that has only
the trivial homomorphism to `G`. This holds if `S` is trivial, and also if `S = SL₂` and `G` is
commutative. Then a Langlands parameter `W × S(K) → G(K) ⋊ W` is determined by its restriction to
`W`. Suppose that the order of the finite group of automorphisms by which `W` acts on `G` is nonzero
in `K`, as it is in characteristic zero. Then the condition of semisimplicity is automatic, and the
parameters are the continuous crossed cocycles `W → G(K)`. Without this assumption even the trivial
cocycle can fail to give a parameter, by `TauCeti.Langlands.LGroup.isSemisimple_inr_iff`.

If `W` acts trivially on `G`, then this order is one, and the parameters are the continuous
homomorphisms `W → G(K)`. If `G` is also commutative, then `G(K)` acts trivially on them by
conjugation, so the classes of parameters are the continuous homomorphisms `W → G(K)`. For `G = 𝔾ₘ`,
which is the dual group of `GL₁`, they are the continuous characters `W → Kˣ`.

## Main definitions

* `TauCeti.Langlands.Parameter.weilCocycleEquiv`: parameters as crossed cocycles of `W`.
* `TauCeti.Langlands.Parameter.continuousMonoidHomEquiv`: parameters for a trivial action as
  homomorphisms `W → G(K)`.
* `TauCeti.Langlands.ParameterClass.continuousMonoidHomEquiv`: the same for classes of parameters.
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

/-- A continuous homomorphism `W → G(K) ⋊ W` over `W` is a splitting of the L-group. -/
private abbrev splittingOfRight (r : W →ₜ* LGroup (ρ.comp (η : W →* Q)) K)
    (hr : ∀ w, (r w).right = w) :
    (toGroupExtension (pointsAction (ρ.comp (η : W →* Q)) K)).Splitting :=
  ⟨r.toMonoidHom, hr⟩

variable [Subsingleton (H ⟶ S)] [NeZero (Nat.card (ρ.comp (η : W →* Q)).range : K)]

/-- **Parameters with values in a torus are crossed cocycles of `W`.** Let `G` be an affine group
all of whose `K`-points are semisimple, for example a torus, and let every homomorphism `S → G` be
trivial. Let the order of the group of automorphisms by which `W` acts on `G` be nonzero in `K`,
which holds in characteristic zero. The restriction to `W` identifies Langlands parameters with the
continuous crossed cocycles `W → G(K)`. -/
def weilCocycleEquiv (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) : Parameter ρ η S ≃
    {c : CrossedCocycle (pointsAction (ρ.comp (η : W →* Q)) K) // Continuous c} :=
  weilEquiv.trans
    { toFun r := ⟨(splittingOfRight r.val r.property.1).toCrossedCocycle,
        (continuous_left.comp r.val.continuous).congr fun w ↦
          ((splittingOfRight r.val r.property.1).toCrossedCocycle_apply w).symm⟩
      invFun c := ⟨⟨c.val.toSplitting.toMonoidHom,
          (c.property.semidirectProduct_mk continuous_id).congr fun w ↦
            (c.val.toSplitting_apply w).symm⟩,
        c.val.toSplitting.rightHom_splitting,
        fun _ ↦ LGroup.isSemisimple_of_forall_isSemisimplePoint hs _⟩
      left_inv r := Subtype.ext <| ContinuousMonoidHom.ext fun w ↦
        DFunLike.congr_fun (CrossedCocycle.toSplitting_toCrossedCocycle
          (splittingOfRight r.val r.property.1)) w
      right_inv c := Subtype.ext c.val.toCrossedCocycle_toSplitting }

@[simp]
theorem coe_weilCocycleEquiv_apply (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g)
    (φ : Parameter ρ η S) (w : W) : (weilCocycleEquiv hs φ).val w = (φ (w, 1)).left := by
  rw [weilCocycleEquiv, Equiv.trans_apply, ← coe_weilEquiv_apply]
  exact GroupExtension.Splitting.toCrossedCocycle_apply _ w

@[simp]
theorem weilCocycleEquiv_symm_apply (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) (c)
    (x : W × WithConv (S →ₐ[K] K)) :
    (weilCocycleEquiv (ρ := ρ) (η := η) hs).symm c x = ⟨c.val x.1, x.1⟩ := by
  rw [weilCocycleEquiv, Equiv.symm_trans_apply, weilEquiv_symm_apply]
  exact c.val.toSplitting_apply x.1

/-- Conjugation of parameters is gauge of crossed cocycles of `W`. -/
@[simp]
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
omit [TopologicalSpace K] [Finite ρ.range] in
private theorem neZero_card_range : NeZero (Nat.card (ρ.comp (η : W →* Q)).range : K) := ⟨by
  rw [comp_eq_one hρ, MonoidHom.range_one, Subgroup.card_bot, Nat.cast_one]
  exact one_ne_zero⟩

include hρ in
/-- If `G` is commutative and `W` acts trivially on it, then `G(K)` acts trivially on parameters by
conjugation. -/
theorem smul_eq_self [Coalgebra.IsCocomm K H] [DiscreteTopology Q] [IsTopologicalGroup W]
    [IsTopologicalSemiring K] (h : WithConv (H →ₐ[K] K)) (φ : Parameter ρ η S) : h • φ = φ :=
  ext fun x ↦ SemidirectProduct.ext
    (by simp [comp_eq_one hρ, mul_comm h]) (by simp)

variable [Subsingleton (H ⟶ S)]

/-- **Parameters with values in a torus with trivial action are homomorphisms.** Let `W` act
trivially on an affine group `G` all of whose `K`-points are semisimple, for example on a torus, and
let every homomorphism `S → G` be trivial. The `G(K)`-coordinate on `W` identifies Langlands
parameters with the continuous homomorphisms `W → G(K)`. -/
def continuousMonoidHomEquiv (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) :
    Parameter ρ η S ≃ (W →ₜ* WithConv (H →ₐ[K] K)) :=
  haveI := neZero_card_range (K := K) hρ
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
theorem continuousMonoidHomEquiv_apply (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g)
    (φ : Parameter ρ η S) (w : W) : continuousMonoidHomEquiv hρ hs φ w = (φ (w, 1)).left :=
  haveI := neZero_card_range (K := K) hρ
  coe_weilCocycleEquiv_apply hs φ w

@[simp]
theorem continuousMonoidHomEquiv_symm_apply (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g)
    (χ : W →ₜ* WithConv (H →ₐ[K] K)) (x : W × WithConv (S →ₐ[K] K)) :
    (continuousMonoidHomEquiv (ρ := ρ) (η := η) hρ hs).symm χ x = ⟨χ x.1, x.1⟩ :=
  haveI := neZero_card_range (K := K) hρ
  weilCocycleEquiv_symm_apply hs _ x

end TrivialAction

end Parameter

namespace ParameterClass

variable [DiscreteTopology Q] [IsTopologicalGroup W] [IsTopologicalSemiring K]
  [Subsingleton (H ⟶ S)] (hρ : ∀ w, ρ (η w) = 1)

/-- **Classes of parameters with values in a torus with trivial action are homomorphisms.** If `W`
acts trivially on a commutative affine group `G` all of whose `K`-points are semisimple, and every
homomorphism `S → G` is trivial, then the classes of Langlands parameters are the continuous
homomorphisms `W → G(K)`. -/
def continuousMonoidHomEquiv [Coalgebra.IsCocomm K H]
    (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) :
    ParameterClass ρ η S ≃ (W →ₜ* WithConv (H →ₐ[K] K)) where
  toFun := Quotient.lift (Parameter.continuousMonoidHomEquiv hρ hs) <| by
    rintro _ φ ⟨h, rfl⟩
    exact congrArg _ (φ.smul_eq_self hρ h)
  invFun χ := Quotient.mk _ ((Parameter.continuousMonoidHomEquiv hρ hs).symm χ)
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h φ => exact congrArg _ ((Parameter.continuousMonoidHomEquiv hρ hs).symm_apply_apply φ)
  right_inv χ := (Parameter.continuousMonoidHomEquiv hρ hs).apply_symm_apply χ

@[simp]
theorem continuousMonoidHomEquiv_mk [Coalgebra.IsCocomm K H]
    (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) (φ : Parameter ρ η S) :
    continuousMonoidHomEquiv hρ hs (Quotient.mk _ φ) =
      Parameter.continuousMonoidHomEquiv hρ hs φ := (rfl)

@[simp]
theorem continuousMonoidHomEquiv_symm_apply [Coalgebra.IsCocomm K H]
    (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) (χ : W →ₜ* WithConv (H →ₐ[K] K)) :
    (continuousMonoidHomEquiv (ρ := ρ) (η := η) (S := S) hρ hs).symm χ =
      Quotient.mk _ ((Parameter.continuousMonoidHomEquiv hρ hs).symm χ) := (rfl)

end ParameterClass

section MultiplicativeGroup

variable [DiscreteTopology Q] [IsTopologicalGroup W] [IsTopologicalSemiring K]
  [Subsingleton (_root_.CommHopfAlgCat.of K K[T;T⁻¹] ⟶ S)]
  {ρ : Q →* Aut (_root_.CommHopfAlgCat.of K K[T;T⁻¹])} [Finite ρ.range]

/-- **Langlands parameters of `GL₁`.** If `W` acts trivially on `𝔾ₘ` and `S` has no nontrivial
character, then the classes of Langlands parameters with values in `𝔾ₘ` are the continuous
characters `W → Kˣ`. -/
def ParameterClass.multiplicativeGroupEquiv (hρ : ∀ w, ρ (η w) = 1) :
    ParameterClass ρ η S ≃ (W →ₜ* Kˣ) :=
  (ParameterClass.continuousMonoidHomEquiv hρ MultiplicativeGroup.isSemisimplePoint).trans
    (MultiplicativeGroup.pointsContinuousMulEquiv K K).continuousMonoidHomCongrRightEquiv

@[simp]
theorem ParameterClass.multiplicativeGroupEquiv_mk (hρ : ∀ w, ρ (η w) = 1) (φ : Parameter ρ η S)
    (w : W) : ParameterClass.multiplicativeGroupEquiv hρ (Quotient.mk _ φ) w =
      MultiplicativeGroup.pointsMulEquiv (φ (w, 1)).left := by
  rw [multiplicativeGroupEquiv, Equiv.trans_apply, continuousMonoidHomEquiv_mk,
    ContinuousMulEquiv.continuousMonoidHomCongrRightEquiv_apply_apply,
    MultiplicativeGroup.pointsContinuousMulEquiv_apply, Parameter.continuousMonoidHomEquiv_apply]

/-- The class of parameters attached to a character `χ : W → Kˣ` is that of
`(w, g) ↦ (χ w, w)`. -/
@[simp]
theorem ParameterClass.multiplicativeGroupEquiv_symm_apply (hρ : ∀ w, ρ (η w) = 1)
    (χ : W →ₜ* Kˣ) :
    (ParameterClass.multiplicativeGroupEquiv (ρ := ρ) (η := η) (S := S) hρ).symm χ =
      Quotient.mk _ ((Parameter.continuousMonoidHomEquiv hρ
        MultiplicativeGroup.isSemisimplePoint).symm
        ((MultiplicativeGroup.pointsContinuousMulEquiv K K).symm.continuousMonoidHomCongrRightEquiv
          χ)) := by
  rw [multiplicativeGroupEquiv, Equiv.symm_trans_apply, continuousMonoidHomEquiv_symm_apply,
    ContinuousMulEquiv.continuousMonoidHomCongrRightEquiv_symm]

/-- **Langlands parameters of `GL₁` by reciprocity.** Let the topological abelianization of `W` be
identified with a group `A` by `e`. For the Weil group of a local field `F` of characteristic zero,
`A` is `Fˣ` and `e` is the reciprocity isomorphism. If `W` acts trivially on `𝔾ₘ` and `S` has no
nontrivial character, then the classes of Langlands parameters with values in `𝔾ₘ` are the
continuous characters `A → Kˣ`. -/
def ParameterClass.multiplicativeGroupEquivOfAbelianization [T1Space Kˣ] {A : Type*} [Group A]
    [TopologicalSpace A] (e : A ≃ₜ* TopologicalAbelianization W) (hρ : ∀ w, ρ (η w) = 1) :
    ParameterClass ρ η S ≃ (A →ₜ* Kˣ) :=
  ((ParameterClass.multiplicativeGroupEquiv hρ).trans TopologicalAbelianization.lift).trans
    e.symm.continuousMonoidHomCongrLeftEquiv

/-- The character of `A` attached to a parameter `φ` takes at `x` the value of `φ` at any element of
`W` whose class corresponds to `x`. -/
theorem ParameterClass.multiplicativeGroupEquivOfAbelianization_mk [T1Space Kˣ] {A : Type*}
    [Group A] [TopologicalSpace A] (e : A ≃ₜ* TopologicalAbelianization W)
    (hρ : ∀ w, ρ (η w) = 1) (φ : Parameter ρ η S) {x : A} {w : W}
    (h : e x = (w : TopologicalAbelianization W)) :
    ParameterClass.multiplicativeGroupEquivOfAbelianization e hρ (Quotient.mk _ φ) x =
      MultiplicativeGroup.pointsMulEquiv (φ (w, 1)).left := by
  rw [multiplicativeGroupEquivOfAbelianization, Equiv.trans_apply, Equiv.trans_apply,
    ContinuousMulEquiv.continuousMonoidHomCongrLeftEquiv_apply_apply, ContinuousMulEquiv.symm_symm,
    h, TopologicalAbelianization.lift_mk, multiplicativeGroupEquiv_mk]

/-- The class of parameters attached to a character `χ` of `A` is the one attached to the character
of `W` that `χ` induces by the projection of `W` to its abelianization `A`. -/
@[simp]
theorem ParameterClass.multiplicativeGroupEquivOfAbelianization_symm_apply [T1Space Kˣ] {A : Type*}
    [Group A] [TopologicalSpace A] (e : A ≃ₜ* TopologicalAbelianization W)
    (hρ : ∀ w, ρ (η w) = 1) (χ : A →ₜ* Kˣ) :
    (ParameterClass.multiplicativeGroupEquivOfAbelianization (ρ := ρ) (η := η) (S := S) e hρ).symm
        χ =
      (ParameterClass.multiplicativeGroupEquiv hρ).symm
        (TopologicalAbelianization.lift.symm (e.continuousMonoidHomCongrLeftEquiv χ)) := by
  rw [multiplicativeGroupEquivOfAbelianization, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    ContinuousMulEquiv.continuousMonoidHomCongrLeftEquiv_symm, ContinuousMulEquiv.symm_symm]

end MultiplicativeGroup

end TauCeti.Langlands
