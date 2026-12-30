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
import TauCeti.Algebra.Group.Subgroup.FiniteRange
import TauCeti.GroupTheory.CrossedCocycle.Continuous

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
* `TauCeti.Langlands.Parameter.smul_eq_self`: the central points of `G` that are fixed by `W` act
  trivially on parameters by conjugation.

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
  {W : Type*} [Group W] [TopologicalSpace W] {σ : W →* Aut H} [Finite σ.range]

namespace Parameter

section Cocycle

/-- A continuous homomorphism `W → G(K) ⋊ W` over `W` is a splitting of the L-group. -/
private abbrev splittingOfRight (r : W →ₜ* LGroup σ K)
    (hr : ∀ w, (r w).right = w) :
    (toGroupExtension (pointsAction σ K)).Splitting :=
  ⟨r.toMonoidHom, hr⟩

variable [Subsingleton (H ⟶ S)] [NeZero (Nat.card σ.range : K)]

/-- **Parameters with values in a torus are crossed cocycles of `W`.** Let `G` be an affine group
all of whose `K`-points are semisimple, for example a torus, and let every homomorphism `S → G` be
trivial. Let the order of the group of automorphisms by which `W` acts on `G` be nonzero in `K`,
which holds in characteristic zero. The restriction to `W` identifies Langlands parameters with the
continuous crossed cocycles `W → G(K)`. -/
def weilCocycleEquiv (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) : Parameter σ S ≃
    {c : CrossedCocycle (pointsAction σ K) // Continuous c} :=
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
    (φ : Parameter σ S) (w : W) : (weilCocycleEquiv hs φ).val w = (φ (w, 1)).left := by
  rw [weilCocycleEquiv, Equiv.trans_apply, ← coe_weilEquiv_apply]
  exact GroupExtension.Splitting.toCrossedCocycle_apply _ w

@[simp]
theorem weilCocycleEquiv_symm_apply (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) (c)
    (x : W × WithConv (S →ₐ[K] K)) :
    (weilCocycleEquiv (σ := σ) hs).symm c x = ⟨c.val x.1, x.1⟩ := by
  rw [weilCocycleEquiv, Equiv.symm_trans_apply, weilEquiv_symm_apply]
  exact c.val.toSplitting_apply x.1

/-- Conjugation of parameters is gauge of crossed cocycles of `W`. -/
@[simp]
theorem coe_weilCocycleEquiv_smul [SeparatelyContinuousMul (LGroup σ K)]
    (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) (h : WithConv (H →ₐ[K] K))
    (φ : Parameter σ S) :
    (weilCocycleEquiv hs (h • φ)).val = h • (weilCocycleEquiv hs φ).val :=
  CrossedCocycle.ext fun w ↦ by simp [mul_assoc]

end Cocycle

/-- **The central points of `G` that are fixed by `W` stabilize every parameter.** If `G` is
commutative and `W` acts trivially on it, then this holds for all points. -/
theorem smul_eq_self [SeparatelyContinuousMul (LGroup σ K)] {h : WithConv (H →ₐ[K] K)}
    (hc : h ∈ Subgroup.center (WithConv (H →ₐ[K] K))) (hW : ∀ w, pointsAction σ K w h = h)
    (φ : Parameter σ S) : h • φ = φ :=
  ext fun x ↦ SemidirectProduct.ext
    (by simp [hW, ← Subgroup.mem_center_iff.mp hc (φ x).left]) (by simp)

section TrivialAction

variable (hσ : σ = 1) [Subsingleton (H ⟶ S)]

/-- The crossed cocycles for the action `pointsAction σ K` with `σ = 1` as homomorphisms. -/
private def trivialCocycleEquiv :
    CrossedCocycle (pointsAction σ K) ≃ (W →* WithConv (H →ₐ[K] K)) :=
  (CrossedCocycle.mapEquiv (.refl _) fun w x ↦ by simp [hσ]).trans CrossedCocycle.equivMonoidHom

omit [TopologicalSpace K] [TopologicalSpace W] [Finite σ.range] in
private theorem trivialCocycleEquiv_apply (c : CrossedCocycle (pointsAction σ K)) (w : W) :
    trivialCocycleEquiv hσ c w = c w := by
  simp [trivialCocycleEquiv]

omit [TopologicalSpace K] [TopologicalSpace W] [Finite σ.range] in
private theorem trivialCocycleEquiv_symm_apply (f : W →* WithConv (H →ₐ[K] K)) (w : W) :
    (trivialCocycleEquiv hσ).symm f w = f w := by
  simp [trivialCocycleEquiv]

/-- **Parameters with values in a torus with trivial action are homomorphisms.** Let `W` act
trivially on an affine group `G` all of whose `K`-points are semisimple, for example on a torus, and
let every homomorphism `S → G` be trivial. The `G(K)`-coordinate on `W` identifies Langlands
parameters with the continuous homomorphisms `W → G(K)`. -/
def continuousMonoidHomEquiv (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) :
    Parameter σ S ≃ (W →ₜ* WithConv (H →ₐ[K] K)) :=
  haveI := MonoidHom.neZero_natCard_range_of_eq_one hσ K
  (weilCocycleEquiv hs).trans
    { toFun c := ⟨trivialCocycleEquiv hσ c.val,
        c.property.congr fun w ↦ (trivialCocycleEquiv_apply hσ c.val w).symm⟩
      invFun χ := ⟨(trivialCocycleEquiv hσ).symm χ.toMonoidHom,
        χ.continuous.congr fun w ↦ (trivialCocycleEquiv_symm_apply hσ _ w).symm⟩
      left_inv c := Subtype.ext ((trivialCocycleEquiv hσ).symm_apply_apply c.val)
      right_inv χ := ContinuousMonoidHom.ext fun w ↦
        DFunLike.congr_fun ((trivialCocycleEquiv hσ).apply_symm_apply χ.toMonoidHom) w }

@[simp]
theorem continuousMonoidHomEquiv_apply (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g)
    (φ : Parameter σ S) (w : W) : continuousMonoidHomEquiv hσ hs φ w = (φ (w, 1)).left :=
  haveI := MonoidHom.neZero_natCard_range_of_eq_one hσ K
  (trivialCocycleEquiv_apply hσ _ w).trans (coe_weilCocycleEquiv_apply hs φ w)

@[simp]
theorem continuousMonoidHomEquiv_symm_apply (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g)
    (χ : W →ₜ* WithConv (H →ₐ[K] K)) (x : W × WithConv (S →ₐ[K] K)) :
    (continuousMonoidHomEquiv (σ := σ) hσ hs).symm χ x = ⟨χ x.1, x.1⟩ :=
  haveI := MonoidHom.neZero_natCard_range_of_eq_one hσ K
  (weilCocycleEquiv_symm_apply hs _ x).trans <|
    SemidirectProduct.ext (trivialCocycleEquiv_symm_apply hσ _ x.1) rfl

end TrivialAction

end Parameter

namespace ParameterClass

variable [SeparatelyContinuousMul (LGroup σ K)] [Subsingleton (H ⟶ S)] (hσ : σ = 1)

/-- **Classes of parameters with values in a torus with trivial action are homomorphisms.** If `W`
acts trivially on a commutative affine group `G` all of whose `K`-points are semisimple, and every
homomorphism `S → G` is trivial, then the classes of Langlands parameters are the continuous
homomorphisms `W → G(K)`. -/
def continuousMonoidHomEquiv [Coalgebra.IsCocomm K H]
    (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) :
    ParameterClass σ S ≃ (W →ₜ* WithConv (H →ₐ[K] K)) where
  toFun := MulAction.orbitRelQuotientLift (Parameter.continuousMonoidHomEquiv hσ hs) fun h φ ↦
    congrArg _ <| Parameter.smul_eq_self (Subgroup.mem_center_iff.mpr fun g ↦ mul_comm g h)
      (fun w ↦ by simp [hσ]) φ
  invFun χ := Quotient.mk _ ((Parameter.continuousMonoidHomEquiv hσ hs).symm χ)
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h φ => simp only [MulAction.orbitRelQuotientLift_mk, Equiv.symm_apply_apply]
  right_inv χ := by rw [MulAction.orbitRelQuotientLift_mk, Equiv.apply_symm_apply]

@[simp]
theorem continuousMonoidHomEquiv_mk [Coalgebra.IsCocomm K H]
    (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) (φ : Parameter σ S) :
    continuousMonoidHomEquiv hσ hs (Quotient.mk _ φ) =
      Parameter.continuousMonoidHomEquiv hσ hs φ :=
  MulAction.orbitRelQuotientLift_mk φ

@[simp]
theorem continuousMonoidHomEquiv_symm_apply [Coalgebra.IsCocomm K H]
    (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) (χ : W →ₜ* WithConv (H →ₐ[K] K)) :
    (continuousMonoidHomEquiv (σ := σ) (S := S) hσ hs).symm χ =
      Quotient.mk _ ((Parameter.continuousMonoidHomEquiv hσ hs).symm χ) := (rfl)

end ParameterClass

section MultiplicativeGroup

variable [IsTopologicalSemiring K] [Subsingleton (_root_.CommHopfAlgCat.of K K[T;T⁻¹] ⟶ S)]
  {σ : W →* Aut (_root_.CommHopfAlgCat.of K K[T;T⁻¹])} [Finite σ.range]
  [SeparatelyContinuousMul (LGroup σ K)]

/-- **Langlands parameters of `GL₁`.** If `W` acts trivially on `𝔾ₘ` and `S` has no nontrivial
character, then the classes of Langlands parameters with values in `𝔾ₘ` are the continuous
characters `W → Kˣ`. -/
def ParameterClass.multiplicativeGroupEquiv (hσ : σ = 1) : ParameterClass σ S ≃ (W →ₜ* Kˣ) :=
  (ParameterClass.continuousMonoidHomEquiv hσ MultiplicativeGroup.isSemisimplePoint).trans
    (MultiplicativeGroup.pointsContinuousMulEquiv K K).continuousMonoidHomCongrRightEquiv

@[simp]
theorem ParameterClass.multiplicativeGroupEquiv_mk (hσ : σ = 1) (φ : Parameter σ S)
    (w : W) : ParameterClass.multiplicativeGroupEquiv hσ (Quotient.mk _ φ) w =
      MultiplicativeGroup.pointsMulEquiv (φ (w, 1)).left := by
  rw [multiplicativeGroupEquiv, Equiv.trans_apply, continuousMonoidHomEquiv_mk,
    ContinuousMulEquiv.continuousMonoidHomCongrRightEquiv_apply_apply,
    MultiplicativeGroup.pointsContinuousMulEquiv_apply, Parameter.continuousMonoidHomEquiv_apply]

/-- The class of parameters attached to a character `χ : W → Kˣ` is that of
`(w, g) ↦ (χ w, w)`. -/
@[simp]
theorem ParameterClass.multiplicativeGroupEquiv_symm_apply (hσ : σ = 1) (χ : W →ₜ* Kˣ) :
    (ParameterClass.multiplicativeGroupEquiv (σ := σ) (S := S) hσ).symm χ =
      Quotient.mk _ ((Parameter.continuousMonoidHomEquiv hσ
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
def ParameterClass.multiplicativeGroupEquivOfAbelianization [IsTopologicalGroup W] [T1Space Kˣ]
    {A : Type*} [Group A] [TopologicalSpace A] (e : A ≃ₜ* TopologicalAbelianization W)
    (hσ : σ = 1) : ParameterClass σ S ≃ (A →ₜ* Kˣ) :=
  ((ParameterClass.multiplicativeGroupEquiv hσ).trans TopologicalAbelianization.lift).trans
    e.symm.continuousMonoidHomCongrLeftEquiv

/-- The character of `A` attached to a parameter `φ` takes at `x` the value of `φ` at any element of
`W` whose class corresponds to `x`. -/
theorem ParameterClass.multiplicativeGroupEquivOfAbelianization_mk [IsTopologicalGroup W]
    [T1Space Kˣ] {A : Type*} [Group A] [TopologicalSpace A] (e : A ≃ₜ* TopologicalAbelianization W)
    (hσ : σ = 1) (φ : Parameter σ S) {x : A} {w : W}
    (h : e x = (w : TopologicalAbelianization W)) :
    ParameterClass.multiplicativeGroupEquivOfAbelianization e hσ (Quotient.mk _ φ) x =
      MultiplicativeGroup.pointsMulEquiv (φ (w, 1)).left := by
  rw [multiplicativeGroupEquivOfAbelianization, Equiv.trans_apply, Equiv.trans_apply,
    ContinuousMulEquiv.continuousMonoidHomCongrLeftEquiv_apply_apply, ContinuousMulEquiv.symm_symm,
    h, TopologicalAbelianization.lift_mk, multiplicativeGroupEquiv_mk]

/-- The class of parameters attached to a character `χ` of `A` is the one attached to the character
of `W` that `χ` induces by the projection of `W` to its abelianization `A`. -/
@[simp]
theorem ParameterClass.multiplicativeGroupEquivOfAbelianization_symm_apply [IsTopologicalGroup W]
    [T1Space Kˣ] {A : Type*} [Group A] [TopologicalSpace A] (e : A ≃ₜ* TopologicalAbelianization W)
    (hσ : σ = 1) (χ : A →ₜ* Kˣ) :
    (ParameterClass.multiplicativeGroupEquivOfAbelianization (σ := σ) (S := S) e hσ).symm χ =
      (ParameterClass.multiplicativeGroupEquiv hσ).symm
        (TopologicalAbelianization.lift.symm (e.continuousMonoidHomCongrLeftEquiv χ)) := by
  rw [multiplicativeGroupEquivOfAbelianization, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    ContinuousMulEquiv.continuousMonoidHomCongrLeftEquiv_symm, ContinuousMulEquiv.symm_symm]

end MultiplicativeGroup

end TauCeti.Langlands
