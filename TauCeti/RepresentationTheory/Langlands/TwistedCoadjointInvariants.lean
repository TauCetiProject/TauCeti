/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Coadjoint.Points
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.InertiaDegree
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.TateCharacter
public import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.Algebra.Regular.NatCast
import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace

/-!
# Nilpotence of the twisted coadjoint invariants of Langlands parameters

Let `K` be a nonarchimedean local field with residue field of order `q` and Weil group `W_K`. Let
`G = Spec H` be an affine group over a commutative ring `R` whose augmentation cotangent space is
finite projective, with Lie algebra `𝔤`, for example the dual group of a reductive group over `K`.
Let `W_K` act on `G` through a homomorphism `η : W_K → Q` and an action `ρ` of `Q` by automorphisms.
Let `A` be a commutative `R`-algebra in which `q` is a unit, and let `c : W_K → G(A)` be a crossed
cocycle, for example the crossed cocycle `φ.toCrossedCocycle` of an L-parameter `φ`, see
`TauCeti.LParameter`. This file studies the `A`-module

  `H⁰(W_K, 𝔤*(1))`

of the linear forms on `A ⊗ 𝔤` that are fixed by the coadjoint action of `W_K` through `c`, twisted
by the Tate character `TauCeti.ClassFieldTheory.weilTateCharacter`, which is `w ↦ q ^ deg w` for the
arithmetic degree. Its elements are called the twisted coadjoint invariants, or the twisted
invariants. These are the linear forms `ψ` with `ψ ∘ Ad(c w, w) = q ^ deg w • ψ` for all `w`.
Fargues and Scholze identify the fibre at `φ` of the singularity stack of the stack of L-parameters
with this module. The identification is not proved here, and the statements below are about the
module. The analogous statement for the tame group, on the chart of framed parameters, is
`CategoryTheory.Functor.CorepresentableBy.coeffH1CotangentEquivCharEigenspace`. It assumes that the
group is smooth, and that the algebra of the chart is locally standard syntomic of the same relative
dimension as the group.

## Nilpotence

The Weil group acts on `G` through the image of `ρ ∘ η`. Let `n` be the residue degree
`MonoidHom.weilInertiaDegree` of `ρ ∘ η`, the index in `ℤ` of the degrees of the elements of its
kernel. If the kernel is the Weil group of a finite extension `L` of `K`, then `n` is the residue
degree of `L/K`. There is an element `w` of degree `n` that acts trivially on `G`, so
`ψ ∘ Ad(c w) = q ^ n • ψ` for every `ψ` in the module. An invariant polynomial `f` on `𝔤*`,
homogeneous of degree `e`, then satisfies `f(ψ) = q ^ (n * e) * f(ψ)`. So `f(ψ) = 0` if
`q ^ (n * e) - 1` is not a zero divisor in `A`. Consequently the module is contained in the
coadjoint nilpotent cone in each of these cases:

* `q ^ (n * e) - 1` is not a zero divisor in `A` for every degree `e` of a set of homogeneous
  generators of the invariant polynomials;
* `A` has prime characteristic `ℓ`, and `ℓ` does not divide `q ^ (n * e) - 1` for these `e`;
* the additive group of `A` is torsion-free, for example `A` is a field of characteristic zero, and
  `n ≠ 0`, for example the image of `ρ ∘ η` is finite.

The conclusion is about the scheme-theoretic cone, and `A` can have nilpotent elements. It is an
inclusion and not an equality. The file
`TauCeti.Examples.RepresentationTheory.Langlands.TwistedCoadjointInvariants` has an example for
`GL₂` in which it is strict, and an example for `𝔾ₘ` with `q = 1` in `A` in which it fails.

## Main definitions

* `TauCeti.CrossedCocycle.twistedCoadjointInvariants`: the module `H⁰(W_K, 𝔤*(1))` at a
  crossed cocycle.

## Main results

* `TauCeti.CrossedCocycle.mem_twistedCoadjointInvariants`: the twisted invariants are the
  linear forms `ψ` with `ψ (Ad (c w) (w • z)) = q ^ deg w * ψ z`.
* `WithConv.twistedCoadjointInvariants_smul`: gauge by `g` moves the module by the coadjoint
  action of `g`.
* `AlgHom.liftBaseChange_comp_mem_twistedCoadjointInvariants`: change of coefficients.
* `TauCeti.CrossedCocycle.twistedCoadjointInvariants_subset_coadjointNilpotentConePoints`,
  and its variants with the suffixes `_of_charP` and `_of_isAddTorsionFree`: nilpotence in the three
  cases above.
* `TauCeti.CrossedCocycle.mem_twistedCoadjointInvariants_iff_of_isCocomm` and
  `TauCeti.CrossedCocycle.twistedCoadjointInvariants_eq_bot_of_isCocomm`: the case of a
  commutative group.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.2.11 and Remarks VIII.2.12 and VIII.2.13](https://arxiv.org/abs/2102.13459)
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct
open _root_.ValuativeRel
open scoped TensorProduct

namespace TauCeti

open ClassFieldTheory GaloisRep _root_.TauCeti.CommHopfAlgCat

universe u v

namespace CrossedCocycle

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R}
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {Q : Type*} [Group Q] {ρ : Q →* Aut H} {η : WeilGroup K →* Q}
  {A : Type*} [CommRing A] [Algebra R A]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

attribute [local instance] Derivation.adjointComodule

/-! ### The module of twisted coadjoint invariants -/

/-- The **twisted coadjoint invariants** at a crossed cocycle `c : W_K → G(A)`: the module
`H⁰(W_K, 𝔤*(1))` of the linear forms on `A ⊗ 𝔤` that are fixed by `W_K`, which acts through
`c` by the coadjoint representation of `G(A) ⋊ Q`, twisted by the Tate character
`w ↦ q ^ deg w`. Here `q` is the order of the residue field of `K`, and it has to be a unit
of `A`. -/
def twistedCoadjointInvariants (c : CrossedCocycle ((pointsAction ρ A).comp η))
    (hq : IsUnit (Nat.card 𝓀[K] : A)) : Submodule A (Module.Dual A (A ⊗[R] 𝔤)) :=
  (Representation.charTwist (weilTateCharacter K hq)
    (Representation.dual ((semidirectAdjoint ρ A).comp c.toSemidirectHom))).invariants

variable {c : CrossedCocycle ((pointsAction ρ A).comp η)} {hq : IsUnit (Nat.card 𝓀[K] : A)}

theorem twistedCoadjointInvariants_def (c : CrossedCocycle ((pointsAction ρ A).comp η))
    (hq : IsUnit (Nat.card 𝓀[K] : A)) :
    c.twistedCoadjointInvariants hq = (Representation.charTwist (weilTateCharacter K hq)
      (Representation.dual ((semidirectAdjoint ρ A).comp c.toSemidirectHom))).invariants :=
  (rfl)

/-- A linear form `ψ` is a twisted invariant if and only if
`ψ (Ad (c w) (w • z)) = q ^ deg w * ψ z` for all `w` and `z`, for the arithmetic degree. -/
theorem mem_twistedCoadjointInvariants {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∈ c.twistedCoadjointInvariants hq ↔ ∀ w z, ψ (semidirectAdjoint ρ A (c.toSemidirectHom w) z) =
      ((hq.unit ^ (weilDegree K w).toAdd : Aˣ) : A) * ψ z := by
  -- The invariants of the twist are the eigenvectors of the dual for the inverse character.
  rw [twistedCoadjointInvariants_def, weilTateCharacter_eq_weilUnramifiedHom,
    ← inv_inv (weilUnramifiedHom K hq.unit),
    ← Representation.charEigenspace_eq_invariants_charTwist,
    Representation.mem_charEigenspace_dual_iff]
  simp only [_root_.inv_apply, inv_inv, weilUnramifiedHom_apply, MonoidHom.comp_apply]

/-- A linear form `ψ` is a twisted invariant if and only if, for each `w`, precomposition
with the adjoint action of `w` through the cocycle scales `ψ` by `q ^ deg w`. The dual action of `w`
then scales `ψ` by `q ^ (-deg w)`. -/
theorem mem_twistedCoadjointInvariants_iff_comp {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∈ c.twistedCoadjointInvariants hq ↔ ∀ w, ψ ∘ₗ semidirectAdjoint ρ A (c.toSemidirectHom w) =
      ((hq.unit ^ (weilDegree K w).toAdd : Aˣ) : A) • ψ := by
  simp only [mem_twistedCoadjointInvariants, LinearMap.ext_iff, LinearMap.comp_apply,
    LinearMap.smul_apply, smul_eq_mul]

/-- **Gauge moves the twisted invariants by the coadjoint action.** -/
theorem _root_.WithConv.comp_endOfPoint_mem_twistedCoadjointInvariants_iff
    (g : WithConv (H →ₐ[R] A)) {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∘ₗ Comodule.endOfPoint 𝔤 g.ofConv ∈ c.twistedCoadjointInvariants hq ↔
      ψ ∈ (g • c).twistedCoadjointInvariants hq := by
  simp only [mem_twistedCoadjointInvariants, toSemidirectHom_smul, map_mul, mul_apply_eq_comp,
    LinearMap.comp_apply, ← semidirectAdjoint_inl ρ g]
  refine forall_congr' fun w ↦ ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · rw [h, Representation.self_inv_apply]
  · rw [← h, Representation.inv_self_apply]

/-- The module of twisted invariants at `g • c` is the image of the module at `c` under the
coadjoint action of `g`. -/
theorem _root_.WithConv.twistedCoadjointInvariants_smul (g : WithConv (H →ₐ[R] A)) :
    (g • c).twistedCoadjointInvariants hq =
      (c.twistedCoadjointInvariants hq).map ((semidirectAdjoint ρ A).dual (inl g)) := by
  -- The coadjoint action of `g` is a linear equivalence, and its inverse is `ψ ↦ ψ ∘ Ad(g)`.
  rw [← Representation.asGroupHom_apply,
    ← LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap]
  ext ψ
  rw [Submodule.mem_map_equiv, Representation.generalLinearEquiv_dual_asGroupHom_symm,
    ← g.comp_endOfPoint_mem_twistedCoadjointInvariants_iff, ← semidirectAdjoint_inl ρ g]
  refine iff_of_eq (congrArg (· ∈ _) (LinearMap.ext fun z ↦ ?_))
  rw [LinearEquiv.dualMap_apply, LinearMap.comp_apply,
    LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv, Representation.asGroupHom_apply]

/-- **Change of coefficients.** If the linear form that extends `ψ : 𝔤 → A` is a twisted
invariant at `c`, then the one that extends `f ∘ ψ`, for an algebra homomorphism `f : A → B`, is a
twisted invariant at the image of `c` in `G(B)`. -/
theorem _root_.AlgHom.liftBaseChange_comp_mem_twistedCoadjointInvariants {B : Type*} [CommRing B]
    [Algebra R B] (f : A →ₐ[R] B) (hq' : IsUnit (Nat.card 𝓀[K] : B)) {ψ : 𝔤 →ₗ[R] A}
    (hψ : LinearMap.liftBaseChange A ψ ∈ c.twistedCoadjointInvariants hq) :
    LinearMap.liftBaseChange B (f.toLinearMap ∘ₗ ψ) ∈
      (c.map (AlgHom.mapValue f) fun w ↦ mapValue_pointsAction ρ f (η w)).twistedCoadjointInvariants
        hq' := by
  rw [mem_twistedCoadjointInvariants_iff_comp]
  rw [mem_twistedCoadjointInvariants] at hψ
  have h (z : A ⊗[R] 𝔤) : LinearMap.liftBaseChange B (f.toLinearMap ∘ₗ ψ)
      (f.toLinearMap.rTensor 𝔤 z) = f (LinearMap.liftBaseChange A ψ z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a x => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have hu : Units.map (f : A →* B) hq.unit = hq'.unit :=
    Units.ext (by simp)
  intro w
  ext x
  have hx := congrArg f (hψ w (1 ⊗ₜ x))
  rw [← h, AlgHom.rTensor_semidirectAdjoint, map_mul, ← h] at hx
  have hw : (⟨AlgHom.mapValue f (c.toSemidirectHom w).left, (c.toSemidirectHom w).right⟩ :
      WithConv (H →ₐ[R] B) ⋊[pointsAction ρ B] Q) = (c.map (AlgHom.mapValue f)
        fun w ↦ mapValue_pointsAction ρ f (η w)).toSemidirectHom w :=
    SemidirectProduct.ext (by simp) (by simp)
  rw [hw] at hx
  have hx' : f ((hq.unit ^ (weilDegree K w).toAdd : Aˣ) : A) =
      ((hq'.unit ^ (weilDegree K w).toAdd : Bˣ) : B) := by
    rw [← hu, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]
  rw [hx'] at hx
  simpa using hx

/-- **The twisted invariants if the Weil group acts trivially on the Lie algebra**: the linear forms
killed by `q - 1`. -/
theorem mem_twistedCoadjointInvariants_iff_of_forall_eq_one
    (hc : ∀ w, semidirectAdjoint ρ A (c.toSemidirectHom w) = 1) {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∈ c.twistedCoadjointInvariants hq ↔ ((Nat.card 𝓀[K] : A) - 1) • ψ = 0 := by
  have hs : ((Nat.card 𝓀[K] : A) - 1) • ψ = 0 ↔ hq.unit • ψ = ψ := by
    simp [LinearMap.ext_iff, sub_mul, sub_eq_zero, Units.smul_def]
  simp only [mem_twistedCoadjointInvariants_iff_comp, hc, Module.End.one_eq_id, LinearMap.comp_id,
    hs]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := surjective_weilDegree K (.ofAdd 1)
    simpa [hw, Units.smul_def] using (h w).symm
  · intro h w
    have hz := MulAction.mem_stabilizer_iff.mp
      (zpow_mem (MulAction.mem_stabilizer_iff.mpr h) (weilDegree K w).toAdd)
    simpa only [Units.smul_def] using hz.symm

/-- **The twisted invariants at the trivial parameter** of a group on which `W_K` acts trivially:
the linear forms killed by `q - 1`. -/
theorem mem_twistedCoadjointInvariants_one_iff (hρ : ρ.comp η = 1) {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∈ (1 : CrossedCocycle ((pointsAction ρ A).comp η)).twistedCoadjointInvariants hq ↔
      ((Nat.card 𝓀[K] : A) - 1) • ψ = 0 := by
  refine mem_twistedCoadjointInvariants_iff_of_forall_eq_one fun w ↦ ?_
  rw [toSemidirectHom_one, MonoidHom.comp_apply, semidirectAdjoint_inr,
    tangentAction_eq_one (ρ := ρ) (by simpa using DFunLike.congr_fun hρ w), Module.End.one_eq_id,
    LinearMap.baseChange_id, Module.End.one_eq_id]

/-- **The twisted invariants for a commutative group** on which `W_K` acts trivially: the linear
forms killed by `q - 1`, at every parameter. -/
theorem mem_twistedCoadjointInvariants_iff_of_isCocomm [Coalgebra.IsCocomm R H] (hρ : ρ.comp η = 1)
    {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∈ c.twistedCoadjointInvariants hq ↔ ((Nat.card 𝓀[K] : A) - 1) • ψ = 0 := by
  refine mem_twistedCoadjointInvariants_iff_of_forall_eq_one fun w ↦ LinearMap.ext fun z ↦ ?_
  rw [semidirectAdjoint_eq_endOfPoint (by simpa using DFunLike.congr_fun hρ w),
    AlgHom.adjointComodule_endOfPoint_eq_self_of_isCocomm, one_apply_eq_self]

/-! ### Nilpotence -/

/-- Let `w` be an element of the Weil group of degree `n` that acts trivially on `G`. Precomposition
with the adjoint action of the point `c w` of `G` scales the twisted invariants by `q ^ n`. -/
theorem comp_endOfPoint_eq_smul_of_mem_twistedCoadjointInvariants {ψ : Module.Dual A (A ⊗[R] 𝔤)}
    (hψ : ψ ∈ c.twistedCoadjointInvariants hq) {w : WeilGroup K} (hw : ρ (η w) = 1) {n : ℕ}
    (hn : weilDegree K w = .ofAdd (n : ℤ)) :
    ψ ∘ₗ Comodule.endOfPoint 𝔤 (c w).ofConv = (Nat.card 𝓀[K] : A) ^ n • ψ := by
  have h := mem_twistedCoadjointInvariants_iff_comp.mp hψ w
  rw [semidirectAdjoint_eq_endOfPoint (by simpa using hw), left_toSemidirectHom, hn] at h
  simpa using h

/-- **Nilpotence of the twisted invariants.** Let `n` be the residue degree
`(ρ.comp η).weilInertiaDegree` of the action of `W_K` on the group. If `q ^ (n * d) - 1` is not a
zero divisor of `A` for the degree `d` of each element of a set of homogeneous generators of the
invariant polynomials on `𝔤*`, then the twisted invariants are contained in the coadjoint nilpotent
cone. -/
theorem twistedCoadjointInvariants_subset_coadjointNilpotentConePoints
    {s : Set (SymmetricAlgebra R 𝔤)}
    (hs : Algebra.adjoin R s = coadjointInvariantPolynomials R H)
    (hc : ∀ p ∈ s, ∃ d, p ∈ SymmetricAlgebra.homogeneousSubmodule R 𝔤 d ∧
      IsLeftRegular ((Nat.card 𝓀[K] : A) ^ ((ρ.comp η).weilInertiaDegree * d) - 1)) :
    (c.twistedCoadjointInvariants hq : Set (Module.Dual A (A ⊗[R] 𝔤))) ⊆
      coadjointNilpotentConePoints R H A := by
  intro ψ hψ
  obtain ⟨w, hw, hn⟩ := (ρ.comp η).exists_apply_eq_one_and_weilDegree_eq
  exact mem_coadjointNilpotentConePoints_of_adjoin_eq
    (comp_endOfPoint_eq_smul_of_mem_twistedCoadjointInvariants hψ hw hn) hs
    (by simpa only [← pow_mul] using hc)

/-- **Nilpotence of the twisted invariants in characteristic `ℓ`.** Let `n` be the residue degree
`(ρ.comp η).weilInertiaDegree` of the action of `W_K` on the group, and let `L` be a ring of prime
characteristic `ℓ`. It can have zero divisors. If `ℓ` does not divide `q ^ (n * d) - 1`
for the degree `d` of each element of a set of homogeneous generators of the invariant polynomials
on `𝔤*`, then the twisted invariants are contained in the coadjoint nilpotent cone. -/
theorem twistedCoadjointInvariants_subset_coadjointNilpotentConePoints_of_charP {L : Type*}
    [CommRing L] [Algebra R L] {ℓ : ℕ} [Fact ℓ.Prime] [CharP L ℓ]
    {c : CrossedCocycle ((pointsAction ρ L).comp η)}
    {hq : IsUnit (Nat.card 𝓀[K] : L)} {s : Set (SymmetricAlgebra R 𝔤)}
    (hs : Algebra.adjoin R s = coadjointInvariantPolynomials R H)
    (hc : ∀ p ∈ s, ∃ d, p ∈ SymmetricAlgebra.homogeneousSubmodule R 𝔤 d ∧
      ¬ ℓ ∣ Nat.card 𝓀[K] ^ ((ρ.comp η).weilInertiaDegree * d) - 1) :
    (c.twistedCoadjointInvariants hq : Set (Module.Dual L (L ⊗[R] 𝔤))) ⊆
      coadjointNilpotentConePoints R H L := by
  refine twistedCoadjointInvariants_subset_coadjointNilpotentConePoints hs fun p hp ↦ ?_
  obtain ⟨d, hpd, hd⟩ := hc p hp
  have hr := ((CharP.isUnit_natCast_iff (R := L) Fact.out).mpr hd).isRegular.left
  rw [Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos), Nat.cast_pow, Nat.cast_one] at hr
  exact ⟨d, hpd, hr⟩

/-- **Nilpotence of the twisted invariants in characteristic zero.** Suppose that the residue degree
`(ρ.comp η).weilInertiaDegree` of the action of `W_K` on the group is not zero. This holds if `W_K`
acts through a finite quotient, see `MonoidHom.weilInertiaDegree_ne_zero`. If `A` is a field of
characteristic zero, or a ring with torsion-free additive group, then the twisted invariants are
contained in the coadjoint nilpotent cone. -/
theorem twistedCoadjointInvariants_subset_coadjointNilpotentConePoints_of_isAddTorsionFree
    [IsAddTorsionFree A] (hn : (ρ.comp η).weilInertiaDegree ≠ 0) :
    (c.twistedCoadjointInvariants hq : Set (Module.Dual A (A ⊗[R] 𝔤))) ⊆
      coadjointNilpotentConePoints R H A := by
  intro ψ hψ
  obtain ⟨w, hw, hw'⟩ := (ρ.comp η).exists_apply_eq_one_and_weilDegree_eq
  refine mem_coadjointNilpotentConePoints_of_comp_endOfPoint_eq_smul
    (comp_endOfPoint_eq_smul_of_mem_twistedCoadjointInvariants hψ hw hw') fun d hd ↦ ?_
  -- `q ^ (n * d) - 1` is a nonzero natural number.
  have hm : Nat.card 𝓀[K] ^ ((ρ.comp η).weilInertiaDegree * d) - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt <| Nat.one_lt_pow (mul_ne_zero hn hd.ne') Finite.one_lt_card
  have hr := (isRegular_natCast_of_ne_zero (S := A) hm).left
  rwa [Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos), Nat.cast_pow, Nat.cast_one, pow_mul] at hr

/-- **The twisted invariants of a commutative group are zero** if `q ^ n - 1` is not a zero divisor
of `A`, where `n` is the residue degree `(ρ.comp η).weilInertiaDegree` of the action of `W_K` on the
group. -/
theorem twistedCoadjointInvariants_eq_bot_of_isCocomm [Coalgebra.IsCocomm R H]
    (h : IsLeftRegular ((Nat.card 𝓀[K] : A) ^ (ρ.comp η).weilInertiaDegree - 1)) :
    c.twistedCoadjointInvariants hq = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun ψ hψ ↦ ?_
  obtain ⟨w, hw, hn⟩ := (ρ.comp η).exists_apply_eq_one_and_weilDegree_eq
  exact (LinearMap.liftBaseChangeEquiv A).symm.map_eq_zero_iff.mp <|
    eq_zero_of_endOfPoint_eq_mul_of_isCocomm
      (Comodule.comp_endOfPoint_eq_smul_iff.mp <|
        comp_endOfPoint_eq_smul_of_mem_twistedCoadjointInvariants hψ hw hn) h

end CrossedCocycle

end TauCeti
