/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Coadjoint.Points
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ResidueDegree
public import TauCeti.NumberTheory.GaloisRepresentation.Unramified.WeilCharacter
public import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.Algebra.Regular.NatCast

/-!
# Nilpotence of the singularity fibres of Langlands parameters

Let `K` be a nonarchimedean local field with residue field of order `q` and Weil group `W_K`. Let
`G = Spec H` be an affine group over a commutative ring `R` whose augmentation cotangent space is
finite projective, with Lie algebra `𝔤`, for example the dual group of a reductive group over `K`.
Let `W_K` act on `G` through a homomorphism `η : W_K → Q` and an action `ρ` of `Q` by automorphisms.
Let `A` be a commutative `R`-algebra in which `q` is a unit, and let `c : W_K → G(A)` be a crossed
cocycle, for example the crossed cocycle `φ.toCrossedCocycle` of an L-parameter `φ`, see
`TauCeti.LParameter`. This file studies the `A`-module

  `H⁰(W_K, 𝔤*(1))`

of the linear forms on `A ⊗ 𝔤` that are fixed by the coadjoint action of `W_K` through `c`, twisted
by the cyclotomic character `w ↦ q ^ deg w`. These are the linear forms `ψ` with
`ψ ∘ Ad(c w, w) = q ^ deg w • ψ` for all `w`. Fargues and Scholze identify the fibre at `φ` of the
singularity stack of the stack of L-parameters with this module. The identification is not proved
here: `TauCeti.CrossedCocycle.singularityFiber` is defined as the module.

## Nilpotence

The Weil group acts on `G` through the image of `ρ ∘ η`. Let `n` be the residue degree
`TauCeti.ClassFieldTheory.weilResidueDegree` of `ρ ∘ η`, the index in `ℤ` of the degrees of the
elements of its kernel. If the kernel is the Weil group of a finite extension `L` of `K`, then `n`
is the residue degree of `L/K`. There is an element `w` of degree `n` that acts trivially on `G`, so
`ψ ∘ Ad(c w) = q ^ n • ψ` for every `ψ` in the fibre. An invariant polynomial `f` on `𝔤*`,
homogeneous of degree `e`, then satisfies `f(ψ) = q ^ (n * e) * f(ψ)`. So `f(ψ) = 0` if
`q ^ (n * e) - 1` is not a zero divisor in `A`. Consequently the fibre is contained in the
coadjoint nilpotent cone in each of these cases:

* `q ^ (n * e) - 1` is not a zero divisor in `A` for every degree `e` of a set of homogeneous
  generators of the invariant polynomials;
* `A` has prime characteristic `ℓ`, and `ℓ` does not divide `q ^ (n * e) - 1` for these `e`;
* the additive group of `A` is torsion-free, for example `A` is a field of
  characteristic zero, and the image of `ρ ∘ η` is finite.

The conclusion is about the scheme-theoretic cone, and `A` can have nilpotent elements. It is an
inclusion and not an equality. The file
`TauCeti.Examples.RepresentationTheory.Langlands.SingularityFiber` has an example for `GL₂` in which
it is strict, and an example for `𝔾ₘ` with `q = 1` in `A` in which it fails.

## Main definitions

* `TauCeti.CrossedCocycle.singularityFiber`: the module `H⁰(W_K, 𝔤*(1))` at a crossed cocycle.

## Main results

* `TauCeti.CrossedCocycle.mem_singularityFiber`: the elements of the fibre are the linear forms
  `ψ` with `ψ (Ad (c w) (w • z)) = q ^ deg w * ψ z`.
* `WithConv.singularityFiber_smul`: gauge by `g` moves the fibre by the coadjoint action of `g`.
* `AlgHom.liftBaseChange_comp_mem_singularityFiber`: change of coefficients.
* `TauCeti.CrossedCocycle.singularityFiber_subset_coadjointNilpotentConePoints`,
  `TauCeti.CrossedCocycle.singularityFiber_subset_coadjointNilpotentConePoints_of_charP` and
  `TauCeti.CrossedCocycle.singularityFiber_subset_coadjointNilpotentConePoints_of_isAddTorsionFree`:
  nilpotence in the three cases above.
* `TauCeti.CrossedCocycle.mem_singularityFiber_iff_of_isCocomm` and
  `TauCeti.CrossedCocycle.singularityFiber_eq_bot_of_isCocomm`: the fibre for a commutative group.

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

/-! ### The singularity fibre -/

/-- The **singularity fibre** at a crossed cocycle `c : W_K → G(A)`: the space `H⁰(W_K, 𝔤*(1))` of
the linear forms on `A ⊗ 𝔤` that are fixed by `W_K`, which acts through `c` by the coadjoint
representation of `G(A) ⋊ Q`, twisted by the cyclotomic character `w ↦ q ^ deg w`. Here `q` is the
order of the residue field of `K`, and it has to be a unit of `A`. -/
def singularityFiber (c : CrossedCocycle ((pointsAction ρ A).comp η))
    (hq : IsUnit (Nat.card 𝓀[K] : A)) : Submodule A (Module.Dual A (A ⊗[R] 𝔤)) :=
  (Representation.charTwist (weilUnramifiedHom K hq.unit)
    (Representation.dual ((semidirectAdjoint ρ A).comp c.toSemidirectHom))).invariants

variable {c : CrossedCocycle ((pointsAction ρ A).comp η)} {hq : IsUnit (Nat.card 𝓀[K] : A)}

theorem singularityFiber_def (c : CrossedCocycle ((pointsAction ρ A).comp η))
    (hq : IsUnit (Nat.card 𝓀[K] : A)) :
    c.singularityFiber hq = (Representation.charTwist (weilUnramifiedHom K hq.unit)
      (Representation.dual ((semidirectAdjoint ρ A).comp c.toSemidirectHom))).invariants :=
  (rfl)

/-- A linear form `ψ` is in the singularity fibre if and only if
`ψ (Ad (c w) (w • z)) = q ^ deg w * ψ z` for all `w` and `z`, for the arithmetic degree. -/
theorem mem_singularityFiber {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∈ c.singularityFiber hq ↔ ∀ w z, ψ (semidirectAdjoint ρ A (c.toSemidirectHom w) z) =
      ((hq.unit ^ (weilDegree K w).toAdd : Aˣ) : A) * ψ z := by
  simp only [singularityFiber_def, Representation.mem_invariants_charTwist_dual_iff,
    weilUnramifiedHom_apply, MonoidHom.comp_apply]

/-- A linear form `ψ` is in the singularity fibre if and only if, for each `w`, precomposition
with the adjoint action of `w` through the cocycle scales `ψ` by `q ^ deg w`. The dual action of `w`
then scales `ψ` by `q ^ (-deg w)`. -/
theorem mem_singularityFiber_iff_comp {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∈ c.singularityFiber hq ↔ ∀ w, ψ ∘ₗ semidirectAdjoint ρ A (c.toSemidirectHom w) =
      ((hq.unit ^ (weilDegree K w).toAdd : Aˣ) : A) • ψ := by
  simp only [mem_singularityFiber, LinearMap.ext_iff, LinearMap.comp_apply, LinearMap.smul_apply,
    smul_eq_mul]

/-- **Gauge moves the singularity fibre by the coadjoint action.** -/
theorem _root_.WithConv.comp_endOfPoint_mem_singularityFiber_iff (g : WithConv (H →ₐ[R] A))
    {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∘ₗ Comodule.endOfPoint 𝔤 g.ofConv ∈ c.singularityFiber hq ↔
      ψ ∈ (g • c).singularityFiber hq := by
  simp only [mem_singularityFiber, toSemidirectHom_smul, map_mul, mul_apply_eq_comp,
    LinearMap.comp_apply, ← semidirectAdjoint_inl ρ g]
  refine forall_congr' fun w ↦ ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · rw [h, Representation.self_inv_apply]
  · rw [← h, Representation.inv_self_apply]

/-- The singularity fibre at `g • c` is the image of the singularity fibre at `c` under the
coadjoint action of `g`. -/
theorem _root_.WithConv.singularityFiber_smul (g : WithConv (H →ₐ[R] A)) :
    (g • c).singularityFiber hq =
      (c.singularityFiber hq).map ((semidirectAdjoint ρ A).dual (inl g)) := by
  -- The coadjoint action of `g` is a linear equivalence, and its inverse is `ψ ↦ ψ ∘ Ad(g)`.
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv
    ((semidirectAdjoint ρ A).dual.toHomUnits (inl g))
  have he : (semidirectAdjoint ρ A).dual (inl g) = e :=
    LinearMap.ext fun φ ↦ by
      rw [LinearEquiv.coe_toLinearMap, LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
        MonoidHom.coe_toHomUnits]
  have hs (ψ : Module.Dual A (A ⊗[R] 𝔤)) : e.symm ψ = ψ ∘ₗ Comodule.endOfPoint 𝔤 g.ofConv := by
    rw [LinearEquiv.symm_apply_eq, ← LinearEquiv.coe_toLinearMap, ← he, Representation.dual_apply,
      Module.Dual.transpose_apply, ← semidirectAdjoint_inl ρ g, LinearMap.comp_assoc,
      ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, _root_.map_one,
      Module.End.one_eq_id, LinearMap.comp_id]
  ext ψ
  rw [he, Submodule.mem_map_equiv, hs, g.comp_endOfPoint_mem_singularityFiber_iff]

/-- **Change of coefficients.** If the linear form that extends `ψ : 𝔤 → A` is in the singularity
fibre at `c`, then the one that extends `f ∘ ψ`, for an algebra homomorphism `f : A → B`, is in the
singularity fibre at the image of `c` in `G(B)`. -/
theorem _root_.AlgHom.liftBaseChange_comp_mem_singularityFiber {B : Type*} [CommRing B]
    [Algebra R B] (f : A →ₐ[R] B) (hq' : IsUnit (Nat.card 𝓀[K] : B)) {ψ : 𝔤 →ₗ[R] A}
    (hψ : LinearMap.liftBaseChange A ψ ∈ c.singularityFiber hq) :
    LinearMap.liftBaseChange B (f.toLinearMap ∘ₗ ψ) ∈
      (c.map (AlgHom.mapValue f) fun w ↦ mapValue_pointsAction ρ f (η w)).singularityFiber
        hq' := by
  rw [mem_singularityFiber_iff_comp]
  rw [mem_singularityFiber] at hψ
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
    DFunLike.congr_fun (toSemidirectHom_map (β' := pointsAction ρ B) (AlgHom.mapValue f)
      (MonoidHom.id Q) (mapValue_pointsAction ρ f) c).symm w
  rw [hw] at hx
  have hx' : f ((hq.unit ^ (weilDegree K w).toAdd : Aˣ) : A) =
      ((hq'.unit ^ (weilDegree K w).toAdd : Bˣ) : B) := by
    rw [← hu, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]
  rw [hx'] at hx
  simpa using hx

/-- **The fibre if the Weil group acts trivially on the Lie algebra**: the linear forms killed by
`q - 1`. -/
theorem mem_singularityFiber_iff_of_forall_eq_one
    (hc : ∀ w, semidirectAdjoint ρ A (c.toSemidirectHom w) = 1) {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∈ c.singularityFiber hq ↔ ((Nat.card 𝓀[K] : A) - 1) • ψ = 0 := by
  have hs : ((Nat.card 𝓀[K] : A) - 1) • ψ = 0 ↔ hq.unit • ψ = ψ := by
    simp [LinearMap.ext_iff, sub_mul, sub_eq_zero, Units.smul_def]
  simp only [mem_singularityFiber_iff_comp, hc, Module.End.one_eq_id, LinearMap.comp_id, hs]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := surjective_weilDegree K (.ofAdd 1)
    simpa [hw, Units.smul_def] using (h w).symm
  · intro h w
    have hz := MulAction.mem_stabilizer_iff.mp
      (zpow_mem (MulAction.mem_stabilizer_iff.mpr h) (weilDegree K w).toAdd)
    simpa only [Units.smul_def] using hz.symm

/-- **The fibre at the trivial parameter** of a group on which `W_K` acts trivially: the linear
forms killed by `q - 1`. -/
theorem mem_singularityFiber_one_iff (hρ : ρ.comp η = 1) {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∈ (1 : CrossedCocycle ((pointsAction ρ A).comp η)).singularityFiber hq ↔
      ((Nat.card 𝓀[K] : A) - 1) • ψ = 0 := by
  refine mem_singularityFiber_iff_of_forall_eq_one fun w ↦ ?_
  rw [toSemidirectHom_one, MonoidHom.comp_apply, semidirectAdjoint_inr,
    tangentAction_eq_one (ρ := ρ) (DFunLike.congr_fun hρ w), Module.End.one_eq_id,
    LinearMap.baseChange_id, Module.End.one_eq_id]

/-- **The fibre for a commutative group** on which `W_K` acts trivially: the linear forms killed by
`q - 1`, at every parameter. -/
theorem mem_singularityFiber_iff_of_isCocomm [Coalgebra.IsCocomm R H] (hρ : ρ.comp η = 1)
    {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∈ c.singularityFiber hq ↔ ((Nat.card 𝓀[K] : A) - 1) • ψ = 0 := by
  refine mem_singularityFiber_iff_of_forall_eq_one fun w ↦ LinearMap.ext fun z ↦ ?_
  rw [semidirectAdjoint_eq_endOfPoint (by simpa using DFunLike.congr_fun hρ w),
    AlgHom.adjointComodule_endOfPoint_eq_self_of_isCocomm, one_apply_eq_self]

/-! ### Nilpotence -/

/-- Let `w` be an element of the Weil group of degree `n` that acts trivially on `G`. Precomposition
with the adjoint action of the point `c w` of `G` scales the elements of the singularity fibre by
`q ^ n`. -/
theorem comp_endOfPoint_eq_smul_of_mem_singularityFiber {ψ : Module.Dual A (A ⊗[R] 𝔤)}
    (hψ : ψ ∈ c.singularityFiber hq) {w : WeilGroup K} (hw : ρ (η w) = 1) {n : ℕ}
    (hn : weilDegree K w = .ofAdd (n : ℤ)) :
    ψ ∘ₗ Comodule.endOfPoint 𝔤 (c w).ofConv = (Nat.card 𝓀[K] : A) ^ n • ψ := by
  have h := mem_singularityFiber_iff_comp.mp hψ w
  rw [semidirectAdjoint_eq_endOfPoint (by simpa using hw), left_toSemidirectHom, hn] at h
  simpa using h

/-- **Nilpotence of the singularity fibre.** Let `n` be the residue degree
`weilResidueDegree (ρ.comp η)` of the action of `W_K` on the group. If `q ^ (n * d) - 1` is not a
zero divisor of `A` for the degree `d` of each element of a set of homogeneous generators of the
invariant polynomials on `𝔤*`, then the singularity fibre is contained in the coadjoint nilpotent
cone. -/
theorem singularityFiber_subset_coadjointNilpotentConePoints {s : Set (SymmetricAlgebra R 𝔤)}
    (hs : Algebra.adjoin R s = coadjointInvariantPolynomials R H)
    (hc : ∀ p ∈ s, ∃ d, p ∈ SymmetricAlgebra.homogeneousSubmodule R 𝔤 d ∧
      IsLeftRegular ((Nat.card 𝓀[K] : A) ^ (weilResidueDegree (ρ.comp η) * d) - 1)) :
    (c.singularityFiber hq : Set (Module.Dual A (A ⊗[R] 𝔤))) ⊆
      coadjointNilpotentConePoints R H A := by
  intro ψ hψ
  obtain ⟨w, hw, hn⟩ := exists_apply_eq_one_and_weilDegree_eq (ρ.comp η)
  exact mem_coadjointNilpotentConePoints_of_adjoin_eq
    (comp_endOfPoint_eq_smul_of_mem_singularityFiber hψ hw hn) hs
    (by simpa only [← pow_mul] using hc)

/-- **Nilpotence of the singularity fibre in characteristic `ℓ`.** Let `n` be the residue degree
`weilResidueDegree (ρ.comp η)` of the action of `W_K` on the group, and let `L` be a ring of prime
characteristic `ℓ`. It can have zero divisors. If `ℓ` does not divide `q ^ (n * d) - 1`
for the degree `d` of each element of a set of homogeneous generators of the invariant polynomials
on `𝔤*`, then the singularity fibre is contained in the coadjoint nilpotent cone. -/
theorem singularityFiber_subset_coadjointNilpotentConePoints_of_charP {L : Type*} [CommRing L]
    [Algebra R L] {ℓ : ℕ} [Fact ℓ.Prime] [CharP L ℓ]
    {c : CrossedCocycle ((pointsAction ρ L).comp η)}
    {hq : IsUnit (Nat.card 𝓀[K] : L)} {s : Set (SymmetricAlgebra R 𝔤)}
    (hs : Algebra.adjoin R s = coadjointInvariantPolynomials R H)
    (hc : ∀ p ∈ s, ∃ d, p ∈ SymmetricAlgebra.homogeneousSubmodule R 𝔤 d ∧
      ¬ ℓ ∣ Nat.card 𝓀[K] ^ (weilResidueDegree (ρ.comp η) * d) - 1) :
    (c.singularityFiber hq : Set (Module.Dual L (L ⊗[R] 𝔤))) ⊆
      coadjointNilpotentConePoints R H L := by
  refine singularityFiber_subset_coadjointNilpotentConePoints hs fun p hp ↦ ?_
  obtain ⟨d, hpd, hd⟩ := hc p hp
  have hr := ((CharP.isUnit_natCast_iff (R := L) Fact.out).mpr hd).isRegular.left
  rw [Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos), Nat.cast_pow, Nat.cast_one] at hr
  exact ⟨d, hpd, hr⟩

/-- **Nilpotence of the singularity fibre in characteristic zero.** If `W_K` acts on the group
through a finite quotient and `A` is a field of characteristic zero, or a ring with torsion-free
additive group, then the singularity fibre is contained in the
coadjoint nilpotent cone. -/
theorem singularityFiber_subset_coadjointNilpotentConePoints_of_isAddTorsionFree
    [IsAddTorsionFree A]
    [Finite (ρ.comp η).range] :
    (c.singularityFiber hq : Set (Module.Dual A (A ⊗[R] 𝔤))) ⊆
      coadjointNilpotentConePoints R H A := by
  intro ψ hψ
  obtain ⟨w, hw, hn⟩ := exists_apply_eq_one_and_weilDegree_eq (ρ.comp η)
  refine mem_coadjointNilpotentConePoints_of_comp_endOfPoint_eq_smul
    (comp_endOfPoint_eq_smul_of_mem_singularityFiber hψ hw hn) fun d hd ↦ ?_
  -- `q ^ (n * d) - 1` is a nonzero natural number.
  have hm : Nat.card 𝓀[K] ^ (weilResidueDegree (ρ.comp η) * d) - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt <| Nat.one_lt_pow
      (mul_ne_zero (weilResidueDegree_ne_zero _) hd.ne') Finite.one_lt_card
  have hr := (isRegular_natCast_of_ne_zero (S := A) hm).left
  rwa [Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos), Nat.cast_pow, Nat.cast_one, pow_mul] at hr

/-- **The singularity fibre of a commutative group is zero** if `q ^ n - 1` is not a zero divisor of
`A`, where `n` is the residue degree `weilResidueDegree (ρ.comp η)` of the action of `W_K` on
the group. -/
theorem singularityFiber_eq_bot_of_isCocomm [Coalgebra.IsCocomm R H]
    (h : IsLeftRegular ((Nat.card 𝓀[K] : A) ^ weilResidueDegree (ρ.comp η) - 1)) :
    c.singularityFiber hq = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun ψ hψ ↦ ?_
  obtain ⟨w, hw, hn⟩ := exists_apply_eq_one_and_weilDegree_eq (ρ.comp η)
  exact (LinearMap.liftBaseChangeEquiv A).symm.map_eq_zero_iff.mp <|
    eq_zero_of_endOfPoint_eq_mul_of_isCocomm
      (Comodule.comp_endOfPoint_eq_smul_iff.mp <|
        comp_endOfPoint_eq_smul_of_mem_singularityFiber hψ hw hn) h

end CrossedCocycle

end TauCeti
