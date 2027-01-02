/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.BigOperators.Pi
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
public import TauCeti.RingTheory.MvPolynomial.Quotient.Polystable.Weight
public import TauCeti.RingTheory.MvPolynomial.Rescale

/-!
# The torus action on a polystable block

Let `B = R[X_i : i ∈ σ] / (∏ i, X_i - ϖ)` be a polystable block. The **torus of block product
one** `TauCeti.PolystableBlock.torus R σ = {u ∈ (Rˣ)^σ | ∏ uᵢ = 1}` acts on `B` by
`R`-algebra automorphisms scaling the coordinates, `X_i ↦ uᵢ X_i`
(`TauCeti.PolystableBlock.torusAction`): the relation `∏ X_i = ϖ` is preserved because the scalars
multiply to `1`. A weight `χ` of the block, the class of `v : σ → ℤ` in
`TauCeti.PolystableBlock.Weight σ = ℤ^σ / ℤ·(1, …, 1)`, gives the character
`TauCeti.PolystableBlock.weightCharacter χ : u ↦ ∏ i, uᵢ ^ vᵢ` of the torus, which is well defined
for the same reason.

* The torus acts on the monomial `X ^ d` through the character of the weight of `d`
  (`TauCeti.PolystableBlock.torusAction_mk_monomial`). For a nonempty coordinate type it acts
  on each weight line by its character (`TauCeti.PolystableBlock.torusAction_weightMonomial`), so
  the action is diagonal in the weight basis
  (`TauCeti.PolystableBlock.weightBasis_repr_torusAction`).
* The root map `X_i ↦ X_i ^ n` intertwines the action of `u ^ n` on the block with parameter
  `ϖ ^ n` with the action of `u` on the block with parameter `ϖ`
  (`TauCeti.PolystableBlock.rootMap_torusAction`). Hence the `n`-torsion of the torus, the group
  `{u | ∏ uᵢ = 1, uᵢ ^ n = 1}` of deck transformations of the `n`-th root stage, fixes the base
  and acts on the root stage linearly over it
  (`TauCeti.PolystableBlock.torusAction_rootMap_mul`).
* On the `n`-th root stage, the value of a character at an `n`-torsion point depends only on the
  reduction of the weight modulo `n`
  (`TauCeti.PolystableBlock.weightCharacter_eq_of_toCharacter_eq`), and an `n`-torsion point acts
  on the character summand of that reduction by this value
  (`TauCeti.PolystableBlock.torusAction_of_mem_characterSummand`). When `R` has no zero divisors
  and contains a primitive `n`-th root of unity, the characters of the deck group separate the
  reductions (`TauCeti.PolystableBlock.exists_weightCharacter_ne_one`), so the character summands
  are exactly the eigenspaces of the deck group
  (`TauCeti.PolystableBlock.toRootStage_mem_characterSummand_iff_forall_torusAction`).
* For `n > 0`, the projection trace and the projection pairing of the root stage intertwine the
  action of `u` on the root stage with the action of `u ^ n` on the base
  (`TauCeti.PolystableBlock.projectionTrace_toRootStage_torusAction`,
  `TauCeti.PolystableBlock.projectionPairing_toRootStage_torusAction`), so they are invariant
  under the deck group.

The character decomposition of the root stage itself
(`TauCeti.PolystableBlock.isInternal_characterSummand`) is by exponents and needs no roots of
unity; this file identifies it with the decomposition by eigenvalues of the deck group. Without
enough roots of unity the two differ: over `ℤ` with `n = 3` the deck group is trivial, while the
root stage in at least two coordinates has nontrivial character summands.

## References

* B. Zavyalov, *Mod-p Poincaré Duality in p-adic Analytic Geometry*,
  [arXiv:2111.01830v3](https://arxiv.org/abs/2111.01830v3): §4.2.2 (the action of the
  roots of unity of block product one on the root stages of a polystable chart) and
  Definition 4.2.17 (the character summands).
-/

public section

namespace TauCeti

open _root_.MvPolynomial

namespace PolystableBlock

/-! ### The torus of block product one and its characters -/

section Torus

variable (R σ : Type*) [CommMonoid R] [Fintype σ]

/-- The **torus of block product one**: the families `u ∈ (Rˣ)^σ` with `∏ i, u i = 1`, the
`R`-points of the torus `{t ∈ 𝔾_m^σ | ∏ tᵢ = 1}` acting on a polystable block in the
coordinates `σ` by scaling the coordinates. -/
def torus : Subgroup (σ → Rˣ) :=
  (Fintype.prodMonoidHom (ι := σ) (M := Rˣ)).ker

variable {R σ}

/-- Membership in the torus of block product one. -/
@[simp]
theorem mem_torus {u : σ → Rˣ} : u ∈ torus R σ ↔ ∏ i, u i = 1 := by
  rw [torus, MonoidHom.mem_ker, Fintype.prodMonoidHom_apply]

/-- The point of the torus with coordinate `ω` at `i`, `ω⁻¹` at `j` and `1` elsewhere. -/
private theorem mulSingle_mul_mulSingle_inv_mem_torus [DecidableEq σ] (i j : σ) (ω : Rˣ) :
    Pi.mulSingle i ω * Pi.mulSingle j ω⁻¹ ∈ torus R σ := by
  simp only [mem_torus, Pi.mul_apply, Finset.prod_mul_distrib, Fintype.prod_pi_mulSingle' i ω,
    Fintype.prod_pi_mulSingle' j]
  simp

end Torus

section Character

variable {R σ : Type*} [CommRing R] [Fintype σ]

/-- The characters of the torus, as a homomorphism out of the weight lattice. -/
private noncomputable def weightCharacterHom : Weight σ →+ Additive (torus R σ →* Rˣ) :=
  QuotientAddGroup.lift _
    { toFun := fun v ↦ Additive.ofMul ((weightChar R v).domRestrict (torus R σ))
      map_zero' := by
        refine Additive.toMul.injective (MonoidHom.ext fun u ↦ ?_)
        simp
      map_add' := fun v v' ↦ by
        refine Additive.toMul.injective (MonoidHom.ext fun u ↦ ?_)
        simp [weightChar_add] }
    (by
      rintro _ ⟨c, rfl⟩
      refine Additive.toMul.injective (MonoidHom.ext fun u ↦ ?_)
      refine (weightChar_const R c (u : σ → Rˣ)).trans ?_
      rw [mem_torus.1 u.property, one_zpow, toMul_zero, one_apply])

/-- The **character of a weight**: for the class of `v : σ → ℤ`, the character
`u ↦ ∏ i, u i ^ v i` of the torus of block product one. It is well defined because the
coordinates of a point of the torus multiply to `1`. -/
noncomputable def weightCharacter (χ : Weight σ) : torus R σ →* Rˣ :=
  (weightCharacterHom χ).toMul

/-- The character of the class of `v` is `u ↦ ∏ i, u i ^ v i`. -/
@[simp]
theorem weightCharacter_mk (v : σ → ℤ) (u : torus R σ) :
    weightCharacter (v : Weight σ) u = ∏ i, (u : σ → Rˣ) i ^ v i :=
  (weightChar_apply R v (u : σ → Rˣ)).trans (torusCharacter_def _ _)

/-- The character of the weight of a monomial `X ^ d` is `u ↦ ∏ i, u i ^ d i`. -/
theorem weightCharacter_weight_coordinateWeight (d : σ →₀ ℕ) (u : torus R σ) :
    weightCharacter (Finsupp.weight (coordinateWeight σ) d) u = ∏ i, (u : σ → Rˣ) i ^ d i := by
  simp

/-- The character of the weight of the coordinate `X_i` is the `i`-th coordinate. -/
@[simp]
theorem weightCharacter_coordinateWeight (i : σ) (u : torus R σ) :
    weightCharacter (coordinateWeight σ i) u = (u : σ → Rˣ) i := by
  classical
  rw [coordinateWeight_def, weightCharacter_mk, Fintype.prod_eq_single i fun j hj ↦ by simp [hj]]
  simp

/-- The trivial weight has the trivial character. -/
@[simp]
theorem weightCharacter_zero : weightCharacter (0 : Weight σ) = (1 : torus R σ →* Rˣ) := by
  simp [weightCharacter]

/-- The characters multiply as the weights add. -/
@[simp]
theorem weightCharacter_add (χ ψ : Weight σ) :
    weightCharacter (χ + ψ) = (weightCharacter χ * weightCharacter ψ : torus R σ →* Rˣ) := by
  simp [weightCharacter]

/-- The opposite weight has the inverse character. -/
@[simp]
theorem weightCharacter_neg (χ : Weight σ) :
    weightCharacter (-χ) = ((weightCharacter χ)⁻¹ : torus R σ →* Rˣ) := by
  simp [weightCharacter]

/-- The character of a difference of weights is a quotient of characters. -/
@[simp]
theorem weightCharacter_sub (χ ψ : Weight σ) :
    weightCharacter (χ - ψ) = (weightCharacter χ / weightCharacter ψ : torus R σ →* Rˣ) := by
  simp [weightCharacter]

/-- The character of a multiple of a weight is a power of its character. -/
@[simp]
theorem weightCharacter_nsmul (n : ℕ) (χ : Weight σ) :
    weightCharacter (n • χ) = (weightCharacter χ ^ n : torus R σ →* Rˣ) := by
  simp [weightCharacter]

/-- The character of an integer multiple of a weight is an integer power of its character. -/
@[simp]
theorem weightCharacter_zsmul (z : ℤ) (χ : Weight σ) :
    weightCharacter (z • χ) = (weightCharacter χ ^ z : torus R σ →* Rˣ) := by
  simp [weightCharacter]

/-- **Characters of the deck group.** At a point of the torus killed by `n`, the value of the
character of a weight depends only on the reduction of the weight modulo `n`. -/
theorem weightCharacter_eq_of_toCharacter_eq {n : ℕ} {u : torus R σ} (hu : u ^ n = 1)
    {χ ψ : Weight σ} (h : Weight.toCharacter n χ = Weight.toCharacter n ψ) :
    weightCharacter χ u = weightCharacter ψ u := by
  obtain ⟨φ, hφ⟩ := Weight.toCharacter_eq_toCharacter_iff.1 h
  rw [sub_eq_iff_eq_add'] at hφ
  rw [hφ, weightCharacter_add, weightCharacter_nsmul, mul_apply, pow_apply,
    ← map_pow, hu, map_one, mul_one]

/-- **The characters of the deck group separate the reductions.** If `R` contains a primitive
`n`-th root of unity and a weight does not reduce to the trivial character modulo `n`, then its
character is nontrivial on the points of the torus killed by `n`. -/
theorem exists_weightCharacter_ne_one {n : ℕ} {ω : Rˣ} (hω : IsPrimitiveRoot ω n)
    {χ : Weight σ} (hχ : Weight.toCharacter n χ ≠ 0) :
    ∃ u : torus R σ, u ^ n = 1 ∧ weightCharacter χ u ≠ 1 := by
  classical
  induction χ using QuotientAddGroup.induction_on with | H v =>
  rw [Weight.toCharacter_mk, Ne, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range] at hχ
  -- Some two coordinates of `v` are incongruent modulo `n`.
  obtain ⟨i, j, hv⟩ : ∃ i j, ((v i : ℤ) : ZMod n) ≠ (v j : ZMod n) := by
    by_contra! h
    rcases isEmpty_or_nonempty σ with _ | ⟨⟨i⟩⟩
    · exact hχ ⟨0, funext isEmptyElim⟩
    · exact hχ ⟨(v i : ZMod n), funext fun j ↦ h i j⟩
  have hij : i ≠ j := by rintro rfl; exact hv rfl
  refine ⟨⟨_, mulSingle_mul_mulSingle_inv_mem_torus i j ω⟩, ?_, ?_⟩
  · ext k : 2
    simp only [SubgroupClass.coe_pow, Pi.pow_apply, Pi.mul_apply, OneMemClass.coe_one,
      Pi.one_apply, mul_pow]
    by_cases hk : k = i <;> by_cases hk' : k = j <;>
      simp [hk, hk', hij, hij.symm, hω.pow_eq_one]
  · rw [weightCharacter_mk, ← torusCharacter_def, torusCharacter_mul,
      torusCharacter_mulSingle, torusCharacter_mulSingle, inv_zpow', ← zpow_add,
      Ne, hω.zpow_eq_one_iff_dvd, ← sub_eq_add_neg, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact fun h ↦ hv h.symm

end Character

/-! ### The action on a block -/

variable {R σ : Type*} [CommRing R] [Fintype σ] {b : R}

local notation "B" => PolystableBlock R σ
local notation "π" a => Ideal.Quotient.mk (Ideal.span {∏ i : σ, (X i : MvPolynomial σ R) - C a})

/-- Scaling the coordinates by a point of the torus fixes the defining relation. -/
private theorem rescale_prod_X_sub_C (u : torus R σ) (b : R) :
    rescale (fun i ↦ ((u : σ → Rˣ) i : R)) (∏ i : σ, (X i : MvPolynomial σ R) - C b) =
      ∏ i : σ, X i - C b := by
  have h : ∏ i, (((u : σ → Rˣ) i : Rˣ) : R) = 1 := by
    rw [← Units.coe_prod, mem_torus.1 u.property, Units.val_one]
  rw [map_sub, map_prod, algHom_C, algebraMap_eq]
  simp only [rescale_X, Finset.prod_mul_distrib, ← map_prod, h, map_one, one_mul]

/-- The endomorphism of a block scaling the coordinates by a point of the torus. -/
private noncomputable def torusAlgHom (b : R) (u : torus R σ) : B b →ₐ[R] B b :=
  Ideal.quotientMapₐ _ (rescale fun i ↦ ((u : σ → Rˣ) i : R)) <|
    (Ideal.span_singleton_le_iff_mem _).2 <| by
      rw [Ideal.mem_comap, AlgHom.coe_toRingHom, rescale_prod_X_sub_C]
      exact Ideal.mem_span_singleton_self _

private theorem torusAlgHom_mk (u : torus R σ) (f : MvPolynomial σ R) :
    torusAlgHom b u ((π b) f) = (π b) (rescale (fun i ↦ ((u : σ → Rˣ) i : R)) f) :=
  (rfl)

/-- The scaling endomorphisms compose as the points of the torus multiply. -/
private noncomputable def torusEnd (b : R) : torus R σ →* (B b →ₐ[R] B b) where
  toFun := torusAlgHom b
  map_one' := Ideal.Quotient.algHom_ext R <| AlgHom.ext fun f ↦ by
    have h : (fun i ↦ (((1 : torus R σ) : σ → Rˣ) i : R)) = 1 := funext fun _ ↦ rfl
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, torusAlgHom_mk, h, rescale_one,
      AlgHom.id_apply, AlgHom.one_apply]
  map_mul' u v := Ideal.Quotient.algHom_ext R <| AlgHom.ext fun f ↦ by
    have h : (fun i ↦ (((u * v : torus R σ) : σ → Rˣ) i : R)) =
        (fun i ↦ ((v : σ → Rˣ) i : R)) * fun i ↦ ((u : σ → Rˣ) i : R) :=
      funext fun i ↦ by simp [mul_comm]
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, torusAlgHom_mk, h, rescale_mul,
      AlgHom.mul_apply]

/-- The **action of the torus of block product one** on the block with parameter `b`, by the
`R`-algebra automorphisms `X_i ↦ u i • X_i`. -/
noncomputable def torusAction (b : R) : torus R σ →* (B b ≃ₐ[R] B b) :=
  (AlgEquiv.algHomUnitsEquiv R (B b)).toMonoidHom.comp (torusEnd b).toHomUnits

/-- On polynomial representatives, the torus scales the variables. -/
theorem torusAction_mk (u : torus R σ) (f : MvPolynomial σ R) :
    torusAction b u ((π b) f) = (π b) (rescale (fun i ↦ ((u : σ → Rˣ) i : R)) f) :=
  (rfl)

/-- The torus scales the coordinates. -/
@[simp]
theorem torusAction_mk_X (u : torus R σ) (i : σ) :
    torusAction b u ((π b) (X i)) = (((u : σ → Rˣ) i : Rˣ) : R) • (π b) (X i) := by
  rw [torusAction_mk, rescale_X, ← smul_eq_C_mul, ← Ideal.Quotient.mkₐ_eq_mk R, map_smul]

/-- **The torus acts on monomials by their characters.** The point `u` multiplies the class of
`c X ^ d` by the value at `u` of the character of the weight of `d`. -/
theorem torusAction_mk_monomial (u : torus R σ) (d : σ →₀ ℕ) (c : R) :
    torusAction b u ((π b) (monomial d c)) =
      (weightCharacter (Finsupp.weight (coordinateWeight σ) d) u : R) • (π b) (monomial d c) := by
  rw [torusAction_mk, rescale_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _,
    weightCharacter_weight_coordinateWeight, ← Ideal.Quotient.mkₐ_eq_mk R, ← map_smul,
    smul_monomial, smul_eq_mul, Units.coe_prod]
  simp only [Units.val_pow_eq_pow_val]

/-- **The root map is equivariant.** The root map `X_i ↦ X_i ^ n` intertwines the action of
`u ^ n` on the block with parameter `b ^ n` with the action of `u` on the block with parameter
`b`. -/
theorem rootMap_torusAction (n : ℕ) (u : torus R σ) (x : B (b ^ n)) :
    rootMap n b (torusAction (b ^ n) (u ^ n) x) = torusAction b u (rootMap n b x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [torusAction_mk, rootMap_mk, rootMap_mk, torusAction_mk]
  congr 1
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_ :
    (expand n).comp (rescale fun i ↦ (((u ^ n : torus R σ) : σ → Rˣ) i : R)) =
      (rescale fun i ↦ ((u : σ → Rˣ) i : R)).comp (expand n)) f
  simp [mul_pow]

/-- **The deck group fixes the base.** A point of the torus killed by `n` fixes the image of the
root map from the block with parameter `b ^ n`. -/
@[simp]
theorem torusAction_rootMap_of_pow_eq_one {n : ℕ} {u : torus R σ} (hu : u ^ n = 1)
    (x : B (b ^ n)) : torusAction b u (rootMap n b x) = rootMap n b x := by
  rw [← rootMap_torusAction, hu, map_one, AlgEquiv.one_apply]

/-- **The deck group acts linearly over the base.** A point of the torus killed by `n` acts on
the `n`-th root stage linearly over the block with parameter `b ^ n`. -/
theorem torusAction_rootMap_mul {n : ℕ} {u : torus R σ} (hu : u ^ n = 1) (a : B (b ^ n))
    (y : B b) : torusAction b u (rootMap n b a * y) = rootMap n b a * torusAction b u y := by
  rw [map_mul, torusAction_rootMap_of_pow_eq_one hu]

/-! ### Weight lines -/

section WeightLine

variable [Nonempty σ]

/-- **The torus acts on each weight line by its character.** -/
@[simp]
theorem torusAction_weightMonomial (u : torus R σ) (χ : Weight σ) :
    torusAction b u (weightMonomial b χ) = (weightCharacter χ u : R) • weightMonomial b χ := by
  rw [weightMonomial_def, torusAction_mk_monomial, Weight.weight_exponent]

/-- **The torus action is diagonal in the weight basis**, with the values of the characters as
its entries. -/
@[simp]
theorem weightBasis_repr_torusAction (u : torus R σ) (x : B b) (χ : Weight σ) :
    (weightBasis b).repr (torusAction b u x) χ =
      weightCharacter χ u * (weightBasis b).repr x χ :=
  (weightBasis b).repr_apply_eq_mul_of_apply_eq_smul (weightBasis b)
    (g := (torusAction b u).toLinearMap) (w := fun ψ ↦ (weightCharacter ψ u : R)) (by simp) x χ

end WeightLine

/-! ### Character summands as eigenspaces of the deck group -/

/-- **The deck group acts on each character summand by its character.** A point `u` of the
torus killed by `n` acts on the character summand of the reduction of `χ` in the `n`-th root
stage as multiplication by the value of the character of `χ` at `u`. -/
theorem torusAction_of_mem_characterSummand {n : ℕ} {u : torus R σ} (hu : u ^ n = 1)
    {χ : Weight σ} {x : B b}
    (hx : toRootStage n b x ∈ characterSummand n b (Weight.toCharacter n χ)) :
    torusAction b u x = (weightCharacter χ u : R) • x := by
  obtain ⟨f, hf, hfx⟩ := mem_characterSummand.1 hx
  obtain rfl := (toRootStage n b).injective hfx.symm
  clear hx hfx
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add f g _ _ hf hg => rw [map_add, map_add, hf, hg, smul_add]
  | monomial d c hd =>
    have h : Weight.toCharacter n (Finsupp.weight (coordinateWeight σ) d) =
        Weight.toCharacter n χ := by
      rw [Weight.toCharacter_weight_coordinateWeight, hd]
    rw [torusAction_mk_monomial, weightCharacter_eq_of_toCharacter_eq hu h]

/-- **The character summands are the eigenspaces of the deck group.** Over a ring without zero
divisors containing a primitive `n`-th root of unity, an element of the `n`-th root stage lies in
the character summand of the reduction of `χ` exactly when every point of the torus killed by `n`
acts on it by the character of `χ`. -/
theorem toRootStage_mem_characterSummand_iff_forall_torusAction [NoZeroDivisors R] {n : ℕ}
    {ω : Rˣ} (hω : IsPrimitiveRoot ω n) {χ : Weight σ} {x : B b} :
    toRootStage n b x ∈ characterSummand n b (Weight.toCharacter n χ) ↔
      ∀ u : torus R σ, u ^ n = 1 → torusAction b u x = (weightCharacter χ u : R) • x := by
  refine ⟨fun hx u hu ↦ torusAction_of_mem_characterSummand hu hx, fun h ↦ ?_⟩
  obtain _ | _ := isEmpty_or_nonempty σ
  · -- Without coordinates there is only one character, and its summand is everything.
    have : Subsingleton (Character σ n) := ⟨fun χ ψ ↦ by
      induction χ using QuotientAddGroup.induction_on
      induction ψ using QuotientAddGroup.induction_on
      exact congrArg _ (Subsingleton.elim _ _)⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact mem_characterSummand.2 ⟨f, fun _ _ ↦ Subsingleton.elim _ _, rfl⟩
  · -- A joint eigenvector has no coordinate at a weight of a different reduction.
    refine toRootStage_mem_characterSummand_iff_weightBasis_repr.2 fun ψ hψ ↦ ?_
    have hψχ : Weight.toCharacter n (ψ - χ) ≠ 0 := by rwa [map_sub, sub_ne_zero]
    obtain ⟨u, hu, hne⟩ := exists_weightCharacter_ne_one hω hψχ
    rw [weightCharacter_sub, div_apply, Ne, div_eq_one] at hne
    exact (weightBasis b).repr_eq_zero_of_weight_ne
      (f := fun u : {u : torus R σ // u ^ n = 1} ↦ (torusAction b u.val).toLinearMap)
      (a := fun ψ u ↦ (weightCharacter ψ u.val : R)) (c := fun u ↦ (weightCharacter χ u.val : R))
      (fun ψ u ↦ by simp) (fun u ↦ h u.val u.property)
      fun he ↦ hne (Units.val_injective (congrFun he ⟨u, hu⟩))

/-! ### Equivariance of the projection trace -/

section Trace

variable {n : ℕ} [NeZero n]

/-- **The projection trace is equivariant.** It intertwines the action of `u` on the `n`-th root
stage with the action of `u ^ n` on the base. -/
theorem projectionTrace_toRootStage_torusAction (u : torus R σ) (x : B b) :
    projectionTrace n b (toRootStage n b (torusAction b u x)) =
      torusAction (b ^ n) (u ^ n) (projectionTrace n b (toRootStage n b x)) := by
  obtain _ | _ := isEmpty_or_nonempty σ
  · -- Without coordinates the torus is trivial.
    simp only [Subsingleton.elim u 1, one_pow, map_one, AlgEquiv.one_apply]
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial d c =>
    have hmem := toRootStage_mk_monomial_mem_characterSummand (n := n) (ϖ := b) d c
    rw [← Weight.toCharacter_weight_coordinateWeight] at hmem
    by_cases h : Weight.toCharacter n (Finsupp.weight (coordinateWeight σ) d) = 0
    · -- A monomial of trivial character comes from the base.
      rw [h] at hmem
      obtain ⟨a, ha⟩ := mem_characterSummand_zero_iff.1 hmem
      rw [← (toRootStage n b).injective ha, ← rootMap_torusAction,
        projectionTrace_toRootStage_rootMap, projectionTrace_toRootStage_rootMap]
    · rw [torusAction_mk_monomial, toRootStage_smul, map_smul,
        projectionTrace_eq_zero_of_mem_characterSummand h hmem, smul_zero, map_zero]

/-- **The projection trace is invariant under the deck group.** -/
@[simp]
theorem projectionTrace_toRootStage_torusAction_of_pow_eq_one {u : torus R σ} (hu : u ^ n = 1)
    (x : B b) :
    projectionTrace n b (toRootStage n b (torusAction b u x)) =
      projectionTrace n b (toRootStage n b x) := by
  rw [projectionTrace_toRootStage_torusAction, hu, map_one, AlgEquiv.one_apply]

/-- **The projection pairing is equivariant.** It intertwines the diagonal action of `u` on the
`n`-th root stage with the action of `u ^ n` on the base. -/
theorem projectionPairing_toRootStage_torusAction (u : torus R σ) (x y : B b) :
    projectionPairing n b (toRootStage n b (torusAction b u x))
        (toRootStage n b (torusAction b u y)) =
      torusAction (b ^ n) (u ^ n)
        (projectionPairing n b (toRootStage n b x) (toRootStage n b y)) := by
  rw [projectionPairing_toRootStage, projectionPairing_toRootStage, ← map_mul,
    projectionTrace_toRootStage_torusAction]

/-- **The projection pairing is invariant under the deck group.** -/
theorem projectionPairing_toRootStage_torusAction_of_pow_eq_one {u : torus R σ} (hu : u ^ n = 1)
    (x y : B b) :
    projectionPairing n b (toRootStage n b (torusAction b u x))
        (toRootStage n b (torusAction b u y)) =
      projectionPairing n b (toRootStage n b x) (toRootStage n b y) := by
  rw [projectionPairing_toRootStage_torusAction, hu, map_one, AlgEquiv.one_apply]

end Trace

end PolystableBlock

end TauCeti
