/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LSPath.Crystal.Character
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.RepresentationTheory.LSPath.Crystal.Operations

/-!
# Littelmann's decomposition formula

For dominant weights `λ` and `μ` of a finite reduced root datum, Littelmann's decomposition
formula expresses the product of the characters of the crystals `B(λ)` and `B(μ)` of
Lakshmibai–Seshadri paths as a sum of characters of such crystals
(`TauCeti.LSPath.finsum_mul_finsum_eq_finsum_finsum_of_minHeight`):

`char B(λ) · char B(μ) = ∑_η char B(λ + η(1))`,

the sum running over the paths `η ∈ B(μ)` with `λ + η(t)` dominant for every `t`, that is
`min_t ⟨η(t), α_i^∨⟩ ≥ -⟨λ, α_i^∨⟩` for every simple root `α_i`. The characters live in the
integral group ring of the weight lattice. This is Littelmann's generalization of the
Littlewood–Richardson rule to all finite reduced root data.

The proof follows Littelmann. Realizing paths and concatenating them is a strict crystal
morphism from the crystal tensor product `B(λ) ⊗ B(μ)` to the crystal of integral paths
(`TauCeti.LSPath.toPLPathHom`, `TauCeti.PLPath.mulHom`), so the character formula for path
crystals applies to the tensor product. Its highest elements are the pairs `(straight λ, η)` with
`ε_i(η) ≤ ⟨λ, α_i^∨⟩` for every `i` (`TauCeti.LSPath.forall_crystal_tensor_e_eq_none_iff`), so
`Δ · char B(λ) · char B(μ)` is the sum of the dot alternatizations `J(e^{λ + η(1)})`. Each of them
is `Δ · char B(λ + η(1))` by the character formula for `B(λ + η(1))`, and `Δ` is cancelled, being
a regular element of the group ring.

## References

* P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. 142 (1995),
  499--525, Introduction and §10.
-/

public section

open Module RootPairing

namespace TauCeti.LSPath

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} [Finite ι] [P.IsReduced] {lam mu : X}
  (hlam : lam ∈ dominantChamber P b) (hmu : mu ∈ dominantChamber P b)

/-! ### Highest elements of the tensor product -/

include hlam hmu

/-- **The highest elements of `B(λ) ⊗ B(μ)`**: a pair `(π, η)` is annihilated by every raising
operator exactly when `π` is the straight path of shape `λ` and `ε_i(η) ≤ ⟨λ, α_i^∨⟩` for every
simple root `α_i`. -/
theorem forall_crystal_tensor_e_eq_none_iff (π : LSPath P b lam) (η : LSPath P b mu) :
    (∀ i, ((crystal hlam).tensor (crystal hmu)).e i (π, η) = none) ↔
      π = straight lam ∧ ∀ i : b.support, ((crystal hmu).ε i η : ℤ) ≤ P.coroot' i lam := by
  simp only [NormalCrystal.tensor_e_eq_none_iff, forall_and, forall_crystal_e_eq_none_iff hlam]
  refine and_congr_right fun hπ ↦ forall_congr' fun i ↦ ?_
  rw [hπ, ← Nat.cast_le (α := ℤ), natCast_crystal_φ_straight hlam]

omit hlam in
/-- If `ε_i(η) ≤ ⟨λ, α_i^∨⟩` for every simple root, the weight `λ + wt η` is dominant. -/
private theorem add_weight_mem_dominantChamber {η : LSPath P b mu}
    (hη : ∀ i : b.support, ((crystal hmu).ε i η : ℤ) ≤ P.coroot' i lam) :
    lam + η.weight ∈ dominantChamber P b := by
  refine (mem_dominantChamber P b _).mpr fun i hi ↦ ?_
  have hsub := (crystal hmu).φ_sub_ε ⟨i, hi⟩ η
  have hε := hη ⟨i, hi⟩
  simp only [crystal_wt, coroot', LinearMap.flip_apply] at hsub hε ⊢
  rw [map_add, LinearMap.add_apply]
  omega

/-- The character of the crystal tensor product: `Δ · char B(λ) · char B(μ)` is the sum of the
dot alternatizations `J(e^{λ + wt η})` over the `η ∈ B(μ)` with `ε_i(η) ≤ ⟨λ, α_i^∨⟩` for every
simple root. -/
private theorem weylDenominator_mul_finsum_mul_finsum [Fintype P.weylGroup]
    [Fintype (LSPath P b mu)] :
    weylDenominator P b * ((∑ᶠ π : LSPath P b lam, AddMonoidAlgebra.single π.weight (1 : ℤ)) *
        ∑ᶠ η : LSPath P b mu, AddMonoidAlgebra.single η.weight (1 : ℤ)) =
      ∑ η ∈ Finset.univ.filter (fun η : LSPath P b mu ↦
          ∀ i : b.support, ((crystal hmu).ε i η : ℤ) ≤ P.coroot' i lam),
        dotAlternatization P b (AddMonoidAlgebra.single (lam + η.weight) 1) := by
  classical
  have := finite hlam
  have := Fintype.ofFinite (LSPath P b lam)
  have hF : ∀ (i : b.support) (x : X), Dual.baseChange ℚ (P.coroot' i)
      ((TensorProduct.mk ℤ ℚ X 1).toAddMonoidHom x) = (P.coroot' i x : ℚ) :=
    fun i ↦ Dual.baseChange_apply_toAddMonoidHom_mk_one (P.coroot' i)
  have hinj : Function.Injective (TensorProduct.mk ℤ ℚ X 1).toAddMonoidHom :=
    P.tensorProduct_mk_injective ℚ
  let ψ := (PLPath.mulHom hinj hF).comp
    ((toPLPathHom hlam hinj hF).tensor (toPLPathHom hmu hinj hF))
  rw [finsum_single_weight_eq_formalCharacter_crystal hlam,
    finsum_single_weight_eq_formalCharacter_crystal hmu, ← NormalCrystal.formalCharacter_tensor,
    NormalCrystal.weylDenominator_mul_formalCharacter_of_raise_of_lower
      (PLPath.apply_root_eq_two hF) (ψ := fun x ↦ (ψ x).val)
      (fun i x ↦ PLPath.normalCrystalOn_e_eq_map_iff.mp (ψ.e_apply i x))
      (fun i x ↦ PLPath.normalCrystalOn_f_eq_map_iff.mp (ψ.f_apply i x)),
    Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [forall_crystal_tensor_e_eq_none_iff hlam hmu, ite_and, NormalCrystal.tensor_wt,
    crystal_wt]
  rw [Fintype.sum_eq_single (straight lam) fun π hπ ↦ by simp [hπ]]
  simp [weight_straight]

/-- **Littelmann's decomposition formula** (Littelmann 1995, Introduction and §10). For dominant
weights `λ` and `μ`, the product of the characters of the crystals `B(λ)` and `B(μ)` of
Lakshmibai–Seshadri paths is the sum of the characters of the crystals `B(λ + wt η)`, over the
paths `η ∈ B(μ)` with `λ + η(t)` dominant for every `t`:

`char B(λ) · char B(μ) = ∑_η char B(λ + η(1))`.

The characters are taken in the integral group ring of the weight lattice, on the lattice
weights of the paths. The condition on `η` is read off the minimal heights of its realized path
in any compatible realization `(f, F)`: `min_t ⟨η(t), α_i^∨⟩ ≥ -⟨λ, α_i^∨⟩` for every simple
root `α_i`. -/
theorem finsum_mul_finsum_eq_finsum_finsum_of_minHeight {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V] (f : X →+ V)
    (F : b.support → Dual 𝕜 V) (hF : ∀ i x, F i (f x) = (P.coroot' i x : 𝕜)) :
    (∑ᶠ π : LSPath P b lam, AddMonoidAlgebra.single π.weight (1 : ℤ)) *
        ∑ᶠ η : LSPath P b mu, AddMonoidAlgebra.single η.weight (1 : ℤ) =
      ∑ᶠ η : {η : LSPath P b mu //
          ∀ i : b.support, -(P.coroot' i lam : 𝕜) ≤ (η.toPLPath 𝕜 f).minHeight (F i)},
        ∑ᶠ π : LSPath P b (lam + η.val.weight), AddMonoidAlgebra.single π.weight (1 : ℤ) := by
  classical
  have := P.finite_weylGroup_of_isCrystallographic
  have := Fintype.ofFinite P.weylGroup
  have := finite hmu
  have := Fintype.ofFinite (LSPath P b mu)
  have hcond : ∀ η : LSPath P b mu,
      (∀ i : b.support, ((crystal hmu).ε i η : ℤ) ≤ P.coroot' i lam) ↔
        ∀ i : b.support, -(P.coroot' i lam : 𝕜) ≤ (η.toPLPath 𝕜 f).minHeight (F i) := by
    refine fun η ↦ forall_congr' fun i ↦ ?_
    rw [minHeight_toPLPath_eq_neg_crystal_ε hmu f i (F i) (hF i), neg_le_neg_iff]
    norm_cast
  apply (isRegular_weylDenominator P b).left
  dsimp only
  rw [weylDenominator_mul_finsum_mul_finsum hlam hmu, finsum_eq_sum_of_fintype, Finset.mul_sum,
    Finset.sum_subtype _ (p := fun η : LSPath P b mu ↦
      ∀ i : b.support, -(P.coroot' i lam : 𝕜) ≤ (η.toPLPath 𝕜 f).minHeight (F i))
      fun η ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcond]]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [weylDenominator_mul_finsum_single_eq_dotAlternatization
    (add_weight_mem_dominantChamber hmu ((hcond η).mpr η.property))]

end TauCeti.LSPath
