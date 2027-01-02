/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.LaurentExterior
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.OneCocycles
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Data.ZMod.Four
import TauCeti.Data.ZMod.Two
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# The mod-two Tate cup square and one-periodicity

For a finite group `G`, the Bockstein for `0 → 𝔽₂ → ℤ/4 → 𝔽₂ → 0` sends a degree-one
Tate class to its cup square. On lifting a character to the representatives `0, 1`, the
coboundary records the carry in addition modulo two. This is the calculation used for
continuous cohomology in `TauCeti.explicitBockstein1_eq_explicitCup11_self`. Here the
comparison `TauCeti.TateCohomology.cup_fromGroupCohomology_H1π` identifies that carry with
the product defined by Tate dimension shifting.

For `G` of order two, let `b` be the degree-one character, `u` the degree-two periodicity
class and `t` its inverse. Then `b² = βb = u`, so `s = b t` in degree `-1` is inverse to
`b` and satisfies `s² = t`. This is the class `zmodNormKernelClass` of `1` in the norm kernel.
Multiplication by either generator shifts Tate cohomology bijectively by one degree.
`modTwoCoeff` and `modTwoCoeff_cupMul` identify the homogeneous groups and products with
those of `𝔽₂[s, s⁻¹]` in all integer degrees. A class of degree `r` has exponent `-r`. In these
coordinates the Bockstein is `s ^ m ↦ m s ^ (m - 1)` (`modTwoCoeff_bockstein`).

## References

* A. Hatcher, *Algebraic Topology*, §3.E.
* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018), §IV.1.
-/

public noncomputable section

open CategoryTheory groupCohomology

namespace TauCeti.TateCohomology

/-- On degree-one Tate classes with trivial mod-two coefficients the Bockstein is the
cup square. -/
theorem bockstein_one_eq_cupMul_self {G : Type} [Group G] [Fintype G]
    (x : tateCohomology (Rep.trivial ℤ G (ZMod 2)) 1) :
    bockstein G 2 1 x = cupMul (ZMod 2) 1 1 2 (by decide) x x := by
  let M := Rep.trivial ℤ G (ZMod 2)
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (Rep.fromGroupCohomology M 1)).1
    inferInstance x
  induction a using H1_induction_on with
  | h f =>
    let μ := Rep.trivialMul ℤ G (ZMod 2)
    let z := mapCocycles₂ (MonoidHom.id G) μ (cocycles₁.cup f f)
    have hz (g l : G) : z (g, l) = (f g : ZMod 2) * f l := by
      unfold z
      rw [TauCeti.groupCohomology.mapCocycles₂_apply, cocycles₁.cup_apply,
        Representation.isTrivial_apply]
      exact Rep.trivialMul_hom_tmul _ _
    have hS := Rep.bocksteinShortComplex_shortExact G 2
    have hδ : groupCohomology.δ hS 1 2 rfl (H1π M f) = H2π M z := by
      refine δ₁_apply hS _ (fun g ↦ (ZMod.cast (n := 2) (f g) : ZMod 4)) ?_ z ?_
      · funext g
        rw [Function.comp_apply, Rep.bocksteinShortComplex_g_hom_apply, ZMod.castHom_apply]
        simpa using ZMod.cast_cast_add_two_mul_cast (f g) 0
      · funext ⟨g, l⟩
        rw [Function.comp_apply, Rep.bocksteinShortComplex_f_hom_apply, ZMod.mulCastHom_apply,
          hz, d₁₂_hom_apply, Representation.isTrivial_apply, cocycles₁_map_mul_of_isTrivial]
        have h := ZMod.cast_add_two_mul_cast_sub_mul (f g) (f l) 0 0
        simp only [add_zero, zero_sub, ZMod.neg_eq_self_mod_two, ZMod.cast_zero, mul_zero] at h
        linear_combination h
    rw [cupMul_apply, cup_fromGroupCohomology_H1π]
    refine (ConcreteCategory.congr_hom (δ_comp_fromGroupCohomology hS 1) _).symm.trans ?_
    rw [ModuleCat.comp_apply, hδ]
    simp only [← Int.cast_ofNat_Int (n := 2),
      fromGroupCohomology_comp_tateCohomologyFunctor_map_apply, H2π_comp_map_apply, z, μ, M]

section Generator

variable {G : Type} [CommGroup G] [Fintype G] {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g)
  (hG : Nat.card G = 2)

/-- For a group of order two, the square of the nontrivial mod-two character is the
periodicity class `u`. -/
theorem cupMul_zmodCharacterClass_self_of_card_eq_two :
    cupMul (ZMod 2) 1 1 2 (by decide) (zmodCharacterClass hg hG.symm.dvd)
      (zmodCharacterClass hg hG.symm.dvd) = zmodPeriodicityClass hg := by
  rw [← bockstein_one_eq_cupMul_self, bockstein_zmodCharacterClass hg hG]

/-- The degree-one character times the norm-kernel class is the unit: `b s = 1`. -/
theorem cupMul_zmodCharacterClass_zmodNormKernelClass :
    cupMul (ZMod 2) 1 (-1) 0 (by decide) (zmodCharacterClass hg hG.symm.dvd)
      (zmodNormKernelClass hG.symm.dvd) = trivialOne (ZMod 2) := by
  rw [← cupMul_zmodCharacterClass_zmodPeriodicityClassInv hg hG.symm.dvd,
    ← cupMul_assoc (r₁ := 2) (by decide) (by decide) (by decide),
    cupMul_zmodCharacterClass_self_of_card_eq_two hg hG,
    cupMul_zmodPeriodicityClass_zmodPeriodicityClassInv]

/-- The norm-kernel class is also a left inverse: `s b = 1`. -/
theorem cupMul_zmodNormKernelClass_zmodCharacterClass :
    cupMul (ZMod 2) (-1) 1 0 (by decide) (zmodNormKernelClass hG.symm.dvd)
      (zmodCharacterClass hg hG.symm.dvd) = trivialOne (ZMod 2) := by
  -- Commute the even class t past b in (b t) b.
  rw [← cupMul_zmodCharacterClass_zmodPeriodicityClassInv hg hG.symm.dvd,
    cupMul_assoc (r₂ := -1) (by decide) (by decide),
    cupMul_comm (p := -2) (q := 1), Int.negOnePow_even _ ⟨-1, by decide⟩, one_smul,
    cupMul_zmodCharacterClass_zmodPeriodicityClassInv hg hG.symm.dvd,
    cupMul_zmodCharacterClass_zmodNormKernelClass hg hG]

/-- The degree-minus-one generator squares to the inverse periodicity class: `s² = t`. -/
theorem cupMul_zmodNormKernelClass_self_of_card_eq_two :
    cupMul (ZMod 2) (-1) (-1) (-2) (by decide) (zmodNormKernelClass hG.symm.dvd)
      (zmodNormKernelClass hG.symm.dvd) = zmodPeriodicityClassInv hg := by
  apply (cupMul_zmodPeriodicityClass_eq_trivialOne_iff hg _).1
  rw [cupMul_assoc (r₂ := 1) (by decide) (by decide),
    cupMul_zmodNormKernelClass_zmodPeriodicityClass hg hG.symm.dvd,
    cupMul_zmodNormKernelClass_zmodCharacterClass hg hG]

/-- **One-periodicity.** Right multiplication by the degree-one character of a group of
order two acts bijectively between successive Tate groups with mod-two coefficients. -/
theorem cupMul_zmodCharacterClass_bijective {r r' : ℤ} (h : r + 1 = r') :
    Function.Bijective fun x : tateCohomology (Rep.trivial ℤ G (ZMod 2)) r ↦
      cupMul (ZMod 2) r 1 r' h x (zmodCharacterClass hg hG.symm.dvd) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun y ↦ cupMul (ZMod 2) r' (-1) r (by omega) y (zmodNormKernelClass hG.symm.dvd), ?_, ?_⟩
  · intro x
    beta_reduce
    rw [cupMul_assoc h (r₂ := 0) (by decide),
      cupMul_zmodCharacterClass_zmodNormKernelClass hg hG, cupMul_trivialOne]
  · intro y
    beta_reduce
    rw [cupMul_assoc (r₂ := 0) (by omega) (by decide),
      cupMul_zmodNormKernelClass_zmodCharacterClass hg hG, cupMul_trivialOne]

end Generator

section Coefficients

variable {G : Type} [Group G] [Fintype G]

/-- The coefficient of `s^(-r)` in a homogeneous Tate class of degree `r` for a group of
order two. Each additive group has order two, so its identification with `𝔽₂` is unique. -/
def modTwoCoeff (hG : Nat.card G = 2) (r : ℤ) :
    tateCohomology (Rep.trivial ℤ G (ZMod 2)) r ≃ₗ[ℤ] ZMod 2 :=
  haveI := isCyclic_of_prime_card hG
  have hc := natCard_tateCohomology_zmod hG.symm.dvd r
  (zmodAddEquivOfGenerator (isAddCyclic_of_prime_card hc).exists_generator.choose_spec
    hc).symm.toIntLinearEquiv

variable (hG : Nat.card G = 2)

/-- The unique nonzero class in each degree has coefficient one. -/
theorem modTwoCoeff_eq_one_iff {r : ℤ} (x : tateCohomology (Rep.trivial ℤ G (ZMod 2)) r) :
    modTwoCoeff hG r x = 1 ↔ x ≠ 0 := by
  rw [← ZMod.ne_zero_iff_eq_one, ne_eq, map_eq_zero_iff _ (modTwoCoeff hG r).injective]

/-- The degree-zero unit corresponds to the constant monomial. -/
@[simp]
theorem modTwoCoeff_trivialOne :
    modTwoCoeff hG 0 (trivialOne (ZMod 2)) = 1 := by
  rw [modTwoCoeff_eq_one_iff]
  simpa using mt (zsmul_trivialOne_eq_zero_iff hG.symm.dvd 1).mp (by decide)

/-- The norm-kernel class is the monomial `s`. -/
@[simp]
theorem modTwoCoeff_zmodNormKernelClass :
    modTwoCoeff hG (-1) (zmodNormKernelClass hG.symm.dvd) = 1 := by
  rw [modTwoCoeff_eq_one_iff]
  simpa using mt (zsmul_zmodNormKernelClass_eq_zero_iff hG.symm.dvd 1).mp (by decide)

/-- **Homogeneous Laurent multiplication** for the mod-two Tate cohomology of a group of
order two. The coefficients of `s^(-p)` and `s^(-q)` multiply to the coefficient of `s^(-r)`
in the product, for all integers `p + q = r`. -/
@[simp]
theorem modTwoCoeff_cupMul {p q r : ℤ} (h : p + q = r)
    (x : tateCohomology (Rep.trivial ℤ G (ZMod 2)) p)
    (y : tateCohomology (Rep.trivial ℤ G (ZMod 2)) q) :
    modTwoCoeff hG r (cupMul (ZMod 2) p q r h x y) =
      modTwoCoeff hG p x * modTwoCoeff hG q y := by
  have := isCyclic_of_prime_card hG
  let : CommGroup G := IsCyclic.commGroup
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let b := zmodCharacterClass hg hG.symm.dvd
  -- Multiplication by b permutes the two classes, preserving zero.
  have step {i j : ℤ} (hij : i + 1 = j) (z : tateCohomology (Rep.trivial ℤ G (ZMod 2)) i) :
      modTwoCoeff hG j (cupMul (ZMod 2) i 1 j hij z b) = modTwoCoeff hG i z := by
    by_cases hz : z = 0
    · simp [hz]
    rw [(modTwoCoeff_eq_one_iff hG z).2 hz, modTwoCoeff_eq_one_iff]
    exact fun e ↦ hz ((cupMul_zmodCharacterClass_bijective hg hG hij).1
      (e.trans (by simp)))
  induction q using Int.induction_on generalizing r with
  | zero =>
    obtain rfl : r = p := by omega
    rcases (modTwoCoeff hG 0 y).eq_zero_or_eq_one with hy | hy
    · have := (map_eq_zero_iff _ (modTwoCoeff hG 0).injective).mp hy
      simp [this]
    · have := (modTwoCoeff hG 0).injective (hy.trans (modTwoCoeff_trivialOne hG).symm)
      simp [this]
  | succ i ih =>
    obtain ⟨z, rfl⟩ := (cupMul_zmodCharacterClass_bijective hg hG (r := i) rfl).2 y
    rw [← cupMul_assoc (r₁ := p + i) rfl rfl (by omega), step, step, ih rfl]
  | pred i ih =>
    have e := ih (r := r + 1) (by omega)
      (cupMul (ZMod 2) _ 1 _ (by omega) y b)
    rw [← cupMul_assoc h (by omega) rfl, step, step] at e
    exact e

/-- In Laurent coordinates, the product of the monomials with coefficients `a` and `b`
has coefficient `a b` in the sum of the degrees. -/
@[simp]
theorem cupMul_modTwoCoeff_symm {p q r : ℤ} (h : p + q = r) (a b : ZMod 2) :
    cupMul (ZMod 2) p q r h ((modTwoCoeff hG p).symm a) ((modTwoCoeff hG q).symm b) =
      (modTwoCoeff hG r).symm (a * b) := by
  apply (modTwoCoeff hG r).injective
  simp

/-- Multiplication by the degree-minus-one generator `s` shifts degrees down bijectively. -/
theorem cupMul_zmodNormKernelClass_bijective {r r' : ℤ} (h : r + -1 = r') :
    Function.Bijective fun x : tateCohomology (Rep.trivial ℤ G (ZMod 2)) r ↦
      cupMul (ZMod 2) r (-1) r' h x (zmodNormKernelClass hG.symm.dvd) := by
  rw [← Function.Bijective.of_comp_iff' (modTwoCoeff hG r').bijective]
  simpa [Function.comp_def] using (modTwoCoeff hG r).bijective

end Coefficients

variable {G : Type} [CommGroup G] [Fintype G] {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g)
  (hG : Nat.card G = 2)

/-- The degree-one character corresponds to `s⁻¹`. -/
@[simp]
theorem modTwoCoeff_zmodCharacterClass :
    modTwoCoeff hG 1 (zmodCharacterClass hg hG.symm.dvd) = 1 := by
  simpa using congrArg (modTwoCoeff hG 0) (cupMul_zmodCharacterClass_zmodNormKernelClass hg hG)

/-- The degree-two periodicity class corresponds to `s⁻²`. -/
@[simp]
theorem modTwoCoeff_zmodPeriodicityClass :
    modTwoCoeff hG 2 (zmodPeriodicityClass hg) = 1 := by
  rw [← cupMul_zmodCharacterClass_self_of_card_eq_two hg hG]
  simp

/-- The inverse periodicity class corresponds to `s²`. -/
@[simp]
theorem modTwoCoeff_zmodPeriodicityClassInv :
    modTwoCoeff hG (-2) (zmodPeriodicityClassInv hg) = 1 := by
  rw [← cupMul_zmodNormKernelClass_self_of_card_eq_two hg hG]
  simp

/-- The coordinate of a mod-two class is its coefficient with respect to the monomials of
`TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.LaurentExterior`, for every
generator. -/
theorem modTwoCoeff_eq_zmodCoeff (r : ℤ) :
    modTwoCoeff hG r = zmodCoeff hg hG.symm.dvd r := by
  refine LinearEquiv.ext fun x ↦ ?_
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · rw [(modTwoCoeff_eq_one_iff hG x).2 hx, eq_comm, ← ZMod.ne_zero_iff_eq_one, ne_eq,
      LinearEquiv.map_eq_zero_iff]
    exact hx

/-- **The Bockstein of `𝔽₂` coefficients in coordinates**: it preserves the coordinate of a class of
odd degree, and it vanishes on classes of even degree. -/
@[simp]
theorem modTwoCoeff_bockstein {G : Type} [Group G] [Fintype G] (hG : Nat.card G = 2) {r : ℤ}
    (x : tateCohomology (Rep.trivial ℤ G (ZMod 2)) r) :
    modTwoCoeff hG (r + 1) (bockstein G 2 r x) = if Odd r then modTwoCoeff hG r x else 0 := by
  have := isCyclic_of_prime_card hG
  let : CommGroup G := IsCyclic.commGroup
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  rw [modTwoCoeff_eq_zmodCoeff hg hG, modTwoCoeff_eq_zmodCoeff hg hG]
  exact zmodCoeff_bockstein hg hG x

end TauCeti.TateCohomology
