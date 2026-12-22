/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Divisible
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.DegreeThree
public import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.Algebra.GroupAction.Trivial
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import TauCeti.RingTheory.QuotSMulTop

/-!
# Scalar associator classes for a group of order two

For a group of order two, a normalized scalar associator has just one potentially
nonidentity value, on the triple of nonidentity elements. The pentagon requires its
square to be one. `TauCeti.groupCohomology.cyclicTwoH3Equiv` identifies the group
of square roots of unity with ordinary third cohomology by this explicit cocycle.
Even an unnormalized change of gauge cannot identify two distinct signs.

For the obstruction in degree four we use the periodic resolution. In positive even
degrees the cohomology with trivial unit coefficients vanishes exactly when every
unit is an `n`-th power, where `n` is the order of the finite cyclic group.
This holds for units of an algebraically closed field with the instance
from `TauCeti.FieldTheory.IsAlgClosed.Units`.

## References

* P. Etingof, D. Nikshych and V. Ostrik, *Fusion categories and homotopy theory*,
  Example 9.4 (the scalar cohomology calculation for Tambara–Yamagami extensions).
-/

public section

open Rep.FiniteCyclicGroup

/-- For a finite cyclic group the positive even scalar cohomology vanishes precisely
when raising a unit to the order of the group is surjective. -/
theorem Rep.FiniteCyclicGroup.subsingleton_groupCohomology_units_iff
    (G R : Type) [Group G] [Finite G] [IsCyclic G] [CommMonoid R]
    (i : ℕ) [NeZero i] (hi : Even i) :
    Subsingleton (groupCohomology (Rep.trivial ℤ G (Additive Rˣ)) i) ↔
      Function.Surjective (fun u : Rˣ => u ^ Nat.card G) := by
  let := Fintype.ofFinite G
  let : CommGroup G := IsCyclic.commGroup
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let e := groupCohomologyTrivialLinearEquivEven ℤ g hg (Additive Rˣ) i hi
  refine e.toEquiv.subsingleton_congr.trans
    (QuotSMulTop.subsingleton_iff_smul_right_surjective.trans ?_)
  -- On Additive Rˣ, natural scalar multiplication reduces to powering.
  simp only [natCast_zsmul]
  constructor
  · intro h u
    obtain ⟨v, hv⟩ := h (Additive.ofMul u)
    exact ⟨v.toMul, congrArg Additive.toMul hv⟩
  · intro h u
    obtain ⟨v, hv⟩ := h u.toMul
    exact ⟨Additive.ofMul v, congrArg Additive.ofMul hv⟩

/-- In particular, divisible units give zero scalar obstruction group in degree four. -/
theorem Rep.FiniteCyclicGroup.subsingleton_groupCohomology_units_four
    (G R : Type) [Group G] [Finite G] [IsCyclic G] [CommMonoid R] [IsRootableBy Rˣ ℕ] :
    Subsingleton (groupCohomology (Rep.trivial ℤ G (Additive Rˣ)) 4) :=
  (subsingleton_groupCohomology_units_iff G R 4 (by decide)).mpr
    (IsRootableBy.surjective_pow Rˣ ℕ (Nat.card_pos (α := G)).ne')

namespace TauCeti.groupCohomology

noncomputable section

variable {G R : Type} [Group G] [CommMonoid R] [DecidableEq G] (hG : Nat.card G = 2)

private def signCochain : Additive (rootsOfUnity 2 R) →+ (G × G × G → Additive Rˣ) where
  toFun ζ p := if p.1 = 1 ∨ p.2.1 = 1 ∨ p.2.2 = 1 then 0 else Additive.ofMul (ζ.toMul : Rˣ)
  map_zero' := by
    funext p
    simp
  map_add' x y := by
    funext p
    simp only [Pi.add_apply, toMul_add, Subgroup.coe_mul, ofMul_mul]
    split <;> simp

/-- The normalized associator cocycle with value `ζ` on the unique nonidentity triple. -/
def cyclicTwoCocycle : Additive (rootsOfUnity 2 R) →+
    cocycles₃ (Rep.trivial ℤ G (Additive Rˣ)) where
  toFun ζ := ⟨signCochain ζ, by
    rw [mem_cocycles₃_iff]
    intro a b c d
    rw [Rep.trivial_ρ_apply]
    obtain ⟨g, hg, hu⟩ := (Nat.card_eq_two_iff' (1 : G)).mp hG
    have gg : g * g = 1 := by rw [← sq, ← hG, pow_card_eq_one']
    have hz : Additive.ofMul (ζ.toMul : Rˣ) + Additive.ofMul (ζ.toMul : Rˣ) = 0 := by
      rw [← ofMul_mul, ← sq, (mem_rootsOfUnity _ _).mp ζ.toMul.property]
      rfl
    have casesG (x : G) : x = 1 ∨ x = g := or_iff_not_imp_left.mpr (hu x)
    rcases casesG a with rfl | rfl <;> rcases casesG b with rfl | rfl <;>
      rcases casesG c with rfl | rfl <;> rcases casesG d with rfl | rfl <;>
      simp [signCochain, gg, hg, hz]⟩
  map_zero' := Subtype.ext (map_zero signCochain)
  map_add' x y := Subtype.ext (map_add signCochain x y)

/-- Evaluation includes all three normalization conditions. -/
@[simp]
theorem cyclicTwoCocycle_apply (ζ : Additive (rootsOfUnity 2 R)) (a b c : G) :
    (cyclicTwoCocycle hG ζ).val (a, b, c) =
      if a = 1 ∨ b = 1 ∨ c = 1 then 0 else Additive.ofMul (ζ.toMul : Rˣ) :=
  (rfl)

/-- The gauge-invariant value at the nonidentity triple includes a correction term
for a representative which need not be normalized. -/
private theorem H3π_cyclicTwoCocycle_eq_imp {g : G} (hg : g ≠ 1)
    (ζ : Additive (rootsOfUnity 2 R)) (f : cocycles₃ (Rep.trivial ℤ G (Additive Rˣ)))
    (h : H3π _ (cyclicTwoCocycle hG ζ) = H3π _ f) :
    Additive.ofMul (ζ.toMul : Rˣ) = f.val (g, g, g) + f.val (g, 1, g) := by
  rw [H3π_eq_iff, mem_coboundaries₃_iff] at h
  obtain ⟨x, hx⟩ := h
  have gg : g * g = 1 := by rw [← sq, ← hG, pow_card_eq_one']
  have h₁ := hx g g g
  have h₂ := hx g 1 g
  simp only [gg, mul_one, one_mul, Pi.sub_apply,
    cyclicTwoCocycle_apply, hg, ↓reduceIte, or_self, true_or, or_true] at h₁ h₂
  rw [Rep.trivial_ρ_apply] at h₁ h₂
  exact sub_eq_zero.mp <| calc
    _ = (Additive.ofMul (ζ.toMul : Rˣ) - f.val (g, g, g)) + (0 - f.val (g, 1, g)) := by abel
    _ = 0 := by rw [← h₁, ← h₂]; abel

-- With the trivial action, the multiplicative cocycle and coboundary identities
-- reduce to the identities for Rep.trivial on Additive Rˣ.
attribute [local instance] trivialMulDistribMulAction

private theorem exists_cyclicTwoCocycle (f : cocycles₃ (Rep.trivial ℤ G (Additive Rˣ))) :
    ∃ ζ : Additive (rootsOfUnity 2 R), H3π _ (cyclicTwoCocycle hG ζ) = H3π _ f := by
  have hf : IsMulCocycle₃ ((Additive.toMul (α := Rˣ)) ∘ f.val) :=
    (isMulCocycle₃_iff _).mpr ((mem_cocycles₃_iff _).mp f.property)
  obtain ⟨w, hw, hb, hn⟩ := exists_normalized_of_isMulCocycle₃ hf
  obtain ⟨g, _, hu⟩ := (Nat.card_eq_two_iff' (1 : G)).mp hG
  have gg : g * g = 1 := by rw [← sq, ← hG, pow_card_eq_one']
  have hs : w (g, g, g) ∈ rootsOfUnity 2 R := by
    have h := ((isMulCocycle₃_iff _).mp hw) g g g g
    rw [gg, hn 1 g g (by simp), hn g g 1 (by simp), hn g 1 g (by simp),
      trivialMulDistribMulAction_smul, one_mul, mul_one] at h
    exact (mem_rootsOfUnity _ _).mpr ((sq _).trans h.symm)
  let ζ := Additive.ofMul (⟨w (g, g, g), hs⟩ : rootsOfUnity 2 R)
  have he : (cyclicTwoCocycle hG ζ).val = Additive.ofMul ∘ w := by
    funext ⟨a, b, c⟩
    rw [cyclicTwoCocycle_apply, Function.comp_apply]
    by_cases h : a = 1 ∨ b = 1 ∨ c = 1
    · rw [ite_eq_left h, hn a b c h]; rfl
    · rw [ite_eq_right h]
      push Not at h
      rw [hu a h.1, hu b h.2.1, hu c h.2.2]
      rfl
  refine ⟨ζ, Eq.symm ?_⟩
  rw [H3π_eq_iff, he, mem_coboundaries₃_iff]
  obtain ⟨x, hx⟩ := (isMulCoboundary₃_iff _).mp hb
  exact ⟨Additive.ofMul ∘ x, hx⟩

/-- Square roots of unity parametrize third cohomology via normalized associator cocycles. -/
def cyclicTwoH3Equiv : Additive (rootsOfUnity 2 R) ≃+
    groupCohomology (Rep.trivial ℤ G (Additive Rˣ)) 3 :=
  AddEquiv.ofBijective ((H3π _).toAddMonoidHom.comp (cyclicTwoCocycle hG)) <| by
    constructor
    · intro ζ ξ h
      obtain ⟨g, hg, _⟩ := (Nat.card_eq_two_iff' (1 : G)).mp hG
      have he := H3π_cyclicTwoCocycle_eq_imp hG hg ζ (cyclicTwoCocycle hG ξ) h
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Additive.ofMul.injective
      simpa [hg] using he
    · intro x
      obtain ⟨f, rfl⟩ := H3π_surjective _ x
      exact exists_cyclicTwoCocycle hG f

/-- The forward map takes the class of the normalized cocycle. -/
theorem cyclicTwoH3Equiv_apply (ζ : Additive (rootsOfUnity 2 R)) :
    cyclicTwoH3Equiv hG ζ = H3π _ (cyclicTwoCocycle hG ζ) :=
  (rfl)

/-- Extract the sign of a class directly from any representative. -/
theorem cyclicTwoH3Equiv_symm_H3π {g : G} (hg : g ≠ 1)
    (f : cocycles₃ (Rep.trivial ℤ G (Additive Rˣ))) :
    ((cyclicTwoH3Equiv hG).symm (H3π _ f)).toMul.val =
      Additive.toMul (α := Rˣ) (f.val (g, g, g)) * Additive.toMul (α := Rˣ) (f.val (g, 1, g)) :=
  congrArg Additive.toMul (H3π_cyclicTwoCocycle_eq_imp hG hg _ f
    ((cyclicTwoH3Equiv hG).apply_symm_apply _))

end

/-- Over a domain the two sign classes are distinct exactly outside characteristic two. -/
theorem card_groupCohomology_units_three_eq_two_iff {G R : Type} [Group G] [CommRing R]
    [NoZeroDivisors R] (hG : Nat.card G = 2) :
    Nat.card (groupCohomology (Rep.trivial ℤ G (Additive Rˣ)) 3) = 2 ↔ (2 : R) ≠ 0 := by
  classical
  let e := (cyclicTwoH3Equiv (R := R) hG).symm.toEquiv.trans Additive.toMul
  rw [Nat.card_congr e, card_rootsOfUnity_two_eq_two_iff]

end TauCeti.groupCohomology
