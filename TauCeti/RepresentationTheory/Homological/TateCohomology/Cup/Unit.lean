/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Product

/-!
# The unit of the Tate cup product

The class of `1` in degree-zero Tate cohomology of the trivial representation is the unit
for the cup product in every integer degree. The two unit laws use the right and left unitors
of the tensor product of representations. These identities normalize the cup product used in
Tate's theorem, including when the order of the finite group vanishes in the coefficient ring.

For integral coefficients, `cupH0_zsmul_bijective_of_isCoprime` gives bijectivity of cup product
with any multiple of the unit by an integer coprime to the group order.

The construction follows the standard normalization of the cup product in Artin and Tate,
*Class Field Theory*, Preliminaries §2.
-/

public noncomputable section

universe u

open CategoryTheory MonoidalCategory Rep

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

/-- The degree-zero Tate class of `1` in the trivial representation. -/
def cupUnit : tateCohomology (𝟙_ (Rep k G)) 0 :=
  H0π _ ⟨1, fun _ ↦ rfl⟩

/-- The unit of the cup product is `trivialOne` of the base ring: the underlying representation of
the monoidal unit `𝟙_ (Rep k G)` is the trivial representation on `k`. -/
theorem cupUnit_eq_trivialOne : cupUnit (k := k) (G := G) = trivialOne k :=
  (trivialOne_def k).symm

/-- The class of `1` is a right unit for the Tate cup product, after the right unitor identifies
`M ⊗ 𝟙` with `M`. -/
@[simp]
theorem cup_right_unit (M : Rep k G) (p : ℤ) (x : tateCohomology M p) :
    (tateCohomologyFunctor p).map (ρ_ M).hom
      (cupH0 M (𝟙_ (Rep k G)) p x cupUnit) = x := by
  rw [cupUnit, cupH0_H0π, ← ModuleCat.comp_apply, ← Functor.map_comp]
  have h : Rep.tensorInvariant M (⟨1, fun _ ↦ rfl⟩ : (𝟙_ (Rep k G)).ρ.invariants) ≫
      (ρ_ M).hom = 𝟙 M := by
    ext m
    have ht : (Rep.tensorInvariant M
        (⟨1, fun _ ↦ rfl⟩ : (𝟙_ (Rep k G)).ρ.invariants)).hom m = m ⊗ₜ[k] (1 : k) :=
      Rep.tensorInvariant_hom_apply M _ m
    simpa [Rep.hom_comp, Rep.hom_id, Representation.IntertwiningMap.comp_apply]
      using congrArg (TensorProduct.rid k M.V) ht
  simp [h]

/-- Cup product with the class of `1` is bijective in every degree. -/
theorem cupH0_cupUnit_bijective (M : Rep k G) (p : ℤ) :
    Function.Bijective fun x : tateCohomology M p ↦ cupH0 M (𝟙_ (Rep k G)) p x cupUnit := by
  have h : (fun x : tateCohomology M p ↦ (tateCohomologyFunctor p).map (ρ_ M).hom
      (cupH0 M (𝟙_ (Rep k G)) p x cupUnit)) = id := funext (cup_right_unit M p)
  refine ((ConcreteCategory.bijective_of_isIso
    ((tateCohomologyFunctor p).map (ρ_ M).hom)).of_comp_iff' _).1 ?_
  exact (congrArg Function.Bijective h).mpr Function.bijective_id

/-- The class of `1` is a left unit for the Tate cup product, after the left unitor identifies
`𝟙 ⊗ M` with `M`. -/
@[simp]
theorem cup_left_unit (M : Rep k G) (p : ℤ) (x : tateCohomology M p) :
    (tateCohomologyFunctor p).map (λ_ M).hom
      (cup0H (𝟙_ (Rep k G)) M p cupUnit x) = x := by
  rw [cup0H_apply, ← ModuleCat.comp_apply, ← Functor.map_comp,
    braiding_leftUnitor]
  simpa only [cup_zero_right] using cup_right_unit M p x

/-- Cup product with an integer `m` prime to `|G|`, read as a class of `H⁰(G, ℤ) = ℤ/|G|`, is
bijective. -/
theorem cupH0_zsmul_bijective_of_isCoprime {G : Type} [Group G] [Fintype G]
    (M : Rep ℤ G) {r m : ℤ}
    (hm : IsCoprime m (Nat.card G : ℤ)) :
    Function.Bijective fun x : tateCohomology M r ↦
      cupH0 M (Rep.trivial ℤ G ℤ) r x (m • trivialOne ℤ) := by
  have hone : Function.Bijective fun x : tateCohomology M r ↦
      cupH0 M (Rep.trivial ℤ G ℤ) r x (trivialOne ℤ) := by
    rw [← cupUnit_eq_trivialOne]
    -- `Rep.trivial ℤ G ℤ` is by definition the monoidal unit `𝟙_ (Rep ℤ G)` of `cupUnit`.
    exact cupH0_cupUnit_bijective M r
  -- `m` is invertible modulo `|G|`, and `|G|` kills the class of `1`.
  obtain ⟨a, b, hab⟩ := hm
  have ha : a • m • trivialOne (k := ℤ) (G := G) ℤ = trivialOne ℤ := by
    apply (H0LinearEquivTrivialIntZModCard G).injective
    have hab' : ((a * m : ℤ) : ZMod (Nat.card G)) = 1 := by
      rw [show a * m = 1 - b * Nat.card G by linarith]
      simp [-Nat.card_eq_fintype_card]
    simp [smul_smul, hab']
  -- Multiplication by `m` on the target is therefore inverted by multiplication by `a`.
  have key (t : tateCohomology (M ⊗ Rep.trivial ℤ G ℤ) r) : a • m • t = t := by
    obtain ⟨x, rfl⟩ := hone.2 t
    simp only
    rw [← map_zsmul, ← map_zsmul, ha]
  have hm' : Function.Bijective fun t : tateCohomology (M ⊗ Rep.trivial ℤ G ℤ) r ↦ m • t :=
    Function.bijective_iff_has_inverse.2 ⟨fun t ↦ a • t, key, fun t ↦ by
      simp only
      rw [← mul_zsmul', mul_zsmul, key]⟩
  have hmap : (fun x : tateCohomology M r ↦
      cupH0 M (Rep.trivial ℤ G ℤ) r x (m • trivialOne ℤ)) =
        (fun t ↦ m • t) ∘ fun x ↦ cupH0 M (Rep.trivial ℤ G ℤ) r x (trivialOne ℤ) :=
    funext fun x ↦ map_zsmul _ m _
  rw [hmap]
  exact hm'.comp hone

end TauCeti.TateCohomology
